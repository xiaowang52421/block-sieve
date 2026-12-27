import BSV2.AppendixProductVisits

/-! One visit to a computed level. The inactive branch still pays
for its test and, separately, all recomputation of the shape. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

def visit (l : ℕ) (e : Expr) (body : Cmd) :=
  Cmd.call [sizeAt l 3 e,rowsAt l 2 3 e] (active l body)
def shapeTime (U : ℕ) := 16+62*(bits U)^3+124*(bits U)^4
def fee (U : ℕ) := shapeTime U+activeTime U
def charge (F : ℕ → ℕ → ℕ) (l Q U i : ℕ) :=
  let u := size l U i
  if 32<bits u then F (rows l Q U i) u else 0
def atInput (m : Mem) (h l Q U i : ℕ) (X Y : Grid (V b L)) :=
  Inputs m h Q U (rows l Q U i) (size l U i) (data l U X i) (data l U Y i)
def atOutput (m : Mem) (h l Q U i : ℕ) (X Y : Grid (V b L)) :=
  Stored m h (rows l Q U i) (2*size l U i)
    (convolve (size l U i) (data l U X i) (data l U Y i))

namespace Arena
variable (env : Arena b L B Q U l h)
include env

theorem shapeArgs {r p : ℕ} (hr : s r=U) (hp : s p=Q)
    (he : Runs m s B 7 i e) (hi : i≤bits U) :
    Args m s B (shapeTime U) [size l U i,Product.rows l Q U i]
      [sizeAt l r e,rowsAt l p r e] := by
  rw [show shapeTime U =
    7+62*(bits U)^3+1+(7+124*(bits U)^4+1+0) by unfold shapeTime;omega]
  exact .cons (env.sizeAt_ok hr he hi) (.cons (env.rowsAt_ok hp hr he hi) .nil)

theorem skip_active (s : Mem) (i : ℕ) (hs : Slice Q U q u)
    (hb : bits u≤32) (m : Mem) (c : Cmd) :
    Cmd.Runs m (viewRegs s L Q U h i q u) B (activeTime U+0) m (active l c) := by
  let g := viewRegs s L Q U h i q u
  have ht := small_ok (s:=g) (u:=u) (i:=0) rfl m hs.order env.threshold
    (env.capacity hs).2.1
  rw [ite_eq_left hb] at ht
  have hh : Cmd.Runs m g B 1 m .skip := Trace.good_pay _ (Nat.zero_le _) _
  exact (Cmd.yes_ok ht one_ne_zero hh _).mono (by unfold activeTime;omega)

theorem forwardVisit [NeZero b] (s : Mem) (ξ : ZMod b)
    (he : Runs m (push (coreRegs s L Q U h) j) B 7 i e) (hi : i≤bits U)
    (hx : atInput m h l Q U i X Y) :
    ∃ v, Cmd.Runs m (push (coreRegs s L Q U h) j) B
        (fee U+charge (forwardTime b l) l Q U i) v (visit l e (twoCalls ξ l)) ∧
      Keeps h (storage Q U) m v ∧ atInput v h l Q U (i+1) X Y := by
  have hg := env.shapeArgs (r:=3) (p:=2) rfl rfl he hi
  have hs := env.layer i
  by_cases hb : 32<bits (size l U i)
  · obtain ⟨v,hv,hk,hy⟩ := env.forward s ξ hs hb hx j
    have ht := Cmd.call_ok hg (env.active_ok s hs hb hv)
    refine ⟨v,ht.mono (by simp only [charge,hb,ite_true,fee,add_assoc];exact le_rfl),hk,?_⟩
    rw [atInput,size_large hb,rows_large Q hb,data_large X hb,data_large Y hb]
    exact hy
  have hr := le_of_not_gt hb
  have ht := Cmd.call_ok hg (env.skip_active s j hs hr m (twoCalls ξ l))
  refine ⟨m,ht.mono (by simp only [charge,hb,ite_false,fee,add_assoc];exact le_rfl),
    Keeps.refl _ _ _,?_⟩
  rw [atInput,size_small hr,rows_small Q hr,data_small X hr,data_small Y hr]
  exact hx

theorem backwardVisit [NeZero b] [Nontrivial (V b L)] (s : Mem) (ξ : ZMod b)
    (hz : ξ*(l:ZMod b)=1)
    (he : Runs m (push (coreRegs s L Q U h) j) B 7 i e) (hi : i≤bits U)
    (hx : atOutput m h l Q U (i+1) X Y) :
    ∃ v, Cmd.Runs m (push (coreRegs s L Q U h) j) B
        (fee U+charge (backwardTime b l) l Q U i) v (visit l e (oneCall ξ l)) ∧
      Keeps h (storage Q U) m v ∧ atOutput v h l Q U i X Y := by
  have hg := env.shapeArgs (r:=3) (p:=2) rfl rfl he hi
  have hs := env.layer i
  by_cases hb : 32<bits (size l U i)
  · rw [atOutput,size_large hb,rows_large Q hb,data_large X hb,data_large Y hb] at hx
    obtain ⟨v,hv,hk,hy⟩ := env.backward s ξ hz hs hb _ _ hx j
    have ht := Cmd.call_ok hg (env.active_ok s hs hb hv)
    exact ⟨v,ht.mono (by simp only [charge,hb,ite_true,fee,add_assoc];exact le_rfl),hk,hy⟩
  have hr := le_of_not_gt hb
  have ht := Cmd.call_ok hg (env.skip_active s j hs hr m (oneCall ξ l))
  rw [atOutput,size_small hr,rows_small Q hr,data_small X hr,data_small Y hr] at hx
  exact ⟨m,ht.mono (by simp only [charge,hb,ite_false,fee,add_assoc];exact le_rfl),
    Keeps.refl _ _ _,hx⟩

end Arena

end BSV2.Appendix.Product.Machine
