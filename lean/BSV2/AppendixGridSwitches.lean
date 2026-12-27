import BSV2.AppendixGridScoreHit

/-! Consecutive chunks and their complements. Two masks are retained
so the same split can be reused by many distinct shear layers. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
open Expr
variable {o : ℕ} {x y : Address I}
variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score

theorem chunk_iff (hd : 0 < d) (i : Fin G) :
    i ∈ chunk G d j ↔ i.val/d=j := by
  simp only [chunk,mem_filter,mem_univ,true_and,← Nat.succ_mul,
    ← Nat.le_div_iff_mul_le hd,← Nat.div_lt_iff_lt_mul hd]
  omega

def mark (reverse : Bool) :=
  let e := op .eq (op .div (reg 0) (reg 3)) (reg 4)
  if reverse then op .sub (lit 1) e else e

def gateRegs (s : Mem) (G g d j : ℕ) := frame s [G,g,d,j]
def markCode (reverse : Bool) := stream 1 0 (mark reverse)
def gateTime (G : ℕ) := 16+30*G

theorem mark_ok (m s : Mem) (reverse : Bool) (hd : 0 < d) (hj : j < G/d)
    (hb : g+G ≤ B) :
    ∃ w, Cmd.Runs m (gateRegs s G g d j) B (3+G*15) w (markCode reverse) ∧
      Keeps g G m w ∧ ∀ i : Fin G,
        w (g+i.val) = if i ∈ (if reverse then (chunk G d j)ᶜ else chunk G d j)
          then 1 else 0 := by
  let f := fun i : ℕ => if reverse then 1-(if i/d=j then 1 else 0) else
    if i/d=j then 1 else 0
  let u := gateRegs s G g d j
  have h₁ := chunk_end hd hj
  have h₂ := hj.trans_le (Nat.div_le_self G d)
  have step (r : ℕ) (hr : r<G) (z : Mem) (_ : Keeps g r m z) (_ : ArrayAt z g r f) :
      Runs z (push u r) B 8 (f r) (mark reverse) := by
    let v := push u r
    have h₀ := Expr.slot_ok z 0 (s:=v) (x:=r) rfl (show r ≤ B by omega)
    have h₃ := Expr.slot_ok z 3 (s:=v) (x:=d) rfl (show d ≤ B by omega)
    have h₄ := Expr.slot_ok z 4 (s:=v) (x:=j) rfl (show j ≤ B by omega)
    have he := eq_ok (div_ok h₀ h₃ hd) h₄ (by omega)
    cases reverse with
    | false => exact he.mono (by decide)
    | true => exact sub_ok (lit_ok z v (show 1 ≤ B by omega)) he
  obtain ⟨w,hw,hk,hv⟩ := stream_data (s:=u) (i:=1) (j:=0) hb rfl rfl f step
  refine ⟨w,hw,hk,fun i => ?_⟩
  rw [hv _ i.isLt]
  cases reverse <;> simp only [f,Bool.false_eq_true,ite_false,ite_true,mem_compl,chunk_iff hd]
  split <;> simp_all

def switches := Cmd.seq (markCode false)
  (.call [reg 0,op .add (reg 1) (reg 0),reg 2,reg 3] (markCode true))

structure Marks (J : Finset (Fin G)) (m : Mem) (g : ℕ) : Prop where
  on : ∀ i : Fin G, m (g+i.val) = if i ∈ J then 1 else 0
  off : ∀ i : Fin G, m (g+G+i.val) = if i ∈ Jᶜ then 1 else 0

theorem switches_ok (s m : Mem) (hd : 0 < d) (hj : j < G/d) (hb : g+2*G ≤ B) :
    ∃ w, Cmd.Runs m (gateRegs s G g d j) B (gateTime G) w switches ∧
      Keeps g (2*G) m w ∧ Marks (chunk G d j) w g := by
  let u := gateRegs s G g d j
  obtain ⟨z,h₁,k₁,f₁⟩ := mark_ok m s false hd hj (by omega : g+G ≤ B)
  obtain ⟨w,h₂,k₂,f₂⟩ := mark_ok z u true hd hj (by omega : g+G+G ≤ B)
  have ht := chunk_end hd hj
  have hj' := hj.trans_le (Nat.div_le_self G d)
  have h₀ := Expr.slot_ok z 0 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have hg := Expr.slot_ok z 1 (s:=u) (x:=g) rfl (show g ≤ B by omega)
  have hh := Expr.slot_ok z 2 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have hi := Expr.slot_ok z 3 (s:=u) (x:=j) rfl (show j ≤ B by omega)
  have he := add_ok hg h₀ (by omega)
  have hr := Cmd.call_ok (.cons h₀ (.cons he (.cons hh (.cons hi .nil)))) h₂
  refine ⟨w,(Cmd.seq_ok h₁ hr).mono (by unfold gateTime;omega),fun i h => ?_,?_,f₂⟩
  · rw [k₂ _ (by omega),k₁ _ (by omega)]
  · intro i
    rw [k₂ _ (Or.inl (Nat.add_lt_add_left i.isLt _))]
    exact f₁ i

end Score
end BSV2.Appendix.Gen.Emit.Grid
