import BSV2.AppendixGridDispatch

/-! The occupied intervals may be written in any order. A single
scratch region is reused for all calls, with the same cache installed. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]

theorem dispatch_ok [NeZero b] (h : Inside P D B L a d R)
    (hp : P.Sound) (s : Mem) (p : Bool) (hl : Ledger D m o)
    (ho : o+storage (total I) ≤ a) (hr : P.ready m)
    (A : PowerVec (ZMod b) E e) (x : Coding.Cell I e → V b L) (j : Fin e)
    (hx : Row D true m a (fun y => x (y,j))) :
    ∃ w, Cmd.Runs m (blockRegs s D.M L P.base a d o (total I) p) B
        (visits P D) w (dispatch P.driver) ∧
      Bank.Protect d R a D.V m w ∧ P.ready w ∧ Ledger D w o ∧
      Row D true w a (fun y => action D.pairs A p x (y,j)) := by
  let z := fun y => x (y,j)
  have hm := D.blocks_le.trans ((Nat.le_add_left ..).trans
    (h.data.trans ((Nat.le_add_right ..).trans h.fits)))
  obtain ⟨w,hw,hk,hr',he⟩ := hp.batch (h.schedule p z) rfl hm hr
    (hx.inputs p) (h.lookups hp s p z hl ho)
  have hf := h.protect hk
  refine ⟨w,hw.mono (jobs_cost P D a p z),hf,hr',
    hl.left (hf.keeps h.data) ho,row_output A x j he⟩

def passRegs (s : Mem) (V M L t o N u a d : ℕ) (p : Bool) :=
  permRegs (frame s [M,L,t,d,p.toNat,widthAt o N,offsetAt o N]) V o u a

def callBlocks : List Expr := [reg 4,reg 5,reg 6,reg 3,reg 7,reg 8,reg 9,reg 10]
def callBack : List Expr := [reg 0,reg 1,reg 3,reg 2]

def pass (D : Bank.Driver) := Cmd.seq (permute false)
  (.seq (.call callBlocks (dispatch D)) (.call callBack (permute true)))

theorem passArgs [NeZero b] (h : Inside P D B L a d R)
    (hp : P.Sound) (s m : Mem) (p : Bool)
    (ho : o+storage (total I) ≤ u) (hu : u+D.V ≤ a) :
    let f := passRegs s D.V D.M L P.base o (total I) u a d p
    Args m f B 16 [D.M,L,P.base,a,d,p.toNat,widthAt o (total I),offsetAt o (total I)]
      callBlocks ∧ Args m f B 8 [D.V,routeAt o,a,u] callBack := by
  let f := passRegs s D.V D.M L P.base o (total I) u a d p
  have hM := D.blocks_le
  have ha := h.data
  have hd := (Nat.le_add_right ..).trans h.fits
  have ht := hp.header.trans h.stop
  have h₂ := h.two
  unfold storage at ho
  have h₀ := Expr.slot_ok m 0 (s:=f) (x:=D.V) rfl (show D.V ≤ B by omega)
  have h₁ := Expr.slot_ok m 1 (s:=f) (x:=routeAt o) rfl (show routeAt o ≤ B by unfold routeAt;omega)
  have h₃ := Expr.slot_ok m 2 (s:=f) (x:=u) rfl (show u ≤ B by omega)
  have h₄ := Expr.slot_ok m 3 (s:=f) (x:=a) rfl (show a ≤ B by omega)
  have h₅ := Expr.slot_ok m 4 (s:=f) (x:=D.M) rfl (show D.M ≤ B by omega)
  have h₆ := Expr.slot_ok m 5 (s:=f) (x:=L) rfl (Nat.lt_two_pow_self.le.trans h.space.span)
  have h₇ := Expr.slot_ok m 6 (s:=f) (x:=P.base) rfl (show P.base ≤ B by omega)
  have h₈ := Expr.slot_ok m 7 (s:=f) (x:=d) rfl hd
  have h₉ := Expr.slot_ok m 8 (s:=f) (x:=p.toNat) rfl (p.toNat_le.trans (by decide : 1 ≤ 2) |>.trans h₂)
  have h₁₀ := Expr.slot_ok m 9 (s:=f) (x:=widthAt o (total I)) rfl
    (show widthAt o (total I) ≤ B by unfold widthAt;omega)
  have h₁₁ := Expr.slot_ok m 10 (s:=f) (x:=offsetAt o (total I)) rfl
    (show offsetAt o (total I) ≤ B by unfold offsetAt;omega)
  exact ⟨.cons h₅ (.cons h₆ (.cons h₇ (.cons h₄ (.cons h₈ (.cons h₉
    (.cons h₁₀ (.cons h₁₁ .nil))))))),.cons h₀ (.cons h₁ (.cons h₄ (.cons h₃ .nil)))⟩

end BSV2.Appendix.Gen.Emit.Grid
