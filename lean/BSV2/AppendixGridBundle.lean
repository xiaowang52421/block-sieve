import BSV2.AppendixGridFieldFill

/-! Writes the permutation, widths and starts, allocating a worst-case
N words for each column. Subsequent traversals use only their actual
lengths V, M and M. The unused suffixes need no initialization. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}

def bundleRegs (s : Mem) (v a d o N : ℕ) := frame s [N,v,a,d,o]

def fieldCode (f : Field) (j : ℕ) :=
  let u := op .add (reg 0) (lit 1)
  Cmd.call [reg 0,reg 1,reg 2,op .add (reg 2) (reg 0),
    op .add (reg 2) (op .mul (lit 2) (reg 0)),reg 3,
    op .add (reg 3) u,op .add (reg 3) (op .mul (lit 2) u),
    op .add (reg 4) (op .mul (lit j) (reg 0))] f.writeCode

theorem fieldCode_ok (ws : Workspace D m v c a d B) (f : Field) (s : Mem)
    (hc : c ≤ o) (ho : o+j*total I+total I ≤ a) (hj : j ≤ 2) :
    ∃ w, Cmd.Runs m (bundleRegs s v a d o (total I)) B (38+Field.writeTime (total I))
        w (fieldCode f j) ∧
      Keeps (o+j*total I) (total I) m w ∧ f.Ready D w (o+j*total I) (total I) := by
  let u := bundleRegs s v a d o (total I)
  have ha := ws.middle
  have hd := ws.high
  have hv := ws.mask.room
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=total I) rfl ws.room
  have h₁ := Expr.slot_ok m 1 (s:=u) (x:=v) rfl (show v ≤ B by omega)
  have h₂ := Expr.slot_ok m 2 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have h₃ := Expr.slot_ok m 3 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=o) rfl (show o ≤ B by omega)
  have h₂' := lit_ok m u (show 2 ≤ B by omega)
  have hp := add_ok h₀ (lit_ok m u (show 1 ≤ B by omega)) (by omega)
  have h₅ := add_ok h₂ h₀ (by omega)
  have h₆ := add_ok h₂ (mul_ok h₂' h₀ (by omega)) (by omega)
  have h₇ := add_ok h₃ hp (by omega)
  have h₈ := add_ok h₃ (mul_ok h₂' hp (by omega)) (by omega)
  have h₉ := add_ok h₄ (mul_ok (lit_ok m u (show j ≤ B by omega)) h₀ (by omega)) (by omega)
  obtain ⟨w,hw,hk,he⟩ := Field.fill_ok ws f u (by omega) ho
  exact ⟨w,Cmd.call_ok (.cons h₀ (.cons h₁ (.cons h₂ (.cons h₅ (.cons h₆
    (.cons h₃ (.cons h₇ (.cons h₈ (.cons h₉ .nil))))))))) hw,hk,he⟩

structure Present (D : Layout I) (m : Mem) (o : ℕ) : Prop where
  route : Field.route.Ready D m o (total I)
  width : Field.width.Ready D m (o+total I) (total I)
  offset : Field.offset.Ready D m (o+2*total I) (total I)

def bundle := Cmd.seq (fieldCode .route 0) (.seq (fieldCode .width 1) (fieldCode .offset 2))

def bundleTime (N : ℕ) := 3*(38+Field.writeTime N)

theorem bundle_ok (ws : Workspace D m v c a d B) (s : Mem)
    (hc : c ≤ o) (ho : o+3*total I ≤ a) :
    ∃ w, Cmd.Runs m (bundleRegs s v a d o (total I)) B (bundleTime (total I)) w bundle ∧
      Keeps o (3*total I) m w ∧ Present D w o := by
  obtain ⟨m₁,h₁,hk₁,he₁⟩ := fieldCode_ok (j:=0) ws .route s hc (by omega) (by decide)
  simp only [zero_mul,add_zero] at hk₁ he₁
  have ws₁ := ws.frame hk₁ hc (by omega)
  obtain ⟨m₂,h₂,hk₂,he₂⟩ := fieldCode_ok (j:=1) ws₁ .width s hc (by omega) (by decide)
  simp only [one_mul] at hk₂ he₂
  have ws₂ := ws₁.frame hk₂ (by omega) (by omega)
  obtain ⟨w,h₃,hk₃,he₃⟩ := fieldCode_ok (j:=2) ws₂ .offset s hc (by omega) (by decide)
  refine ⟨w,(Cmd.seq_ok h₁ (Cmd.seq_ok h₂ h₃)).mono (by unfold bundleTime;omega),
    fun i hi => ?_,⟨he₁.transfer ?_,he₂.transfer ?_,he₃⟩⟩
  · rw [hk₃ _ (by omega),hk₂ _ (by omega),hk₁ _ (by omega)]
  · intro i hi
    rw [hk₃ _ (by omega),hk₂ _ (by omega)]
  · intro i hi
    exact hk₃ _ (Or.inl (by omega))

end BSV2.Appendix.Gen.Emit.Grid
