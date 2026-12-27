import BSV2.RAMShortCalls

/-! Machine specification, including the scratch interval, and its
single-coefficient base case. -/
namespace BSV2.RAM.Short
open Expr BSV2.Dyadic DFT
variable {D P B : ℕ}

def Spec (D : ℕ) (c : Cmd) : Prop :=
  ∀ {J P B} (s m : Mem), Valid J D P B → ∀ (x y : ℕ → Ring J.X),
    ArrayAt m J.a J.K (values x) → ArrayAt m J.b J.K (values y) →
    ∃ w, Cmd.Runs m (J.regs s) B (duration D J.h J.K) w c ∧
      Keeps J.u (P-J.u) m w ∧ ArrayAt w J.u J.T (values (product J.K x y))

def firstWord := branch (reg 0) (lit 0)
  (reduce2 .mul (reg 5) (load (reg 3)) (load (reg 4)))
def base : Cmd := .call [reg 6,lit 2,reg 4,reg 5,modWord 0] (stream 0 1 firstWord)

theorem base_ok : Spec 0 base := by
  intro J P B s m h x y f g
  have hk := h.depth
  rw [Nat.zero_mul] at hk
  have he : J.K = 1 := by rw [h.length,Nat.eq_zero_of_le_zero hk,pow_zero]
  have ht : J.T=2 := by rw [Job.T,he,Nat.mul_one]
  have h₁ := h.left
  have h₂ := h.right
  have hu := h.output
  have hw := h.work
  have hp := h.bound
  have hb : J.u+2 ≤ B := by omega
  have ha : Args m (J.regs s) B 14 [J.u,2,J.a,J.b,modulus J.X]
      [reg 6,lit 2,reg 4,reg 5,modWord 0] :=
    .cons (slot_ok _ 6 rfl (by omega : J.u ≤ B)) (.cons (lit_ok _ _ h.two)
      (.cons (slot_ok _ 4 rfl (by omega : J.a ≤ B)) (.cons (slot_ok _ 5 rfl (by omega : J.b ≤ B))
        (.cons (modWord_ok _ h.toFit rfl) .nil))))
  let v := frame (J.regs s) [J.u,2,J.a,J.b,modulus J.X]
  have step (i : ℕ) (hi : i<2) (w : Mem) (hw' : Keeps J.u i m w)
      (_ : ArrayAt w J.u i (values (product J.K x y))) :
      Runs w (push v i) B 9 (values (product J.K x y) i) firstWord := by
    have I := slot_ok w 0 (s:=push v i) (x:=i) rfl (by omega : i ≤ B)
    by_cases h0 : i=0
    · subst i
      have A := slot_ok w 3 (s:=push v 0) (x:=J.a) rfl (by omega : J.a ≤ B)
      have C := slot_ok w 4 (s:=push v 0) (x:=J.b) rfl (by omega : J.b ≤ B)
      have V := slot_ok w 5 (s:=push v 0) (x:=modulus J.X) rfl h.arithmetic.base
      have U := read_ok A ((f.left hw' h₁) 0 h.positive) (val_fits h.arithmetic _)
      have Y := read_ok C ((g.left hw' h₂) 0 h.positive) (val_fits h.arithmetic _)
      simp only [values,he,product,Finset.sum_range_one,Nat.add_zero,↓reduceIte]
      exact no_ok I _ (dynamic_mul h.arithmetic V U Y)
    · have e : product J.K x y i = 0 := by simp only [he,product,Finset.sum_range_one,Nat.add_zero,ite_eq_right (Ne.symm h0)]
      rw [values,e,ZMod.val_zero]
      exact (yes_ok I h0 (lit_ok _ _ (Nat.zero_le _))
        (reduce2 .mul (reg 5) (load (reg 3)) (load (reg 4)))).mono (by omega)
  obtain ⟨w,hc,hkeep,hf⟩ := stream_data (s:=v) (i:=0) (j:=1) hb rfl rfl _ step
  rw [ht]
  refine ⟨w,(Cmd.call_ok ha hc).mono ?_,hkeep.subset le_rfl (by omega),hf⟩
  simp only [duration,factor,he,Nat.mul_one]
  omega

end BSV2.RAM.Short
