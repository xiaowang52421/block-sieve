import BSV2.RAMRules

/-! Shift a list of physical words down in place, clearing the remainder. -/
namespace BSV2.RAM.Directory
open Expr

private def shiftMem (len : ℕ) (m : Mem) (k : ℕ) : Mem :=
  fun a => if a < k then (if a < len then m (a+1) else 0) else m a

private theorem shiftMem_zero (len : ℕ) (m : Mem) : shiftMem len m 0 = m := by
  funext a
  simp [shiftMem]

private theorem shiftMem_step (len : ℕ) (m : Mem) (i : ℕ) :
    write (shiftMem len m i) i (if i<len then m (i+1) else 0) = shiftMem len m (i+1) := by
  funext a
  by_cases ha : a=i
  · subst a
    simp [write,shiftMem]
  · have he : (a < i) = (a < i+1) := propext (by omega)
    simp only [write,ha,↓reduceIte,shiftMem,he]

def shift : Cmd :=
  .repeatN (reg 1) (.store (reg 0)
    (branch (op .lt (reg 0) (reg 1)) (load (op .add (reg 0) (lit 1))) (lit 0)))

theorem shift_ok {P len span : ℕ} {s m : Mem} (h0 : s 0=len) (h1 : s 1=span)
    (hl : len ≤ span) (hP : span+1 ≤ P) (hv : ∀ i, i ≤ P → m i ≤ P) :
    ∃ m', Cmd.Runs m s P (128*(span+1)) m' shift ∧
      ∀ i<span, m' i=if i<len then m (i+1) else 0 := by
  let f := shiftMem len m
  have hp : 1 ≤ P := by omega
  have start : Runs m s P 1 span (reg 1) := by
    simpa only [h1] using (reg_ok m 1 (show s 1 ≤ P by rw [h1]; omega))
  have body (i : ℕ) (hi : i<span) :
      Cmd.Runs (f i) (push s i) P 12 (f (i+1))
        (.store (reg 0) (branch (op .lt (reg 0) (reg 1))
          (load (op .add (reg 0) (lit 1))) (lit 0))) := by
    have hiP : i+1 ≤ P := by omega
    have hlen : (push s i) 1 = len := h0
    have r0 : Runs (f i) (push s i) P 1 i (reg 0) :=
      reg_ok (f i) 0 (show (push s i) 0 ≤ P by change i ≤ P; omega)
    have r1 : Runs (f i) (push s i) P 1 len (reg 1) := by
      simpa only [hlen] using (reg_ok (f i) 1 (show (push s i) 1 ≤ P by rw [hlen]; omega))
    have test : Runs (f i) (push s i) P 3 (if i<len then 1 else 0)
        (op .lt (reg 0) (reg 1)) := lt_ok r0 r1 hp
    have V : Runs (f i) (push s i) P 10 (if i<len then m (i+1) else 0)
        (branch (op .lt (reg 0) (reg 1)) (load (op .add (reg 0) (lit 1))) (lit 0)) := by
      by_cases h : i<len
      · have eqn : f i (i+1) = m (i+1) := by
          simp only [f,shiftMem,show ¬ i+1 < i by omega,↓reduceIte]
        have addr : Runs (f i) (push s i) P 3 (i+1) (op .add (reg 0) (lit 1)) :=
          op_ok .add r0 (lit_ok _ _ hp) hiP
        have value : Runs (f i) (push s i) P 4 (m (i+1)) (load (op .add (reg 0) (lit 1))) := by
          simpa only [eqn] using (load_ok addr (show f i (i+1) ≤ P by rw [eqn]; exact hv _ hiP))
        simpa only [h,↓reduceIte] using
          ((yes_ok (by simpa only [h,↓reduceIte] using test) (by decide) value (lit 0)).mono
            (by decide : 3+(1+4) ≤ 10))
      · simpa only [h,↓reduceIte] using
          ((no_ok (by simpa only [h,↓reduceIte] using test)
            (load (op .add (reg 0) (lit 1))) (lit_ok (f i) (push s i) (by omega : 0 ≤ P))).mono
              (by decide : 3+(1+1) ≤ 10))
    have C := Cmd.store_ok r0 V
    rw [show write (f i) i (if i<len then m (i+1) else 0) = f (i+1) from
      shiftMem_step len m i] at C
    exact C.mono (by decide)
  have C := Cmd.repeat_ok start f (shiftMem_zero len m) body
  refine ⟨f span,?_,?_⟩
  · exact C.mono (by omega)
  · intro i hi
    simp [f,shiftMem,hi]

end BSV2.RAM.Directory
