import BSV2.DirectoryBasic

/-! Trace rules charge the actual number of executed instructions. -/
namespace BSV2.RAM.Directory
open Trace
variable {α β : Type} {P F : ℕ}

theorem scaled_pay (x : α) (k q : ℕ) {p : ℕ} (hp : p ≤ P) (hf : 0 < F) :
    Good P ((pay x k q).ticks*F) (pay x k q).out (pay x k p) :=
  ⟨rfl,Nat.le_mul_of_pos_right _ hf,hp,rfl⟩

theorem scaled_bind {a b : Trace α} {f g : α → Trace β}
    (h : Good P (a.ticks*F) a.out b)
    (k : Good P ((f a.out).ticks*F) (f a.out).out (g a.out)) :
    Good P (((a.bind f).ticks)*F) (a.bind f).out (b.bind g) := by
  change Good P ((a.ticks+(f a.out).ticks)*F) (f a.out).out (b.bind g)
  rw [Nat.add_mul]
  exact h.bind k

theorem scaled_loop {B : ℕ} {f g : ℕ → α → Trace α} {z : α}
    (step : ∀ i v, (f i v).peak ≤ B → (f i v).valid = true →
      Good P ((f i v).ticks*F) (f i v).out (g i v))
    (hBP : B ≤ P) (hF : 0 < F) (k : ℕ)
    (hb : (loop f z k).peak ≤ B) (hv : (loop f z k).valid = true) :
    Good P ((loop f z k).ticks*F) (loop f z k).out (loop g z k) := by
  induction k with
  | zero => exact scaled_pay z 2 0 (Nat.zero_le _) hF
  | succ i ih =>
    have hl : (loop f z i).peak ≤ B := (le_max_left _ _).trans hb
    have hs : (f i (loop f z i).out).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    have hi : i+1 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    have hv' : (loop f z i).valid = true ∧ (f i (loop f z i).out).valid = true := by
      simpa only [loop,Trace.bind,Trace.pay,Bool.and_true,Bool.and_eq_true] using hv
    have h₁ := ih hl hv'.1
    have h₂ := step i _ hs hv'.2
    have h₃ := scaled_pay (f i (loop f z i).out).out 3 (i+1) (hi.trans hBP) hF
    simpa only [loop] using (scaled_bind h₁ (scaled_bind h₂ h₃))

end BSV2.RAM.Directory
