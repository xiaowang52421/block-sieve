import BSV2.AppendixBankCode

/-! An entire bank from one successful component certificate. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n : ℕ} [NeZero b] {A : Engine (ZMod b)}
  {s m w : Mem}
open Expr

def Filled (A : Engine (ZMod b)) (j t v K i : ℕ) (m : Mem) :=
  ∀ k < i, BoundPage A j t v K k m

theorem Filled.succ (h : Filled A j t v K i m) (hi : i ≤ K)
    (hk : Keeps (address t v K i) (space v i) m w) (hp : BoundPage A j t v K i w) :
    Filled A j t v K (i+1) w := by
  intro k he
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with h'|rfl
  · exact (h k h').left hk (earlier t v h' hi)
  · exact hp

theorem Compiler.fill_ok (C : Compiler A) (s m : Mem) (hj : 3 ≤ j)
    (hv : fee (A.code j) ≤ v) (hb : t+size v K ≤ B)
    (hw : ceiling t v K C.degree ≤ B) :
    ∃ w, Cmd.Runs m (inputs s t v K (A.code j)) B (duration v K C.degree) w C.fill ∧
      Keeps t (size v K) m w ∧ Book A j t v K w := by
  let I := fun i w => Keeps t (size v K) m w ∧ Filled A j t v K i w
  have h := (room_size v K).2.2
  have rk := slot_ok (s:=inputs s t v K (A.code j)) m 1 (x:=K) rfl (show K ≤ B by omega)
  have r := add_ok rk (lit_ok m _ (show 1 ≤ B by omega)) (by omega)
  have hz : I 0 m := ⟨Keeps.refl _ _ _,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨w,hc,he,hf⟩ := Cmd.repeat_const (u:=steps v K C.degree+38) (c:=C.step) r I hz
    (fun i hi u hu => by
      have hi' := Nat.le_of_lt_succ hi
      obtain ⟨v',h₁,h₂,h₃⟩ := C.step_ok s u hj hv hi' hb hw
      obtain ⟨h₄,h₅⟩ := interval t v hi'
      exact ⟨v',h₁,hu.1.trans (h₂.subset h₄ h₅),hu.2.succ hi' h₂ h₃⟩)
  exact ⟨w,hc.mono (le_of_eq (by unfold duration;ring)),he,⟨hj,hv,fun _ hk => hf _ (Nat.lt_succ_of_le hk)⟩⟩

end BSV2.Appendix.Gen.Emit.Bank
