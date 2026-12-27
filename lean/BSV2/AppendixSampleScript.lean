import BSV2.AppendixSamplePair

/-!
A small recursively usable two-axis script over Z/3. It implements
the exact transform, but its two calls are much too many to meet the
asymptotic certificate inequality. It is used only for executable
checks, never for a claimed fast bound.
-/
namespace BSV2.Appendix.Gen.Sample
open Kernel Matrix Tensor

def residue : ZMod 2 ≃ Fin (Fintype.card (Plane 2 2)/2) :=
  (digitEquiv 2).symm.trans (finCongr (by rw [plane_card];decide))

def rightDigit : Plane 2 2 ≃ Split (Plane 2 2) 2 :=
  (finTwoArrowEquiv _).trans (residue.prodCongr (Equiv.refl _))

def leftDigit : Plane 2 2 ≃ Split (Plane 2 2) 2 :=
  ((finTwoArrowEquiv _).trans (Equiv.prodComm _ _)).trans (residue.prodCongr (Equiv.refl _))

def program : Script R (Plane 2 2) 2 (Fin 1) (Fin 1) :=
  .put (.inr (.inr rightDigit),some 0,none)
    (.put (.inr (.inr leftDigit),some none,none) (.done (fun _ => some none)))

def script : Template R 2 := ⟨2,1,program⟩

def point : Fin 4 ≃ Plane 2 2 := (planeOrder 2 2).symm

theorem axis_identity : axis F leftDigit * axis F rightDigit = chars F (Fin 2) := by
  ext u v
  obtain ⟨i,rfl⟩ := point.surjective u
  obtain ⟨j,rfl⟩ := point.surjective v
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem exact : Implements F script.code (chars F (Fin script.width)) := by
  intro f
  funext x i
  change Fin 1 at i
  have e : i=0 := Subsingleton.elim ..
  subst i
  change Fin 1 → Columns f (Plane 2 2) → R at x
  change (power (axis F leftDigit) f).mulVec
    ((power (axis F rightDigit) f).mulVec (x 0)) =
    (power (chars F (Fin 2)) f).mulVec (x 0)
  rw [← power_mulVec,axis_identity]

theorem insufficient (j : ℕ) :
    ¬ (4*script.code.calls)^(2*(j+1)) ≤ script.rows^(2*(j+1))*script.width^((j+1)+1) := by
  change ¬ (4*2)^(2*(j+1)) ≤ 1^(2*(j+1))*2^((j+1)+1)
  rw [one_pow,one_mul,show (4:ℕ)*2=2^3 by decide,← pow_mul]
  exact not_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))

def fourier (k : ℕ) := compile F script (by decide) (by decide) k

theorem fourier_ok (k : ℕ) : (fourier k).Good (dft F) := compile_good _ _ exact k

def shear (k : ℕ) := shearTable paired script (by decide) (by decide) k

end BSV2.Appendix.Gen.Sample
