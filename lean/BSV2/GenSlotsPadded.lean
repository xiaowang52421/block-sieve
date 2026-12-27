import BSV2.GenSlotsIndex
import BSV2.GenWeights

/-! Interpolate from a vector indexed by every band. Missing positions have zero weight and transpose uses the same stored coefficients. -/
namespace BSV2.RAM.Gen.Slots
open Appendix.Gen.Emit Finset Curve
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {n k : A → ℕ} {S : A → Finset ℕ} {p d : ℕ} [hp : Fact p.Prime]

section
variable {R E O : Type} [CommRing R] [CommRing E] [Algebra R E]
  {m s r : ℕ} (B : PowerVec R E r) (hr : 0<r) (z : Fin s → E) (J : Fin m → Fin s)

noncomputable def padded (a : Fin m) (c : Fin s × Fin r) :=
  ∑ i, if J i=c.1 then Coding.rowMatrix B hr z J a (i,c.2) else 0

theorem apply_padded (a : Fin m) (data : Fin s × Fin r → R) :
    ∑ c, padded B hr z J a c * data c =
      ∑ t : Fin m × Fin r, Coding.rowMatrix B hr z J a t * data (J t.1,t.2) := by
  simp only [padded,Fintype.sum_prod_type,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp

theorem as_recovery (T : Finset O) (P : ↥T → Fin m → Fin s) (D : Coding.Scans s r O → R)
    (o : ↥T) (a : Fin m) :
    (∑ c : Fin s × Fin r, padded B hr z (P o) a c * D (c.1,c.2,o.val)) =
      Coding.recovery B hr z T P D (o,a) :=
  apply_padded B hr z (P o) a (fun c => D (c.1,c.2,o.val))

end

end BSV2.RAM.Gen.Slots
