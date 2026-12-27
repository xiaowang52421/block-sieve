import BSV2.AppendixLaw

/-! Common diagonalization, tensor powers, and scalar extension. -/
namespace BSV2.Appendix
open Matrix Finset
variable {X J K E : Type} [CommRing K] [CommRing E] {l M : ℕ}

def modes (κ : X → Plane l M) {f : ℕ} (x : Columns f X) := ∑ i, κ (x i)

theorem product_map (F : Phase K l) (π : K →+* E) (k : Plane l M) :
    phaseProduct (mapPhase π F) k = π (phaseProduct F k) := χ_map .. 

theorem feature_map (F : Phase K l) (π : K →+* E) (k : Plane l M) (u : Input l M) :
    feature (mapPhase π F) k u = π (feature F k u) := χ_map .. 

omit [CommRing E] in
theorem feature_modes [NeZero l] (F : Phase K l) (κ : X → Plane l M)
    {f : ℕ} (x : Columns f X) (u : Input l M) :
    feature F (modes κ x) u = ∏ i, feature F (κ (x i)) u := by
  simp only [feature,modes,Finset.sum_apply,mul_sum,χ_sum]

theorem product_modes [NeZero l] (F : Phase K l) (κ : X → Plane l M)
    {f : ℕ} (x : Columns f X) :
    phaseProduct F (modes κ x) = ∏ i, phaseProduct F (κ (x i)) := by
  unfold phaseProduct modes
  simp only [Finset.sum_apply]
  rw [sum_comm,χ_sum]

variable [Fintype X] [DecidableEq X]

def Eigen (S Q : Matrix X X K) (a : X → K) : Prop := S * Q = diagonal a * S

theorem Eigen.point {S Q : Matrix X X K} {a : X → K} (h : Eigen S Q a)
    (x : X → K) (i : X) :
    S.mulVec (Q.mulVec x) i = a i * S.mulVec x i := by
  rw [mulVec_mulVec,h,← mulVec_mulVec,mulVec_diagonal]

theorem Eigen.map {S Q : Matrix X X K} {a : X → K} (h : Eigen S Q a) (π : K →+* E) :
    Eigen (S.map π) (Q.map π) (fun x => π (a x)) := by
  rw [Eigen,← Matrix.map_mul,h,Matrix.map_mul]
  congr 1
  ext i j
  simp only [Matrix.map_apply,diagonal_apply]
  split <;> simp

theorem Eigen.power {S Q : Matrix X X K} {a : X → K} (h : Eigen S Q a) (f : ℕ) :
    Eigen (Appendix.power S f) (Appendix.power Q f) (fun x => ∏ i, a (x i)) := by
  rw [Eigen,← power_mul,h,power_mul,power_diagonal]

/-- A fixed column-level diagonalization witness. -/
structure Spectrum (F : Phase K l) (X : Type) [Fintype X] [DecidableEq X] (M : ℕ) where
  S : Matrix X X K
  U : Matrix X X K
  op : Input l M → Matrix X X K
  goal : Matrix X X K
  key : X → Plane l M
  left : U*S = 1
  right : S*U = 1
  op_law : ∀ u, Eigen S (op u) (fun x => feature F (key x) u)
  goal_law : Eigen S goal (fun x => phaseProduct F (key x))

namespace Spectrum
variable {F : Phase K l} (P : Spectrum F X M)

def extend (π : K →+* E) (A : Matrix X X K) (f : ℕ) := power (A.map π) f

omit [DecidableEq X] in
theorem extend_mul (π : K →+* E) (A B : Matrix X X K) (f : ℕ) :
    extend π (A*B) f = extend π A f * extend π B f := by
  rw [extend,Matrix.map_mul,power_mul]
  rfl

omit [Fintype X] in
theorem extend_one (π : K →+* E) (f : ℕ) :
    extend π (1 : Matrix X X K) f = 1 := by
  rw [extend,Matrix.map_one,power_one] <;> simp

def lift [NeZero l] (π : K →+* E) (f : ℕ) :
    Spectrum (mapPhase π F) (Columns f X) M where
  S := extend π P.S f
  U := extend π P.U f
  op := fun u => extend π (P.op u) f
  goal := extend π P.goal f
  key := modes P.key
  left := by rw [← extend_mul,P.left,extend_one]
  right := by rw [← extend_mul,P.right,extend_one]
  op_law := by
    intro u
    simp_rw [feature_modes,feature_map]
    exact ((P.op_law u).map π).power f
  goal_law := by
    simp_rw [product_modes,product_map]
    exact (P.goal_law.map π).power f

theorem S_inj : Function.Injective P.S.mulVec := by
  intro x y he
  have h1 := congrArg P.U.mulVec he
  rwa [mulVec_mulVec,mulVec_mulVec,P.left,one_mulVec,one_mulVec] at h1

end Spectrum
end BSV2.Appendix
