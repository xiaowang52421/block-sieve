import BSV2.LunaSpaceGridShape

/-! Uniform polynomial control for the physical dimensions. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ}

namespace Input.Size

theorem products {x : Input p d} {C D : ℕ} (s : x.Size C D) (a : ℕ) :
    let X := (x.n+2)^(3*Input.exponent C D+a)
    a*(x.N*x.r)≤X ∧ a*x.packs≤X ∧ a*(x.U*x.N)≤X ∧
      a*(x.packs*(x.N*x.U))≤X := by
  let z := Input.exponent C D
  let M := x.n+2
  have hM : 2≤M := by dsimp [M];omega
  have hn : x.N≤M^z := s.header_bound 1
  have hr : x.r≤M^z := s.header_bound 2
  have hu : x.U≤M^z := s.header_bound 3
  have hk : x.packs≤M^z := s.header_bound 11
  have ha : a≤M^a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hM _)
  have h2 : M^z*M^z≤M^(3*z) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : M^z*(M^z*M^z)≤M^(3*z) := by
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : M^z≤M^(3*z) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfin : M^a*M^(3*z)=M^(3*z+a) := by rw [← pow_add,Nat.add_comm]
  have hnr := (Nat.mul_le_mul hn hr).trans h2
  have hun := (Nat.mul_le_mul hu hn).trans h2
  have hku := (Nat.mul_le_mul hk (Nat.mul_le_mul hn hu)).trans h3
  change a*(x.N*x.r)≤M^(3*z+a) ∧ a*x.packs≤M^(3*z+a) ∧
    a*(x.U*x.N)≤M^(3*z+a) ∧ a*(x.packs*(x.N*x.U))≤M^(3*z+a)
  exact ⟨(Nat.mul_le_mul ha hnr).trans_eq hfin,
    (Nat.mul_le_mul ha (hk.trans h1)).trans_eq hfin,
    (Nat.mul_le_mul ha hun).trans_eq hfin,
    (Nat.mul_le_mul ha hku).trans_eq hfin⟩

end Input.Size

namespace Family
variable (b : Family p d)

theorem volume_wide : Wide b.coldFrame (fun x => (b.data x).N*(b.data x).r) :=
  (b.header_wide 1).mul (b.header_wide 2)

theorem packs_wide : Wide b.coldFrame (fun x => (b.data x).packs) :=
  b.header_wide 11

theorem rank_cols_wide : Wide b.coldFrame (fun x => (b.data x).U*(b.data x).N) :=
  (b.header_wide 3).mul (b.header_wide 1)

theorem layer_wide : Wide b.coldFrame (fun x => (b.data x).packs*((b.data x).N*(b.data x).U)) :=
  b.packs_wide.mul ((b.header_wide 1).mul (b.header_wide 3))

theorem weighted_layer_wide (a : ℕ) :
    Wide b.coldFrame (fun x => a*((b.data x).packs*((b.data x).N*(b.data x).U))) :=
  (Bound.const a).mul b.layer_wide

end Family
end
end BSV2.RAM.GridRun
