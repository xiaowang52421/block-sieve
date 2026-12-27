import BSV2.WaveCost

/-! Choose the two physical circuit families, plus a common local kernel.
The resulting program has no assumed support or hidden frequency weights. -/
namespace BSV2.Cost
open Finset Wave Short Supply Tensor
variable {p d n L S t c k k' K : ℕ} {α : ℝ} {D : Design p d n L S}
variable {T : Labels n S}

structure Device (D : Design p d n L S) (T : Labels n S) where
  left : Plan D (first T)
  right : Plan D (last T)
  localNet : LocalKernel (PowerVec.ofData D.data) (D.layout.len n)

namespace Device
variable (M : Device D T)

def program : Program D.data T :=
  ⟨M.left.circuit,M.right.circuit,M.localNet,M.left.certified,M.right.certified⟩

structure Bounds (t c k : ℕ) (α : ℝ) : Prop where
  left : M.left.Bounds t c k α
  right : M.right.Bounds t c k α
  gates : M.localNet.gates ≤ localCost (base p) (radix_choice p) (D.layout.len n) D.layout.e

theorem layer_le (h : M.Bounds t c k α) (hk : k ≤ k') (ha : 80*(k+1) ≤ k'+1)
    (j : Level n) :
    (M.program.layerTraffic j:ℝ) * H n ≤ goal D k' α j.val := by
  have hl := M.left.front_le j
  have hr := M.right.rear_le j
  have h1 : M.program.layerTraffic j ≤ 20*M.left.pass j + 20*M.right.pass j := by
    change 2*stripeCost M.left.circuit j + stripeCost (back M.right.circuit) j ≤ _
    omega
  have h2 : (M.program.layerTraffic j:ℝ) ≤ 20*M.left.pass j + 20*M.right.pass j := by
    exact_mod_cast h1
  apply (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (H n))).trans
  apply le_trans _ (scale_goal D α j.val hk ha)
  linarith only [h.left.work j,h.right.work j]

theorem transform_le (h : M.Bounds t c k α) (hk : k ≤ k') (ha : 80*(k+1) ≤ k'+1)
    (j : ℕ) (hj : j ∈ loop (H n)) :
    (M.program.byLayer j:ℝ) * H n ≤ goal D k' α j := by
  rw [Program.byLayer,dite_eq_left (mem_range.mp hj)]
  exact M.layer_le h hk ha ⟨j,mem_range.mp hj⟩

theorem products_le (h : M.Bounds t c k α) (hl : Smooth n L)
    (hb : 2 ≤ p^(d+1)) (hN : H n ≤ D.layout.N)
    (hk : 256 ≤ k') (ha : freqCoeff (p^(d+1)) ≤ k'+1) :
    M.program.localTraffic ≤ load n k' * S :=
  (middle_bound D hl hb hN M.localNet h.gates).trans
    (Nat.mul_le_mul_right _ (absorb_load _ ha hk))

theorem exact [NeZero (p^(d+1))] (hs : Resolution n S) {F G f g : ℕ → Scalar p d}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (M.program.result F G) (pref (dirMul f g)) :=
  M.program.exact_table (period_cap D hs) hf hg

noncomputable def gridBuild (t c : ℕ) (α : ℝ) :=
  ∑ j : Level n, (M.left.setup t c α j + M.right.setup t c α j)

theorem grid_le (h : M.Bounds t c k α) :
    M.gridBuild t c α ≤ (H n+3) * (2*(D.layout.N * perAddress D ^ setupPower t c)) := by
  apply (sum_le_card_nsmul _ _ _ (fun j _ =>
    (Nat.add_le_add (h.left.generate j) (h.right.generate j)).trans_eq (two_mul _).symm)).trans
  simp only [smul_eq_mul,card_univ,Level,Fintype.card_fin]
  exact le_rfl

end Device

theorem device_exists (D : Design p d n L S) (hb : Ready n (p^(d+1)) t K)
    (hp : p.Prime) (hp' : p ≤ H n) (hl : Smooth n L) (hs : Resolution n S)
    (hn : 2^(3*ell n^8) ≤ D.layout.N) (hE : Sync.Local (AdjoinRoot D.poly))
    (hsh : Kernels (Scalar p d) (ell n) t α) (hα : (1:ℝ)/2 ≤ α) (hα' : α ≤ 1)
    (hk : sparseExponent t ≤ k) (c : ℕ) (T : Labels n S) :
    ∃ M : Device D T, M.Bounds t c k α := by
  obtain ⟨X,hX⟩ := make_plan D hb hp hp' hl hs hn hE hsh hα hα' hk c (first T)
  obtain ⟨Y,hY⟩ := make_plan D hb hp hp' hl hs hn hE hsh hα hα' hk c (last T)
  obtain ⟨Z,hZ,_⟩ := local_circuits D hp hl hb.modulus (long_height hn)
  exact ⟨⟨X,Y,Z⟩,hX,hY,hZ⟩

end BSV2.Cost
