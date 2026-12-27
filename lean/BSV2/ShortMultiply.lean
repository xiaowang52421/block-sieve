import BSV2.Chunking

/-! Lemma 2.3, gate-count assertion for multiplication. The witness is a binary
bilinear circuit, built recursively with no fast multiplication hypothesis. -/
namespace BSV2.Short
open ShortCost Polynomial
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {l k n c u w g C : ℕ}

theorem recursive_layer (A : Room u w n c) (B : PowerVec R E c)
    (F : Phase E n) (hs : B.Sparse) (hl : l=2 ∨ l=3) (hn : n=l^k)
    (hf : F.root=B.T) (z : R) (hz : F.inv=algebraMap R E z)
    (hg : Bilinear (R:=R) (linearProduct c) g) :
    Bilinear (R:=R) (linearProduct u) (n*g+15*n*c+72*n*c*k+2*u) := by
  have hp := B.internal_bilinear hs hg
  have h₁ : B.cheap (dft n F.root) (24*n*c*k) := by
    rw [hf]
    exact B.dft_forward hl hs hn (by rw [← hf]; exact F.periodic)
  have h₂ := F.idft_cost B hl hs hn hf z hz
  have h₃ := B.cyclic_bilinear F h₁ h₂ hp
  have h₄ := h₃.sandwich A.input_cost A.input_cost (Room.output_cost (u:=u) (w:=w))
  exact (h₄.congr (fun x y => congrFun (A.output_correct B F x y))).mono (by exact le_of_eq (by ring))

theorem auxiliary_layer [Nontrivial R] (hl : l=2 ∨ l=3) (hlR : IsUnit (l:R))
    (hn : n=l^(k+1)) (hc : c=(l-1)*l^k)
    (A : Room u w n c) (hg : Bilinear (R:=R) (linearProduct c) g) :
    Bilinear (R:=R) (linearProduct u) (n*g+15*n*c+72*n*c*(k+1)+2*u) := by
  subst n
  have hl' : 0 < l := by omega
  let P := relation R l (l^k)
  have hmon : P.Monic := (ordinary_relation _ hl (Nat.pow_pos hl')).1
  let B := PowerVec.ofBasis (AdjoinRoot.powerBasis' hmon)
  have hd : (AdjoinRoot.powerBasis' hmon).dim = (l-1)*l^k :=
    (ordinary_relation (R:=R) _ hl (Nat.pow_pos hl')).2
  have hdc : c=(AdjoinRoot.powerBasis' hmon).dim := hc.trans hd.symm
  clear hc
  subst c
  have he : law l (l^k) B.T := law_root R _ _
  have hi : IsUnit (l:AdjoinRoot P) := by
    have hh := hlR.map (algebraMap R (AdjoinRoot P))
    rwa [_root_.map_natCast] at hh
  have hs := B.sparse_of_relation hl hd he hi
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hlR
  have ha' : algebraMap R (AdjoinRoot P) a * (l:AdjoinRoot P) = 1 := by
    rw [mul_comm,← _root_.map_natCast (algebraMap R (AdjoinRoot P)),← _root_.map_mul,ha,
       _root_.map_one]
  obtain ⟨F,hF,hz⟩ := build_phase hl B.T he _ ha'
  exact recursive_layer A B F hs hl rfl hF (a^(k+1)) (by rw [_root_.map_pow];exact hz) hg

theorem scale_small (hl : l=2 ∨ l=3) (hu : 32 < bits u) :
    radixExp l u ≤ bits u ∧ radix l u * ShortCost.degree l u ≤ 144*u := by
  have hl2 : 2 ≤ l := by omega
  have hu' := large_input hu
  have hu0 : 0 < u := by omega
  have hr := radix_upper hl hu0
  have hu1 : radix l u < u := by
    have h2 : (radix l u)^2 < u^2 := hr.trans_le (by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
    exact (Nat.pow_lt_pow_iff_left (by decide)).mp h2
  have h3 : 2^(radixExp l u) < 2^(bits u) :=
    (Nat.pow_le_pow_left hl2 _).trans_lt (hu1.trans (lt_pow_bits u))
  exact ⟨((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h3).le,
    (Nat.mul_le_mul_left _ (degree_le hl _)).trans (by rw [← sq]; exact hr.le)⟩

theorem nonrecursive_cost (hl : l=2 ∨ l=3) (hu : 32 < bits u) (hC : 16000 ≤ C) :
    15*radix l u*ShortCost.degree l u +
    72*radix l u*ShortCost.degree l u*radixExp l u + 2*u ≤ C*u*bits u := by
  obtain ⟨h1,h2⟩ := scale_small hl hu
  have h3 := Nat.mul_le_mul h2 h1
  have h4 := Nat.le_mul_of_pos_right u (bits_pos u)
  have h5 := Nat.mul_le_mul_right (u*bits u) hC
  nlinarith only [h2,h3,h4,h5,Nat.zero_le u]

theorem short_bilinear [Nontrivial R] (hl : l=2 ∨ l=3) (hlR : IsUnit (l:R))
    (hC : 16000 ≤ C) (u : ℕ) :
    Bilinear (R:=R) (linearProduct u) (work l C hl u) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu : 32 < bits u
    · rw [work_large hl C hu]
      have hu0 : 0 < u := lt_of_lt_of_le (by decide) (large_input hu)
      obtain ⟨k,hn,_,hc⟩ := power_radix hl hu0
      have hA : Room u (halfWidth l u) (radix l u) (ShortCost.degree l u) :=
        ⟨by unfold halfWidth;have := degree_pos hl hu0;omega,
          no_wrap_inner hl hu0,no_wrap_outer hl hu0⟩
      have h := auxiliary_layer hl hlR hn hc hA (ih _ (recursive_smaller hl hu))
      apply h.mono
      have he : radixExp l u = k+1 :=
        (Nat.pow_right_injective (by omega : 2 ≤ l)) hn
      rw [← he]
      have := nonrecursive_cost hl hu hC
      omega
    · rw [work_small hl C (not_lt.mp hu)]
      exact (linearProduct_bilinear u).mono (Nat.mul_le_mul_right _ (by omega))

theorem short_quasi [Nontrivial R] (hl : l=2 ∨ l=3) (hlR : IsUnit (l:R)) (u : ℕ) :
    Bilinear (R:=R) (linearProduct u) (2^32*16000*u*(bits u)^32) :=
  (short_bilinear hl hlR le_rfl u).mono (work_le hl ..)

end BSV2.Short

