import BSV2.LambdaConstruction
import BSV2.LambdaUniformCost
import BSV2.UnitStepStandalone

/-! Uniform primitive-step preparation of the extension parameters and of all the linear functionals. Both programs start with just n and S. The exponents and word constants precede all size and resolution quantifiers. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open Supply Gen Gen.LambdaTable Appendix.Gen.Emit Finset
open scoped Classical

theorem extension_units (p d : ℕ) [Fact p.Prime] :
    ∃ K R k : ℕ, ∃ P : List Instr, Fixed K R P ∧
      (∀ ε : ℝ, 0 < ε →
        (fun n => ((160*localSize p n^k:ℕ):ℝ)) =o[atTop]
          (fun n : ℕ => (n.sqrt:ℝ)^ε)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
        ∃ (h : Seed.Ready p n (parameter n) S) (w : Mem),
          Output P K R n [n,S] (160*localSize p n^k) w ∧
          planSize p n (parameter n) S < wordSize n K ∧ Plan h d 0 w := by
  obtain ⟨c,k,q,_,hq⟩ := extension_time p d
  obtain ⟨K,R,hK,hf,hout⟩ := UnitStep.standalone q (max c 4)
  refine ⟨K,R,k,_,hf,fun ε hε => ?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using (local_subpower p k hε).const_mul_left 160
  filter_upwards [hq] with n hn
  intro S hs
  obtain ⟨h,w,hr,hp⟩ := hn S hs
  have hs' := hs.2.1.trans (Nat.sqrt_le_self n)
  have hw : wordSize n c-1 ≤ wordSize n (max c 4)-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
      (wordBits_mono n (le_max_left ..))) _
  have ht : Recovery.gap n ≤ (n+2)^K := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨h,w,hout n [n,S] _ w (by simp) (by simp [hs']) (hr.expand hw),
    (plan_fit h).trans_lt (ht.trans_lt (word_fits n (by omega))),hp⟩

theorem coefficient_units (p d : ℕ) [Fact p.Prime] :
    ∃ K R k : ℕ, ∃ P : List Instr, Fixed K R P ∧
      (∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
        C*(160*per_period p k n S) ≤ S) ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
        ∃ (h : Seed.Ready p n (parameter n) S) (w : Mem),
          Output P K R n [n,S] (160*per_period p k n S) w ∧
          weightSize p d n (parameter n) S < S ∧ S < wordSize n K ∧
          ArrayAt w 0 (weightSize p d n (parameter n) S) (weights h d) ∧
          ∀ j < Seed.period n p (parameter n) S,
            (∀ W : Finset ℕ, (W.image ((h.design d).data.functional n j)).card ≤ 12005) ∧
            ∀ u, (∀ i < Seed.rank p (parameter n),
              storedCoeff h d w 0 j u i = (h.design d).data.prepared n j u i) ∧
              ∀ z, (h.design d).data.functional n j u z =
                ∑ i ∈ range (Seed.rank p (parameter n)),
                  storedCoeff h d w 0 j u i * (h.design d).data.coord i z := by
  obtain ⟨c,k,q,hc,hq⟩ := coefficient_time p d
  obtain ⟨K,R,hK,hf,hout⟩ := UnitStep.standalone q c
  refine ⟨K,R,k,_,hf,fun C => ?_,?_⟩
  · simpa only [Nat.mul_assoc] using period_absorb p k (C*160)
  filter_upwards [hq,weight_fit p d] with n hn hu
  intro S hs
  obtain ⟨h,w,hr,ha⟩ := hn S hs
  have hs' := hs.2.1.trans (Nat.sqrt_le_self n)
  exact ⟨h,w,hout n [n,S] _ w (by simp) (by simp [hs']) hr,hu S hs,
    hs'.trans_lt (input_lt_word n K (hc.trans_le hK)),ha⟩

end BSV2.Paper
