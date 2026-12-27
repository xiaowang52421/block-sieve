import BSV2.PaperStored

/-! The two public bounds measured on the actual fixed program images. The images are quantified before the inputs and the vanishing exponent. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open StaticROM

theorem quarter_rom (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (h : StoredImage K R P (image P)),
      ROMSolves b h ∧ (∀ n, (quotients n).card ≤ runtime b h n) ∧
      (fun n => (runtime b h n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^(1/4:ℝ)*(ell n:ℝ)^k) ∧
      (fun n => (runtime b h n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨N,c,k,p,hs,ht⟩ := classical_algorithm hb
  obtain ⟨h,hr,he⟩ := fixed_arrays b hs
  refine ⟨_,_,k,_,h,hr,?_⟩
  rwa [he]

theorem single_rom (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (h : StoredImage K R P (image P)) (j : ℕ → ℕ),
      ROMSolves b h ∧ (∀ n, (quotients n).card ≤ runtime b h n) ∧
      Tendsto j atTop atTop ∧ (∀ᶠ n in atTop, 3 ≤ j n ∧ 3^(j n) ≤ ell n) ∧
      Budgeted (fun n => 2*j n) k (runtime b h) ∧ NearLinear (runtime b h) := by
  obtain ⟨A,D,N,c,k,p,hs,hl,hj,_,hp,_,ht,ha⟩ := uniform_algorithm hb
  obtain ⟨h,hr,he⟩ := fixed_arrays b hs
  refine ⟨_,_,k,_,h,Cost.stage D.slow.registry.spent,hr,?_⟩
  rw [he]
  exact ⟨hl,hj,hp.mono fun n hn => ⟨hn.1,hn.2.1.trans hn.2.2⟩,ht,ha⟩

end BSV2.Paper
