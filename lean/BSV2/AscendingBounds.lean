import BSV2.AscendingROM

/-! The complete algorithm on the ascending, contiguous arrays. Both conversions, all preprocessing and the final writes are part of the execution of the same stored instruction array. -/
namespace BSV2.RAM.Ascending
open Machine Machine.UnitStep FiniteWords
open Cost Asymptotics Filter
variable {b K n R c t k : ℕ} {P : List Instr} {q : Cmd} {T a : ℕ → ℕ}

open StaticROM Appendix.Gen Appendix.Gen.Emit

theorem quarter (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (h : Paper.StoredImage K R P (image P)),
      SolvesROM b h ∧ (∀ n, (quotients n).card ≤ runtime b h n) ∧
      (fun n => (runtime b h n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^(1/4:ℝ)*(ell n:ℝ)^k) ∧
      (fun n => (runtime b h n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨N,K,R,k,p,h,hs,hl,ht⟩ := stored hb quarter_den Main.staged_classical
  exact ⟨K,R,k,_,h,hs,hl,ht.quarter,ht.quarter.trans (literal_classical k)⟩

theorem single (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (h : Paper.StoredImage K R P (image P)) (j : ℕ → ℕ),
      SolvesROM b h ∧ (∀ n, (quotients n).card ≤ runtime b h n) ∧
      Tendsto j atTop atTop ∧ (∀ᶠ n in atTop, 3 ≤ j n ∧ 3^(j n) ≤ ell n) ∧
      Budgeted (fun n => 2*j n) k (runtime b h) ∧ Paper.NearLinear (runtime b h) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  obtain ⟨M⟩ := Bank.compilers A
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  let i : Part b := ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩
  obtain ⟨hj,he,hp,_⟩ := Paper.selector D i
  obtain ⟨N,K,R,k,p,h,hs,hl,ht⟩ := stored hb he (Main.staged_adaptive D.slow M)
  exact ⟨K,R,k,_,h,Cost.stage D.slow.registry.spent,hs,hl,hj,
    hp.mono fun n hn => ⟨hn.1,hn.2.1.trans hn.2.2⟩,ht,Paper.decay hj hl ht⟩

theorem main (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr) (h : Paper.StoredImage K R P (image P)),
      SolvesROM b h ∧ ∀ ε : ℝ, 0 < ε → (fun n => (runtime b h n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨K,R,_,P,h,_,hs,_,_,_,_,ht⟩ := single hb
  exact ⟨K,R,P,h,hs,fun ε he => (ht.1 ε he).2.isBigO⟩

end BSV2.RAM.Ascending
