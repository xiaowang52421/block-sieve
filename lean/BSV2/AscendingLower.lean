import BSV2.AscendingSource
import BSV2.LunaSpaceAscendingLower

/-! Every solution with this layout has at least one execution that writes the complete output region. This lower bound is on the same time function as the upper bound. -/
namespace BSV2.RAM.Ascending
open Machine Machine.UnitStep FiniteWords
open Cost Asymptotics Filter
variable {b K n R c t k : ℕ} {P : List Instr} {q : Cmd} {T a : ℕ → ℕ}

theorem ComputesAll.lower [NeZero b] (h : ComputesAll b K R P)
    (hb : 2 ≤ b) (hk : 6 ≤ K) (hb' : b ≤ K) (hr : 0 < R) (n : ℕ) :
    (quotients n).card ≤ maximum b K R P n := by
  refine time_lower hb hk (modulus_lt_word n K b hb') hr P _ ?_
  intro F G w hl hf hg
  obtain ⟨t,ht,v,hs,ho,_⟩ := ((h.2 n).2 F G).2 w hl hf hg
  exact ⟨t,ht,v,hs,ho⟩

theorem compiled_rate [NeZero b] (hb : 2 ≤ b) (h : Within b c T q) (ht : Budgeted a k T) :
    ∃ K R, 6 ≤ K ∧ ComputesAll b K R (compile q) ∧
      (∀ n, (quotients n).card ≤ maximum b K R (compile q) n) ∧
      Budgeted a k (maximum b K R (compile q)) := by
  obtain ⟨K,R,hk,hb',hr,hs,hu⟩ := h.rate ht
  exact ⟨K,R,hk,hs,hs.lower hb hk hb' hr,hu⟩

end BSV2.RAM.Ascending
