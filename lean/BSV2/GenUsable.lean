import BSV2.GenFilter

/-! The sorted list of usable prime factors is computed, including
all primality, divisibility and exclusion tests. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Supply Finset
variable {A : Type} {Γ : Scope A} {a b L : A → ℕ}

theorem Calc.dvd (ca : Calc Γ a) (cb : Calc Γ b) : Detect Γ (fun x => a x ∣ b x) := by
  apply (ca.test (.const 0)).cases
  · intro B Δ f p he
    have t : Detect Δ (fun y => a (f y) ∣ b (f y)) :=
      ((cb.scope p).test (.const 0)).congr fun y => by rw [he,zero_dvd_iff]
    exact t
  intro B Δ f p he
  have c := (cb.scope p).rem (ca.scope p) fun y => Nat.pos_of_ne_zero (he y)
  exact (c.test (.const 0)).congr fun _ => Nat.dvd_iff_mod_eq_zero.symm

theorem Calc.prime (ca : Calc Γ a) (ha : Short Γ.toFrame a) :
    Detect Γ (fun x => (a x).Prime) := by
  have t : Detect Γ (fun x => ∃ i<a x, i ∣ a x ∧ i ≠ 1) := by
    apply ca.some ha
    intro B Δ f p i ci _
    exact (ci.dvd (ca.scope p)).and (ci.test (.const 1)).neg
  apply (((Calc.const 1).less ca).and t.neg).congr
  intro x
  rw [Nat.prime_def_lt]
  push Not
  rfl

theorem Calc.usable (p : ℕ) (c : Calc Γ L) (h : Short Γ.toFrame L) :
    Seq Γ (fun x => (Supply.usable p (L x)).sort (· ≤ ·)) := by
  let P x (i : ℕ) := i ≠ p ∧ i ≠ 3 ∧ i ≠ 2 ∧ i.Prime ∧ i-1 ∣ L x
  have H : Criteria Γ (fun x => L x+2) P := by
    intro B Δ f t i ci hi
    have hs : Short Δ.toFrame i := (t.short (h.add (.const 2))).mono fun y => (hi y).le
    exact (ci.test (.const p)).neg.and ((ci.test (.const 3)).neg.and
      ((ci.test (.const 2)).neg.and
        ((ci.prime hs).and ((ci.sub (.const 1)).dvd (c.scope t)))))
  apply (H.sorted (c.add (.const 2)) (h.add (.const 2))).congr
  intro x
  have he : (range (L x+2)).filter (P x) = Supply.usable p (L x) := by
    ext q
    simp only [P,Supply.usable,mem_erase,candidates,mem_filter]
    tauto
  rw [he]

end BSV2.RAM.Gen
