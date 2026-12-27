import BSV2.AppendixAcceptance

/-! The arithmetic validation hypothesis of Suite.stage_ok is discharged.
For each fixed modulus there is one first-order RAM program for stage
selection, with a polynomial instruction bound and explicit word cap. -/
namespace BSV2.Appendix.Gen
open RAM Finset Cost Tensor Filter
variable {R : Type} [CommRing R] {b n v j B : ℕ} {A : Machines b}

theorem verifier_exists (A : Engine R) : Nonempty (Verifier A) := by
  let s := fun p : ℕ × ℕ => arguments p.1 p.2
  have hj : Can s Prod.fst := Can.reg 1
  have hz : Can s Prod.snd := Can.reg 0
  have h : Can s (fun p => bit (Accept A.coding A.phase p.1 p.2)) :=
    accept_check A.coding A.phase hj hz
  obtain ⟨u,hu⟩ := h.realize
  exact ⟨⟨u,fun j z => (hu (j,z)).trans (by simp [bit])⟩⟩

theorem suite_exists (A : Machines b) : Nonempty (Suite A) :=
  ⟨⟨fun q => Classical.choice (verifier_exists (A q)),univ.toList,fun q => by simp⟩⟩

namespace Suite
variable (D : Suite A) {m s : Mem} {credit stageSlot : ℕ}

theorem selected_code (hc : s credit=v) (hj : s stageSlot=j)
    (hr : room v ≤ B) (hl : D.largest ≤ B)
    (hs : D.registry.spent j ≤ v) (q : Part b) :
    Expr.Runs m s B ((D.test q).searchTime v) ((A q).code j)
      ((D.test q).search credit stageSlot) := by
  have hq : (D.test q).cap j ≤ v := (D.registry.need_le q j).trans hs
  have he := (D.test q).search_ok (m:=m) hc hj hr ((D.test_le q).trans hl)
    (D.registry.spent_le_iff.mp hs).1.le
  rwa [ite_eq_left hq] at he

def certificate (credit : ℕ) (q : Part b) :=
  Expr.save (D.selector credit) ((D.test q).search (credit+1) 0)

def certificateTime (q : Part b) (v : ℕ) := D.time v + ((D.test q).searchTime v + 1)

theorem certificate_polynomial (q : Part b) : PolynomialTime (D.certificateTime q) :=
  D.polynomial.add ((D.test q).search_polynomial.add (.constant 1))

theorem certificate_ok (hc : s credit=ell n)
    (hs : D.registry.spent (stage D.registry.spent n) ≤ ell n) (q : Part b) :
    Expr.Runs m s (max (room (ell n)) D.largest) (D.certificateTime q (ell n))
      ((A q).code (stage D.registry.spent n)) (D.certificate credit q) := by
  have ht := D.stage_ok (m:=m) hc
  have he := D.selected_code (m:=m) (s:=push s (stage D.registry.spent n))
    (credit:=credit+1) (stageSlot:=0) hc rfl (le_max_left _ _) (le_max_right _ _) hs q
  exact (Expr.save_ok ht he).mono (by unfold certificateTime;omega)

theorem eventually_uniform :
    ∀ᶠ n in atTop, ∀ (m s : Mem) (credit : ℕ), s credit=ell n →
      ∀ q : Part b, ∀ k : ℕ, let j := stage D.registry.spent n
        let P := (A q).selected j k
        Expr.Runs m s (max (room (ell n)) D.largest) (D.certificateTime q (ell n))
          ((A q).code j) (D.certificate credit q) ∧
        P.Good (shearPower k) ∧
        (P.count:ℝ) ≤ ell n * (2:ℝ)^k * ((k:ℝ)+1)^stageRate j := by
  filter_upwards [completed D.registry.spent] with n hn
  intro m s credit hc q k
  exact ⟨D.certificate_ok hc hn.2.2 q,
    (A q).selected_correct hn.1 ((D.registry.fee_le q _).trans hn.2.2) k⟩

end Suite

theorem uniform_search (b : ℕ) :
    ∃ (A : Machines b) (D : Suite A),
      StageBounds b D.registry.spent ∧ Inputs b 1 (fun _ => 1) (den D.registry.spent) ∧
      PolynomialTime D.time ∧ (∀ q : Part b, PolynomialTime (D.certificateTime q)) ∧
      (∀ (n : ℕ) (m s : Mem) (credit : ℕ), s credit=ell n →
        Expr.Runs m s (max (room (ell n)) D.largest) (D.time (ell n))
          (stage D.registry.spent n) (D.selector credit)) := by
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  exact ⟨A,D,D.registry.stages,D.registry.inputs,D.polynomial,D.certificate_polynomial,
    fun _ _ _ _ h => D.stage_ok h⟩

end BSV2.Appendix.Gen
