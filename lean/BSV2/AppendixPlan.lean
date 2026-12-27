import BSV2.AppendixResponse

/-!
A fixed finite plan for all frequencies. Every intermediate row is
independent; the only whole-array Fourier calls in the correction will
be the checks of the original/predicted rows and the two returns.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {K E J : Type} [CommRing K] [CommRing E] {p ν l M b s t : ℕ}

section Response
variable [Fintype J] [DecidableEq J]

theorem response_exists [DecidableEq E] {z : J → E} (hz : Separated z)
    (v : J → E) (a : E) (hk : (bad v a).card ≤ s)
    (hu : ∀ j, v j = a ∨ IsUnit (v j-a)) :
    ∃ R : Matrix (Fin s) (Fin s) E, responseSpec z v a R := by
  let B := bad v a
  let k := Fintype.card B
  let e : Fin k ≃ B := (Fintype.equivFin B).symm
  let c := fun i => (e i).val
  have hc : Function.Injective c := fun _ _ he => e.injective (Subtype.ext he)
  have hs : ∀ j, j ∈ Set.range c ↔ v j ≠ a := by
    intro j
    constructor
    · rintro ⟨i,rfl⟩
      exact (mem_filter.mp (e i).property).2
    · intro h
      let j' : B := ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact ⟨e.symm j',by unfold c; rw [e.apply_symm_apply]⟩
  have hks : k ≤ s := (Fintype.card_coe B).le.trans hk
  exact ⟨_,response_ok hz v a hc hs hks (fun j h => (hu j).resolve_left h)⟩

end Response

variable [NeZero l]

structure Plan (F : Phase E l) (J : Type) [Fintype J] [DecidableEq J] (M s t : ℕ) where
  mix : Input l M → Matrix J J E
  values : Plane l M → J → E
  nodes : J → E
  restore : Plane l M → Matrix (Fin s) (Fin s) E
  power : ∀ k, (matrixPencil F mix k)^t = diagonal (values k)
  repair : ∀ k, responseSpec nodes (values k) (phaseProduct F k) (restore k)

theorem plan_exists [Fact p.Prime] [NeZero b] (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (F : Phase K l) (G : Phase E b)
    (π : K →+* E) (hM : 0 < M) (hb : span M+1 ≤ b)
    {z : Rows l M b → E} (hz : Separated z) :
    Nonempty (Plan (mapPhase π F) (Rows l M b) M (checks l M b) (b*powerExp p l ν)) := by
  classical
  obtain ⟨mix,hm⟩ := powered_pencil F G π hM hb p ν
  have hr : ∀ k : Plane l M, ∃ R : Matrix (Fin (checks l M b)) (Fin (checks l M b)) E,
      responseSpec z (corrected (b:=b) F π p ν k) (phaseProduct (mapPhase π F) k) R := by
    intro k
    have hx : phaseProduct (mapPhase π F) k = π (phaseProduct F k) := χ_map .. 
    rw [hx]
    exact response_exists hz _ _ (bad_card hl hpl hM F π ν k) (corrected_unit B hl hpl F π k)
  choose R hR using hr
  exact ⟨⟨mix,corrected F π p ν,z,R,hm,hR⟩⟩

namespace Plan
variable {F : Phase E l} [Fintype J] [DecidableEq J] (P : Plan F J M s t)

def H := parity P.nodes s

def solve (k : Plane l M) (y x : Fin s → E) :=
  (P.restore k).mulVec (y-phaseProduct F k • x)

def predicted (k : Plane l M) (x : J → E) :=
  ((matrixPencil F P.mix k)^t).mulVec x

theorem predicted_eq (k : Plane l M) (x : J → E) (j : J) :
    P.predicted k x j = P.values k j*x j := by
  rw [predicted,P.power,mulVec_diagonal]

theorem solve_eq (k : Plane l M) (x : J → E) :
    P.solve k (P.H.mulVec (P.predicted k x)) (P.H.mulVec x) =
      (P.restore k).mulVec (P.H.mulVec (fun j => (P.values k j-phaseProduct F k)*x j)) := by
  rw [solve,← mulVec_smul,← mulVec_sub]
  congr 2
  funext j
  rw [Pi.sub_apply,P.predicted_eq,Pi.smul_apply,smul_eq_mul,sub_mul]

theorem solve_recovers (k : Plane l M) (x : J → E) (j : J)
    (hj : P.values k j ≠ phaseProduct F k) :
    P.H.transpose.mulVec (P.solve k (P.H.mulVec (P.predicted k x)) (P.H.mulVec x)) j = x j := by
  rw [P.solve_eq]
  exact P.repair k x j hj

theorem correction (k : Plane l M) (x : J → E) :
    let a := P.solve k (P.H.mulVec (P.predicted k x)) (P.H.mulVec x)
    P.predicted k x - P.predicted k (P.H.transpose.mulVec a) +
      P.H.transpose.mulVec (phaseProduct F k • a) = phaseProduct F k • x := by
  dsimp only
  rw [mulVec_smul]
  funext j
  rw [Pi.add_apply,Pi.sub_apply,P.predicted_eq,P.predicted_eq,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul]
  by_cases h : P.values k j = phaseProduct F k
  · rw [h]; ring
  · rw [P.solve_recovers k x j h]; ring

end Plan
end BSV2.Appendix
