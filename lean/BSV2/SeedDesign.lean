import BSV2.SeedLift
import BSV2.Scales

/-! All fields of the Fourier design are fixed by the arithmetic
parameters. The finite-field witnesses only occur in correctness proofs. -/
namespace BSV2.Seed
open Supply Cost
variable {p d n S L : ℕ} [hp : Fact p.Prime]

structure Ready (p n L S : ℕ) : Prop where
  smooth : Smooth n L
  resolution : Resolution n S
  big : 6*p ≤ n.sqrt
  room : padding n * (18*(L+1)^2) ≤ S

open Filter in
theorem ready (p : ℕ) :
    ∀ᶠ n in atTop, ∀ L S, Smooth n L → Resolution n S → Ready p n L S := by
  filter_upwards [budget_ready,sqrt_to_top.eventually (eventually_ge_atTop (6*p))] with n h h'
  exact fun L S hl hs => ⟨hl,hs,h',h S L hs hl⟩

noncomputable section
def rank (p L : ℕ) [Fact p.Prime] := (seed p L).natDegree
def period (n p L S : ℕ) [Fact p.Prime] := (primes n p L S (rank p L)).prod
def rows (n p L S : ℕ) [Fact p.Prime] := batches S (rank p L * period n p L S)

theorem rank_bounds (hL : 0<L) : 0<rank p L ∧ rank p L ≤ 18*(L+1)^2 := by
  let _ := Fintype.ofFinite (GaloisField p (degree p L))
  have h := seed_ok (p:=p) hL
  exact ⟨h.1.basic.2.1,h.2.trans (degree_bounds p hL).2⟩

namespace Ready
variable (h : Ready p n L S)
include h

theorem length :
    let e := rank p L
    let N := period n p L S
    let r := rows n p L S
    0<N ∧ 0<r ∧ padding n*e*N ≤ S ∧ S < padding n*e*N*(L+1) ∧
    32*S ≤ e*r*N ∧ e*r*N ≤ 33*S ∧ padding n ≤ r ∧ r ≤ 33*padding n*(L+1) := by
  let e := rank p L
  let N := period n p L S
  let r := rows n p L S
  have hp' := h.smooth.1
  have he := rank_bounds (p:=p) hp'
  have h₁ := (Nat.mul_le_mul_left (padding n) he.2).trans h.room
  have hg : 0 < padding n := by unfold padding; positivity
  have h₂ := supply_large hp.out h.big h.resolution.2.1 h.smooth.2.1
  have hb := choose_bounds hg he.1 h₁ h₂
  have hN : 0 < N := chosen_pos ..
  have hl : padding n * e * N ≤ S := hb.1
  have hu : S < padding n * e * N * (L+1) := hb.2
  have hh := lane_bounds (Nat.mul_pos he.1 hN) hg (by rw [← Nat.mul_assoc]; exact hl)
    (by rw [← Nat.mul_assoc (padding n) _ N]; exact hu : S < padding n * (e*N) * (L+1))
  have ha : e*r*N=e*N*r := by ring
  exact ⟨hN,hg.trans_le hh.2.2.1,hl,hu,hh.1.trans_eq ha.symm,
    ha.le.trans hh.2.1,hh.2.2⟩

def layout : Layout S :=
  Layout.from_length (rank p L) (rows n p L S) (period n p L S)
    (rank_bounds h.smooth.1).1 h.length.2.1 h.length.1 h.length.2.2.2.2.1

def design (d : ℕ) : Design p d n L S where
  poly := lifted p d L
  monic := (lifted_ok h.smooth.1).1
  layout := h.layout
  rank := (lifted_ok h.smooth.1).2.1.symm
  small_rank := (rank_bounds h.smooth.1).2
  selected := rfl
  batched := rfl
  lengthLo := h.length.2.2.2.2.1
  lengthHi := h.length.2.2.2.2.2.1
  manyRows := h.length.2.2.2.2.2.2.1
  fewRows := h.length.2.2.2.2.2.2.2
  padOK := h.length.2.2.1
  close := h.length.2.2.2.1
  data := Lifting.fromBasis (phase p d h.smooth.1 h.length.1 (chosen_dvd ..))
    (AdjoinRoot.powerBasis' (lifted_ok h.smooth.1).1)
    ((AdjoinRoot.powerBasis'_dim _).trans (lifted_ok h.smooth.1).2.1)
  roots := fun _ hu hd => ⟨phase p d h.smooth.1 hu hd⟩

theorem local_ring (d : ℕ) (z : AdjoinRoot (h.design d).poly) : IsUnit z ∨ IsUnit (1+z) :=
  (ring_ok p d h.smooth.1).1 z

theorem root_eq (d : ℕ) : (h.design d).data.F.root = twist p d L (period n p L S) := rfl
theorem gen_eq (d : ℕ) : (h.design d).data.ξ = AdjoinRoot.root (lifted p d L) :=
  AdjoinRoot.powerBasis'_gen (lifted_ok h.smooth.1).1

end Ready
end
end BSV2.Seed
