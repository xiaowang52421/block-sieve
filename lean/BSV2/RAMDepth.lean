import BSV2.RAMFactorPages

/-! Exponent invariant during a walk over one arithmetic progression. -/
namespace BSV2.RAM.Factors
open Sieve
variable {n lo hi p g i v : ℕ}

def depth (lo n p g i v : ℕ) :=
  let D := capped n p (g+1)
  if D ∣ v ∧ v/D ≤ lo/D+i then g+1 else min g (v.factorization p)

theorem at_depth (hp : p.Prime) (hv : 0 < v) (hu : v ≤ n) :
    capped n p (g+1) ∣ v ↔ g+1 ≤ v.factorization p := by
  rw [capped_dvd hv hu,hp.pow_dvd_iff_le_factorization hv.ne']

theorem depth_le (hp : p.Prime) (hv : 0 < v) (hu : v ≤ n) :
    depth lo n p g i v ≤ v.factorization p := by
  simp only [depth]
  split
  next h => exact (at_depth hp hv hu).mp h.1
  exact min_le_right _ _

theorem depth_start (hp : p.Prime) (hl : lo < v) :
    depth lo n p g 0 v = min g (v.factorization p) := by
  exact ite_eq_right (seen_start (capped_pos hp.pos) hl)

theorem depth_end (hp : p.Prime) (hv : 0 < v) (hu : v ≤ hi) (hb : hi ≤ n) :
    depth lo n p g (visits lo hi (capped n p (g+1))) v = min (g+1) (v.factorization p) := by
  have e := (seen_end (lo:=lo) (d:=capped n p (g+1)) hu).trans (at_depth hp hv (hu.trans hb))
  simp only [depth]
  split
  next h => exact (min_eq_left (e.mp h)).symm
  next h => have := mt e.mpr h; omega

theorem depth_else (hp : p.Prime) (h : v ≠ atVisit lo (capped n p (g+1)) i) :
    depth lo n p g (i+1) v = depth lo n p g i v := by
  have e : seen lo (capped n p (g+1)) (i+1) v ↔ seen lo (capped n p (g+1)) i v := by
    rw [seen_next (capped_pos hp.pos),or_iff_left h]
  unfold seen at e
  simp only [depth,e]

theorem depth_hit (hp : p.Prime) (hv : v = atVisit lo (capped n p (g+1)) i)
    (hu : v ≤ n) :
    depth lo n p g i v = g ∧ depth lo n p g (i+1) v = g+1 ∧
    g+1 ≤ v.factorization p ∧ capped n p (g+1) = p^(g+1) := by
  let D := capped n p (g+1)
  have hd : 0 < D := capped_pos hp.pos
  have hv' : v = (lo/D+i+1)*D := hv
  have hq : v/D = lo/D+i+1 := by rw [hv',Nat.mul_div_cancel _ hd]
  have hz : D ∣ v := hv' ▸ dvd_mul_left _ _
  have hpos : 0 < v := by rw [hv']; exact Nat.mul_pos (Nat.succ_pos _) hd
  have h := (at_depth hp hpos hu).mp hz
  have e : D = p^(g+1) := min_eq_right ((power_le hpos hp h).trans (by omega))
  have hbefore : ¬ seen lo D i v := fun hs => (by have := hs.2; omega)
  have hafter : seen lo D (i+1) v := ⟨hz,by omega⟩
  exact ⟨(ite_eq_right hbefore).trans (min_eq_left (by omega)),ite_eq_left hafter,h,e⟩

end BSV2.RAM.Factors
