import BSV2.SweepCollect

/-! Identification of the three kinds of sweep. A point-supported
first operand implements the transpose without rebuilding a table
inside the product loop. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle
variable {n b v t m S : ℕ} {P : Sweep}

def restrictSmall (n : ℕ) (F : ℕ → ZMod b) (i : ℕ) := if i≤n.sqrt then F i else 0

theorem restricted (n : ℕ) (F : ℕ → ZMod b) : SmallInput n (restrictSmall n F) :=
  fun _ hi => ite_eq_right (not_le.mpr hi)

theorem restrict_dir (F G : ℕ → ZMod b) (hv : v ∈ initial n.sqrt) :
    dirMul (restrictSmall n F) (restrictSmall n G) v = dirMul F G v := by
  refine sum_congr rfl fun d hd => ?_
  have he := (mem_initial.mp hv).2
  rw [restrictSmall,restrictSmall,ite_eq_left (mem_initial.mp (div_in_initial hd he)).2,
    ite_eq_left ((Nat.div_le_self v d).trans he)]

theorem atom_dir (z : ZMod b) (G : ℕ → ZMod b) (hv : 0<v) :
    dirMul (atom z) G v = z*G v := by
  rw [dirMul,sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hv.ne')]
  · simp [atom]
  · intro d _ hd; simp [atom,hd]

theorem pull_divisors (F G : ℕ → ZMod b) (m : ℕ) (ht : 0<t) :
    (∑ v ∈ initial m, if t ∈ v.divisors then F v*G (v/t) else 0) = pull m F G t := by
  rw [pull,← sum_filter,← sum_filter]
  refine sum_bij' (fun v _ => v/t) (fun y _ => y*t) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,hd⟩ := mem_filter.mp hv
    have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    exact mem_filter.mpr ⟨div_in_initial (dual_divisor hd) (mem_initial.mp hv).2,
      he.le.trans (mem_initial.mp hv).2⟩
  · intro y hy
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    have hp := Nat.mul_pos (mem_initial.mp hy).1 ht
    exact mem_filter.mpr ⟨mem_initial.mpr ⟨hp,hl⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left ..,hp.ne'⟩⟩
  · exact fun v hv => Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_filter.mp hv).2)
  · exact fun y _ => Nat.mul_div_cancel y ht
  · intro v hv
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_filter.mp hv).2)]

theorem returned_pull (F G : ℕ → ZMod b) (hp : P.interval = initial n.sqrt) (ht : 0<t) :
    P.returned (fun v => atom (F v)) (restrictSmall n G) t = pull n.sqrt F G t := by
  rw [Sweep.returned,hp,← pull_divisors _ _ _ ht]
  refine sum_congr rfl fun v hv => ?_
  unfold contribution
  split
  · next h =>
    rw [atom_dir _ _ (Nat.pos_of_mem_divisors (dual_divisor h)),restrictSmall,
      ite_eq_left ((Nat.div_le_self v t).trans (mem_initial.mp hv).2)]
  · rfl

def pairAt (L : Labels n S) (F G : ℕ → ZMod b) (i j t : ℕ) :=
  ∑ v ∈ window n S, contribution v (masked n.sqrt L.A F i) (masked n.sqrt L.A G j) t

theorem repairs_by_pairs (L : Labels n S) (F G : ℕ → ZMod b) (t : ℕ) :
    shortRepairs L F G t =
      ∑ i ∈ range 64, ∑ j ∈ range 64, classWeight L t i j * pairAt L F G i j t := by
  simp only [shortRepairs,repairedSite,sum_complement,pairAt,mul_sum]
  symm
  calc
    _ = ∑ v ∈ window n S, ∑ i ∈ range 64, ∑ j ∈ range 64,
        classWeight L t i j *
        contribution v (masked n.sqrt L.A F i) (masked n.sqrt L.A G j) t := by
      rw [sum_comm (s:=window n S)]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun v _ => ?_
      by_cases h : t∈v.divisors
      · simp only [contribution,ite_eq_left h,classProduct]
      · simp [contribution,h]

end BSV2.RAM.Packets
