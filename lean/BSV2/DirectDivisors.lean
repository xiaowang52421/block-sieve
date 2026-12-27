import BSV2.BundleTime

/-! For an exceptional v use only its factor page. A coefficient at
q ∣ v can be evaluated by filtering the same divisor enumeration. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle Mixed BlockSieve.Digits
open Boundary (tau)
variable {n b v t i q d : ℕ} {F G : ℕ → ZMod b}

def divisor (v i : ℕ) := value (axes v) i

theorem divisor_mem (hv : 0<v) (hi : i<tau v) : divisor v i ∈ v.divisors :=
  value_mem hv (by rw [volume_eq hv]; exact hi)

theorem divisors_sum {A : Type} [AddCommMonoid A] (hv : 0<v) (f : ℕ → A) :
    ∑ i ∈ range (tau v), f (divisor v i) = ∑ t ∈ v.divisors, f t := by
  have h := sum_divisors hv f
  rw [volume_eq hv] at h
  exact h

def term (F G : ℕ → ZMod b) (q d : ℕ) := if d ∣ q then F d * G (q/d) else 0

theorem term_sum (hv : 0<v) (hd : q ∣ v) (F G : ℕ → ZMod b) :
    ∑ i ∈ range (tau v), term F G q (divisor v i) = dirMul F G q := by
  have hq := Nat.pos_of_dvd_of_pos hd hv
  rw [divisors_sum hv (term F G q),dirMul]
  symm
  refine sum_subset_zero_on_sdiff (fun _ hi =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans hd,hv.ne'⟩) ?_ ?_
  · intro d he
    exact ite_eq_right (fun h => (mem_sdiff.mp he).2 (Nat.mem_divisors.mpr ⟨h,hq.ne'⟩))
  · intro d he
    exact (ite_eq_left (Nat.dvd_of_mem_divisors he)).symm

def oneTerm (v : ℕ) (F G : ℕ → ZMod b) (t j : ℕ) :=
  if t=j then dirMul F G (v/t) else 0

theorem all_terms (hv : 0<v) (F G : ℕ → ZMod b) (t : ℕ) :
    ∑ i ∈ range (tau v), oneTerm v F G (divisor v i) t = contribution v F G t := by
  rw [divisors_sum hv (fun d => oneTerm v F G d t)]
  unfold oneTerm contribution
  rw [sum_ite_eq' _ _ (fun d => dirMul F G (v/d))]

theorem scalar_clean [NeZero b] (l : Large n b) (z : ZMod b) :
    Radix.Clean (base n) b (Bundle.slots n) z.val := by
  refine ⟨(ZMod.val_lt z).trans l.bound,fun i => ?_⟩
  exact (Nat.mod_le ..).trans_lt ((Nat.div_le_self ..).trans_lt (ZMod.val_lt _))

theorem scalar_give [NeZero b] (l : Large n b) (ht : 0<t) (z : ZMod b) (i : ℕ) :
    give b n t 0 z.val i = if t=i then z else 0 := by
  have hh := (row_cut ht 0).mul
  have hx : z.val < base n := by have := l.radix; have := ZMod.val_lt z; omega
  rw [part_zero,Nat.one_mul] at hh
  rw [give,part_zero,hh,return_one,Nat.mod_eq_of_lt hx,Nat.cast_ite,Nat.cast_zero,ZMod.natCast_zmod_val]

end BSV2.RAM.Packets
