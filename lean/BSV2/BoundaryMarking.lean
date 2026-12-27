import BSV2.BoundaryDirect

/-!
An explicit Eratosthenes scan up to m. The finite set represents the true
flags of the logical Boolean array. A write is charged for every selected
multiple, including writes to previously set flags.
-/
namespace BSV2.Boundary
open Finset
variable {m p k z : ℕ}

def strikes (m p : ℕ) : Finset ℕ := (Icc 2 (m/p)).image fun t => t*p

theorem mem_strikes (hp : 0 < p) :
    z ∈ strikes m p ↔ z ≤ m ∧ p ∣ z ∧ p < z := by
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,hq⟩ := mem_Icc.mp ht
    have h2 := Nat.mul_le_mul_right p ht
    exact ⟨(Nat.le_div_iff_mul_le hp).mp hq,dvd_mul_left _ _,by omega⟩
  · rintro ⟨hm,hd,hlt⟩
    have he := Nat.div_mul_cancel hd
    have ht : 2 ≤ z/p := by
      by_contra! h
      have h1 := Nat.mul_le_mul_right p (show z/p ≤ 1 from Nat.le_of_lt_succ h)
      omega
    exact mem_image.mpr ⟨z/p,mem_Icc.mpr ⟨ht,Nat.div_le_div_right hm⟩,he⟩

def flags (m : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 =>
    let old := flags m k
    if 2 ≤ k+1 ∧ k+1 ∉ old then old ∪ strikes m (k+1) else old

def hitBy (m k z : ℕ) : Prop :=
  z ≤ m ∧ ∃ p ≤ k, p.Prime ∧ p ∣ z ∧ p < z

theorem clear_iff_prime (hk : k+1 ≤ m) (hf : k+1 ∈ flags m k ↔ hitBy m k (k+1)) :
    (2 ≤ k+1 ∧ k+1 ∉ flags m k) ↔ (k+1).Prime := by
  constructor
  · rintro ⟨hk2,hf'⟩
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show k+1 ≠ 1 by omega)
    have hlt : p < k+1 :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) hd) (fun he => hn (he ▸ hp))
    exact hf' (hf.mpr ⟨hk,p,Nat.le_of_lt_succ hlt,hp,hd,hlt⟩)
  · intro hk'
    refine ⟨hk'.two_le,?_⟩
    intro h
    obtain ⟨_,p,_,hp,hd,hlt⟩ := hf.mp h
    rcases hk'.eq_one_or_self_of_dvd p hd with h|h
    · exact hp.ne_one h
    · exact hlt.ne h

theorem mem_flags (hk : k ≤ m) : z ∈ flags m k ↔ hitBy m k z := by
  induction k generalizing z with
  | zero =>
    rw [flags,iff_of_false (notMem_empty _)]
    rintro ⟨_,p,hp,hprime,_⟩
    exact hprime.pos.not_ge hp
  | succ k ih =>
    have hk' : k ≤ m := by omega
    have ht := clear_iff_prime hk (ih (z:=k+1) hk')
    rw [flags]
    change z ∈ (if 2 ≤ k+1 ∧ k+1 ∉ flags m k then flags m k ∪ strikes m (k+1)
      else flags m k) ↔ _
    by_cases hp : (k+1).Prime
    · rw [ite_eq_left (ht.mpr hp),mem_union,ih hk',mem_strikes (Nat.succ_pos _)]
      constructor
      · rintro (⟨hm,p,hpk,hpr,hd,hlt⟩|⟨hm,hd,hlt⟩)
        · exact ⟨hm,p,by omega,hpr,hd,hlt⟩
        · exact ⟨hm,k+1,le_rfl,hp,hd,hlt⟩
      · rintro ⟨hm,p,hpk,hpr,hd,hlt⟩
        rcases Nat.eq_or_lt_of_le hpk with rfl | hpk
        · exact Or.inr ⟨hm,hd,hlt⟩
        · exact Or.inl ⟨hm,p,Nat.le_of_lt_succ hpk,hpr,hd,hlt⟩
    · rw [ite_eq_right (mt ht.mp hp),ih hk']
      constructor
      · rintro ⟨hm,p,hpk,hpr,hd,hlt⟩
        exact ⟨hm,p,by omega,hpr,hd,hlt⟩
      · rintro ⟨hm,p,hpk,hpr,hd,hlt⟩
        have hn : p ≠ k+1 := fun he => hp (he ▸ hpr)
        exact ⟨hm,p,by omega,hpr,hd,hlt⟩

def prePrimes (m : ℕ) : Finset ℕ :=
  (Icc 1 m).filter fun p => 2 ≤ p ∧ p ∉ flags m (p-1)

theorem prePrimes_exact (m : ℕ) : prePrimes m = m.primesLE := by
  ext p
  rw [prePrimes,mem_filter,mem_Icc,Nat.mem_primesLE]
  by_cases hp : 1 ≤ p ∧ p ≤ m
  · obtain ⟨hp1,hpm⟩ := hp
    have ht := clear_iff_prime (m:=m) (k:=p-1) (by omega) (mem_flags (by omega))
    rw [Nat.sub_add_cancel hp1] at ht
    exact ⟨fun h => ⟨hpm,ht.mp h.2⟩,fun h => ⟨⟨hp1,hpm⟩,ht.mpr h.2⟩⟩
  · exact iff_of_false (fun h => hp h.1) (fun h => hp ⟨h.2.pos,h.1⟩)

def preSieveLoops (m : ℕ) : ℕ := m + ∑ p ∈ prePrimes m, (Icc 2 (m/p)).card

theorem preSieveLoops_le (m : ℕ) : preSieveLoops m ≤ m+initialMarks m := by
  rw [preSieveLoops,prePrimes_exact,initialMarks]
  refine Nat.add_le_add_left (sum_le_sum fun p _ => ?_) _
  rw [Nat.card_Icc]
  exact (Nat.sub_le_sub_left (by decide : 1 ≤ 2) _).trans_eq (Nat.add_sub_cancel _ _)

end BSV2.Boundary
