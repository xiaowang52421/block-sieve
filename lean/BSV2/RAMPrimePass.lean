import BSV2.RAMHit

/-! The stored pages after any prefix of the sieve. -/
namespace BSV2.RAM.Factors
open Boundary Sieve
variable {n lo hi t d B r g : ℕ} {m u : Mem}

def Through (m : Mem) (d n lo hi r : ℕ) (u : Mem) :=
  Keeps d (span n) m u ∧ ∀ v, lo < v → v ≤ hi → Book u (address d n v) v r

def AtPower (m : Mem) (d n lo hi r g : ℕ) (u : Mem) :=
  Keeps d (span n) m u ∧ ∀ v, lo < v → v ≤ hi →
    Current u (address d n v) v r (r+1) (min g (v.factorization (r+1)))

theorem enter (h : Through m d n lo hi r u) : AtPower m d n lo hi r 0 u := by
  refine ⟨h.1,fun v hl hu => ?_⟩
  rw [Nat.zero_min]
  exact (h.2 _ hl hu).start _

theorem leave (hp : (r+1).Prime) (hb : hi ≤ n)
    (h : AtPower m d n lo hi r (powers n (r+1)) u) : Through m d n lo hi (r+1) u := by
  refine ⟨h.1,fun v hl hu => ?_⟩
  have hc := h.2 _ hl hu
  have hle := enough_powers hp ((power_le (by omega : 0 < v) hp le_rfl).trans (hu.trans hb))
  rw [min_eq_right hle] at hc
  exact hc.successor

theorem no_prime (hp : ¬(r+1).Prime) (h : Through m d n lo hi r u) :
    Through m d n lo hi (r+1) u := by
  refine ⟨h.1,fun v hl hu => (h.2 v hl hu).skip (by omega) ?_⟩
  intro p hm hb
  have he := Nat.prime_of_mem_primeFactors hm
  have : p ≠ r+1 := fun e => hp (e ▸ he)
  omega

theorem before_hits (hp : (r+1).Prime) (h : AtPower m d n lo hi r g u) :
    Walking m d n lo hi r g 0 u := by
  refine ⟨h.1,fun v hl hu => ?_⟩
  rw [depth_start hp hl]
  exact h.2 v hl hu

theorem after_hits (hp : (r+1).Prime) (hb : hi ≤ n)
    (h : Walking m d n lo hi r g (visits lo hi (capped n (r+1) (g+1))) u) :
    AtPower m d n lo hi r (g+1) u := by
  refine ⟨h.1,fun v hl hu => ?_⟩
  have hc := h.2 v hl hu
  rw [depth_end hp (by omega) hu hb] at hc
  exact hc

theorem primes_preserved (h : Space n lo hi t d B) (hp : Primes m t n.sqrt)
    (hk : Keeps d (span n) m u) : Primes u t n.sqrt :=
  ArrayAt.left hp hk h.below

theorem actual_hits (s : Mem) (h : Space n lo hi t d B) (hf : Primes m t n.sqrt) :
    ByPrime applyHit (push s d) 75 n lo hi t B (Through m d n lo hi) := by
  intro r _ u hu
  refine ⟨primes_preserved h hf hu.1,fun hp => no_prime hp hu,fun hp => ?_⟩
  refine ⟨AtPower m d n lo hi r,enter hu,fun _ hc => leave hp h.high hc,?_⟩
  intro g _ v hv
  exact ⟨Walking m d n lo hi r g,before_hits hp hv,single m s h hp g,
    fun _ hw => after_hits hp h.high hw⟩

theorem prime_pass (s : Mem) (h : Space n lo hi t d B) (hf : Primes m t n.sqrt)
    (hh : 2048 ≤ H n)
    (hz : ∀ v, lo < v → v ≤ hi → Book m (address d n v) v 0) :
    ∃ w, Cmd.Runs m (regs s d n lo hi t) B (traverseCost 75 n lo hi) w (traverse applyHit) ∧
      Through m d n lo hi n.sqrt w :=
  traverse_ok h.toSegment hh (Through m d n lo hi) ⟨Keeps.refl _ _ _,hz⟩ (actual_hits s h hf)

end BSV2.RAM.Factors
