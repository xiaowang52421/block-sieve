import BSV2.FrontCost

/-! Estimate for arrays of frequency-local short products. The envelope is
independent of the number of distinct constants used at the frequencies. -/
namespace BSV2.Cost
open Supply Filter
open Boundary (lanes slotBits chunks)
variable {b p d n L S k K c a u lam : ℕ} {D : Design p d n L S}

def shortLength (D : Design p d n L S) := 64*D.layout.e*D.layout.r*H n

theorem shortLength_le (D : Design p d n L S) : shortLength D ≤ 64 * shortSize D := by
  unfold shortLength shortSize perAddress
  calc
    _ = 64*(H n * D.layout.e * 1 * D.layout.r) := by ring
    _ ≤ _ := by gcongr; omega

theorem short_bits (hl : Smooth n L) (hu : u ≤ shortLength D) :
    ShortCost.bits u ≤ 24*ell n^8 := by
  have h := hu.trans ((shortLength_le D).trans (Nat.mul_le_mul_left _ (shortSize_le D hl)))
  have hx : u ≤ 2^(6 + 17*ell n^8) := by rw [pow_add]; exact h
  unfold ShortCost.bits
  have hs := Nat.log_mono_right (b:=2) hx
  rw [Nat.log_pow (by decide)] at hs
  have hp := Nat.pow_pos (n:=8) (ell_pos n)
  omega

def polyFactor (c : ℕ) := 2^32 * c * 24^32

theorem short_quasilinear (hl : Smooth n L) (hu : u ≤ shortLength D)
    (hlam : lam = 2 ∨ lam = 3) (c : ℕ) :
    ShortCost.work lam c hlam u ≤ polyFactor c * u * ell n^256 := by
  apply (ShortCost.work_le hlam c u).trans
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (short_bits hl hu) 32))
  rw [mul_pow, ← pow_mul]
  unfold polyFactor
  exact le_of_eq (by ring)

theorem short_local {work : ℕ → ℕ}
    (hlam : lam = 2 ∨ lam = 3)
    (h0 : ∀ u, ShortCost.bits u ≤ 32 → work u ≤ c*u^2)
    (h1 : ∀ u, 32 < ShortCost.bits u → work u ≤ ShortCost.radix lam u *
      work (ShortCost.degree lam u) + c*u*ShortCost.bits u)
    (hl : Smooth n L) (hu : u ≤ shortLength D) :
    work u ≤ polyFactor c * u * ell n^256 :=
  (ShortCost.le_work hlam c work h0 h1 _).trans (short_quasilinear hl hu hlam c)

/-- Charging per full frequency block, including the last block after zero padding. -/
def repetitions (D : Design p d n L S) (b : ℕ) := chunks D.layout.N (lanes b (H n))

theorem repeat_le (hb : 2 ≤ b) (hN : H n ≤ D.layout.N) :
    H n * repetitions D b ≤ (16*slotBits b+1)*D.layout.N := by
  rw [Nat.add_mul,Nat.one_mul]
  exact (Boundary.chunks_scaled hb _ _).trans (Nat.add_le_add_left hN _)

def freqFactor (b c : ℕ) := 2112*(16*slotBits b+1)*c

theorem all_frequencies {g : ℕ} (hb : 2 ≤ b) (hN : H n ≤ D.layout.N)
    (hg : g ≤ c * shortLength D * ell n^a) :
    repetitions D b * g ≤ freqFactor b c * ell n^a * S := by
  apply Nat.le_of_mul_le_mul_left _ (H_pos n)
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul (repeat_le hb hN) hg).trans ?_
  unfold shortLength freqFactor
  calc
    _ = H n * (64*(16*slotBits b+1)*c*ell n^a*(D.layout.e*D.layout.r*D.layout.N)) := by ring
    _ ≤ H n * (64*(16*slotBits b+1)*c*ell n^a*(33*S)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ D.lengthHi)
    _ = _ := by ring

/-- A list of local polynomial multiplications. Lengths may vary. -/
def shortJobs (lengths : List ℕ) (lam c : ℕ) (hlam : lam=2 ∨ lam=3) :=
  (lengths.map (ShortCost.work lam c hlam)).sum

theorem jobs_le {lengths : List ℕ} (hl : Smooth n L)
    (hu : ∀ u ∈ lengths, u ≤ shortLength D)
    (hlam : lam = 2 ∨ lam = 3) (c : ℕ) :
    shortJobs lengths lam c hlam ≤ polyFactor c * lengths.sum * ell n^256 := by
  induction lengths with
  | nil => simp [shortJobs]
  | cons u us ih =>
    have he := short_quasilinear hl (hu _ (List.mem_cons_self ..)) hlam c
    have hs := ih (fun u h => hu u (List.mem_cons_of_mem _ h))
    simp only [shortJobs,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul] at hs ⊢
    exact Nat.add_le_add he hs

theorem jobs_packed {lengths : List ℕ} (hl : Smooth n L)
    (hu : ∀ u ∈ lengths, u ≤ shortLength D)
    (hs : lengths.sum ≤ a*shortLength D)
    (hlam : lam=2 ∨ lam=3) (c : ℕ)
    (hb : 2 ≤ b) (hN : H n ≤ D.layout.N) :
    repetitions D b * shortJobs lengths lam c hlam ≤ freqFactor b (polyFactor c*a)*ell n^256*S := by
  apply all_frequencies hb hN
  apply (jobs_le hl hu hlam c).trans
  rw [Nat.mul_assoc (polyFactor c) a]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)

theorem short_radius (D : Design p d n L S) :
    D.layout.e * (3 * D.layout.r * (H n + 3)) ≤ shortLength D := by
  have h := H_pos n
  have hsl : 3*(H n+3) ≤ 64*H n := by omega
  have hx := Nat.mul_le_mul_left (D.layout.e*D.layout.r) hsl
  unfold shortLength
  convert hx using 1 <;> ring

end BSV2.Cost

