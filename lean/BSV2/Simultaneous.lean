import BSV2.Composite

/-! Simultaneous existence at all resolutions. The external number theory
is still separated from the construction on one admissible instance. -/
namespace BSV2.Cost
open Supply Tensor Filter
variable {b n L S t c : ℕ} {α : ℝ}

def ShearAt (b n t : ℕ) (α : ℝ) :=
  ∀ q : Part b, Kernels (ZMod (Part.modulus q)) (ell n) t α

theorem standard (b n : ℕ) : ShearAt b n 0 1 :=
  fun _ => kernel_classical _ _

theorem choose_part (hb : 2 ≤ b) (hr : Room b n t c) (hl : Smooth n L)
    (hs : Resolution n S) (ha : (1:ℝ)/2 ≤ α) (ha' : α ≤ 1)
    (hsh : ShearAt b n t α) (q : Part b) :
    ∃ (D : Design q.val (Part.exponent q) n L S)
      (M : Device D (Grid.labels n S hs.1 hs.2.1)),
      M.Bounds t c (sparseExponent t) α ∧
      Fits D α (exponentCap b t) (prepPower t c) (M.schedule t c α) := by
  have : Fact q.val.Prime := ⟨Part.prime q⟩
  have hp := Part.prime q
  have hle := Nat.le_of_dvd (show 0 < b by omega) (Nat.mem_primeFactors.mp q.property).2.1
  have hm := (Nat.mul_le_mul_left 6 hle).trans hr.parts
  obtain ⟨D,hD⟩ := choose_local q.val (Part.exponent q) hm hs.2.1 hl.1 hl.2.1 (hr.padding S L hs hl)
  have hn := hr.long _ _ _ _ D hs hl
  have h := hr.ready q
  have hp' := (Nat.le_self_pow (Nat.succ_ne_zero (Part.exponent q)) q.val).trans h.fits
  obtain ⟨M,hM⟩ := device_exists D h hp hp' hl hs hn hD (hsh q) ha ha' le_rfl c
    (Grid.labels n S hs.1 hs.2.1)
  exact ⟨D,M,hM,M.schedule_fits hM hl hs h (long_height hn) (hr.width q) (needs q t) (hr.start q)⟩

structure Sound (A : Composite b n S) (t c : ℕ) (α : ℝ) : Prop where
  bounds : ∀ q, (A.devices q).Bounds t c (sparseExponent t) α
  fits : (A.ledger t c α).Within α (exponentCap b t) (prepPower t c)

theorem choose_composite (hb : 2 ≤ b) (hr : Room b n t c) (hl : Smooth n L)
    (hs : Resolution n S) (ha : (1:ℝ)/2 ≤ α) (ha' : α ≤ 1)
    (hsh : ShearAt b n t α) : ∃ A : Composite b n S, Sound A t c α := by
  choose D M hM using choose_part hb hr hl hs ha ha' hsh
  let A : Composite b n S := ⟨L,hl,hs,D,M⟩
  exact ⟨A,fun q => (hM q).1,A.within (fun q => (hM q).2) (exponent_ge b t)⟩

theorem all_resolutions (hb : 2 ≤ b) (supply : PrimeSupply) (t c : ℕ) :
    ∀ᶠ n in atTop, ∀ (S : ℕ) (α : ℝ), Resolution n S → (1:ℝ)/2 ≤ α → α ≤ 1 →
      ShearAt b n t α → ∃ A : Composite b n S, Sound A t c α := by
  filter_upwards [supply,room_eventually b t c] with n hl hr
  obtain ⟨L,hL⟩ := hl
  exact fun _ _ => choose_composite hb hr hL

end BSV2.Cost
