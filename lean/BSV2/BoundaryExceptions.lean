import BSV2.BoundaryMoments

/-!
Explicit boundary estimates, Part III.  Control of exceptional products. The
high-exponent argument uses p ≤ sqrt m and a power-weighted harmonic sum, rather
than estimating a real power of n.  All estimates count the whole interval union.
-/

namespace BSV2.Boundary
open Finset

variable {n m W H ell v : ℕ}

/-- The tail handled by direct enumeration because the divisor vector is long. -/
def highTau (n m W H : ℕ) : Finset ℕ :=
  (V n m W).filter fun x => H^30 < tau x

/-- Products with any prime-power exponent exceeding the cap. -/
def highPower (n m W ell : ℕ) : Finset ℕ :=
  (V n m W).filter fun x => ∃ p ∈ x.primeFactors, 80*ell < x.factorization p

/-- The ordinary products to be processed with packed divisor vectors. -/
def regular (n m W H ell : ℕ) : Finset ℕ :=
  (V n m W).filter fun x =>
    tau x ≤ H^30 ∧ ∀ p ∈ x.primeFactors, x.factorization p ≤ 80*ell

def exceptions (n m W H ell : ℕ) : Finset ℕ :=
  V n m W \ regular n m W H ell

theorem mem_regular :
    v ∈ regular n m W H ell ↔
      v ∈ V n m W ∧ tau v ≤ H^30 ∧ ∀ p ∈ v.primeFactors, v.factorization p ≤ 80*ell :=
  mem_filter

theorem regular_subset (n m W H ell : ℕ) : regular n m W H ell ⊆ V n m W :=
  filter_subset _ _

theorem regular_card_le (n H ell : ℕ) (hw : m ≤ W) :
    (regular n m W H ell).card ≤ 2 * W :=
  (card_le_card (regular_subset ..)).trans (V_card_le hw)

theorem regular_tau_sum_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1) (hw : m ≤ W)
    (ell : ℕ) : (∑ x ∈ regular n m W H ell, tau x) ≤ 6*W*H :=
  (sum_le_sum_of_subset (regular_subset ..)).trans (tau_sum_le hm hH hw)

private theorem dyadic_base (i j k : ℕ) (hi : 2^i = k) (hk : i*j+1 ≤ k) :
    2*k^j ≤ 2^k := by
  calc
    _ = 2^(i*j+1) := by rw [pow_succ 2 (i*j), pow_mul, hi, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hk

theorem power_128 (H : ℕ) (h : 2048 ≤ H) : 2 * H^128 ≤ 2^H := by
  induction H, h using Nat.le_induction with
  | base => exact dyadic_base 11 128 2048 (by decide) (by decide)
  | succ H hH ih =>
    have hstep : (H+1)^128 ≤ 2*H^128 := by
      have h0 : 2048*(H+1) ≤ 2049*H := by omega
      have h1 := Nat.pow_le_pow_left h0 128
      rw [mul_pow, mul_pow] at h1
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (2048:ℕ)^128 by positivity)
      calc
        _ ≤ 2049^128 * H^128 := h1
        _ ≤ (2*2048^128)*H^128 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by rw [mul_comm 2 (2048^128), mul_assoc]
    rw [pow_succ 2 H, mul_comm (2 ^ H)]
    exact Nat.mul_le_mul_left _ (hstep.trans ih)

theorem height_128_le (hH : H = Nat.log 2 m + 1) (hbig : 2048 ≤ H) : H^128 ≤ m := by
  have hpos : m ≠ 0 := by
    intro h
    rw [h] at hH
    simp at hH
    omega
  have h0 : 2^H ≤ 2*m := by
    rw [hH, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hpos)
  exact Nat.le_of_mul_le_mul_left ((power_128 H hbig).trans h0) (by decide)

theorem high_tau_pointwise (h : H^30 < tau v) :
    (H:ℝ)^18 * (tau v:ℝ)^2 ≤ (tau v:ℝ)^((13:ℝ)/5) := by
  have h' : (H:ℝ)^30 ≤ tau v := by exact_mod_cast h.le
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (5:ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast (by positivity), show (13:ℝ)/5 * ↑(5:ℕ) = ↑(13:ℕ) by norm_num,
     Real.rpow_natCast]
  calc
    _ = ((H:ℝ)^30)^3 * (tau v:ℝ)^10 := by ring
    _ ≤ (tau v:ℝ)^3 * (tau v:ℝ)^10 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' _) (by positivity)
    _ = _ := by ring

theorem highTau_cost_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1) (hw : m ≤ W) :
    H^2 * ∑ x ∈ highTau n m W H, tau x ^ 2 ≤ 96 * W := by
  have hh : 0 < H := by omega
  have hr : (H:ℝ)^18 * ∑ x ∈ highTau n m W H, (tau x:ℝ)^2 ≤ 96 * (W:ℝ)*H^16 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (g:=fun x => (tau x:ℝ)^((13:ℝ)/5)) ?_) ?_
    · exact fun x hx => high_tau_pointwise (mem_filter.mp hx).2
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (by intros; positivity)).trans (tau_moment_le hm hH hw)
  have hnat : H^18 * ∑ x ∈ highTau n m W H, tau x^2 ≤ 96 * W * H^16 := by
    exact_mod_cast hr
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hh 16)
  rw [mul_right_comm, ← pow_add]
  exact hnat

/-- Every prime with too large an exponent is among 2,...,sqrt m. -/
theorem highPower_cover (hm : m = n.sqrt) (hell : ell = Nat.clog 2 H + 1)
    (W : ℕ) : highPower n m W ell ⊆
      (Icc 2 m.sqrt).biUnion (fun p => (V n m W).filter (p^(80*ell) ∣ ·)) := by
  intro v hv
  obtain ⟨hmem,p,hp,hpow⟩ := mem_filter.mp hv
  obtain ⟨hprime,_,hv0⟩ := Nat.mem_primeFactors.mp hp
  have hd : p^(80*ell) ∣ v :=
    (hprime.pow_dvd_iff_le_factorization hv0).mpr hpow.le
  have hm4 : p^4 ≤ v := (Nat.pow_le_pow_right hprime.pos (by omega : 4 ≤ 80*ell)).trans
    (Nat.le_of_dvd (v_pos hmem) hd)
  have h1 : p * p ≤ m := by
    apply Nat.le_of_not_gt
    intro hgt
    have h2 : m+1 ≤ p*p := by omega
    have h3 := Nat.mul_le_mul h2 h2
    rw [show p*p*(p*p) = p^4 by ring] at h3
    exact (v_below_square hm hmem).not_ge (h3.trans hm4)
  exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hprime.two_le,Nat.le_sqrt.mpr h1⟩,
    mem_filter.mpr ⟨hmem,hd⟩⟩

theorem quotient_sum_le (W : ℕ) (h : m < 2^H) :
    (∑ p ∈ Icc 2 m.sqrt, W/p) ≤ W * H := by
  have hs : Icc 2 m.sqrt ⊆ Icc 1 m := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hp
    exact mem_Icc.mpr ⟨by omega,h2.trans (Nat.sqrt_le_self m)⟩
  have hreal : (∑ p ∈ Icc 2 m.sqrt, ((W/p:ℕ):ℝ)) ≤ (W:ℝ)*H := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_of_lt_pow h)
      (Nat.cast_nonneg W))
    unfold harmonic
    rw [mul_sum]
    exact sum_le_sum fun _ _ => Nat.cast_div_le.trans_eq (by ring)
  exact_mod_cast hreal

theorem large_power_ratio (p : ℕ) (hp : 2 ≤ p) (hell : ell = Nat.clog 2 H + 1) :
    H^65*p ≤ p^(80*ell) := by
  have hle : H ≤ p^ell := (log_height hell).le.trans (Nat.pow_le_pow_left hp ell)
  calc
    _ ≤ (p^ell)^65 * p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 65)
    _ = p^(ell*65+1) := by rw [pow_succ p (ell*65), pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem highPower_sum_le (W : ℕ) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) :
    H^64 * ∑ p ∈ Icc 2 m.sqrt, W / p^(80*ell) ≤ W := by
  have hpos : 0 < H := by omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [mul_right_comm, ← pow_succ, mul_sum]
  refine le_trans (sum_le_sum (g:=fun p => W/p) ?_) (quotient_sum_le W (power_height hH))
  intro p hp
  have hpl := (mem_Icc.mp hp).1
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (large_power_ratio p hpl hell)).trans (Nat.mul_div_le _ _)

theorem highPower_count_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) (hbig : 2048 ≤ H) :
    H^64 * (highPower n m W ell).card ≤ 3 * W := by
  have hroot : H^64 ≤ m.sqrt := by
    rw [Nat.le_sqrt, ← pow_add]
    exact height_128_le hH hbig
  have hcount : (highPower n m W ell).card ≤
      (∑ p ∈ Icc 2 m.sqrt, W/p^(80*ell)) + (Icc 2 m.sqrt).card +
      ∑ p ∈ Icc 2 m.sqrt, m/p^(80*ell) := by
    refine le_trans ((card_le_card (highPower_cover hm hell W)).trans card_biUnion_le) ?_
    rw [card_eq_sum_ones (Icc 2 m.sqrt), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hpl := (mem_Icc.mp hp).1
    exact counts_le _ _ _ (pow_pos (by omega : 0 < p) _)
  have hceil : H^64 * (Icc 2 m.sqrt).card ≤ m := by
    rw [Nat.card_Icc]
    exact (Nat.mul_le_mul hroot (show m.sqrt+1-2 ≤ m.sqrt by omega)).trans (Nat.sqrt_le m)
  have ht := Nat.mul_le_mul_left (H^64) hcount
  rw [mul_add, mul_add] at ht
  have hm' := highPower_sum_le m hH hell
  have hw' := highPower_sum_le W hH hell
  omega

theorem exceptions_eq (n m W H ell : ℕ) :
    exceptions n m W H ell =
      highTau n m W H ∪ (highPower n m W ell).filter (fun x => tau x ≤ H^30) := by
  ext x
  simp only [exceptions, mem_sdiff, mem_regular, mem_union, highTau, highPower, mem_filter]
  constructor
  · rintro ⟨hx,hr⟩
    by_cases hd : tau x ≤ H^30
    · have ha : ¬∀ p ∈ x.primeFactors, x.factorization p ≤ 80*ell :=
        fun ha => hr ⟨hx,hd,ha⟩
      push Not at ha
      exact Or.inr ⟨⟨hx,ha⟩,hd⟩
    · exact Or.inl ⟨hx,by omega⟩
  · rintro (⟨hx,ht⟩|⟨⟨hx,p,hp,he⟩,_⟩)
    · exact ⟨hx,fun hr => ht.not_ge hr.2.1⟩
    · exact ⟨hx,fun hr => he.not_ge (hr.2.2 p hp)⟩

theorem exceptions_cost_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) (hbig : 2048 ≤ H) :
    H^2 * ∑ x ∈ exceptions n m W H ell, tau x ^ 2 ≤ 99 * W := by
  let B := (highPower n m W ell).filter fun x => tau x ≤ H^30
  have hdis : Disjoint (highTau n m W H) B := by
    refine disjoint_left.mpr fun _ hx hy => ?_
    exact (mem_filter.mp hx).2.not_ge (mem_filter.mp hy).2
  have hB : H^2 * (∑ x ∈ B, tau x^2) ≤ 3*W := by
    have hpoint : ∀ x ∈ B, tau x^2 ≤ H^60 := by
      intro x hx
      exact (Nat.pow_le_pow_left (mem_filter.mp hx).2 2).trans_eq (Nat.pow_mul H 30 2).symm
    calc
      _ ≤ H^2 * ∑ _x ∈ B, H^60 := Nat.mul_le_mul_left _ (sum_le_sum hpoint)
      _ = H^62 * B.card := by
        rw [sum_const, smul_eq_mul, ← mul_assoc, mul_right_comm, ← pow_add]
      _ ≤ H^64 * (highPower n m W ell).card :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide)) (card_filter_le _ _)
      _ ≤ _ := highPower_count_le hm hH hell hw hbig
  rw [exceptions_eq, sum_union hdis, mul_add]
  have ht := highTau_cost_le hm hH hw
  omega

/-- A finite set of all ordered three-factor decompositions. -/
def triples (v : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((v.divisors ×ˢ v.divisors).filter fun ij => ij.1 * ij.2 ∣ v).image
    fun ij => (ij.1,ij.2,v / (ij.1*ij.2))

theorem mem_triples {i j k : ℕ} :
    (i,j,k) ∈ triples v ↔ i*j*k = v ∧ v ≠ 0 := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp h
    obtain ⟨hxy,hd⟩ := mem_filter.mp hm
    have hv := Nat.ne_zero_of_mem_divisors (mem_product.mp hxy).1
    change (x,y,v/(x*y)) = (i,j,k) at he
    obtain ⟨rfl,he'⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
    exact ⟨Nat.mul_div_cancel' hd,hv⟩
  · rintro ⟨he,hv⟩
    have hd : i*j ∣ v := ⟨k,he.symm⟩
    have hi : i ∈ v.divisors := Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right i j) hd,hv⟩
    have hj : j ∈ v.divisors := Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left j i) hd,hv⟩
    have hpos : 0 < i*j := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hv)
    refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hd⟩,?_⟩
    exact congrArg (fun x => (i,j,x)) (Nat.div_eq_of_eq_mul_right hpos he.symm)

theorem triples_card_le (v : ℕ) : (triples v).card ≤ tau v ^ 2 := by
  unfold triples tau
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  rw [card_product, sq]

theorem pairs_card (v : ℕ) : v.divisorsAntidiagonal.card = tau v := by
  rw [← Nat.map_div_right_divisors,card_map]
  rfl

/-- Direct enumeration pays for both pairs and triples, up to 2H+1 visits per output. -/
def directWork (n m W H ell : ℕ) : ℕ :=
  ∑ v ∈ exceptions n m W H ell,
    (2*H+1)*(v.divisorsAntidiagonal.card + (triples v).card)

theorem directWork_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (hw : m ≤ W) (hbig : 2048 ≤ H) :
    H * directWork n m W H ell ≤ 594 * W := by
  unfold directWork
  rw [← mul_sum]
  have hu : (∑ x ∈ exceptions n m W H ell, (x.divisorsAntidiagonal.card + (triples x).card))
      ≤ 2 * ∑ x ∈ exceptions n m W H ell, tau x^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hp : 0 < tau x := tau_pos (v_pos (mem_sdiff.mp hx).1)
    rw [pairs_card, two_mul]
    exact Nat.add_le_add (by simpa using (Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)))
      (triples_card_le _)
  rw [← mul_assoc]
  calc
    _ ≤ 3*H^2*(2 * ∑ x ∈ exceptions n m W H ell, tau x^2) :=
      Nat.mul_le_mul (by nlinarith) hu
    _ = 6*(H^2 * ∑ x ∈ exceptions n m W H ell, tau x^2) := by ring
    _ ≤ 6*(99*W) := Nat.mul_le_mul_left _ (exceptions_cost_le hm hH hell hw hbig)
    _ = _ := by ring

end BSV2.Boundary
