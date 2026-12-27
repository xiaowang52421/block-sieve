import BSV2.APRError

/-! Prime supply reduces to a *one-sided* Siegel–Walfisz bound.
The modulus is squarefree, the complement is coprime for every divisor,
and every counted k gives exactly the candidate predicate in Supply. -/
namespace BSV2.Primes
open Filter Real Cost Supply Finset
variable {K t W g h m H : ℕ}

theorem product_room (ht : 2 ≤ t) (hk : 1 ≤ K) (hw : W ≤ 2^g) (hg : t ≤ g)
    (he : h = 2*(K*g)^2) (hb : h ≤ t^3) (hp : 128*t^3 ≤ 2^t) :
    128*W*h ≤ 2^((K*g)^2) ∧ 7 ≤ 2^h := by
  have h1 := ht.trans hg
  have h2 : g ≤ K*g := Nat.le_mul_of_pos_left _ hk
  have h3 : t+g ≤ (K*g)^2 := by
    rw [sq]
    exact (show t+g ≤ 2*g by omega).trans (Nat.mul_le_mul (h1.trans h2) h2)
  constructor
  · rw [mul_right_comm]
    have h4 := Nat.mul_le_mul_left 128 hb
    exact (Nat.mul_le_mul (h4.trans hp) hw).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) h3)
  · exact (show 7 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem counting_room (ht : 1 ≤ t) (hh : h+1 ≤ t^3)
    (hp : 32*t^6 ≤ 2^t) (hH : H ≤ 2^t) :
    8*h*(4*H)*(h+1) < 2^(4*t) := by
  calc
    _ ≤ 8*t^3*(4*2^t)*(t^3) := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_of_succ_le hh)) (Nat.mul_le_mul_left _ hH)) hh
    _ = 32*t^6*2^t := by ring
    _ ≤ 2^t * 2^t := Nat.mul_le_mul_right _ hp
    _ < _ := by rw [← pow_add]; exact pow_lt_pow_right₀ (by decide) (by omega)

theorem prime_supply_of_estimate (hest : OneSided) : PrimeSupply := by
  obtain ⟨a,C,ha,hc,est⟩ := hest
  obtain ⟨K,hk,hK⟩ := pick_K ha C
  filter_upwards [ell_to_top.eventually many_divisors,
    ell_to_top.eventually (exponent_fits K hk),
    ell_to_top.eventually (eventually_ge_atTop 2),
    ell_to_top.eventually (power_absorb_nat 128 3),
    ell_to_top.eventually (power_absorb_nat 32 6)] with n hdiv hsize ht hp hp'
  obtain ⟨W,hs,hw,hcard⟩ := hdiv
  let _ : NeZero W := ⟨hs.ne_zero⟩
  let g := span (ell n)
  let b := (K*g)^2
  let h := 2*b
  let X := 2^h
  have hg : ell n ≤ g := span_lower _
  change h+g+1 ≤ ell n^3 at hsize
  have hb : h+1 ≤ ell n^3 := by omega
  obtain ⟨hroom,h7⟩ := product_room ht hk hw hg (show h = 2*(K*g)^2 by rfl) (by omega) hp
  have hm := modulus_range (show X = 2^(2*(K*g)^2) by rfl) hw hk
  have he := multiplied_error (show X = 2^(2*(K*g)^2) by rfl) (show 1 ≤ g by omega)
    hw ha hc hK
  have hr : PairRich W X := pair_rich (show X = 2^(2*b) by rfl) h7 hroom hs
    (by positivity) he (fun _ hχ => est hχ (by change 3 ≤ 2^h; omega) hm)
  have hbig := counting_room (by omega : 1 ≤ ell n) hb hp' (height_lt n).le
  obtain ⟨k,hk',hprod⟩ := many_primes (show X = 2^h by rfl) hr (hbig.trans_le hcard)
  obtain ⟨hk0,hkx⟩ := mem_Icc.mp hk'
  refine ⟨k*W,Nat.mul_pos hk0 (NeZero.pos _),?_,?_⟩
  · apply lt_of_le_of_lt _ hprod
    rw [mul_comm 4,pow_mul]
    exact Nat.pow_le_pow_left (Boundary.power_height (m:=n.sqrt) rfl).le 4
  · have hkw := Nat.mul_le_mul hkx hw
    change k*W ≤ 2^h*2^g at hkw
    rw [← pow_add] at hkw
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hsize)
    rw [pow_succ]
    have hh : 0 < 2^(h+g) := by positivity
    omega

end BSV2.Primes
