import BSV2.Weights

namespace BSV2
open Finset
variable {R E : Type*} [CommRing R] [CommRing E] {n N k i h c : ℕ}

/-- Exact powering and geometric sum together, five or fewer ring operations per bit. -/
def geo (z : E) : ℕ → ℕ → E × E
  | 0,_ => (1,0)
  | h+1,i =>
    let (u,s) := geo z h (i/2)
    let q := u*u
    let t := s + u*s
    if i%2 = 0 then (q,t) else (q*z,t+q)

theorem geo_exact (z : E) (hi : i < 2^h) :
    geo z h i = (z^i, ∑ j ∈ range i, z^j) := by
  induction h generalizing i with
  | zero =>
    have he : i = 0 := by simp at hi; omega
    simp [he,geo]
  | succ h ih =>
    rw [pow_succ] at hi
    rw [geo,ih (i:=i/2) (by omega)]
    have he (m : ℕ) :
        (∑ j ∈ range (m+m), z^j) = (∑ j ∈ range m, z^j) + z^m*(∑ j ∈ range m, z^j) := by
      rw [sum_range_add,mul_sum]
      simp only [pow_add]
    have even (m : ℕ) :
        (z^(m+m), ∑ j ∈ range (m+m), z^j) =
        (z^m*z^m, (∑ j ∈ range m, z^j) + z^m*(∑ j ∈ range m, z^j)) := by
      rw [he,pow_add]
    have odd (m : ℕ) :
        (z^(m+m+1), ∑ j ∈ range (m+m+1), z^j) =
        (z^m*z^m*z, (∑ j ∈ range m, z^j) + z^m*(∑ j ∈ range m, z^j)+z^m*z^m) := by
      rw [sum_range_succ,he,pow_succ,pow_add]
    dsimp only
    split
    · have he' := even (i/2)
      rw [show i/2+i/2 = i by omega] at he'
      exact he'.symm
    · have he' := odd (i/2)
      rw [show i/2+i/2+1 = i by omega] at he'
      exact he'.symm

theorem Phase.rev_as_power (F : Phase E N) (hk : k < N) (hc : c < N) :
    F.rev k c = (F.root^(N-k))^c := by
  have h1 := F.rev_cancel k hc
  have h2 := F.rev_cancel c hk
  rw [F.χ_swap k c] at h1
  have h : F.rev k c = F.rev c k := by
    calc
      _ = F.rev k c * (F.rev c k * F.χ c k) := by rw [h2,mul_one]
      _ = (F.rev k c * F.χ c k) * F.rev c k := by ac_rfl
      _ = _ := by rw [h1,one_mul]
  rw [h,Phase.rev,Nat.mul_comm,pow_mul]

namespace FourierData
variable [Algebra R E] {S : ℕ} {P : Layout S} (D : FourierData R E P)

def shortFunctional (n k w : ℕ) (z : E) :=
  let phase := (geo D.F.root (H n) (P.N-k)).1
  ∑ a ∈ range P.e, D.coord a
    (D.F.inv * ((geo phase (H n) (P.reach n w a)).2 * z))

theorem short_eq (hs : 0 < S) (hn : P.N < 2^H n) (hk : k < P.N) (w : ℕ) (z : E) :
    D.functional n k w z = D.shortFunctional n k w z := by
  unfold functional pick shortFunctional
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hc : P.reach n w a < 2^H n := (P.reach_le n w a).trans_lt hn
  rw [geo_exact _ (by omega : P.N-k < 2^H n)]
  dsimp only
  rw [geo_exact _ hc]
  dsimp only
  simp only [sum_mul,mul_sum,map_sum]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (P.reach_le n w a)) ?_ ?_
  · intro c hw
    rw [mem_sdiff,mem_range,mem_range] at hw
    exact ite_eq_right (mt (P.reach_iff hs hw.1).mpr hw.2)
  · intro c hc'
    have hcn := (mem_range.mp hc').trans_le (P.reach_le _ _ _)
    rw [ite_eq_left ((P.reach_iff hs hcn).mp (mem_range.mp hc')),D.F.rev_as_power hk hcn]

theorem shared (n k : ℕ) {w v : ℕ} (hw : P.key n w = P.key n v) :
    D.shortFunctional n k w = D.shortFunctional n k v := by
  funext z
  unfold shortFunctional
  refine sum_congr rfl fun a ha => ?_
  rw [Layout.key_reach hw (mem_range.mp ha)]

theorem functional_smul (n k w : ℕ) (z : E) (x : R) :
    D.functional n k w (z*algebraMap R E x) = D.functional n k w z * x := by
  have he (q : E) : q * (z*algebraMap R E x) = x • (q * z) := by
    rw [Algebra.smul_def]
    ac_rfl
  unfold functional pick
  simp only [he,mul_smul_comm,LinearMap.map_smul,smul_eq_mul,sum_mul,ite_mul,zero_mul]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  rw [mul_comm x]

/-- The prepared row is a vector of e base-ring coefficients. -/
def prepared (n k w a : ℕ) := D.shortFunctional n k w (D.ξ^a)

theorem prepared_eq (hs : 0 < S) (hn : P.N < 2^H n) (hk : k < P.N) (w : ℕ) (z : E) :
    D.functional n k w z =
      ∑ a ∈ range P.e, D.prepared n k w a * D.coord a z := by
  conv => lhs; rw [← D.expand z]
  rw [D.functional_sum]
  apply sum_congr rfl
  intro i _
  rw [D.functional_smul,D.short_eq hs hn hk]
  rfl

theorem prepared_constant (n k : ℕ) {w v : ℕ} (hw : P.key n w = P.key n v) :
    D.prepared n k w = D.prepared n k v := by
  funext a
  unfold prepared
  rw [D.shared _ _ hw]

open scoped Classical in
theorem prepared_card (n k : ℕ) (W : Finset ℕ) :
    (W.image (D.prepared n k)).card ≤ 5*7^4 := by
  classical
  let I := W.image (P.key n)
  have h : ∀ i ∈ I, ∃ w ∈ W, P.key n w = i := fun _ hi => mem_image.mp hi
  choose! rep hrep using h
  have hx : W.image (D.prepared n k) ⊆ I.image (fun i => D.prepared n k (rep i)) := by
    intro f hf
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hf
    have hi : P.key n w ∈ I := mem_image_of_mem _ hw
    exact mem_image.mpr ⟨_,hi,D.prepared_constant n k (hrep _ hi).2⟩
  exact (card_le_card hx).trans (card_image_le.trans (P.keys_bound n W))

end FourierData
end BSV2

