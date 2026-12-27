import BSV2.RAMExactRows

/-! Reading a neighbouring pair of exact rows and returning a whole
word of reduced digits, optionally shifted once after reduction. -/
namespace BSV2.RAM
open Expr Radix
variable {ι : Type*} {s : Finset ι} {x y e : ι → ℕ} {m v : Mem}
  {R W B A a T q u b L j t : ℕ} {f g d p : Expr}

def overlapWord (d f g : Expr) :=
  op .add (op .mod (load (op .add d f)) g)
    (branch f (op .div (load (op .add d (op .sub f (lit 1)))) g) (lit 0))

theorem overlap_ok {i k : ℕ} (h : Light R A s x y) (hw : 0<W)
    (ht : R^(2*W) ≤ B) (hb : a+T ≤ B) (ha : ArrayAt m a T (exactRow R W s x y e))
    (hd : Runs m v B i a d) (hf : Runs m v B t q f) (hg : Runs m v B k (R^W) g) (hq : q < T) :
    Runs m v B (2*i+3*t+2*k+11) (overlap R W (exactRow R W s x y e) q)
      (overlapWord d f g) := by
  have hr := h.base
  have hp : 0<R^W := by positivity
  have low := mod_ok (read_ok (add_ok hd hf (by omega)) (ha _ hq)
    ((h.raw_lt hw e q).le.trans ht)) hg hp
  have high : Runs m v B (t+1+(i+t+3+2+k+1))
      (if 0<q then exactRow R W s x y e (q-1)/R^W else 0)
      (branch f (op .div (load (op .add d (op .sub f (lit 1)))) g) (lit 0)) := by
    by_cases he : 0<q
    · rw [ite_eq_left he]
      have Q := sub_ok hf (lit_ok _ _ (by omega : 1 ≤ B))
      have U := read_ok (add_ok hd Q (by omega)) (ha _ (by omega))
        ((h.raw_lt hw e _).le.trans ht)
      exact (yes_ok hf he.ne' (div_ok U hg hp) _).mono (by omega)
    · rw [ite_eq_right he]
      rw [Nat.eq_zero_of_not_pos he] at hf
      exact (no_ok hf _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)
  exact (add_ok low high ((h.overlap_lt hw e q).le.trans (result_le hg))).mono (by omega)

def chunkOut (R W b : ℕ) (z : ℕ → ℕ) (q j : ℕ) :=
  trim R b (overlap R W z q) / R^j

theorem chunkOut_digit (h : Light R A s x y) (b q j : ℕ) {i : ℕ} (hi : j+i < W) :
    (atDigit R (chunkOut R W b (exactRow R W s x y e) q j) i : ZMod b) =
      (coefficient s x y e (q*W+(j+i)) : ZMod b) := by
  rw [chunkOut,at_div,trim_digit h.base,h.recover e _ hi,ZMod.natCast_mod]

theorem chunkOut_clean (h : Light R A s x y) (hw : 0<W) (he : W ≤ L)
    (hb : 0 < b) (e : ι → ℕ) (q j : ℕ) :
    Clean R b L (chunkOut R W b (exactRow R W s x y e) q j) := by
  have hr := Nat.zero_lt_of_lt h.base
  exact Clean.right (x:=trim R b (overlap R W (exactRow R W s x y e) q))
    ⟨(trim_le h.base ..).trans_lt ((h.overlap_lt hw e q).trans_le (Nat.pow_le_pow_right hr he)),
     trim_small h.base hb _⟩ _

end BSV2.RAM
