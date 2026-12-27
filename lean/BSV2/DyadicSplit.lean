import BSV2.DyadicSpectra

/-! One step of fixed-depth multiplication, including the unfurled
formula for all output addresses. -/
namespace BSV2.Dyadic
open Finset
variable {X Q L d r k i : ℕ}

def prepared (Q L : ℕ) (x : ℕ → Ring X) := layer X (2*Q) L (pad (Q*L) x)
def rows (L : ℕ) (x y : ℕ → Ring X) (i : ℕ) :=
  product L (sliced L x (i/(2*L))) (sliced L y (i/(2*L))) (i%(2*L))
def accumulated (Q L : ℕ) (x y : ℕ → Ring X) :=
  layer X (2*Q) (2*L) (rows L (prepared Q L x) (prepared Q L y))
def unpack (N L k : ℕ) (z : ℕ → Ring X) (i : ℕ) :=
  inverseScale X k * (z (reverseIndex N (2*L) (i/L) (i%L)) +
    if 0 < i/L then z (reverseIndex N (2*L) (i/L-1) (L+i%L)) else 0)

theorem rows_at (x y : ℕ → Ring X) (z : ℕ) (hr : r < 2*L) :
    rows L x y (z*(2*L)+r) = product L (sliced L x z) (sliced L y z) r := by
  rw [rows,(qr (d:=z) hr).1,(qr (d:=z) hr).2]

theorem rows_columns (x y : ℕ → Ring X) (hx : 0<X) (hd : 2*Q ∣ 2*X) (he : 2*Q = 2^k)
    (z : ℕ) (hr : r < 2*L) :
    rows L (prepared Q L x) (prepared Q L y) (z*(2*L)+r) =
      product L (columns (phaseN hx hd he) L x z) (columns (phaseN hx hd he) L y z) r := by
  rw [rows_at _ _ z hr]
  unfold product sliced prepared
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  rw [pad_columns x hx hd he z (mem_range.mp hu),pad_columns y hx hd he z (mem_range.mp hv)]

theorem accumulated_eval (x y : ℕ → Ring X) (hx : 0<X) (hd : 2*Q ∣ 2*X)
    (he : 2*Q = 2^k) (hd' : d < 2*Q) (hr : r < 2*L) :
    inverseScale X k * accumulated Q L x y (reverseIndex (2*Q) (2*L) d r) =
      box Q L x y d r := by
  unfold accumulated
  rw [reverse_eval _ hx hd he d hr, ← inverse_product (phaseN hx hd he) x y hd' L r]
  exact congrArg (fun f => (phaseN hx hd he).inverse f d)
    (funext fun z => rows_columns x y hx hd he z hr)

theorem split_correct (x y : ℕ → Ring X) (hx : 0<X) (hd : 2*Q ∣ 2*X)
    (he : 2*Q = 2^k) (hl : 0<L) (hi : i < 2*(Q*L)) :
    unpack (2*Q) L k (accumulated Q L x y) i = product (Q*L) x y i := by
  have hd' : i/L < 2*Q := (Nat.div_lt_iff_lt_mul hl).mpr (by rwa [Nat.mul_assoc])
  have hr := Nat.mod_lt i hl
  rw [unpack,mul_add,mul_ite,mul_zero,accumulated_eval x y hx hd he hd' (by omega),
    accumulated_eval (d:=i/L-1) (r:=L+i%L) x y hx hd he ((Nat.sub_le _ _).trans_lt hd') (by omega),← product_carry x y Q (i/L) hr,
    Nat.mul_comm (i/L) L,Nat.div_add_mod]

end BSV2.Dyadic
