import BSV2.DyadicCell

/-! A length-Q transform padded to 2Q groups. Every frequency requires
one ordinary product of length L. Inversion separates the sums of group
indices from the sums of indices inside each group. -/
namespace BSV2.Dyadic
open Finset
variable {E : Type*} [CommRing E] {Q L d u v r : ℕ}

def product (L : ℕ) (x y : ℕ → E) (r : ℕ) : E :=
  ∑ u ∈ range L, ∑ v ∈ range L, if u+v = r then x u*y v else 0

def columns (F : Phase E (2*Q)) (L : ℕ) (x : ℕ → E) (z u : ℕ) : E :=
  ∑ a ∈ range Q, F.χ z a * x (a*L+u)

def box (Q L : ℕ) (x y : ℕ → E) (d r : ℕ) : E :=
  ∑ u ∈ range L, ∑ v ∈ range L, ∑ a ∈ range Q, ∑ b ∈ range Q,
    if u+v = r ∧ a+b = d then x (a*L+u)*y (b*L+v) else 0

theorem inverse_pair (F : Phase E (2*Q)) (x y : ℕ → E) (hd : d < 2*Q) (L u v r : ℕ) :
    F.inverse (fun z => if u+v=r then columns F L x z u * columns F L y z v else 0) d =
      ∑ a ∈ range Q, ∑ b ∈ range Q,
        if u+v = r ∧ a+b = d then x (a*L+u)*y (b*L+v) else 0 := by
  by_cases h : u+v = r
  · simp only [h, ↓reduceIte,true_and, columns, sum_mul_sum]
    rw [F.inverse_sum (range Q) (fun a z => ∑ b ∈ range Q,
      F.χ z a * x (a*L+u) * (F.χ z b * y (b*L+v)))]
    refine sum_congr rfl fun a ha => ?_
    rw [F.inverse_sum (range Q) (fun b z => F.χ z a * x (a*L+u) * (F.χ z b * y (b*L+v)))]
    refine sum_congr rfl fun b hb => ?_
    have hl : a+b < 2*Q := by simp only [mem_range] at ha hb; omega
    have he (z : ℕ) : F.χ z a * x (a*L+u) * (F.χ z b * y (b*L+v)) =
        F.χ z (a+b) * (x (a*L+u)*y (b*L+v)) := by rw [F.χ_add]; ac_rfl
    simp only [he,F.point _ hd hl, eq_comm (a:=d)]
  · simp [h,Phase.inverse]

theorem inverse_product (F : Phase E (2*Q)) (x y : ℕ → E) (hd : d < 2*Q) (L r : ℕ) :
    F.inverse (fun z => product L (columns F L x z) (columns F L y z) r) d =
      box Q L x y d r := by
  unfold product box
  rw [F.inverse_sum (range L) (fun u z => ∑ v ∈ range L,
    if u+v=r then columns F L x z u * columns F L y z v else 0)]
  refine sum_congr rfl fun u _ => ?_
  rw [F.inverse_sum (range L) (fun v z =>
    if u+v=r then columns F L x z u * columns F L y z v else 0)]
  exact sum_congr rfl fun v _ => inverse_pair F x y hd L u v r

end BSV2.Dyadic
