import BSV2.PolyTapeBase

/-! School multiplication with a fixed upper bound on the number of taps. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {W q u p d j : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

abbrev Pairs := ℕ → ℕ → ℕ × ℕ

def source (W : ℕ) (x : ℕ → R) (a : ℕ) := if a < W then x a else 0

def dotPairs (W : ℕ) (P : Pairs) (x y : ℕ → R) (o : ℕ) :=
  ∑ j ∈ range (2^32), source W x (P o j).1 * source W y (P o j).2

def schoolPairs (W u : ℕ) : Pairs := fun o j =>
  let p := o / (2*u)
  let d := o % (2*u)
  if j<u ∧ j≤d ∧ d-j<u then (p*u+j,p*u+(d-j)) else (W,W)

theorem school_at (W : ℕ) (hu : 0 < u) (hd : d < 2*u) (p j : ℕ) :
    schoolPairs W u (p*(2*u)+d) j =
      if j<u ∧ j≤d ∧ d-j<u then (p*u+j,p*u+(d-j)) else (W,W) := by
  have h : 0 < 2*u := by omega
  have hdiv : (p*(2*u)+d)/(2*u) = p := by
    rw [Nat.mul_comm p _,Nat.mul_add_div h,Nat.div_eq_of_lt hd,Nat.add_zero]
  have hmod : (p*(2*u)+d)%(2*u) = d := by
    rw [Nat.mul_comm p _,Nat.mul_add_mod,Nat.mod_eq_of_lt hd]
  simp only [schoolPairs,hdiv,hmod]

theorem school_term (hx : Holds W q u x X) (hy : Holds W q u y Y)
    (hp : p<q) (hd : d<2*u) (hj : j<u) :
    source W x (schoolPairs W u (p*(2*u)+d) j).1 *
      source W y (schoolPairs W u (p*(2*u)+d) j).2 =
      if j≤d then X p j * pad u (Y p) (d-j) else 0 := by
  have hu : 0<u := by omega
  rw [school_at W hu hd]
  by_cases hjd : j≤d
  · by_cases hdj : d-j<u
    · have ha := hx p hp j hj
      have hb := hy p hp (d-j) hdj
      simp only [hj,hjd,hdj,and_self,ite_true,source,ha.1,ha.2,hb.1,hb.2,pad]
    · simp only [hj,hjd,hdj,and_false,ite_false,source,lt_irrefl,ite_true,pad,mul_zero]
  · simp only [hjd,and_false,false_and,ite_false,source,lt_irrefl,mul_zero]

theorem school_sum (M : ℕ) (hM : u≤M) (hx : Holds W q u x X) (hy : Holds W q u y Y)
    (hp : p<q) (hd : d<2*u) :
    (∑ j ∈ range M, source W x (schoolPairs W u (p*(2*u)+d) j).1 *
      source W y (schoolPairs W u (p*(2*u)+d) j).2) = convolve u X Y p d := by
  have hu : 0<u := by omega
  unfold convolve
  calc
    _ = ∑ j ∈ range u, source W x (schoolPairs W u (p*(2*u)+d) j).1 *
          source W y (schoolPairs W u (p*(2*u)+d) j).2 := by
      symm
      apply sum_subset (range_mono hM)
      intro j _ hj
      have hj' : ¬ j<u := fun h => hj (mem_range.mpr h)
      simp only [school_at W hu hd, hj',false_and,ite_false,source,lt_irrefl,mul_zero]
    _ = _ := sum_congr rfl (fun j hj => school_term hx hy hp hd (mem_range.mp hj))

theorem schoolPairs_ok (hu : bits u≤32) (hw : q*(2*u)≤W)
    (hx : Holds W q u x X) (hy : Holds W q u y Y) :
    Holds W q (2*u) (dotPairs W (schoolPairs W u) x y) (convolve u X Y) := by
  have hu' : u≤2^32 := (lt_pow_bits u).le.trans (Nat.pow_le_pow_right (by decide) hu)
  intro p hp d hd
  refine ⟨addr_lt hw hp hd,?_⟩
  exact school_sum _ hu' hx hy hp hd

end BSV2.Appendix.Product.Tape
