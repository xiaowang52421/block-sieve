import BSV2.PolyTapeBase

namespace BSV2.Appendix.Product.Tape

open Finset
variable {R : Type} [CommRing R] {W q n c l A m p d j : ℕ}
  {x : ℕ → R} {X : Grid R}

/-- Six signed references implement a radix two or radix three butterfly. -/
def butterfly (n c l A : ℕ) : Layer R := fun o s =>
  let p := o/c
  let d := o%c
  let j := s/2
  let e := if s%2=0 then d else c+d%(n-c)
  let v := back n (angle n A p j) e
  if j<l ∧ v<c then
    ⟨if s%2=0 then 1 else -1, prior n A l p j*c+v⟩
  else blank

private theorem flat_div (hd : d<c) : (p*c+d)/c=p := by
  rw [Nat.mul_comm p c, Nat.mul_add_div (Nat.zero_lt_of_lt hd), Nat.div_eq_of_lt hd,
    add_zero]

private theorem flat_mod (hd : d<c) : (p*c+d)%c=d := by
  rw [Nat.mul_comm p c, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

private theorem butterfly_even (hn : n=A*(m*l)) (h : 0<n)
    (hx : Holds W (q*n) c x X) (hp : p<q*n) (hd : d<c) (hj : j<l) :
    ((butterfly n c l A) (p*c+d) (2*j)).eval W x =
      rotate n c (angle n A p j) (X (prior n A l p j)) d := by
  have hv := prior_lt hn h hp hj
  by_cases ht : back n (angle n A p j) d < c
  · simp only [butterfly, flat_div hd, flat_mod hd,
      show (2*j)/2=j by omega, show (2*j)%2=0 by omega, ite_true, hj, ht,
      and_self]
    rw [hx.eval _ hv ht]
    simp [rotate, pad, ht]
  · simp [butterfly, flat_div hd, flat_mod hd, show (2*j)/2=j by omega,
      show (2*j)%2=0 by omega, hj, ht, rotate, pad]

private theorem butterfly_odd (hn : n=A*(m*l)) (h : 0<n)
    (hx : Holds W (q*n) c x X) (hp : p<q*n) (hd : d<c) (hj : j<l) :
    ((butterfly n c l A) (p*c+d) (2*j+1)).eval W x =
      -rotate n c (angle n A p j) (X (prior n A l p j)) (c+d%(n-c)) := by
  have hv := prior_lt hn h hp hj
  by_cases ht : back n (angle n A p j) (c+d%(n-c)) < c
  · simp only [butterfly, flat_div hd, flat_mod hd,
      show (2*j+1)/2=j by omega, show (2*j+1)%2=1 by omega,
      show ¬ (1:ℕ)=0 by decide, ite_false, hj, ht, and_self, ite_true]
    rw [hx.eval _ hv ht]
    simp [rotate, pad, ht]
  · simp [butterfly, flat_div hd, flat_mod hd, show (2*j+1)/2=j by omega,
      show (2*j+1)%2=1 by omega, hj, ht, rotate, pad]

private theorem butterfly_pair (hn : n=A*(m*l)) (h : 0<n)
    (hx : Holds W (q*n) c x X) (hp : p<q*n) (hd : d<c) (hj : j<l) :
    ((butterfly n c l A) (p*c+d) (2*j)).eval W x +
      ((butterfly n c l A) (p*c+d) (2*j+1)).eval W x =
      twiddle n c (angle n A p j) (X (prior n A l p j)) d := by
  rw [butterfly_even hn h hx hp hd hj, butterfly_odd hn h hx hp hd hj]
  simp only [twiddle, project, sub_eq_add_neg]

private theorem butterfly_unused (hd : d<c) (hs : l≤s/2) :
    ((butterfly n c l A) (p*c+d) s).eval W x = 0 := by
  simp [butterfly, flat_div hd, flat_mod hd, Nat.not_lt.mpr hs]

/-- The flattened butterfly layer computes the same coefficients as a stage. -/
theorem butterfly_ok (hl : l=2 ∨ l=3) (hn : n=A*(m*l)) (h : 0<n)
    (hx : Holds W (q*n) c x X) :
    Holds W (q*n) c (act W (butterfly n c l A) x) (stage n c l A X) := by
  intro p hp d hd
  refine ⟨(hx p hp d hd).1, ?_⟩
  rw [act_six]
  rcases hl with rfl | rfl
  · have h0 := butterfly_pair hn h hx hp hd (j:=0) (by decide)
    have h1 := butterfly_pair hn h hx hp hd (j:=1) (by decide)
    have h4 := butterfly_unused (n:=n) (A:=A) (l:=2) (W:=W) (x:=x) (p:=p) hd (s:=4) (by decide)
    have h5 := butterfly_unused (n:=n) (A:=A) (l:=2) (W:=W) (x:=x) (p:=p) hd (s:=5) (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd] at h0 h1
    simp only [stage, sum_range_succ, sum_range_zero, zero_add]
    rw [h4, h5]
    linear_combination h0 + h1
  · have h0 := butterfly_pair hn h hx hp hd (j:=0) (by decide)
    have h1 := butterfly_pair hn h hx hp hd (j:=1) (by decide)
    have h2 := butterfly_pair hn h hx hp hd (j:=2) (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2
    simp only [stage, sum_range_succ, sum_range_zero, zero_add]
    linear_combination h0 + h1 + h2

end BSV2.Appendix.Product.Tape

