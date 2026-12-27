import BSV2.PolyTapeBase

/-! Four-tap projection of the folded coefficient rows. -/
namespace BSV2.Appendix.Product.Tape
variable {R : Type} [CommRing R] {W q u n c : ℕ}
  {x : ℕ → R} {X : Grid R}

/-- A coefficient in a row, with zero padding at the row boundary. -/
def rowTap (u i d : ℕ) (a : R) : Tap R :=
  if d < u then ⟨a, i*u+d⟩ else blank

theorem Holds.rowTap (h : Holds W q u x X) (a : R) {i d : ℕ} (hi : i < q) :
    (rowTap u i d a).eval W x = a * pad u (X i) d := by
  by_cases hd : d < u
  · simpa only [Tape.rowTap, hd, ↓reduceIte, pad] using h.eval a hi hd
  · simp only [Tape.rowTap, hd, ↓reduceIte, blank_eval, pad, mul_zero]

def projectLayer (n c : ℕ) : Layer R := fun o j =>
  let i := o/c
  let d := o%c
  let e := c+d%(n-c)
  if j=0 then rowTap (2*c) i d 1
  else if j=1 then rowTap (2*c) i (n+d) 1
  else if j=2 then rowTap (2*c) i e (-1)
  else if j=3 then rowTap (2*c) i (n+e) (-1)
  else blank

theorem projectLayer_ok (h : q*c ≤ W) (hx : Holds W q (2*c) x X) :
    Holds W q c (act W (projectLayer n c) x) (cyclic n c X) := by
  intro i hi d hd
  have hc : 0 < c := Nat.zero_lt_of_lt hd
  have hdiv : (i*c+d)/c = i := by
    rw [Nat.mul_comm i c, Nat.mul_add_div hc, Nat.div_eq_of_lt hd, Nat.add_zero]
  have hmod : (i*c+d)%c = d := by
    rw [Nat.mul_comm i c, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  refine ⟨addr_lt h hi hd, ?_⟩
  rw [act_six]
  simp [projectLayer, hdiv, hmod]
  rw [hx.rowTap _ hi, hx.rowTap _ hi, hx.rowTap _ hi, hx.rowTap _ hi]
  simp only [one_mul, neg_mul, cyclic, reduce, project, foldPair]
  ring

end BSV2.Appendix.Product.Tape