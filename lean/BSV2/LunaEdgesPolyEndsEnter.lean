import BSV2.PolyTapeBase

/-! Pack one coefficient at a time into the rectangular Fourier layout. -/
namespace BSV2.Appendix.Product.Tape
variable {R : Type} [CommRing R] {W q u w n c p d : ℕ}
  {x : ℕ → R} {X : Grid R}

theorem index_split (hd : d<c) : (p*c+d)/c=p ∧ (p*c+d)%c=d := by
  have hc : 0<c := by omega
  constructor
  · rw [Nat.mul_comm p c,Nat.mul_add_div hc,Nat.div_eq_of_lt hd,Nat.add_zero]
  · rw [Nat.mul_comm p c,Nat.mul_add_mod,Nat.mod_eq_of_lt hd]

def enterLayer (u w n c : ℕ) : Layer R := fun o s =>
  let p := o/c
  let d := o%c
  let j := d+w*(p%n)
  if s=0 ∧ d<w ∧ j<u then wire ((p/n)*u+j) else blank

theorem enterLayer_at (hd : d<c) :
    act W (enterLayer (R:=R) u w n c) x (p*c+d) =
      (if d<w ∧ d+w*(p%n)<u then wire ((p/n)*u+(d+w*(p%n))) else blank).eval W x := by
  obtain ⟨ha,hb⟩ := index_split (p:=p) hd
  rw [act_six]
  simp only [enterLayer,ha,hb,Nat.reduceEqDiff,false_and,true_and,ite_false,
    blank_eval,add_zero]

theorem enterLayer_ok (h : 0<n) (hc : q*n*c≤W) (hx : Holds W q u x X) :
    Holds W (q*n) c (act W (enterLayer u w n c) x) (expand u w n X) := by
  intro p hp d hd
  refine ⟨addr_lt hc hp hd,?_⟩
  rw [enterLayer_at hd]
  unfold expand
  by_cases h₁ : d<w
  · by_cases h₂ : d+w*(p%n)<u
    · have hp' : p/n < q := (Nat.div_lt_iff_lt_mul h).mpr hp
      simp only [h₁,h₂,and_self,ite_true,BSV2.Appendix.Product.pad]
      exact hx.wire hp' h₂
    · simp only [h₁,h₂,and_false,ite_false,ite_true,blank_eval,
        BSV2.Appendix.Product.pad]
  · simp only [h₁,false_and,ite_false,blank_eval]

end BSV2.Appendix.Product.Tape

