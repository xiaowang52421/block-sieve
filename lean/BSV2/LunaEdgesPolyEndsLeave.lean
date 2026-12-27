import BSV2.LunaEdgesPolyEndsEnter

/-! Unpack the inverse Fourier rows, adding the two possible overlapping
    chunks. A missing row or digit contributes zero. -/
namespace BSV2.Appendix.Product.Tape
variable {R : Type} [CommRing R] {W q u w n c p d i : ℕ}
  {x : ℕ → R} {X : Grid R}

def leaveTap (n c : ℕ) (z : R) (p i d : ℕ) : Tap R :=
  if i<n ∧ d<c then ⟨z,(p*n+(n-i)%n)*c+d⟩ else blank

def leaveLayer (u w n c : ℕ) (z : R) : Layer R := fun o s =>
  let p := o/(2*u)
  let d := o%(2*u)
  let i := d/w
  let j := d%w
  if s=0 then leaveTap n c z p i j
  else if s = 1 then
    if 0 < i then leaveTap n c z p (i-1) (j+w) else blank
  else blank

theorem leaveTap_eval (h : 0<n) (hp : p<q) (hx : Holds W (q*n) c x X)
    (z : R) (i d : ℕ) :
    (leaveTap n c z p i d).eval W x = lookup2 n c (reverseRows n z X p) i d := by
  by_cases hi : i<n
  · by_cases hd : d<c
    · have hp' : p*n+(n-i)%n < q*n :=
        addr_lt (le_refl _) hp (Nat.mod_lt _ h)
      simpa only [leaveTap,hi,hd,and_self,ite_true,lookup2,pad,reverseRows] using
        hx.eval z hp' hd
    · simp only [leaveTap,hi,hd,and_false,ite_false,blank_eval,lookup2,ite_true,pad]
  · simp only [leaveTap,hi,false_and,ite_false,blank_eval,lookup2]

theorem leaveLayer_at' (z : R) (hd : d<2*u) :
    act W (leaveLayer u w n c z) x (p*(2*u)+d) =
      (leaveTap n c z p (d/w) (d%w)).eval W x +
      (if 0<d/w then leaveTap n c z p (d/w-1) (d%w+w) else blank).eval W x := by
  obtain ⟨ha,hb⟩ := index_split (p:=p) hd
  rw [act_six]
  simp [leaveLayer,ha,hb]

theorem leaveLayer_ok (h : 0<n) (hc : q*(2*u)≤W) (z : R)
    (hx : Holds W (q*n) c x X) :
    Holds W q (2*u) (act W (leaveLayer u w n c z) x)
      (fun p => collapse n c w (reverseRows n z X p)) := by
  intro p hp d hd
  refine ⟨addr_lt hc hp hd,?_⟩
  rw [leaveLayer_at' z hd]
  rw [leaveTap_eval h hp hx z]
  change _ = collapse n c w (reverseRows n z X p) d
  unfold collapse
  by_cases hi : 0<d/w
  · simp only [hi,ite_true,leaveTap_eval h hp hx z]
  · simp only [hi,ite_false,blank_eval,add_zero]

end BSV2.Appendix.Product.Tape


