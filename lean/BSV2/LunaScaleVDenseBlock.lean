import BSV2.PolyFixedRegular
import BSV2.FlatBasic
import BSV2.GenStripMany

namespace BSV2.Appendix.Product.Tape.Fixed

open BSV2.Appendix.Gen.Emit RAM BSV2.RAM.Gen
variable {X : Type} {Γ : RAM.Gen.Scope X}
  {pg dep wid : X → ℕ} {P Q : X → ℕ → Mem → Prop}
  {b l : ℕ} {z : ZMod b} {u : X → ℕ} {v : ∀ x, Fin (u x) → ZMod b}

def gap (u : ℕ) := depth u * width u

/-- Put a page, a gap and a final block consecutively. -/
private theorem strip_block
    (hg : RAM.Gen.Calc Γ (fun x => dep x * wid x))
    (sg : Short Γ.toFrame (fun x => dep x * wid x))
    (pp : Strip Γ pg P) (rv : Strip Γ wid Q) :
    Strip Γ (fun x => pg x+(dep x+1)*wid x)
      (fun x a w => P x a w ∧ Q x ((a+pg x)+dep x*wid x) w) := by
  have h := (pp.append (Strip.pad hg sg)).append rv
  have he : ∀ x, (pg x+dep x*wid x)+wid x = pg x+(dep x+1)*wid x := by
    intro x
    rw [Nat.add_mul,one_mul]
    omega
  apply (h.cast he).implies
  intro x a w hw
  exact ⟨hw.1.1,by simpa only [Nat.add_assoc] using hw.2⟩

/-- Assemble the program page and the final vector in the last buffer. -/
theorem record_strip
    (hg : RAM.Gen.Calc Γ (fun x => gap (u x)))
    (sg : Short Γ.toFrame (fun x => gap (u x)))
    (pp : Strip Γ (fun x => page (u x))
      (fun x a w => ArrayAt w a (page (u x)) (circuit l z (u x)).datum))
    (rv : Strip Γ (fun x => width (u x))
      (fun x a w => VecAt w a (width (u x)) (result l (u x) (coefficient (u x) (v x))))) :
    Strip Γ (fun x => room (u x)) (fun x a w => Recorded l z w a (u x) (v x)) := by
  have hh := strip_block (dep:=fun x => depth (u x)) (wid:=fun x => width (u x))
    (pg:=fun x => page (u x)) hg sg pp rv
  apply hh.implies
  intro x a w hw
  exact ⟨hw.1,hw.2⟩

private theorem array_atBase {w : Mem} {a t N : ℕ} {f : ℕ → ℕ}
    (h : ArrayAt w (a+t) N f) : ArrayAt (Flat.atBase a w) t N f := by
  intro i hi
  simpa only [Flat.atBase, Nat.add_assoc] using h i hi

theorem Recorded.atBase {u t a : ℕ} {w : Mem} {v : Fin u → ZMod b}
    (h : Recorded l z w (a+t) u v) : Recorded l z (Flat.atBase a w) t u v := by
  have he : base (a+t) u = a+base t u := by
    unfold base slot
    omega
  have hv := h.2
  change ArrayAt w (base (a+t) u) (width u) _ at hv
  rw [he] at hv
  exact ⟨array_atBase h.1,array_atBase hv⟩

theorem prepared_atBase {u a : ℕ} {w : Mem} {F : Polynomial (ZMod b)}
    (h₁ : Recorded l z w (a+startAddr u) u (Poly.part u (Poly.reciprocal F)))
    (h₂ : Recorded l z w (a+secondAddr u) u (Poly.vector u F)) :
    Prepared l z u F (Flat.atBase a w) :=
  ⟨h₁.atBase,h₂.atBase⟩

end BSV2.Appendix.Product.Tape.Fixed
