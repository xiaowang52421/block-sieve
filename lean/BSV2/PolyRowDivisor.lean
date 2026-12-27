import BSV2.PolyRowOperand
import BSV2.PolyFixedRegular

/-! The inverse and direct products of the divisor are emitted from one input strip. Both are reconstructed relative to the base of the new row. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.RAM BSV2.RAM.Gen BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {b l : ℕ} [NeZero b] {z : ZMod b}
  {n u d t B T : X → ℕ} {P Q : X → Mem → Prop} {q : Cmd}
  {v : ∀ x, Fin (u x) → ZMod b}

def divisorLength (u : ℕ) := startAddr u+room u+room u

theorem dense_start (hu : DenseValue Γ u) : DenseValue Γ (fun x => startAddr (u x)) :=
  (DenseValue.const 3).mul hu

theorem dense_divisor (hu : DenseValue Γ u) : DenseValue Γ (fun x => divisorLength (u x)) :=
  (dense_secondAddr hu.1 hu.2).add (dense_room hu.1 hu.2)

theorem divisor_strip [Nontrivial (ZMod b)] (hl : l=2 ∨ l=3) (z : ZMod b)
    (hu : DenseValue Γ u) {F : X → Polynomial (ZMod b)}
    (hF : ∀ x, (F x).Monic) (hp : ∀ x, 0<(F x).natDegree)
    (hd : ∀ x, (F x).natDegree<u x) (cd : RAM.Gen.Calc Γ (fun x => (F x).natDegree))
    (p : Strip Γ u (fun x a m => Machine.Raw m a (Poly.vector (u x) (F x)))) :
    Strip Γ (fun x => divisorLength (u x))
      (fun x a w => Prepared l z (u x) (F x) (Flat.atBase a w)) := by
  obtain ⟨cmd,k,hq⟩ := regular hl z
  let M x := (u x+2)^k
  have hs : Short Γ.toFrame M := (hu.2.add (.const 2)).raised k
  have h : SourceRuns (OperandInput (fun x => Poly.vector (u x) (F x))) u
      (fun x => (F x).natDegree) M M cmd (fun x w => Prepared l z (u x) (F x) w) := by
    intro x m hm
    obtain ⟨w,hr,_,hw⟩ := hq _ _ m (hF x) (hp x) (hd x) hm
    exact ⟨w,hr,hw⟩
  have ha := dense_start hu
  have hw := dense_secondAddr hu.1 hu.2
  have inp := raw_input p
  have h1 := extract (v:=fun x => Poly.part (u x) (Poly.reciprocal (F x))) (z:=z)
    hl h inp hu cd hs hs ha (fun _ _ e => e.1)
  have h2 := extract (v:=fun x => Poly.vector (u x) (F x)) (z:=z)
    hl h inp hu cd hs hs hw (fun _ _ e => e.2)
  have ho := ((Strip.pad ha.1 ha.2).append h1).append h2
  exact ho.implies (fun _ _ _ hv => prepared_atBase hv.1.2 hv.2)

end BSV2.Appendix.Product.Tape.Fixed
