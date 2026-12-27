import BSV2.GenTickRaw
import BSV2.LunaSelectVDense
import BSV2.GenStripMany

/-! Padded raw coefficient arrays for the fixed-operand multiplier. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Appendix.Product
open Appendix.Product.Machine
variable {A : Type} {Γ : Scope A} {b : ℕ} [Fact (1<b)]
  {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {z : ∀ x, AdjoinRoot (Q x)}

private theorem zerosStrip {n : A → ℕ} (cn : Calc Γ n) (sn : Short Γ.toFrame n) :
    Strip Γ n (fun x a w => ∀ i < n x, w (a+i)=0) :=
  ⟨fun _ _ => 0,⟨cn,sn,fun _ _ _ _ _ _ _ => .const 0⟩,
    fun _ _ _ h => h⟩

omit [Fact (1<b)] in
/-- A basis representative, extended by zeros to twice the degree. -/
theorem Elt.rawDouble (h : Elt E z) :
    Strip Γ (fun x => 2*(Q x).natDegree)
      (fun x a w => Raw w a
        (wires (Poly.Fixed.pad (Q x).natDegree (2*(Q x).natDegree) )
          ((E.basis x).encode (z x)))) := by
  have p := h.raw.append (zerosStrip E.degree E.small)
  have p' := p.cast (fun x => show (Q x).natDegree+(Q x).natDegree =
    2*(Q x).natDegree by omega)
  apply p'.implies
  intro x a w hw j
  by_cases hj : j.val < (Q x).natDegree
  · simpa only [wires,Poly.Fixed.pad,hj,↓reduceDIte,read_some] using
      hw.1 (⟨j.val,hj⟩ : Fin (Q x).natDegree)
  · have hj' : j.val-(Q x).natDegree < (Q x).natDegree := by
      have := j.isLt
      omega
    have hz := hw.2 (j.val-(Q x).natDegree) hj'
    have he : a+(Q x).natDegree+(j.val-(Q x).natDegree) = a+j.val := by omega
    rw [he] at hz
    simpa only [wires,Poly.Fixed.pad,hj,↓reduceDIte,read_zero,ZMod.val_zero] using hz

/-- The full monic relation through degree \(2e-1\), including its leading one. -/
theorem Ext.polyDouble (E : Ext Γ Q) :
    Strip Γ (fun x => 2*(Q x).natDegree)
      (fun x a w => Raw w a (Poly.vector (2*(Q x).natDegree) (Q x))) := by
  have h₀ := E.poly
  have h₁ := Strip.one (Γ:=Γ) (Calc.const 1)
  have h₂ := zerosStrip (E.degree.sub (.const 1))
    (E.small.mono (fun _ => Nat.sub_le _ _))
  have h := (h₀.append h₁).append h₂
  have h' := h.cast (fun x => show
    (Q x).natDegree + 1 + ((Q x).natDegree-1) = 2*(Q x).natDegree by
      have := E.pos x
      omega)
  apply h'.implies
  intro x a w hw j
  have hp := E.pos x
  have hj := j.isLt
  have he : (E.basis x).relation = Q x :=
    Appendix.Product.Monic.basis_relation (E.monic x) hp
  have hl (i : Fin (Q x).natDegree) :
      w (a+i.val) = ((Q x).coeff i.val).val := by
    have hi := hw.1.1 i
    simpa only [he,Appendix.Product.Monic.forward,Poly.vector] using hi
  change w (a+j.val) = ((Q x).coeff j.val).val
  by_cases hlt : j.val < (Q x).natDegree
  · exact hl ⟨j.val,hlt⟩
  by_cases heq : j.val = (Q x).natDegree
  · rw [heq,(E.monic x).coeff_natDegree]
    simpa only [ZMod.val_one] using hw.1.2
  have hgt : (Q x).natDegree < j.val := by omega
  have hz := hw.2 (j.val-((Q x).natDegree+1)) (by omega)
  have he' : a+((Q x).natDegree+1)+(j.val-((Q x).natDegree+1))=a+j.val := by omega
  rw [he'] at hz
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,ZMod.val_zero]
  exact hz

end BSV2.RAM.Gen
