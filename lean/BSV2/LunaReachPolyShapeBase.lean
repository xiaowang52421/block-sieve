import BSV2.AppendixProductRadix
import BSV2.AppendixClipped
import BSV2.AppendixSuffixWords

/-! Uniform short computations of the radix parameters. -/
namespace BSV2.Appendix.Product.Tape
open RAM RAM.Expr BSV2.Appendix.Gen.Emit BSV2.Appendix.Product.Machine ShortCost
variable {X : Type} {Γ : BSV2.Appendix.Gen.Emit.Frame X} {U : X → ℕ} {l : ℕ}

theorem brief_bits (h : Brief Γ U) (hp : ∀ x, 0<U x) :
    Brief Γ (fun x => bits (U x)) := by
  have hs : Short Γ (fun x => bits (U x)) :=
    h.short.mono (fun x => bits_le (hp x))
  refine ⟨?_,hs⟩
  intro Y Δ f p
  obtain ⟨e,B,T,hB,hT,he⟩ := h.num p
  have hw : Wide Δ (fun y => 2*(U (f y)+2)) :=
    (Bound.const 2).mul ((p.wide h.num.wide).add (.const 2))
  have ht : Short Δ (fun y => T y+13+8*bits (U (f y))) :=
    (hT.add (.const 13)).add ((Bound.const 8).mul (p.short hs))
  refine ⟨bitsE e,_,_,hB.max hw,ht,fun y => ?_⟩
  exact bitsE_ok (raisePeak (he y) (le_max_left _ _)) (hp (f y))
    ((le_max_right _ _)) 

theorem radixExp_bound (hl : l=2 ∨ l=3) (u : ℕ) :
    radixExp l u ≤ bits u+4 := by
  apply (radix_minimal hl u _).mpr
  have ha : 16*u ≤ 2^(bits u+4) := by
    rw [pow_add]
    have := lt_pow_bits u
    norm_num
    omega
  have hb : 2^(bits u+4) ≤ l^(bits u+4) :=
    Nat.pow_le_pow_left (lam_bound hl).1 _
  exact ha.trans (hb.trans (Nat.le_self_pow (by decide : 2≠0) _))

theorem brief_radixExp (hl : l=2 ∨ l=3) (h : Brief Γ U) (hp : ∀ x, 0<U x) :
    Brief Γ (fun x => radixExp l (U x)) := by
  have hbits := brief_bits h hp
  have hs : Short Γ (fun x => radixExp l (U x)) :=
    (hbits.short.add (.const 4)).mono (fun x => radixExp_bound hl _)
  refine ⟨?_,hs⟩
  have test : Test Γ (fun x => 32 < bits (U x)) :=
    (Quick.const 32).less hbits.num
  apply test.casesOn
  · intro Y Δ f p hh
    have hu := h.scope p
    intro Z Ξ g q
    obtain ⟨e,B,T,hB,hT,he⟩ := hu.num q
    have hw : Wide Ξ (fun z => 144*U (f (g z))+144) :=
      ((Bound.const 144).mul ((p.trans q).wide h.num.wide)).add (.const 144)
    have ht : Short Ξ (fun z => T z+(1+36*(bits (U (f (g z))))^2)) :=
      hT.add ((Bound.const 1).add ((Bound.const 36).mul
        (((p.trans q).short hbits.short).raised 2)))
    refine ⟨.save e (exponent l),_,_,hB.max hw,ht,fun z => ?_⟩
    exact Expr.save_ok (raisePeak (he z) (le_max_left _ _))
      (exponent_ok _ _ hl (hh (g z)) (le_max_right _ _))
  · intro Y Δ f p hh
    have hu (y : Y) : U (f y) < 2^32 := by
      exact (lt_pow_bits _).trans_le (Nat.pow_le_pow_right (by decide) (by
        have := hh y
        omega))
    let v : Y → Fin (2^32) := fun y => ⟨U (f y),hu y⟩
    exact Quick.finite v Fin.val Fin.val_injective (h.num.scope p)
      (fun i => radixExp l i.val)

theorem brief_radix (hl : l=2 ∨ l=3) (h : Brief Γ U) (hp : ∀ x, 0<U x) :
    Brief Γ (fun x => radix l (U x)) := by
  have he := brief_radixExp hl h hp
  have hb (x : X) : radix l (U x) ≤ 144*U x := by
    have ht := radix_upper hl (hp x)
    have hs := Nat.le_self_pow (by decide : 2≠0) (radix l (U x))
    omega
  have hw : Wide Γ (fun x => 144*U x) := (Bound.const 144).mul h.num.wide
  exact ⟨(Quick.const l).power he (hw.mono hb),
    (h.short.mul (.const 144)).mono (fun x => by simpa only [mul_comm] using hb x)⟩

theorem brief_degree (hl : l=2 ∨ l=3) (h : Brief Γ U) (hp : ∀ x, 0<U x) :
    Brief Γ (fun x => degree l (U x)) := by
  have hr := brief_radix hl h hp
  exact ((Brief.const (Γ:=Γ) (l-1)).mul (hr.div (Quick.const l))).congr
    (fun _ => rfl)

theorem brief_halfWidth (hl : l=2 ∨ l=3) (h : Brief Γ U) (hp : ∀ x, 0<U x) :
    Brief Γ (fun x => halfWidth l (U x)) := by
  exact (((brief_degree hl h hp).add (.const 1)).div (Quick.const 2)).congr
    (fun _ => rfl)

end BSV2.Appendix.Product.Tape

