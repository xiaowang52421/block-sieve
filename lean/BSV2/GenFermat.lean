import BSV2.GenSeed

/-! Power in the lifted local ring by the exponent of the ambient
finite field followed by a principal unit power. Only the short
degree is used as a loop bound, never the field cardinality. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Seed Supply Lifting
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {v w : ∀ x, AdjoinRoot (Q x)} {p d : ℕ} [hp : Fact p.Prime] {L : A → ℕ}

theorem unit_period {L : ℕ} (hl : 0<L) {z : RingAt p d L} (hz : IsUnit z) :
    z^((p^degree p L-1)*p^d) = 1 := by
  obtain ⟨⟨_,a,_,he⟩,_⟩ := seed_ok (p:=p) hl
  obtain ⟨hm,_,hf⟩ := lifted_ok (p:=p) (d:=d) hl
  have h := hf.trans he
  let π := AdjoinRoot.lift _ _ (lifted_eval h)
  have hi : IsIntegral (ZMod p) a := Algebra.IsIntegral.isIntegral _
  rw [pow_mul]
  apply unit_principal π (kernel hi hm h) (nilpotent p d _)
  let _ := Fintype.ofFinite (GaloisField p (degree p L))
  have hc := GaloisField.card p _ (degree_bounds p hl).1.ne'
  rw [Nat.card_eq_fintype_card] at hc
  rw [map_pow,← hc]
  exact FiniteField.pow_card_sub_one_eq_one _ (hz.map π).ne_zero

theorem Elt.fermat {n : A → ℕ} (h : Elt E v) (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (he : ∀ x, 0<n x) (p : ℕ) (hp : 2≤p) : Elt E (fun x => v x^(p^n x-2)) := by
  let T x i := v x^(p^(i+1)-2)
  have H : Elt E (fun x => T x (n x-1)) := by
    apply Elt.loop (F:=T) E (cn.sub (.const 1)) (hn.mono (fun _ => Nat.sub_le ..))
    · exact (h.powConst (p-2)).congr fun _ => by simp [T]
    intro B Δ f t i _ _ hT
    apply ((hT.powConst p).mul ((h.scope t).powConst (2*p-2))).congr
    intro y
    have h₂ : 2 ≤ p^(i y+1) := hp.trans (Nat.le_self_pow (by omega) _)
    unfold T
    rw [← pow_mul,← pow_add,pow_succ p (i y+1),Nat.sub_mul]
    have hh := Nat.mul_le_mul_right p h₂
    congr 1
    omega
  exact H.congr fun x => by unfold T; rw [Nat.sub_add_cancel (he x)]

end BSV2.RAM.Gen
