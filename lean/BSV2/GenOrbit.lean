import BSV2.GenSelect

/-! Computing a truncated orbit polynomial. Multiplication by a
linear factor never reads the discarded high coefficients. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Seed Finset
variable {A : Type} {Γ : Scope A} {b : ℕ} [Fact b.Prime] {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {d i m : A → ℕ}

theorem entry_next (Q : (ZMod b)[X]) (d i : ℕ) :
    Seed.entry Q (d+1) i = (if i=0 then 0 else Seed.entry Q d (i-1))
      - Seed.entry Q d i * root Q^(b^d) := by
  unfold Seed.entry orbit
  rw [prod_range_succ,mul_sub,coeff_sub,coeff_mul_C]
  cases i with
  | zero => rw [coeff_mul_X_zero,ite_eq_left rfl]
  | succ j => rw [coeff_mul_X,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]

theorem Ext.entries (E : Ext Γ Q) (cd : Calc Γ d) (hd : Short Γ.toFrame d)
    (cm : Calc Γ m) (hm : Short Γ.toFrame m) :
    Elements E m (fun x => Seed.entry (Q x) (d x)) := by
  apply Elements.loop (G:=fun x => Seed.entry (Q x)) E cd hd cm hm
  · apply Elements.make
    intro B Δ f p j cj _
    exact (Elt.ite (cj.test (.const 0)) (.one (E.scope p)) (.zero _)).congr
      fun _ => by simp only [Seed.entry,orbit,range_zero,prod_empty,coeff_one]
  intro B Δ f p k ck hk t
  have sk : Short Δ.toFrame k := (p.short hd).mono fun _ => (hk _).le
  have pow := (Elt.gen (E.scope p)).towers b ck sk
  apply Elements.make
  intro C Θ g q j cj hj
  have a : Elt ((E.scope p).scope q) (fun z => if j z=0 then 0
      else Seed.entry (Q (f (g z))) (k (g z)) (j z-1)) := by
    apply Elt.branch (cj.test (.const 0))
    · intro V Ξ r u _
      exact Elt.zero _
    intro V Ξ r u _
    exact (t.scope (q.trans u)).get ((cj.sub (.const 1)).scope u)
      fun _ => (Nat.sub_le ..).trans_lt (hj _)
  exact (a.sub (((t.scope q).get cj hj).mul (pow.scope q))).congr
    fun _ => (entry_next ..).symm

theorem Ext.entryAt (E : Ext Γ Q) (cd : Calc Γ d) (hd : Short Γ.toFrame d)
    (ci : Calc Γ i) (hi : ∀ x, i x<d x) :
    Elt E (fun x => Seed.entry (Q x) (d x) (i x)) :=
  (E.entries cd hd cd hd).get ci hi

end BSV2.RAM.Gen
