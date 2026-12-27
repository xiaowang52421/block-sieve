import BSV2.GenFactors

/-! Encoding of a monic polynomial by its degree and its lower
coefficients. Unused slots of a bounded record have value zero. -/
namespace BSV2.RAM.Gen
open Polynomial Appendix.Gen.Emit
variable {A : Type} {Γ : Scope A} {b : ℕ} {Q : A → (ZMod b)[X]} {D : A → ℕ}

noncomputable def record (Q : (ZMod b)[X]) (j : ℕ) :=
  if j=0 then Q.natDegree else if j-1<Q.natDegree then (Q.coeff (j-1)).val else 0

theorem record_le [NeZero b] (Q : (ZMod b)[X]) (j : ℕ) :
    record Q j ≤ Q.natDegree+b := by
  rw [record]
  split
  · exact Nat.le_add_right ..
  split
  · exact (ZMod.val_lt _).le.trans (Nat.le_add_left ..)
  exact Nat.zero_le _

theorem Ext.pack (E : Ext Γ Q) (D : A → ℕ) :
    Table Γ (fun x => D x+1) (fun x => record (Q x)) := by
  intro B Δ f p j cj _
  unfold record
  apply (cj.test (.const 0)).ite (E.degree.scope p)
  have c := cj.sub (.const 1)
  apply (c.less (E.degree.scope p)).branch
  · intro C Θ g q hi
    exact ((E.coeff.scope (p.trans q)).get (c.scope q) hi).val
  intro C Θ g q _
  exact .const 0

theorem Ext.unpack (h : Table Γ (fun x => D x+1) (fun x => record (Q x)))
    (hd : Short Γ.toFrame D) (hm : ∀ x, (Q x).Monic) (hp : ∀ x, 0<(Q x).natDegree)
    (hu : ∀ x, (Q x).natDegree ≤ D x) : Ext Γ Q := by
  refine ⟨hm,hp,hd.mono hu,?_,?_⟩
  · exact (h.get (.const 0) (fun _ => Nat.succ_pos _)).congr fun _ =>
      by simp only [record,↓reduceIte]
  intro B Δ f p i ci hi
  have hu' y := Nat.succ_lt_succ ((hi y).trans_le (hu _))
  exact (h p (ci.add (.const 1)) hu').congr fun y =>
    by simp only [record,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,hi y]

theorem Ext.loop [NeZero b] {F : A → ℕ → (ZMod b)[X]} {n : A → ℕ}
    (cn : Calc Γ n) (hn : Short Γ.toFrame n) (cd : Calc Γ D) (hd : Short Γ.toFrame D)
    (ok : ∀ x i, i≤n x → (F x i).Monic ∧ 0<(F x i).natDegree ∧ (F x i).natDegree ≤ D x)
    (base : Ext Γ (fun x => F x 0))
    (next : ∀ {B : Type} {Δ : Scope B} {f : B → A}, Link Γ Δ f →
      ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y<n (f y)) →
        Ext Δ (fun y => F (f y) (i y)) → Ext Δ (fun y => F (f y) (i y+1))) :
    Ext Γ (fun x => F x (n x)) := by
  have h x := ok x _ le_rfl
  apply Ext.unpack _ hd (fun x => (h x).1) (fun x => (h x).2.1) (fun x => (h x).2.2)
  apply cn.vector (F:=fun x i => record (F x i)) hn (cd.add (.const 1)) (hd.add (.const 1))
    (cd.wide.add (.const b)) (fun x i hi j _ => (record_le _ j).trans
      (Nat.add_le_add_right (ok x i hi).2.2 _)) (base.pack D)
  intro B Δ f p i ci hi t
  have a y := ok (f y) _ (hi y).le
  have u := Ext.unpack t (p.short hd) (fun y => (a y).1) (fun y => (a y).2.1)
    (fun y => (a y).2.2)
  exact (next p ci hi u).pack (fun y => D (f y))

end BSV2.RAM.Gen
