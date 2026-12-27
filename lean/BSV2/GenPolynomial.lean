import BSV2.GenScreen

/-! Monic output, expansion of the old polynomial, and the marked
polynomial computed by the coefficient sieve. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Seed
variable {A : Type} {Γ : Scope A} {b : ℕ} {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {v : ∀ x, AdjoinRoot (Q x)} {d q : A → ℕ}
  {a : A → ℕ → ZMod b}

theorem Ext.ofDegree (monic : ∀ x, (Q x).Monic) (he : ∀ x, (Q x).natDegree=d x)
    (hp : ∀ x, 0<d x) (cd : Calc Γ d) (hd : Short Γ.toFrame d)
    (c : Digits Γ d (fun x => (Q x).coeff)) : Ext Γ Q := by
  obtain rfl : (fun x => (Q x).natDegree)=d := funext he
  exact ⟨monic,hp,hd,cd,c⟩

theorem Ext.monicOf [Fact (1<b)] (hp : ∀ x, 0<d x) (cd : Calc Γ d)
    (hd : Short Γ.toFrame d) (ca : Digits Γ d a) :
    Ext Γ (fun x => Seed.monicOf (d x) (a x)) := by
  apply ofDegree (fun _ => (monicOf_ok ..).1) (fun _ => (monicOf_ok ..).2) hp cd hd
  intro B Δ f p i ci hi
  exact ((ca.scope p).get ci hi).val.congr fun y =>
    congrArg ZMod.val (by simp only [monicOf_coeff,hi y,↓reduceIte])

theorem Ext.expand (E : Ext Γ Q) (hp : ∀ x, 0<q x)
    (cq : Calc Γ q) (hq : Short Γ.toFrame q) :
    Ext Γ (fun x => Polynomial.expand (ZMod b) (q x) (Q x)) := by
  apply ofDegree (fun x => (E.monic x).expand (hp x)) (fun _ => natDegree_expand ..)
    (fun x => Nat.mul_pos (E.pos x) (hp x)) (E.degree.mul cq) (E.small.mul hq)
  intro B Δ f p i ci hi
  have cq' := cq.scope p
  have hp' y := hp (f y)
  have a := (E.coeff.scope p).get (ci.quot cq' hp')
    fun y => (Nat.div_lt_iff_lt_mul (hp' y)).mpr (hi y)
  have t : Detect Δ (fun y => q (f y) ∣ i y) :=
    ((ci.rem cq' hp').test (.const 0)).congr fun _ => Nat.dvd_iff_mod_eq_zero.symm
  exact (Residue.ite t a (.const 0)).val.congr fun y =>
    congrArg ZMod.val (coeff_expand (hp' y) _ _).symm

theorem Elt.polynomial [Fact b.Prime] (h : Elt E v) (cd : Calc Γ d)
    (hd : Short Γ.toFrame d) : Ext Γ (fun x => Seed.polynomial (v x) (d x)) := by
  have c := h.size cd hd
  have s : Short Γ.toFrame (fun x => Seed.size (v x) (d x)) :=
    (hd.add (.const 1)).mono fun _ => Nat.add_le_add_right (locate_bound ..) _
  exact Ext.monicOf (fun _ => Nat.succ_pos _) c s (h.digits c s)

end BSV2.RAM.Gen
