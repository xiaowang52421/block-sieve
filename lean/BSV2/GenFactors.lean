import BSV2.GenList
import BSV2.SeedOrders

/-! An exponent represented by a short sequence of small factors.
The product itself is never computed by the powering program. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Seed
variable {A : Type} {Γ : Scope A} {b : ℕ} {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {v : ∀ x, AdjoinRoot (Q x)} {D W q : A → ℕ} {s : A → List ℕ}

theorem Elt.powProduct [Fact (1<b)] (h : Elt E v) (l : Seq Γ s)
    (hw : Short Γ.toFrame W) (hs : ∀ x a, a ∈ s x → a ≤ W x) :
    Elt E (fun x => v x^(s x).prod) := by
  let F x i := v x^((s x).take i).prod
  have t : Elt E (fun x => F x (s x).length) := by
    apply Elt.loop (F:=F) E l.length l.small
    · exact h.congr fun _ => by simp [F]
    intro B Δ f p i ci hi k
    have c := (l.scope p).get ci hi
    have ht : Short Δ.toFrame (fun y => item (s (f y)) (i y)) :=
      (p.short hw).mono fun y => hs _ _ (item_mem (hi y))
    exact (k.pow c ht).congr fun y => by simp only [F,List.take_succ_eq_append_getElem (hi y),
      List.prod_append,List.prod_singleton,item_at (hi y),pow_mul]
  exact t.congr fun _ => by simp only [F,List.take_length]

theorem Ext.next [Fact b.Prime] (E : Ext Γ Q) (cd : Calc Γ D) (hd : Short Γ.toFrame D)
    (l : Seq Γ s) (hw : Short Γ.toFrame W) (hs : ∀ x a, a ∈ s x → a ≤ W x)
    (cq : Calc Γ q) (hp : ∀ x, 0<q x) (hq : Short Γ.toFrame q) :
    Ext Γ (fun x => Seed.next (Q x) (D x) (s x).prod (q x)) := by
  have T := E.expand hp cq hq
  exact (((Elt.gen T).powProduct l hw hs).sub (.one T)).polynomial cd hd

theorem next_bound [Fact b.Prime] (G : (ZMod b)[X]) (D J q : ℕ) :
    (Seed.next G D J q).natDegree ≤ D+1 := by
  unfold Seed.next Seed.polynomial
  dsimp only
  rw [(monicOf_ok ..).2]
  exact Nat.add_le_add_right (locate_bound ..) _

end BSV2.RAM.Gen
