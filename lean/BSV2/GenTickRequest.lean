import BSV2.GenTickCopies
import BSV2.GenArgument

/-! Specialise a generator with a variable ordinal parameter, keeping
a single command for all legal requests. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

theorem Elt.argument (c : Calc Γ n) {v : ∀ x, AdjoinRoot (Q x)}
    (h : Elt (E.scope (Γ.more n)) v) : Elt E v := by
  apply Elt.make
  intro B Δ f t i ci hi
  apply (c.scope t).argument
  exact (h.scope (t.push n)).get (ci.scope (Δ.more _)) hi

theorem Entry.argument (c : Calc Γ n)
    (h : Entry (D.scope (Γ.more n)) (E.scope (Γ.more n)) P i) : Entry D E P i :=
  ⟨c.argument h.source,Elt.argument c h.scale,c.argument h.link⟩

abbrev Request (n : A → ℕ) := Σ x, Fin (n x)

namespace Request

def slot (u : Request n) := u.2.val
def env (Γ : Scope A) (n : A → ℕ) := (Γ.pull (Sigma.fst (β:=fun x => Fin (n x)))).push slot

def into (Γ : Scope A) (n : A → ℕ) : Link Γ (env Γ n) Sigma.fst :=
  (Γ.sub Sigma.fst).trans ((Γ.pull Sigma.fst).more slot)

theorem index (hn : Wide Γ.toFrame n) : Calc (env Γ n) slot :=
  Calc.head (Γ:=Γ.pull Sigma.fst) (((Γ.sub Sigma.fst).wide hn).mono fun y => y.2.isLt.le)

def call (t : Link Γ Δ f) {j : B → ℕ} (e : ∀ y, j y<n (f y)) :
    Link (env Γ n) (Δ.push j) (fun y => ⟨f y,⟨j y,e y⟩⟩) :=
  Link.push (Γ:=Γ.pull (Sigma.fst (β:=fun x => Fin (n x)))) (Δ:=Δ)
    (f:=fun y => (⟨f y,⟨j y,e y⟩⟩ : Request n))
    ⟨⟨t.time,t.size,⟨t.slots.slot,t.slots.get⟩⟩,t.lower,t.same⟩ slot

theorem invoke {p : ∀ u : Request n, ℕ → Tick (AdjoinRoot (Q u.1)) (I u.1)}
    (h : Issued (D.scope (into Γ n)) (E.scope (into Γ n)) (fun u => m u.1) p)
    (t : Link Γ Δ f) {j a : B → ℕ} (cj : Calc Δ j) (e : ∀ y, j y<n (f y))
    (ca : Calc Δ a) (ha : ∀ y, a y<m (f y)) {r : ∀ y, I (f y)} (hr : (D.scope t).Known r) :
    Entry (D.scope t) (E.scope t) (fun y => p ⟨f y,⟨j y,e y⟩⟩ (a y)) r :=
  Entry.argument cj (h (call t e) (ca.scope (Δ.more j)) ha (hr.scope (Δ.more j)))

end Request

end BSV2.RAM.Gen
