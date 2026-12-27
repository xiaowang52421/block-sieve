import BSV2.GenFiltered
import BSV2.GenLanes
import BSV2.Partition

/-! Compute the dyadic group count and the ordinal enumeration of
one residue class of prime positions. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle

theorem count_pos (m : ℕ) : 0<Axis.count m := Nat.pow_pos (by decide)

theorem count (c : Calc Γ n) (s : Short Γ.toFrame n) (ht : ∀ x, 3≤n x) :
    Calc Γ (fun x => Axis.count (n x)) ∧ Short Γ.toFrame (fun x => Axis.count (n x)) := by
  have v := (c.quot (.const 3) (fun _ => by decide)).log2
    (s.mono fun _ => Nat.div_le_self ..)
  have q : Short Γ.toFrame (fun x => Axis.count (n x)) :=
    s.mono fun x => by have := (count_bounds (ht x)).1; omega
  exact ⟨((Calc.const 1).shl v ((q.larger Γ.le).congr
    (fun _ => (one_mul _).symm))).congr (fun _ => one_mul _),q⟩

theorem positions (c : Calc Γ n) (s : Short Γ.toFrame n) (ht : ∀ x, 3≤n x)
    (j : ∀ x, Fin (Axis.count (n x))) (cj : Calc Γ (fun x => (j x).val)) :
    ∃ D : Book Γ (fun x => (groupBy (ht x)).In (j x)),
      D.Sends (Book.fin c s) (fun _ => Subtype.val) := by
  obtain ⟨cg,_⟩ := count c s ht
  apply (Book.fin c s).filtered (fun x i => (groupBy (ht x)).group i=j x)
  intro B Δ f t i hi
  exact ((hi.calc.rem (cg.scope t) (fun _ => count_pos _)).test (cj.scope t)).congr
    (fun _ => ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩)

end Bundle

end BSV2.RAM.Gen
