import BSV2.ListedGridSequence

/-! Relocate the persistent words of a listed sequence to a new base. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix Appendix.Gen Appendix.Gen.Emit Appendix.Gen.Emit.Bank SparseCount
open BSV2.Appendix.Gen.Emit.Grid
noncomputable section

theorem stored_shift {K I O : Type} {q p u : ℕ} {r : K ≃ Fin q} {c : I ≃ Fin p}
    {e : O ≃ Fin u} {P : DAG K I O} {w : Mem} {a s n : ℕ}
    (h : Stored r c e P w (a+s) n) : Stored r c e P (Flat.atBase a w) s n :=
  ⟨h.fit,fun i hi => by
    simpa only [Flat.atBase,Nat.add_assoc] using h.cells i hi⟩

theorem pages_shift {b α} [NeZero b] (W : UniformShear b α) {a c K : ℕ} {w : Mem}
    (h : W.Pages (a+c) K w) : W.Pages c K (Flat.atBase a w) := by
  intro k hk
  have hp : Stored (digitEquiv b).symm (RAM.Tape.cubeCode k) (RAM.Tape.cubeCode k)
      (W.table k) w (address (a+c) W.factor K k) (BSV2.Appendix.Gen.Emit.span W.factor k) := h k hk
  apply stored_shift (a:=a)
  simpa only [address,Nat.add_assoc] using hp

theorem ledger_shift {G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] {D : BSV2.Appendix.Gen.Emit.Grid.Layout I} {w : Mem} {a c : ℕ}
    (h : Ledger D w (a+c)) : Ledger D (Flat.atBase a w) c := by
  refine ⟨h.full,?_,?_,?_,?_,?_⟩
  · simpa only [Flat.atBase,Nat.add_assoc] using h.volume
  · simpa only [Flat.atBase,Nat.add_assoc] using h.blocks
  · intro x
    simpa only [Flat.atBase,routeAt,Nat.add_assoc] using h.route x
  · intro z
    simpa only [Flat.atBase,widthAt,Nat.add_assoc] using h.width z
  · intro z
    simpa only [Flat.atBase,offsetAt,Nat.add_assoc] using h.offset z

end
end BSV2.RAM.Gen.ListedGrid
