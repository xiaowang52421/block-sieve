import BSV2.AppendixGridLayout
import BSV2.Assigned

namespace BSV2.RAM.Gen.ListedGrid

open BSV2.Appendix.Gen.Emit BSV2.SparseCount BSV2.Coding
variable {G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]

/-- Encode the extension coordinate after the mixed-radix address. -/
def cellCode (C : Radix.Letters I) (e : ℕ) : Cell I e ≃ Fin (Grid.total I * e) :=
  ((Equiv.prodCongr (Radix.code C) (Equiv.refl (Fin e))).trans finProdFinEquiv)

/-- Enumerate cells in increasing code order. -/
def cells (C : Radix.Letters I) (e : ℕ) : List (Cell I e) :=
  (List.finRange (Grid.total I * e)).map (cellCode C e).symm

@[simp] theorem codes_cells (C : Radix.Letters I) (e : ℕ) :
    (cells C e).map (cellCode C e) = List.finRange (Grid.total I * e) := by
  simp only [cells, List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id']

theorem nodup_cells (C : Radix.Letters I) (e : ℕ) : (cells C e).Nodup :=
  (List.nodup_finRange _).map (cellCode C e).symm.injective

@[simp] theorem length_cells (C : Radix.Letters I) (e : ℕ) :
    (cells C e).length = Grid.total I * e := by
  simp only [cells, List.length_map, List.length_finRange]

variable [∀ i, DecidableEq (I i)]

@[simp] theorem toFinset_cells (C : Radix.Letters I) (e : ℕ) :
    (cells C e).toFinset = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨cellCode C e x, List.mem_finRange _,
    (cellCode C e).symm_apply_apply x⟩

end BSV2.RAM.Gen.ListedGrid


