import BSV2.AppendixGridRoundBudget
import BSV2.Synchronize

/-! A matching is given by one word per row: 0 for none, 1+column
otherwise. Alphabet compilation will not use the noncomputable choice
of representatives in Sync.Match.paired. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N : ℕ} {m s w : Mem}
variable {A : Type} [Fintype A] [DecidableEq A] {C : A ≃ Fin N} {M : Sync.Match A} {x y : A}

def encoded (C : A ≃ Fin N) (M : Sync.Match A) (x : A) :=
  match M.get x with
  | none => 0
  | some y => (C y).val+1

def primary (M : Sync.Match A) (x : A) := ∀ y, M.get y ≠ some x

omit [Fintype A] [DecidableEq A] in
theorem encoded_le (C : A ≃ Fin N) (M : Sync.Match A) (x : A) :
    encoded C M x ≤ N := by
  unfold encoded
  split
  · omega
  · exact Fin.isLt _

theorem head_label (C : A ≃ Fin N) (M : Sync.Match A)
    (i : Fin (Fintype.card ↥M.heads)) (z : M.Bit i) (f : Fin 3) :
    token C M.paired (M.value ⟨i,z⟩) f = ![(C (M.head i)).val,M.dim i,z.val] f := by
  unfold token Tensor.lower Tensor.zeroAt
  rw [M.on_value]
  rfl

theorem primary_label (C : A ≃ Fin N) (hx : primary M x) (f : Fin 3) :
    token C M.paired x f = ![(C x).val,if encoded C M x = 0 then 0 else 1,0] f := by
  obtain ⟨⟨i,z⟩,rfl⟩ := M.value_onto x
  have hz : z.val = 0 := by
    by_contra he
    exact hx _ (M.second he)
  rw [head_label]
  have hv : M.value ⟨i,z⟩ = M.head i := ite_eq_left hz
  rw [hv,hz]
  unfold Sync.Match.dim encoded
  cases he : M.get (M.head i) <;> simp

theorem secondary_label (C : A ≃ Fin N) (hx : M.get x=some y) (f : Fin 3) :
    token C M.paired y f = ![(C x).val,1,1] f := by
  obtain ⟨⟨i,z⟩,rfl⟩ := M.value_onto y
  have hz : z.val ≠ 0 := by
    intro he
    rw [show M.value ⟨i,z⟩ = M.head i from ite_eq_left he] at hx
    exact M.no_head i x hx
  have hs := M.second hz
  have hv := M.once _ _ _ hx hs
  have hd : M.dim i = 1 := by simp [Sync.Match.dim,hs]
  have he : z.val=1 := by have := M.bit_bound z;omega
  rw [head_label,he,hd,hv]

end BSV2.Appendix.Gen.Emit.Grid.Clock
