import BSV2.GenGroupTensor
import BSV2.GenGroupCount
import BSV2.AppendixGridEncoding

/-! Canonical numbering of the letters of each group. Restriction
of a global ordinal to one letter is just reduction by its radix. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle
open Tensor
variable {t G v : ℕ} (P : Axis.Partition t G) (M : Moduli (Fin t) v)

def sub (j : Fin G) : Moduli (P.In j) (Fintype.card (P.Block M j)) :=
  restrict M (Function.Embedding.subtype _) (by
    simp only [Axis.Partition.Block,Fintype.card_pi,Fintype.card_fin]
    rfl)

noncomputable def code : Radix.Letters (P.Block M) :=
  fun j => (sub P M j).crt.symm

theorem reduce (a : Fin v) (j : Fin G) :
    (code P M j (P.label M a j)).val = a.val%Fintype.card (P.Block M j) := by
  let r : P.In j ↪ Fin t := Function.Embedding.subtype _
  have e := encode_sub M r (sub P M j).total (M.crt a)
  rw [Equiv.symm_apply_apply] at e
  exact e

theorem short {l : ℕ} (h : ∀ i, M.q i≤l) (j : Fin G) :
    Fintype.card (P.Block M j)≤l^6 := by
  have hl : 0<l := by
    have e : 3≤Fintype.card (P.In j) := (P.size j).1
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card (P.In j) by omega)
    exact (M.prime i.val).pos.trans_le (h _)
  rw [← (sub P M j).total]
  exact (Finset.prod_le_prod (g:=fun _ => l) (fun i _ => h i.val)).trans
    (by rw [prod_const,card_univ]; exact Nat.pow_le_pow_right hl (P.size j).2)

end Bundle

end BSV2.RAM.Gen
