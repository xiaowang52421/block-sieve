import BSV2.GenTickRows
import BSV2.CRTPhase

/-! Index a subproduct by the residues of one ordinal. Restriction to
any smaller family needs only a single remainder. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {v w : ℕ} (M : Moduli X v)

omit [DecidableEq X] [DecidableEq Y] in
def restrict (r : Y ↪ X) (h : ∏ j, M.q (r j) = w) : Moduli Y w :=
  ⟨fun i => M.q (r i),fun i => M.prime (r i),fun i => M.large (r i),
    M.different.comp r.injective,h⟩

include M in
omit [DecidableEq X] in
theorem pos : 0<v := by
  rw [← M.total]
  exact prod_pos fun j _ => (M.prime j).pos

theorem encode_sub (r : Y ↪ X) (h : ∏ j, M.q (r j) = w) (z : M.Index) :
    ((restrict M r h).crt.symm (fun j => z (r j))).val = (M.crt.symm z).val%w := by
  let U := restrict M r h
  let x := M.crt.symm z
  suffices U.crt.symm (fun j => z (r j))=⟨x.val%w,Nat.mod_lt _ (pos U)⟩ from
    congrArg Fin.val this
  apply U.crt.injective
  refine (U.crt.apply_symm_apply _).trans ?_
  funext j
  apply Fin.ext
  change (z (r j)).val = (x.val%w)%U.q j
  rw [Nat.mod_mod_of_dvd _ (U.divides j)]
  exact (congrArg Fin.val (congrFun (M.crt.apply_symm_apply z) (r j))).symm

theorem erase_total (i : X) :
    ∏ j : {j : X // j≠i}, M.q j.val = v/M.q i := by
  have e := Fintype.card_congr (peelAxis (fun j => Fin (M.q j)) i)
  simp only [Address,Sync.Except,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,M.total] at e
  exact ((Nat.mul_div_cancel _ (M.prime i).pos).symm.trans (congrArg (· / M.q i) e.symm))

def tail (i : X) : Moduli {j : X // j≠i} (v/M.q i) :=
  restrict M (Function.Embedding.subtype _) (erase_total M i)

theorem tail_large (i : X) (h : 3≤Fintype.card X) : 16≤v/M.q i := by
  have e := enough_fibres (I:=fun j => Fin (M.q j)) (fun j => by
    rw [Fintype.card_fin]; exact le_trans (by decide) (M.large j)) h i
  simpa only [Sync.Except,Fintype.card_pi,Fintype.card_fin,erase_total] using e

end Bundle

end BSV2.RAM.Gen
