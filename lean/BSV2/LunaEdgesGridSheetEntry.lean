import BSV2.LunaEdgesGridSheetScale
import BSV2.LunaReachGridPositions
import BSV2.RAMWorkMatrix

/-! The sheet stores one plus each live coefficient, and zero off the selected rows. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
open SparseCount (active)
open Gen.Slots
open BSV2.RAM.RowMem
noncomputable section

variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

def spanSize (z : WideJob p d b) (v : Request) (β : ℕ) :=
  blockCount z v β * (samples z v * aux z v)

abbrev Place (z : WideJob p d b) (v : Request) (β : ℕ) :=
  OutputAt z v β × InputAt z v

def placeKey (z : WideJob p d b) (v : Request) (β : ℕ) :
    Place z v β ≃ Fin (spanSize z v β) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem key_number (t : OutputAt z v β) (c : InputAt z v) :
    (placeKey z v β (t,c)).val =
      c.2.val + aux z v*c.1.val + samples z v*aux z v*t.val := rfl

theorem AtScale.span_pos (e : AtScale z v β i) : 0 < spanSize z v β :=
  Nat.mul_pos (SparseCount.need_pos ..)
    (Nat.mul_pos ((SparseCount.need_pos ..).trans_le e.count) (Curve.rank_pos ..))

def AtScale.ticket (e : AtScale z v β i) (x : AddressAt z) (w : Place z v β) : ℕ :=
  if hx : x ∈ rowsAt z v β i then (e.matrixAt x hx w.1 w.2).val+1 else 0

theorem AtScale.active (e : AtScale z v β i) (x : AddressAt z) (w : Place z v β) :
    0 < e.ticket x w ↔ x ∈ rowsAt z v β i := by
  unfold ticket
  split <;> simp_all only [Nat.zero_lt_succ,lt_self_iff_false]

theorem AtScale.payload (e : AtScale z v β i) (x : AddressAt z) (hx : x ∈ rowsAt z v β i)
    (t : OutputAt z v β) (c : InputAt z v) :
    e.ticket x (t,c)-1 = (e.matrixAt x hx t c).val := by
  rw [ticket,dite_eq_left hx,Nat.add_sub_cancel]

def enabled (z : WideJob p d b) (v : Request) (β i : ℕ) :=
  (rowsAt z v β i).map (code z).toEmbedding

omit [Fact p.Prime] in
theorem enabled_iff (j : Fin (points z)) :
    j ∈ enabled z v β i ↔ (code z).symm j ∈ rowsAt z v β i := by
  obtain ⟨x,rfl⟩ := (code z).surjective j
  rw [(code z).symm_apply_apply]
  exact Finset.mem_map' (code z).toEmbedding

omit [Fact p.Prime] in
theorem unchart (z : WideJob p d b) (j : Fin (points z)) :
    access z ((chart z).symm j) = (code z).symm j :=
  rfl

namespace AtScale

def coefficientsAt (e : AtScale z v β i) (j : Fin (points z)) (t : OutputAt z v β)
    (w : Fin (samples z v * aux z v)) : ZMod (p^(d+1)) :=
  ↑(e.ticket ((code z).symm j) (t,w.divNat,w.modNat)-1)

theorem weight_eq (e : AtScale z v β i) (x : AddressAt z) (hx : x ∈ rowsAt z v β i)
    (t : OutputAt z v β) (j : Fin (samples z v)) (c : Fin (aux z v)) :
    e.coefficientsAt (code z x) t (digit j c) = e.matrixAt x hx t (j,c) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  rw [coefficientsAt,(code z).symm_apply_apply,(digit_split ..).1,(digit_split ..).2,
    e.payload x hx,ZMod.natCast_zmod_val]

end AtScale
end
end BSV2.RAM.GridRun.Job.WideJob


