import BSV2.BundleParents
import BSV2.BoundaryCollection
import BSV2.RAMPrepared

/-! A common two-level traversal of all occupied prefix rows, in either
order. The factor table supplies the actual length of every inner loop. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle Finset
variable {n b N d j i B a t : ℕ} {s m : Mem}

def order (rev : Bool) (K r : ℕ) := if rev then K-r else r+1
def walkValue (rev : Bool) := if rev then op .sub (reg 1) (reg 0) else op .add (reg 0) (lit 1)
def walkIndex (rev : Bool) := if rev then op .sub (reg 1) (reg 0) else reg 0

def group (rev : Bool) (c : Cmd) : Cmd :=
  .save (walkValue rev) (.save (Factors.pageE 3 4 0) (.save (load (reg 0))
    (.repeatN (op .add (reg 0) (lit 1)) (.save (walkIndex rev) c))))
def scan (rev : Bool) (c : Cmd) : Cmd := .repeatN (reg 0) (group rev c)

def rowRegs (s : Mem) (d n z v r i : ℕ) :=
  frame s [i,r,degree v,Factors.address d n v,v,z]

theorem order_bounds (rev : Bool) (hi : i<N) : 0 < order rev N i ∧ order rev N i ≤ N := by
  unfold order; split <;> omega

theorem order_sum (rev : Bool) (f : ℕ → ℕ) (N : ℕ) :
    (∑ i ∈ range N, f (order rev N i)) = ∑ v ∈ initial N, f v := by
  refine sum_bij' (fun i _ => order rev N i) (fun v _ => if rev then N-v else v-1)
    (fun _ hi => mem_initial.mpr (order_bounds rev (mem_range.mp hi))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    obtain ⟨_,_⟩ := mem_initial.mp hv
    rw [mem_range]
    split <;> omega
  · intro i hi
    rw [mem_range] at hi
    unfold order; split <;> omega
  · intro v hv
    obtain ⟨_,_⟩ := mem_initial.mp hv
    unfold order; split <;> omega

theorem walkValue_ok (m : Mem) (rev : Bool) (hn : s 0=N) (hb : N ≤ B) (hi : i<N) :
    Runs m (push s i) B 4 (order rev N i) (walkValue rev) := by
  have A := slot_ok m 0 (s:=push s i) (x:=i) rfl (hi.le.trans hb)
  have D := slot_ok m 1 (s:=push s i) hn hb
  cases rev
  · exact (add_ok A (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)).mono (by omega)
  · exact sub_ok D A

theorem walkIndex_ok (m : Mem) (rev : Bool) (hn : s 0=N) (hb : N ≤ B) (hi : i ≤ N) :
    Runs m (push s i) B 4 (order rev (N+1) i-1) (walkIndex rev) := by
  have A := slot_ok m 0 (s:=push s i) (x:=i) rfl (hi.trans hb)
  have D := slot_ok m 1 (s:=push s i) hn hb
  cases rev
  · exact A.mono (by omega)
  · rw [show order true (N+1) i-1=N-i by simp [order]; omega]
    exact sub_ok D A

theorem rows_count (l : Large n b) :
    (∑ v ∈ initial n.sqrt, (degree v+1)) ≤ 48*n.sqrt*ell n := by
  have hsub : initial n.sqrt ⊆ Boundary.V n n.sqrt n.sqrt := subset_union_right
  have hcost := Boundary.scans_le (n:=n) (ell:=ell n) (H:=H n) rfl rfl rfl
    (by have := l.size; omega) le_rfl
  apply le_trans _ ((sum_le_sum_of_subset hsub).trans hcost)
  refine sum_le_sum fun v _ => ?_
  rw [Boundary.scanWidth,sum_add_distrib,← card_eq_sum_ones,degree]
  omega

end BSV2.RAM.Prefix
