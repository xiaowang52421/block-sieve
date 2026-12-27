import BSV2.BundleChain

/-! Entry point of the depth-first traversal. The dimension bound
ell+1 is fixed from n. Only the realized tree contributes to the
multiplicative factor in the time estimate. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n b v D p B t : ℕ} {m s : Mem} {u : Node} {rev : Bool}
  {c : Cmd} {I : ℕ → Forest → Mem → Prop}

def traverse (rev : Bool) (c : Cmd) : Cmd :=
  .seq plant (burst 0 (reg 6) (visit rev c))

def travelTime (n t k : ℕ) := 8+burstTime 1 (ell n+1) k (visitTime n t)

theorem traverse_ok (h : Fit n b v D p B) (g : Visitor n v D p B t s rev c I)
    (hu : Node.Sound n v u) (hi : I 1 (fun _ => u) m) (he : s 0 = ell n+1)
    (hx : s 1 = pack n u) :
    ∃ w, Cmd.Runs m (args s n D p) B (travelTime n t (Node.weight n v u)) w (traverse rev c) ∧
      ∃ f, I 0 f w := by
  obtain ⟨A,hk,hs⟩ := plant_ok s h m hu hx
  have hh : tasks n v 1 (fun _ => u) = Node.weight n v u := by simp [tasks,pending]
  have hm := visits_bound n u.tail hu.depth
  obtain ⟨hc,hn,hb⟩ := h.cap_bound
  have hr : Node.weight n v u ≤ 2*H n :=
    (Nat.le_succ _).trans (hm.trans (Nat.mul_le_mul_left _ (hu.fits.trans hc)))
  have hc' : Node.weight n v u ≤ 2*n := hr.trans (Nat.mul_le_mul_left _ hn)
  have he' : Node.weight n v u < 2^(ell n+1) := by
    rw [pow_succ']
    exact hr.trans_lt (Nat.mul_lt_mul_of_pos_left (Boundary.log_height rfl) (by decide))
  have hf : Current n v p I (Node.weight n v u) (init p n u m) :=
    ⟨1,fun _ => u,hs,fun _ _ => hu,g.free hi hk,hh⟩
  obtain ⟨w,W,hw,ho⟩ := complete_chain h g hc' hf
  have hp := h.right
  have hq := h.size
  have E := slot_ok (init p n u m) 6 (s:=args s n D p) he hb
  exact ⟨w,Cmd.seq_ok A (W.run rfl (by omega) hw (by omega) E he'),ho⟩

end BSV2.RAM.Packets
