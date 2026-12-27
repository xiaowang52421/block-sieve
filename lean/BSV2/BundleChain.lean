import BSV2.BundleVisit

/-! A complete run of the bounded-loop scheduler. Neither the visit
count nor an advice string appears among the registers. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n b v D p B q t k : ℕ} {m s w : Mem} {f : Forest} {u : Node} {rev : Bool}
  {c : Cmd} {I : ℕ → Forest → Mem → Prop}

theorem complete_chain (h : Fit n b v D p B) (g : Visitor n v D p B t s rev c I)
    (hk : k ≤ 2*n) (hs : Current n v p I k m) :
    ∃ w, Chain p (args s n D p) B (visitTime n t) (visit rev c) k m w ∧
      w p = 0 ∧ ∃ f, I 0 f w := by
  induction k generalizing m with
  | zero =>
    obtain ⟨q,f,ht,_,hi,he⟩ := hs
    have hh := size_tasks n v q f
    obtain rfl : q=0 := by omega
    exact ⟨m,.nil _,ht.1,f,hi⟩
  | succ k ih =>
    obtain ⟨q,f,ht,hv,hi,he⟩ := hs
    cases q with
    | zero => simp [tasks,pending] at he
    | succ q =>
      obtain ⟨w,hw,hs⟩ := visit_ok h g ht hv hi (he.le.trans hk)
      rw [he,Nat.add_sub_cancel] at hs
      obtain ⟨y,hy,hz,hh⟩ := ih (by omega) hs
      have hp := (size_tasks ..).trans (he.le.trans hk)
      have hb := h.size
      exact ⟨y,.cons (ht.1.symm ▸ Nat.succ_pos _) (by rw [ht.1]; omega) hw hy,hz,hh⟩

def plant : Cmd :=
  .seq (.store (reg 0) (lit 1)) (.store (op .add (reg 0) (lit 1)) (reg 7))
def init (p n : ℕ) (u : Node) (m : Mem) := write (write m p 1) (p+1) (pack n u)

theorem plant_ok (s : Mem) (h : Fit n b v D p B) (m : Mem)
    (hu : Node.Sound n v u) (hx : s 1 = pack n u) :
    Cmd.Runs m (args s n D p) B 8 (init p n u m) plant ∧
    Keeps p (room n) m (init p n u m) ∧ Stack n p 1 (fun _ => u) (init p n u m) := by
  have hr := h.right
  have hl := h.left
  have hv := h.reg.pos.trans_le h.reg.le
  unfold room at hr
  let r := args s n D p
  have P := slot_ok m 0 (s:=r) (x:=p) rfl (by omega : p≤B)
  have K := slot_ok (write m p 1) 0 (s:=r) (x:=p) rfl (by omega : p≤B)
  have X := slot_ok (write m p 1) 7 (s:=r) hx (fits h.word h.large h.reg.le hu)
  refine ⟨Cmd.seq_ok (Cmd.store_ok P (lit_ok _ _ (by omega : 1≤B)))
    (Cmd.store_ok (add_ok K (lit_ok _ _ (by omega : 1≤B)) (by omega)) X),
    (Keeps.write_at le_rfl (by unfold room; omega) _).trans
      (Keeps.write_at (by omega) (by unfold room; omega) _),?_,?_⟩
  · simp [init,write]
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ite_eq_left rfl

theorem Fit.cap_bound (h : Fit n b v D p B) :
    BSV2.Bundle.cap n ≤ H n ∧ H n ≤ n ∧ ell n+1 ≤ B := by
  have hc := Boundary.cap_domain (H:=H n) (ell:=ell n) rfl (by have := h.large.size; omega)
  have he : ell n ≤ H n := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans hc
  have hn := (height_le (Nat.sqrt_pos.mp h.large.sqrt_pos)).trans (Nat.sqrt_le_self n)
  have := h.n_le
  exact ⟨Nat.div_le_self ..,hn,by omega⟩

end BSV2.RAM.Packets
