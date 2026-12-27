import BSV2.BundlePush

/-! Expansion, removal and the two tests performed on an active stack. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n b v D p B q t : ℕ} {m s w : Mem} {f : Forest} {u : Node}

theorem split_ok (rev : Bool) (s : Mem) (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (ht : Stack n p (q+1) f m) (hv : Valid n v (q+1) f) (hc : Node.Cross n v (f q))
    (hq : tasks n v (q+1) f ≤ 2*n) :
    ∃ w, Cmd.Runs m (inside s n D p q (f q)) B (79+expandTime n) w (splitCmd rev) ∧
      Keeps p (room n) m w ∧
      Stack n p (q+Node.arity v (f q)) (spawn rev n v q f) w := by
  let r := inside s n D p q (f q)
  let k := Node.arity v (f q)
  have hh : q+1 ≤ 2*n := (size_tasks ..).trans hq
  have hu := size_tasks n v (q+k) (spawn rev n v q f)
  rw [tasks_spawn rev hc] at hq
  have hk : q+k ≤ 2*n := hu.trans ((Nat.le_succ _).trans hq)
  have hr := h.right
  unfold room at hr
  have args' := split_args s h hp hv.top (Node.cross_pos hc) hh
  have ha : p+1+q+k ≤ B := by omega
  obtain ⟨w,hc',ho,hw⟩ := expand_ok h hv.top (Node.cross_pos hc) m (frame r [p,q]) rev ha
  let z := loading r n v p q (f q)
  have K := slot_ok w 9 (s:=z) (x:=p) rfl (by omega : p ≤ B)
  have Q := slot_ok w 10 (s:=z) (x:=q) rfl (by omega : q ≤ B)
  have N := slot_ok w 8 (s:=z) (x:=k) rfl (by omega : k ≤ B)
  have C := Cmd.store_ok K (add_ok Q N (by omega))
  have A := Cmd.call_ok args' (Cmd.seq_ok hc' C)
  have hm : Keeps p (room n) m w := ho.subset (by omega) (by unfold room; omega)
  exact ⟨_,A.mono (by omega),hm.trans (Keeps.write_at le_rfl (by unfold room; omega) _),
    stack_push ht ho hw⟩

def pop : Cmd := .store (reg 6) (reg 5)
def miss := op .lt (reg 8) (reg 1)
def crosses := op .lt (reg 8) (op .mul (Prefix.fieldE 0 (reg 0)) (reg 1))

theorem pop_ok (s : Mem) (h : Fit n b v D p B) (ht : Stack n p (q+1) f m) (hq : q<2*n) :
    Cmd.Runs m (inside s n D p q (f q)) B 3 (write m p q) pop ∧
    Keeps p (room n) m (write m p q) ∧ Stack n p q f (write m p q) := by
  have hr := h.right
  unfold room at hr
  refine ⟨Cmd.store_ok (slot_ok _ _ rfl (by omega : p≤B)) (slot_ok _ _ rfl (by omega : q≤B)),
    Keeps.write_at le_rfl (by unfold room; omega) _,ite_eq_left rfl,fun i hi => ?_⟩
  rw [write,ite_eq_right (by omega)]
  exact ht.2 i (by omega)

theorem test_ok (s : Mem) (q : ℕ) (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hu : Node.Sound n v u) :
    let r := inside s n D p q u
    Runs m r B 3 (if n.sqrt < u.tail then 1 else 0) miss ∧
    Runs m r B 14 (if n.sqrt < u.tail*part v u.level then 1 else 0) crosses := by
  let r := inside s n D p q u
  have hb := h.n_le
  have hs := Nat.sqrt_le_self n
  obtain ⟨hi,hc,_⟩ := hu.bounds h.large h.reg.le
  have I := slot_ok m 0 (s:=r) (x:=u.level) rfl (by omega : u.level≤B)
  have C := slot_ok m 1 (s:=r) (x:=u.tail) rfl (by omega : u.tail≤B)
  have S := slot_ok m 8 (s:=r) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have ht := (hu.bound.2.2.trans h.reg.le).trans (by omega : n≤B)
  rw [Nat.mul_comm] at ht
  have M := mul_ok ((h.asPage hp).product rfl I hu.depth) C ht
  rw [Nat.mul_comm] at M
  exact ⟨lt_ok S C (by omega), lt_ok S M (by omega)⟩

end BSV2.RAM.Packets
