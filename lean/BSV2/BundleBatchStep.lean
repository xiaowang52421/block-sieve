import BSV2.BundleOut

/-! One iteration of each batch, with all root preparation charged. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
open BSV2.Bundle renaming limit → packetLimit
open Prefix (Account total capacity)
variable {n b v D p B a o r k : ℕ} {m : Mem} {F G : ℕ → ZMod b}

def fetchRoot : Cmd := .call (rootArgs (nodeE false) (op .add (reg 14) (reg 0))) readTree
def returnRoot : Cmd := .call (rootArgs (nodeE true) resultE) sendTree
def iteration (n v k : ℕ) := 96+3*pickTime n+rootTime n (visits n v (cutRank n v) (root n v k))

theorem fetch_ok [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (ht : Prefix.Table m n a F) (hf : SmallInput n F) (hd : D+1+4*n+4 ≤ o)
    (ha : a+capacity n ≤ o) (ho : o+rows n v ≤ p) (hk : k<rootCount n v) (s : Mem) :
    ∃ w, Cmd.Runs m (sheetAt s n v D p a o 0 k) B (iteration n v k) w fetchRoot ∧
      Twin (o+k) 1 p (room n) m w ∧ w (o+k) = row n v (front n v) F k := by
  let z := sheetAt s n v D p a o 0 k
  have hr := h.right
  have hl := h.reg.rows_bound.2.1
  have hh := forward_sound h.large h.reg.toOrdinary hk
  have hy : Node.forward n v F (forwardNode n v k) ≤ B := by
    rw [forward_value h.reg.toOrdinary hk]
    exact (row_bound h.large h.reg.toOrdinary F k).le.trans
      (h.params.2.2.2.trans ((Nat.le_add_right ..).trans h.n_le))
  obtain ⟨w,W,hw,he⟩ := read_tree (o:=o+k) z h hp ht hf (by omega) (by omega) (by omega) hh hy
  have Y := node_ok false h hp hk s a o 0
  have X := add_ok (slot_ok m 14 (s:=z) (x:=o) rfl (by omega : o≤B))
    (slot_ok m 0 (s:=z) (x:=k) rfl (by omega)) (by omega)
  have H := args_ok h (by omega : a≤B) (Nat.zero_le B) Y X
  refine ⟨w,(Cmd.call_ok H W).mono ?_,hw,he.trans (forward_value h.reg.toOrdinary hk F)⟩
  unfold iteration Node.weight forwardNode
  dsimp only
  omega

theorem return_ok [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hd : D+1+4*n+4 ≤ a) (ha : a+capacity n ≤ p) (ht : Account b n a m)
    (hf : Prefix.reducer n b r m) (hr : r+packetLimit n ≤ a)
    (hs : haveRows n v o F G m) (ho : o+2*rows n v ≤ p) (hk : k<rootCount n v) (s : Mem) :
    ∃ w, Cmd.Runs m (sheetAt s n v D p a o r k) B (iteration n v k) w returnRoot ∧
      Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
      ∀ t ≤ n.sqrt, total b n a w t = total b n a m t + credit n v F G k t := by
  let z := sheetAt s n v D p a o r k
  have hb := h.right
  have hc := front_cut n h.reg.pos
  have hh := back_sound h.large h.reg.toOrdinary hk
  have hx := hc.clean h.large h.reg.toOrdinary (front_fit h.large v) F G (root n v k)
  obtain ⟨w,W,hw,he,ht'⟩ := send_tree z h hp hd ha ht hf hr hx hh
  have Y := node_ok true h hp hk s a o r
  have X := result_ok h hp hk hs (by omega) hf (by omega) s a
  have H := args_ok h (by omega : a≤B) (by omega : r≤B) Y X
  refine ⟨w,(Cmd.call_ok H W).mono ?_,hw,he,ht'⟩
  unfold iteration Node.weight backNode
  dsimp only
  omega

end BSV2.RAM.Packets
