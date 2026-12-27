import BSV2.BundleSend

/-! Send an already computed clean word, with the same root traversal used
for a product word. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
open Prefix (Account total capacity)
variable {n b v D p B a o r k : ℕ} {m : Mem} {x : ℕ → ℕ}

def directWord : Expr := load (op .add (reg 14) (reg 0))

def returnDirect : Cmd := .call (rootArgs (nodeE true) directWord) sendTree

theorem direct_word_ok (h : Fit n b v D p B) (hk : k<rootCount n v)
    (hs : ArrayAt m o (rootCount n v) x)
    (hx : ∀ k<rootCount n v, Radix.Clean (base n) b (packetSlots n) (x k))
    (ho : o+rootCount n v ≤ p) (s : Mem) :
    Runs m (sheetAt s n v D p a o r k) B 4 (x k) directWord := by
  let z := sheetAt s n v D p a o r k
  have hp := h.right
  have ho' : o+k ≤ B := by omega
  have hO := slot_ok m 14 (s:=z) (x:=o) rfl (by omega : o≤B)
  have hK := slot_ok m 0 (s:=z) (x:=k) rfl (by omega : k≤B)
  have hxB : x k ≤ B := ((hx k hk).1.le.trans h.large.table_size).trans
    ((Nat.sqrt_le_self n).trans (by have := h.n_le; omega))
  unfold directWord
  rw [← hs k hk]
  exact load_ok (add_ok hO hK ho') (by rw [hs k hk]; exact hxB)

theorem return_direct_ok [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hd : D+1+4*n+4 ≤ a) (ha : a+capacity n ≤ p) (ht : Account b n a m)
    (hf : Prefix.reducer n b r m) (hr : r+packetLimit n ≤ a)
    (hs : ArrayAt m o (rootCount n v) x)
    (hx : ∀ k<rootCount n v, Radix.Clean (base n) b (packetSlots n) (x k))
    (ho : o+rootCount n v ≤ p) (hk : k<rootCount n v) (s : Mem) :
    ∃ w, Cmd.Runs m (sheetAt s n v D p a o r k) B (iteration n v k) w returnDirect ∧
      Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
      ∀ t ≤ n.sqrt, total b n a w t = total b n a m t + Node.back b n v (x k) (backNode n v k) t := by
  let z := sheetAt s n v D p a o r k
  have hh := back_sound h.large h.reg.toOrdinary hk
  obtain ⟨w,W,hw,he,ht'⟩ := send_tree z h hp hd ha ht hf hr (hx k hk) hh
  have Y := node_ok true h hp hk s a o r
  have X := direct_word_ok (a:=a) (r:=r) h hk hs hx ho s
  have H := args_ok h (by have := h.right; omega : a≤B)
    (by have := h.right; omega : r≤B) Y X
  refine ⟨w,(Cmd.call_ok H W).mono ?_,hw,he,ht'⟩
  unfold iteration Node.weight backNode
  dsimp only
  omega

end BSV2.RAM.Packets
