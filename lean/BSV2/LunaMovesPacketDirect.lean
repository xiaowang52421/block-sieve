import BSV2.LunaMovesPacketDirectStep

/-! One reverse pass for an arbitrary array of clean words. The pass reads
only the rootCount entries, so padding needs no contract. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle Expr
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
open Prefix (Account total capacity)
variable {n b v D p B a o r : ℕ} {m : Mem} {x : ℕ → ℕ}

def sendDirect : Cmd := .repeatN (reg 11) returnDirect

theorem send_direct [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hd : D+1+4*n+4 ≤ a) (ha : a+capacity n ≤ o) (ht : Account b n a m)
    (hf : Prefix.reducer n b r m) (hr : r+packetLimit n ≤ a)
    (hs : ArrayAt m o (rootCount n v) x)
    (hx : ∀ k<rootCount n v, Radix.Clean (base n) b (packetSlots n) (x k))
    (ho : o+rootCount n v ≤ p) (s : Mem) :
    ∃ w, Cmd.Runs m (sheet s n v D p a o r) B (batchTime n v) w sendDirect ∧
      Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
      ∀ t ≤ n.sqrt, total b n a w t = total b n a m t +
        ∑ k ∈ range (rootCount n v), Node.back b n v (x k) (backNode n v k) t := by
  let z := sheet s n v D p a o r
  have he : a+capacity n ≤ p := by omega
  let I (k : ℕ) (w : Mem) := Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
    ∀ t ≤ n.sqrt, total b n a w t = total b n a m t +
      ∑ i ∈ range k, Node.back b n v (x i) (backNode n v i) t
  have h₀ : I 0 m := ⟨Twin.refl _ _ _ _ _,ht,fun t _ => by simp⟩
  have step (k : ℕ) (hk : k<rootCount n v) (w : Mem) (hw : I k w) :
      ∃ y, Cmd.Runs w (push z k) B (iteration n v k) y returnDirect ∧ I (k+1) y := by
    have H := hw.1.prefix he
    have hp' := book_left hp h.reg.pos h.reg.le H hd
    obtain ⟨y,Y,hy,ht',hy'⟩ := return_direct_ok h hp' hd he hw.2.1
      (ArrayAt.left hf H hr) hr (hw.1.middle hs ha ho) hx ho hk s
    refine ⟨y,Y,hw.1.trans hy,ht',fun t ht => ?_⟩
    rw [hy' t ht,hw.2.2 t ht,sum_range_succ,add_assoc]
  have hh := h.reg.rows_bound.2.1
  have hb := h.right
  have C := slot_ok m 11 (s:=z) (x:=rootCount n v) rfl (by omega : rootCount n v ≤ B)
  obtain ⟨w,W,hw,hw',hy⟩ := Cmd.repeat_inv C I (iteration n v) h₀ step
  exact ⟨w,W.mono (by unfold batchTime; omega),hw,hw',hy⟩

end BSV2.RAM.Packets
