import BSV2.BundleLoad

/-! Every contribution for a fixed v reaches the global table after
the loop. The two source operands and the product remain reusable. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle Expr
open BSV2.Bundle renaming limit → packetLimit
open Prefix (Account total capacity)
variable {n b v D p B a o r q j k : ℕ} {m w : Mem} {F G : ℕ → ZMod b}

theorem Twin.middle {g : ℕ → ℕ} (h : Twin a j p k m w)
    (ht : ArrayAt m o q g) (ha : a+j ≤ o) (ho : o+q ≤ p) :
    ArrayAt w o q g := by
  intro i hi
  rw [h _ (Or.inr (by omega)) (Or.inl (by omega)),ht i hi]

def sendRows : Cmd := .repeatN (reg 11) returnRoot

theorem send_rows [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hd : D+1+4*n+4 ≤ a) (ha : a+capacity n ≤ o) (ht : Account b n a m)
    (hf : Prefix.reducer n b r m) (hr : r+packetLimit n ≤ a)
    (hs : haveRows n v o F G m) (ho : o+2*rows n v ≤ p) (s : Mem) :
    ∃ w, Cmd.Runs m (sheet s n v D p a o r) B (batchTime n v) w sendRows ∧
      Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
      ∀ t ≤ n.sqrt, total b n a w t = total b n a m t + contribution v F G t := by
  let z := sheet s n v D p a o r
  have hb := h.right
  have hh := h.reg.rows_bound.2.1
  have he : a+capacity n ≤ p := by omega
  let I (k : ℕ) (w : Mem) := Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
    ∀ t ≤ n.sqrt, total b n a w t = total b n a m t + ∑ i ∈ range k, credit n v F G i t
  have h₀ : I 0 m := ⟨Twin.refl _ _ _ _ _,ht,fun t _ => by simp⟩
  have step (k : ℕ) (hk : k<rootCount n v) (w : Mem) (hw : I k w) :
      ∃ y, Cmd.Runs w (push z k) B (iteration n v k) y returnRoot ∧ I (k+1) y := by
    have H := hw.1.prefix he
    have hp' := book_left hp h.reg.pos h.reg.le H hd
    obtain ⟨y,Y,hy,ht',hy'⟩ := return_ok h hp' hd he hw.2.1 (ArrayAt.left hf H hr) hr
      (hw.1.middle hs ha ho) ho hk s
    refine ⟨y,Y,hw.1.trans hy,ht',fun t ht => ?_⟩
    rw [hy' t ht,hw.2.2 t ht,sum_range_succ,add_assoc]
  have C := slot_ok m 11 (s:=z) (x:=rootCount n v) rfl (by omega : rootCount n v ≤ B)
  obtain ⟨w,W,hw,hw',hy⟩ := Cmd.repeat_inv C I (iteration n v) h₀ step
  refine ⟨w,W.mono (by unfold batchTime; omega),hw,hw',fun t ht => ?_⟩
  rw [hy t ht,credit_sum h.large h.reg.toOrdinary]

end BSV2.RAM.Packets
