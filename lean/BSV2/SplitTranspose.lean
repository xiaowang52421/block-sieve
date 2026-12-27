import BSV2.LunaMovesPacketDirect
import BSV2.LunaRatePacketSplit
import BSV2.LunaSpacePacketBatch
import BSV2.LunaEdgesPacketRead

/-! Pointwise natural-index output for arbitrary packed vectors. The inner-product identity is for all simultaneous inputs and every choice of returned entries. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
open Prefix (Account total capacity)
variable {n b v D p B a o r : ℕ} {m : Mem} {x : ℕ → ℕ}

def Encoded (n v : ℕ) (Y : ℕ → ℕ → ZMod b) (x : ℕ → ℕ) : Prop :=
  ∀ k < rootCount n v, Radix.Clean (base n) b (packetSlots n) (x k) ∧
    x k < packetLimit n ∧ ∀ d ∈ (front n v).divisors, readBack b n (front n v) d (x k) = Y k d

def scatter (n v : ℕ) (Y : ℕ → ℕ → ZMod b) (t : ℕ) :=
  ∑ k ∈ range (rootCount n v), ∑ d ∈ (front n v).divisors,
    if root n v k*d=t then Y k d else 0

variable {Y : ℕ → ℕ → ZMod b}

theorem Encoded.scatter_eq (h : Encoded n v Y x) (t : ℕ) :
    (∑ k ∈ range (rootCount n v), Node.back b n v (x k) (backNode n v k) t) =
      scatter n v Y t := by
  apply sum_congr rfl
  intro k hk
  rw [backNode_expand]
  refine sum_congr rfl fun d hd => ?_
  rw [(h k (mem_range.mp hk)).2.2 d hd]

theorem adjoint (l : Large n b) (ho : Ordinary n v) (F : ℕ → ZMod b)
    (hf : SmallInput n F) (Y : ℕ → ℕ → ZMod b) :
    (∑ t ∈ initial n.sqrt, F t * scatter n v Y t) =
      ∑ k ∈ range (rootCount n v), ∑ d ∈ (front n v).divisors,
        F (root n v k*d) * Y k d := by
  obtain ⟨x,hx⟩ := vector_batch l ho Y
  have hh : Encoded n v Y x := hx
  simp_rw [← hh.scatter_eq]
  exact packet_mixed ho.pos x F hf Y (fun k hk => (hx k hk).2.2)

theorem scatter_batch [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hd : D+1+4*n+4 ≤ a) (ha : a+capacity n ≤ o) (ht : Account b n a m)
    (hf : Prefix.reducer n b r m) (hr : r+packetLimit n ≤ a)
    (hs : ArrayAt m o (rootCount n v) x) (hx : Encoded n v Y x)
    (ho : o+rootCount n v ≤ p) (s : Mem) :
    ∃ w, Cmd.Runs m (sheet s n v D p a o r) B (batchTime n v) w sendDirect ∧
      Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
      ∀ t ≤ n.sqrt, total b n a w t = total b n a m t + scatter n v Y t := by
  obtain ⟨w,hw,htw,ha',hret⟩ := send_direct h hp hd ha ht hf hr hs (fun k hk => (hx k hk).1) ho s
  refine ⟨w,hw,htw,ha',?_⟩
  intro t htm
  rw [hret t htm,hx.scatter_eq]

end BSV2.RAM.Packets
