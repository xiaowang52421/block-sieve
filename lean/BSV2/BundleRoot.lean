import BSV2.BundleScatter

/-! Fixed commands for an entire packet request, including all splits
and the zero initialization of the destination of a forward gather. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
open Prefix (capacity Account total)
variable {n b v D p B a o r x : ℕ} {m : Mem} {u : Node} {F : ℕ → ZMod b}

def rootRegs (s : Mem) (n D p a x r : ℕ) (u : Node) :=
  args (frame s [ell n+1,pack n u,a,x,bits n,r]) n D p

def readTree : Cmd := .seq (.store (.reg 9) (.lit 0)) (traverse false gatherLeaf)
def sendTree : Cmd := traverse true scatterLeaf

def rootTime (n k : ℕ) := 3+travelTime n 51 k

theorem read_tree [NeZero b] (s : Mem) (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (ht : Prefix.Table m n a F) (hf : SmallInput n F) (hd : D+1+4*n+4 ≤ o)
    (ha : a+capacity n ≤ o) (ho : o < p) (hu : Node.Sound n v u)
    (hy : Node.forward n v F u ≤ B) :
    ∃ w, Cmd.Runs m (rootRegs s n D p a o 0 u) B (rootTime n (Node.weight n v u)) w readTree ∧
      Twin o 1 p (room n) m w ∧ w o=Node.forward n v F u := by
  let z := frame s [ell n+1,pack n u,a,o,bits n,0]
  have hg := gather_visitor (s:=z) h hp ht hf hd ha ho rfl rfl rfl hy
  have hh := h.right
  have Z : Cmd.Runs m (args z n D p) B 3 (write m o 0) (.store (.reg 9) (.lit 0)) :=
    Cmd.store_ok (Expr.slot_ok m 9 rfl (by omega : o≤B)) (Expr.lit_ok _ _ (Nat.zero_le _))
  have init : Gathering n v o p (Node.forward n v F u) F m 1 (fun _ => u) (write m o 0) :=
    ⟨(Twin.refl m _ _ _ _).left (Keeps.write_at le_rfl (Nat.lt_succ_self _) _),
      by simp [write,pending]⟩
  obtain ⟨w,W,f,hk,he⟩ := traverse_ok h hg hu init rfl rfl
  simp only [pending,Finset.range_zero,Finset.sum_empty,Nat.add_zero] at he
  refine ⟨w,(Cmd.seq_ok Z W).mono ?_,hk,he⟩
  unfold rootTime travelTime burstTime visitTime
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (by omega)) _) _) _

theorem send_tree (s : Mem) (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hd : D+1+4*n+4 ≤ a) (ha : a+capacity n ≤ p) (ht : Account b n a m)
    (hf : Prefix.reducer n b r m) (hr : r+packetLimit n ≤ a)
    (hx : Radix.Clean (base n) b (packetSlots n) x) (hu : Node.Sound n v u) :
    ∃ w, Cmd.Runs m (rootRegs s n D p a x r u) B (rootTime n (Node.weight n v u)) w sendTree ∧
      Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
      ∀ t ≤ n.sqrt, total b n a w t = total b n a m t + Node.back b n v x u t := by
  let z := frame s [ell n+1,pack n u,a,x,bits n,r]
  let G := fun t => total b n a m t + Node.back b n v x u t
  have hg := scatter_visitor (s:=z) h hp hd ha rfl rfl rfl rfl hf hr hx G
  have init : Scattering b n v a p x G m 1 (fun _ => u) m :=
    ⟨Twin.refl _ _ _ _ _,ht,fun t _ => by simp [pending,G]⟩
  obtain ⟨w,W,f,hk,hw,he⟩ := traverse_ok h hg hu init rfl rfl
  exact ⟨w,W.mono (Nat.le_add_left ..),hk,hw,fun t ht => by simpa [pending,G] using he t ht⟩

end BSV2.RAM.Packets
