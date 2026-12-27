import BSV2.BundleLeaf

/-! Forward visitor. Pending contributions are natural numbers, so the
bound on the final row also bounds every intermediate sum and shift. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle
open Prefix (capacity)
variable {n b v D p B q a o Y : ℕ} {m s w : Mem} {u : Node} {F : ℕ → ZMod b}

theorem Twin.prefix {j k : ℕ} (h : Twin o j p k m w) (he : o+j ≤ p) :
    Keeps o (p+k) m w :=
  h.hull le_rfl (by omega) (by omega) (by omega)

def Gathering (n v o p Y : ℕ) (F : ℕ → ZMod b) (m : Mem) (q : ℕ) (f : Forest) (w : Mem) :=
  Twin o 1 p (room n) m w ∧ w o+pending q f (Node.forward n v F) = Y

theorem gather_visitor [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (ht : Prefix.Table m n a F) (hf : SmallInput n F) (hd : D+1+4*n+4 ≤ o)
    (ha : a+capacity n ≤ o) (ho : o < p)
    (hs : s 2=a) (hs' : s 3=o) (ht' : s 4=bits n) (hy : Y ≤ B) :
    Visitor n v D p B 30 s false gatherLeaf (Gathering n v o p Y F m) := by
  have H (w : Mem) (hk : Twin o 1 p (room n) m w) : Factors.Book w D v v :=
    book_left hp h.reg.pos h.reg.le (hk.prefix ho) hd
  refine ⟨fun i => H _ i.1,?_,?_,?_,?_⟩
  · intro q f w z i k
    exact ⟨i.1.right k,by rw [k _ (Or.inl ho)]; exact i.2⟩
  · intro q f w i _ he
    have hi := i.2
    rw [pending_last,Node.miss_forward hf he,Nat.add_zero] at hi
    exact ⟨i.1,hi⟩
  · intro q f w i hv hc
    refine ⟨i.1,?_⟩
    rw [spawn_eq hv hc (fun _ hu he => Node.forward_step hu.depth he n F)]
    exact i.2
  · intro q f w i hv he
    have hr := h.right
    have hi := i.2
    rw [pending_last] at hi
    have hh : w o+Node.forward n v F (f q) ≤ B := by omega
    have T := ht.left (i.1.prefix ho) ha
    have A := gather_ok h (H w i.1) hv.top he T (by omega) (by omega) hs hs' ht' hh q
    refine ⟨_,A,⟨i.1.left (Keeps.write_at le_rfl (Nat.lt_succ_self _) _),?_⟩,?_⟩
    · rw [write,ite_eq_left rfl]; omega
    · intro j hj
      exact ite_eq_right (by omega)

end BSV2.RAM.Packets
