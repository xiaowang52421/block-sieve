import BSV2.BundleTransfer

/-! Reverse scan invariant. The transfer is strictly triangular in the
physical table addresses. Zero rank is an output, never a source. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit
variable {n b d a f v i B r : ℕ} {m s : Mem} {F : ℕ → ZMod b}

def Drained (b n a : ℕ) (F : ℕ → ZMod b) (v i : ℕ) (m : Mem) :=
  Account b n a m ∧ total b n a m = F ∧
    ∀ u j, Legal n u j → 0 < j → (v<u ∨ v=u ∧ i<j) → m (location a n u j) = 0

theorem Drained.next (h : Drained b n a F v (i+1) m) (l : Large n b)
    (hv : Legal n v (i+1)) : Drained b n a F v i (transfer b n a v i m) := by
  obtain ⟨ha,ht⟩ := transfer_total l h.1 hv
  refine ⟨ha,ht.trans h.2.1,?_⟩
  intro u j hu hj he
  have hl : location a n v (i+1) ≤ location a n u j := by
    rcases he with he|⟨rfl,he⟩
    · exact (Nat.add_lt_add_left (key_step he hv.level) _).le
    · unfold location key; omega
  rw [transfer_later hv m b hl]
  split
  · rfl
  · next hn =>
    apply h.2.2 u j hu hj
    rcases he with he|⟨rfl,he⟩
    · exact Or.inl he
    · right
      have : j ≠ i+1 := by rintro rfl; exact hn rfl
      exact ⟨rfl,by omega⟩

def drainCell : Cmd := .branch (reg 0) dispatch .skip

theorem drain_cell (h : Cursor n b d a f v i B m s) (he : f+packetLimit n ≤ a)
    (hp : Factors.Complete m d n 0 n.sqrt) (hf : reducer n b f m) (ha : Drained b n a F v i m) :
    ∃ w, Cmd.Runs m s B 157 w drainCell ∧ Keeps a (capacity n) m w ∧
      Drained b n a F v (i-1) w := by
  cases i with
  | zero =>
    have hs : Cmd.Runs m s B 1 m .skip := Trace.good_pay _ (Nat.zero_le B) _
    exact ⟨m,(Cmd.no_ok h.R dispatch hs).mono (by omega),Keeps.refl _ _ _,ha⟩
  | succ i =>
    obtain ⟨hc,hk⟩ := dispatch_ok h he hp hf ha.1
    exact ⟨_,Cmd.yes_ok h.R (Nat.succ_ne_zero _) hc _,hk,ha.next h.room.large h.good⟩

def Outer (b n a : ℕ) (F : ℕ → ZMod b) (z : ℕ) (m : Mem) :=
  Account b n a m ∧ total b n a m = F ∧
    ∀ u j, Legal n u j → 0 < j → n.sqrt-z<u → m (location a n u j) = 0

def Inner (b n a : ℕ) (F : ℕ → ZMod b) (v r : ℕ) :=
  Drained b n a F v (degree v-r)

theorem Outer.enter {z : ℕ} (h : Outer b n a F z m) :
    Inner b n a F (order true n.sqrt z) 0 m := by
  refine ⟨h.1,h.2.1,?_⟩
  intro u j hu hj he
  rcases he with he|⟨he,hl⟩
  · exact h.2.2 _ _ hu hj he
  · rw [he] at hl; exact False.elim ((Nat.not_lt_of_ge hu.2) hl)

theorem Inner.leave {z : ℕ} (hz : z < n.sqrt)
    (h : Inner b n a F (order true n.sqrt z) (degree (order true n.sqrt z)+1) m) :
    Outer b n a F (z+1) m := by
  refine ⟨h.1,h.2.1,fun u j hu hj he => h.2.2 _ _ hu hj ?_⟩
  simp only [order,↓reduceIte]
  omega

end BSV2.RAM.Prefix
