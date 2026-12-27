import BSV2.GenWeightExec

/-! The first two tables fit in distinct physical regions. -/
namespace BSV2.RAM.Gen
open Supply
open Recovery (block gap)
variable {p d n L S a b k : ℕ} [Fact p.Prime] {m v : Mem} {h : Seed.Ready p n L S}

noncomputable def planSize (p n L S : ℕ) [Fact p.Prime] :=
  4 + Seed.rank p L + Seed.rank p L + Seed.rank p L + (axes p n L S).length

theorem plan_fit (h : Seed.Ready p n L S) : planSize p n L S ≤ gap n := by
  have hs := h.resolution.2.1.trans (Nat.sqrt_le_self n)
  have h₁ : L≤S := (Nat.le_succ L).trans (h.smooth.2.2.trans
    ((limit_small n).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans h.room)))
  have h₂ : Seed.rank p L ≤ S :=
    (Seed.rank_bounds h.smooth.1).2.trans
      ((Nat.le_mul_of_pos_left _ (by unfold padding;positivity)).trans h.room)
  have h₃ : (axes p n L S).length ≤ L+2 := by
    have he : axes p n L S <+: (usable p L).sort (· ≤ ·) := prefix_sub ..
    apply he.length_le.trans
    rw [Finset.length_sort]
    apply (Finset.card_le_card (t:=Finset.range (L+2)) ?_).trans_eq (Finset.card_range _)
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (good hq).2.2.1)
  have hg : 4+4*n+2 ≤ gap n := by
    unfold gap
    nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4)]
  unfold planSize
  omega

theorem Plan.left (P : Plan h d a m) (H : Keeps b k m v) (ha : a + planSize p n L S ≤ b) :
    Plan h d a v := by
  unfold planSize at ha
  obtain ⟨e,N,r,c,g,x,y,q⟩ := P
  exact ⟨(H a (Or.inl (by omega))).trans e,(H _ (Or.inl (by omega))).trans N,
    (H _ (Or.inl (by omega))).trans r,(H _ (Or.inl (by omega))).trans c,
    g.left H (by omega),x.left H (by omega),y.left H (by omega),q.left H (by omega)⟩

theorem Plan.at_block (P : Plan h d (block n 8) m) (H : Keeps (block n 9) k m v) :
    Plan h d (block n 8) v :=
  P.left H ((Nat.add_le_add_left (plan_fit h) _).trans (Recovery.block_room n (by decide)))

end BSV2.RAM.Gen
