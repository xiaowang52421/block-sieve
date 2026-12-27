import BSV2.BundleAccount

/-! Zero initialization touches only legal cells. Once all positive
rows have been drained, the pending sum is stored at row zero. -/
namespace BSV2.RAM.Prefix
open Expr Finset BSV2.Bundle
variable {n b d a v i B t : ℕ} {m : Mem}

def Cleared (n a : ℕ) (m : Mem) :=
  ∀ u j, Legal n u j → 0 < j → m (location a n u j)=0

theorem total_done (h : Cleared n a m) (b : ℕ) (ht : t ∈ initial n.sqrt) :
    total b n a m t = (m (location a n t 0) % base n : ℕ) := by
  have eq (v : ℕ) (hv : 0 < v) (w : ℕ) :
      give b n v 0 w t = if v=t then (w%base n : ℕ) else 0 := by
    have hh := (row_cut hv 0).mul
    rw [part_zero,Nat.one_mul] at hh
    rw [give,part_zero,hh,return_one]
  rw [total,sum_eq_single_of_mem (t,0) (keys_iff.mpr ⟨ht,Nat.zero_le _⟩)]
  · rw [eq t (mem_initial.mp ht).1 _, ite_eq_left rfl]
  · rintro ⟨v,j⟩ hv hn
    have hu : Legal n v j := keys_iff.mp hv
    change give b n v j _ t = 0
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · rw [eq v hu.pos,ite_eq_right (by rintro rfl; exact hn rfl), Nat.cast_zero]
    · rw [h _ _ hu hj,give,return_zero]

def zeroTable : Cmd := scan false (.store thisLoc (lit 0))

theorem empty_ok (s : Mem) (h : Space n b d a 0 B) (hp : Factors.Complete m d n 0 n.sqrt) :
    ∃ w, Cmd.Runs m (regs s n d a 0) B (scanTime 11 n) w zeroTable ∧
      Keeps a (capacity n) m w ∧ Account b n a w ∧ ∀ t, total b n a w t = 0 := by
  let F : ℕ → ZMod b := fun _ => 0
  have H (v i : ℕ) : stored n F v i = 0 := by
    simp [stored,F,sourceValue,prefixWord,Radix.sparse]
  let I (z : ℕ) := Built n a F (z+1) 0
  have init : I 0 m := fun _ _ hv he => False.elim (by have := hv.pos; omega)
  have step (v : ℕ) (hv : v ∈ initial n.sqrt) (z r : ℕ) (hr : r<degree v+1)
      (w : Mem) (hw : Keeps a (capacity n) m w) (ht : Built n a F v r w) :
      ∃ u, Cmd.Runs w (rowRegs (regs s n d a 0) d n z v r r) B 11 u (.store thisLoc (lit 0)) ∧
        Keeps a (capacity n) w u ∧ Built n a F v (r+1) u := by
    have hx := Preparation.complete_left hp (Nat.sqrt_le_self _) hw h.factors
    have hc := cursor h ⟨hv,Nat.le_of_lt_succ hr⟩ hx s z r
    have ha := hc.good.location a
    have hh := ht.next hc.good
    rw [H] at hh
    exact ⟨_,Cmd.store_ok (hc.address hc.V hc.R hc.good) (lit_ok _ _ (Nat.zero_le _)),
      Keeps.write_at ha.1 ha.2 _,hh⟩
  obtain ⟨w,hw,hk,ht⟩ := scan_ok h.large (h.walk s) false hp I (Built n a F) init
    (fun _ _ _ h => h) (fun _ _ _ h => h.leave) step
  have he (v i : ℕ) (hv : Legal n v i) : w (location a n v i) = 0 :=
    (ht _ _ hv (Or.inl (Nat.lt_succ_of_le (mem_initial.mp hv.1).2))).trans (H _ _)
  refine ⟨w,hw,hk,fun v i hv => ?_,fun t => sum_eq_zero fun p hp' => ?_⟩
  · rw [he _ _ hv]
    exact Radix.Clean.zero (base_pos _) (by have := h.large.positive; omega) _
  · rw [he _ _ (keys_iff.mp hp'),give,return_zero]

end BSV2.RAM.Prefix
