import BSV2.RecoverRates

/-! Emit each quotient from the main, correction and small-prefix arrays. -/
namespace BSV2.RAM.Recovery
open Expr
open Prefix (Input)
variable {n b S B i j k r : ℕ} {m s : Mem} {L : Labels n S} {f g F G : ℕ → ZMod b}

def middle (L : Labels n S) (F G : ℕ → ZMod b) :=
  fastMain L (mass n F) (mass n G)

structure Columns (m : Mem) (L : Labels n S) (F G : ℕ → ZMod b) : Prop where
  bigArgs : Input m n (block n 5) (big n F G)
  correction : Input m n (block n 6) (small L F G)
  main : Input m n (block n 7) (middle L F G)

theorem Columns.stable (h : Columns m L F G) (hi : i ∈ initial (slots n)) (z : ℕ) :
    Columns (write m (cell 2 i) z) L F G := by
  have hs := (mem_initial.mp hi).2.trans (slots_le n)
  have hn := Nat.sqrt_le_self n
  have hh (k : ℕ) := (before_scratch n).trans (block_mono n (Nat.zero_le k))
  unfold scratch at hh
  have hw : Keeps (cell 2 i) 1 m (write m (cell 2 i) z) :=
    fun j hj => ite_eq_right (by omega)
  exact ⟨h.bigArgs.right hw (by have := hh 5; unfold cell; omega),
    h.correction.right hw (by have := hh 6; unfold cell; omega),
    h.main.right hw (by have := hh 7; unfold cell; omega)⟩

def ask (b : ℕ) := save (op .div (reg 3) (reg 0))
  (branch (op .lt (reg 3) (reg 0)) (readVector 5 1) (plus b (readVector 7 0) (readVector 6 0)))

def sources (s : Mem) (n : ℕ) := frame s [block n 5,block n 6,block n 7]

theorem Space.get [NeZero b] (z : Space n b S B) (hk : k<14)
    (h : Input m n (block n k) F) (hi : s i = block n k) (hj : s j = r)
    (hr : r ∈ initial n.sqrt) : Runs m s B 4 (F r).val (readVector i j) := by
  have hp := z.vec hk
  have h' := (mem_initial.mp hr).2
  exact read_ok (RAM.pair_ok m hi hj (by omega)) (h _ hr) (val_fits z.toScale.tables.modulus _)

theorem Space.ask_ok [NeZero b] (z : Space n b S B) (s : Mem)
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g))
    (hm : Columns m z.labels F G) (hi : i < slots n) :
    Runs m (query (sources s n) n i) B 19 (pref (dirMul f g) (entry n (i+1))).val
      (ask b) := by
  let q := entry n (i+1)
  let v := query (sources s n) n i
  let w := push v (n/q)
  have hq : q ∈ quotients n := entry_mem (mem_initial.mpr ⟨Nat.succ_pos _,hi⟩)
  have h := z.toScale.tables
  have N := slot_ok m 3 (s:=v) (x:=n) rfl h.size
  have Q := slot_ok m 0 (s:=v) (x:=q) rfl ((mem_initial.mp (quotient_initial hq)).2.trans h.size)
  have D := div_ok N Q (quotient_pos hq)
  have T := slot_ok m 0 (s:=w) (x:=n/q) rfl (result_le D)
  have M := slot_ok m 3 (s:=w) (x:=n.sqrt) rfl ((Nat.sqrt_le_self n).trans h.size)
  have E := lt_ok M T h.one
  have he : usingLabels z.labels F G (n/q) = pref (dirMul f g) q := by
    rw [usingLabels_exact hf hg _ hq,pref_dir]
  change Runs m v B 19 (pref (dirMul f g) q).val _
  rw [← he]
  by_cases ht : n.sqrt < n/q
  · have hx : q ∈ initial n.sqrt := mem_initial.mpr ⟨quotient_pos hq,
      (dual_involutive hq).symm.le.trans (large_dual_small ht)⟩
    have X := z.get (by decide : 5<14) hm.bigArgs (s:=w) (i:=5) (j:=1) rfl rfl hx
    rw [ite_eq_left ht] at E
    simp only [usingLabels,join,ite_eq_right (not_le.mpr ht),dual_involutive hq]
    exact (save_ok D (yes_ok E (by decide) X _)).mono (by omega)
  · have hx : n/q ∈ initial n.sqrt := mem_initial.mpr ⟨quotient_pos (dual_closed hq),le_of_not_gt ht⟩
    have X := z.get (by decide : 7<14) hm.main (s:=w) (i:=7) (j:=0) rfl rfl hx
    have Y := z.get (by decide : 6<14) hm.correction (s:=w) (i:=6) (j:=0) rfl rfl hx
    rw [ite_eq_right ht] at E
    simp only [usingLabels,join,ite_eq_left (le_of_not_gt ht),add_assoc]
    have Z := plus_ok h.modulus X Y
    unfold Recovery.small withWings at Z
    rw [add_assoc (shortRepairs _ _ _ _)] at Z
    exact save_ok D (no_ok E _ Z)

end BSV2.RAM.Recovery
