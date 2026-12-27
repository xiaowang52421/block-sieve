import BSV2.BundleExtract

/-! The transposed outer boxes use an operand supported only at 1.
The current scalar is a register, not a table rebuilt for each v. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle Expr
variable {n b v D p B a o x : ℕ} {m : Mem} {F : ℕ → ZMod b}

def atom (z : ZMod b) (i : ℕ) := if i=1 then z else 0

theorem atom_row [NeZero b] (hv : 0<v) (z : ZMod b) (n k : ℕ) :
    row n v (front n v) (atom z) k = if k=0 then z.val else 0 := by
  unfold row Radix.chunk Radix.sparse
  rw [sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hv.ne')]
  · have he : slot n v 1 = 0 := by
      rw [slot,index_empty (fun _ hp => (Nat.prime_of_mem_primeFactors hp).not_dvd_one)]
      simp
    simp [he,weights,atom,eq_comm]
  · intro j _ hj
    simp [weights,atom,hj]

def Supplied (mode : Bool) (n a x : ℕ) (F : ℕ → ZMod b) (m : Mem) :=
  if mode then ∃ z : ZMod b, x=z.val ∧ F=atom z
  else x+Prefix.capacity n ≤ a ∧ Prefix.Table m n x F ∧ SmallInput n F

def loadOperand (mode : Bool) :=
  if mode then stream 13 15 (branch (reg 0) (lit 0) (reg 13)) else loadRows

def inputTime (n v : ℕ) := loadTime n v + 2*rows n v

theorem supplied_le {mode : Bool} [NeZero b] (h : Supplied mode n a x F m)
    (l : Large n b) (ha : a≤B) (hn : n≤B) : x≤B := by
  unfold Supplied at h
  split at h
  · obtain ⟨z,rfl,_⟩ := h
    exact (ZMod.val_lt z).le.trans (l.bound.le.trans (l.table_size.trans ((Nat.sqrt_le_self _).trans hn)))
  · exact (Nat.le_add_right ..).trans (h.1.trans ha)

theorem load_operand [NeZero b] {mode : Bool} (h : Fit n b v D p B)
    (hp : Factors.Book m D v v) (ht : Supplied mode n a x F m)
    (hd : D+1+4*n+4 ≤ a) (ha : a ≤ o) (ho : o+rows n v ≤ p) (s : Mem) :
    ∃ w, Cmd.Runs m (sheet s n v D p x o 0) B (inputTime n v) w (loadOperand mode) ∧
      Twin o (rows n v) p (room n) m w ∧ ArrayAt w o (rows n v) (row n v (front n v) F) := by
  have hb := h.right
  have hn := h.n_le
  have hx := supplied_le (B:=B) ht h.large (by omega) (by omega)
  cases mode with
  | false =>
    obtain ⟨hu,hp',hf⟩ : x+Prefix.capacity n ≤ a ∧ Prefix.Table m n x F ∧ SmallInput n F := ht
    obtain ⟨w,W,hw,he⟩ := load_rows h hp hp' hf (hd.trans ha) (hu.trans ha) ho s
    exact ⟨w,W.mono (Nat.le_add_right ..),hw,he⟩
  | true =>
    obtain ⟨z,rfl,rfl⟩ : ∃ z : ZMod b, x=z.val ∧ F=atom z := ht
    let r := sheet s n v D p z.val o 0
    have step (i : ℕ) (hi : i<rows n v) (w : Mem) :
        Runs w (push r i) B 3 (row n v (front n v) (atom z) i)
          (branch (reg 0) (lit 0) (reg 13)) := by
      have I := slot_ok w 0 (s:=push r i) (x:=i) rfl (by omega : i≤B)
      rw [atom_row h.reg.pos]
      by_cases he : i=0
      · subst i
        rw [ite_eq_left rfl]
        exact no_ok I _ (slot_ok w 13 rfl hx)
      · rw [ite_eq_right he]
        exact yes_ok I he (lit_ok _ _ (Nat.zero_le _)) _
    obtain ⟨w,W,hw,he⟩ := stream_data (s:=r) (m:=m) (i:=13) (j:=15) (a:=o) (N:=rows n v)
      (by omega) rfl rfl (row n v (front n v) (atom z)) (fun i hi w _ _ => step i hi w)
    exact ⟨w,W.mono (by unfold inputTime loadTime; omega),
      (Twin.refl m _ _ _ _).left hw,he⟩

end BSV2.RAM.Packets
