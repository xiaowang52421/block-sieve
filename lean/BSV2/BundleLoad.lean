import BSV2.BundleBatchStep

/-! Fill all root rows for one operand, including explicit padding. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle Expr
open Prefix (capacity)
variable {n b v D p B a o : ℕ} {m : Mem} {F : ℕ → ZMod b}

def batchTime (n v : ℕ) :=
  3+∑ k ∈ range (rootCount n v), (iteration n v k+3)
def loadTime (n v : ℕ) := 3+rows n v*8+batchTime n v
def loadRows : Cmd := .seq (zeros 13 15) (.repeatN (reg 11) fetchRoot)

theorem load_rows [NeZero b] (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (ht : Prefix.Table m n a F) (hf : SmallInput n F) (hd : D+1+4*n+4 ≤ o)
    (ha : a+capacity n ≤ o) (ho : o+rows n v ≤ p) (s : Mem) :
    ∃ w, Cmd.Runs m (sheet s n v D p a o 0) B (loadTime n v) w loadRows ∧
      Twin o (rows n v) p (room n) m w ∧ ArrayAt w o (rows n v) (row n v (front n v) F) := by
  let z := sheet s n v D p a o 0
  have hb := h.right
  have hh := h.reg.rows_bound.2.1
  let I (k : ℕ) (w : Mem) := Twin o (rows n v) p (room n) m w ∧
    ∀ j < rows n v, j<k ∨ rootCount n v ≤ j → w (o+j) = row n v (front n v) F j
  obtain ⟨u,U,hu,he⟩ := zeros_ok (a:=o) (N:=rows n v) (s:=z) (i:=13) (j:=15) m rfl rfl (ho.trans (by omega : p≤B))
  have h₀ : I 0 u := by
    refine ⟨(Twin.refl m _ _ _ _).left hu,fun j hj hj' => ?_⟩
    have hl : rootCount n v ≤ j := by omega
    rw [he j hj,(front_cut n h.reg.pos).row_zero h.reg.gap F hl]
  have step (k : ℕ) (hk : k<rootCount n v) (w : Mem) (hw : I k w) :
      ∃ y, Cmd.Runs w (push z k) B (iteration n v k) y fetchRoot ∧ I (k+1) y := by
    have H := hw.1.prefix ho
    have hp' := book_left hp h.reg.pos h.reg.le H hd
    obtain ⟨y,Y,hy,he'⟩ := fetch_ok h hp' (ht.left H ha) hf hd ha ho hk s
    refine ⟨y,Y,hw.1.trans (hy.subset (by omega) (by omega)),fun j hj hj' => ?_⟩
    rcases eq_or_ne j k with rfl|hn
    · exact he'
    · rw [hy _ (by omega) (Or.inl (by omega)),hw.2 j hj (by omega)]
  have C := slot_ok u 11 (s:=z) (x:=rootCount n v) rfl (by omega : rootCount n v ≤ B)
  obtain ⟨w,W,hw,hf'⟩ := Cmd.repeat_inv C I (iteration n v) h₀ step
  exact ⟨w,(Cmd.seq_ok U W).mono (by unfold loadTime batchTime; omega),
    hw,fun j hj => hf' j hj (by omega)⟩

end BSV2.RAM.Packets
