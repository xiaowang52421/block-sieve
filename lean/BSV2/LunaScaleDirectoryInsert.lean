import BSV2.LunaScaleDirectoryOther

/-! Allocate a record, write its links in order, and publish the new head.
The caller supplies the key in slot one and the value in slot zero. -/
namespace BSV2.RAM.Directory
open Trace Expr
noncomputable section
variable {B w t T P d n x y i : ℕ} {m s : Mem}

def insertLink (d : ℕ) : Cmd :=
  .store (op .add (op .add (freshE (d+1)) (lit 2)) (reg 0)) (otherE (d+1))

def insert (d : ℕ) : Cmd :=
  .seq (.store (freshE d) (reg 1))
    (.seq (.store (op .add (freshE d) (lit 1)) (reg 0))
      (.seq (.repeatN (reg d) (insertLink d))
        (.store (reg (d+1)) (op .add (load (reg (d+1))) (lit 1)))))

theorem insertLink_ok (R : Room B w t T P) (H : Header d w t s)
    (L : Layout B w t n m) (hn : n < T) (hx : x ≤ B)
    (ex : s 1 = x) (hi : i < w) :
    Cmd.Runs (recordFill w t n x y m i) (push s i) P (200*(w+1))
      (recordFill w t n x y m (i+1)) (insertLink d) := by
  let m' := recordFill w t n x y m i
  let s' := push s i
  have H' : Header (d+1) w t s' := ⟨H.width,H.base⟩
  have L' : Layout B w t n m' := L.keep
    (fun _ _ ha => recordFill_keep hi.le (Or.inl ha))
  have hf := freshE_ok R H' L'.head hn
  have he := fresh_end_le R hn
  have hs := block_succ w t (n+1)
  have h1 := add_ok hf (lit_ok m' s' (show 2 ≤ P by have := R.four; omega))
    (show block w t (n+1)+2 ≤ P by omega)
  have h2 := add_ok h1 (slot_ok m' 0 (show s' 0 = i from rfl)
    (show i ≤ P by have := R.width; omega))
    (show block w t (n+1)+2+i ≤ P by omega)
  have h3 := otherE_ok R H' L' (by omega : n ≤ T) hx
    (show s' 2 = x from ex) (show s' 0 = i from rfl) hi
  rw [recordFill_other L hi] at h3
  have h4 := Cmd.store_ok h2 h3
  exact h4.mono (by omega)

theorem insert_ok (R : Room B w t T P) (H : Header d w t s)
    (L : Layout B w t n m) (hn : n < T) (hx : x ≤ B) (hy : y ≤ B)
    (ex : s 1 = x) (ey : s 0 = y) :
    ∃ m', Cmd.Runs m s P (800*(w+1)^2) m' (insert d) ∧ Appended w t n x y m m' := by
  let m₀ := write m (block w t (n+1)) x
  let m₁ := recordStart w t n x y m
  have ht := base_lt_block w t (n+1)
  have h0 : m₀ t = n := by simp [m₀, write, show t ≠ block w t (n+1) by omega, L.head]
  have hW : recordFill w t n x y m w t = n :=
    (recordFill_keep le_rfl (Or.inl ht)).trans L.head
  have hf := freshE_ok R H L.head hn
  have he := fresh_end_le R hn
  have hs := block_succ w t (n+1)
  have hc₀ := Cmd.store_ok hf (slot_ok m 1 ex (hx.trans R.word))
  have ha := add_ok (freshE_ok R H h0 hn)
    (lit_ok m₀ s (show 1 ≤ P by have := R.four; omega))
    (show block w t (n+1)+1 ≤ P by omega)
  have hc₁ := Cmd.store_ok ha (slot_ok m₀ 0 ey (hy.trans R.word))
  have hc₂ := Cmd.repeat_ok (slot_ok m₁ d H.width
    (show w ≤ P by have := R.width; omega)) (recordFill w t n x y m) rfl
    (fun i hi => insertLink_ok R H L hn hx ex hi)
  have hc₃ := Cmd.store_ok (slot_ok (recordFill w t n x y m w) (d+1) H.base
    (show t ≤ P by omega))
    (add_ok (read_ok (slot_ok (recordFill w t n x y m w) (d+1) H.base
        (show t ≤ P by omega))
      hW
      (show n ≤ P by have := R.count; omega))
      (lit_ok _ _ (show 1 ≤ P by have := R.four; omega))
      (show n+1 ≤ P by have := R.count; omega))
  have h := Cmd.seq_ok hc₀ (Cmd.seq_ok hc₁ (Cmd.seq_ok hc₂ hc₃))
  exact ⟨recordDone w t n x y m, h.mono (by nlinarith [Nat.zero_le w]),
    recordDone_appended⟩

end
end BSV2.RAM.Directory
