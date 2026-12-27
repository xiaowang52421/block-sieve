import BSV2.DirectoryKeep

/-! Allocation and preservation for one directory record. The intermediate
memory after the first (i) links is independent of the RAM evaluator. -/
namespace BSV2.RAM.Directory

variable {B w t T P n x y i j a : ℕ} {m : Mem}

def recordStart (w t n x y : ℕ) (m : Mem) : Mem :=
  write (write m (block w t (n+1)) x) (block w t (n+1)+1) y

def recordFill (w t n x y : ℕ) (m : Mem) : ℕ → Mem
  | 0 => recordStart w t n x y m
  | i+1 => write (recordFill w t n x y m i) (block w t (n+1)+2+i) (other w t m x i)

def recordDone (w t n x y : ℕ) (m : Mem) : Mem :=
  write (recordFill w t n x y m w) t (n+1)

theorem recordFill_keep (hi : i ≤ w)
    (ha : a < block w t (n+1) ∨ block w t (n+2) ≤ a) :
    recordFill w t n x y m i a = m a := by
  have hs : block w t (n+2) = block w t (n+1)+2+w := block_succ w t (n+1)
  have h0 : a ≠ block w t (n+1) := by omega
  have h1 : a ≠ block w t (n+1)+1 := by omega
  induction i with
  | zero => simp [recordFill, recordStart, write, h0, h1]
  | succ i ih =>
    have h2 : a ≠ block w t (n+1)+2+i := by omega
    simpa [recordFill, write, h2] using ih (by omega)

theorem recordFill_key :
    recordFill w t n x y m i (block w t (n+1)) = x := by
  induction i with
  | zero => simp [recordFill, recordStart, write]
  | succ i ih => simpa [recordFill, write, show block w t (n+1) ≠ block w t (n+1)+2+i by omega] using ih

theorem recordFill_value :
    recordFill w t n x y m i (block w t (n+1)+1) = y := by
  induction i with
  | zero => simp [recordFill, recordStart, write]
  | succ i ih => simpa [recordFill, write, show block w t (n+1)+1 ≠ block w t (n+1)+2+i by omega] using ih

theorem recordFill_link (hj : j < i) :
    recordFill w t n x y m i (block w t (n+1)+2+j) = other w t m x j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : j = i
    · subst j
      simp [recordFill, write]
    · simp only [recordFill, write]
      split
      · omega
      · exact ih (by omega)

theorem recordFill_other (L : Layout B w t n m) (hi : i < w) :
    other w t (recordFill w t n x y m i) x i = other w t m x i :=
  L.other_eq (fun _ _ ha => recordFill_keep hi.le (Or.inl ha)) x hi

theorem recordDone_appended : Appended w t n x y m (recordDone w t n x y m) := by
  have ht := base_lt_block w t (n+1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [recordDone, write]
  · simpa [recordDone, write, show block w t (n+1) ≠ t by omega] using
      (recordFill_key (w:=w) (t:=t) (n:=n) (x:=x) (y:=y) (m:=m) (i:=w))
  · simpa [recordDone, write, show block w t (n+1)+1 ≠ t by omega] using
      (recordFill_value (w:=w) (t:=t) (n:=n) (x:=x) (y:=y) (m:=m) (i:=w))
  · intro i hi
    simpa [recordDone, write, show block w t (n+1)+2+i ≠ t by omega] using
      (recordFill_link (w:=w) (t:=t) (n:=n) (x:=x) (y:=y) (m:=m) hi)
  · intro a ha hb
    simpa [recordDone, write, ha] using
      (recordFill_keep (w:=w) (t:=t) (n:=n) (x:=x) (y:=y) (m:=m) (i:=w) le_rfl hb)

end BSV2.RAM.Directory
