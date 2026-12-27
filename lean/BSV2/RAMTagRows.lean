import BSV2.RAMRaw
import BSV2.RAMDirect

/-! The two consecutive tables hold the actual input and output labels.
Construction is independent of the function values. -/
namespace BSV2.RAM.Lookup
open Expr Grid
variable {n S B d r : ℕ} {s m : Mem}

def sumsAt (d n : ℕ) := d+(n.sqrt+1)
def tagsAt (d n S : ℕ) := sumsAt d n+(size S+1)
def endTags (d n S : ℕ) := tagsAt d n S+n.sqrt+n.sqrt
def footprint (n S : ℕ) := (n.sqrt+1)+(size S+1)+(n.sqrt+n.sqrt)

structure Space (d n S B : ℕ) : Prop where
  input : 0 < n
  resolution : 0 < S
  budget : allowance n S ≤ B
  array : endTags d n S ≤ B

structure Tables (m : Mem) (d n S : ℕ) : Prop where
  logs : ArrayAt m d (n.sqrt+1) (Nat.log 2)
  sums : ArrayAt m (sumsAt d n) (size S+1) (cumul (size S))

structure Tags (m : Mem) (d n S : ℕ) : Prop where
  first : ArrayAt m (tagsAt d n S) n.sqrt (fun i => inputTag S (i+1))
  last : ArrayAt m (tagsAt d n S+n.sqrt) n.sqrt (fun i => outputTag n S (i+1))

def params (s : Mem) (d n S : ℕ) := push (push (push (push (push s n) (H n)) S) n.sqrt) d
def scalars (s : Mem) (d n S : ℕ) :=
  push (push (push (params s d n S) (sumsAt d n)) (size S)) (scale S)
def constants (s : Mem) (d n S : ℕ) :=
  push (push (scalars s d n S) (16*cutoff n S)) (raw S n)
def tagRegs (s : Mem) (d n S : ℕ) :=
  push (push (constants s d n S) (tagsAt d n S)) (tagsAt d n S+n.sqrt)

def smallRaw := rawE 6 5 7 (nextE 0) (indexE 8 (nextE 0))
def tagA := labelE smallRaw (lit 0) (lit 0)
def tagC := labelE smallRaw (reg 4) (reg 3)
def writeTags : Cmd := .seq (stream 1 8 tagA) (stream 0 8 tagC)

theorem Space.tables (h : Space d n S B) :
    d+(n.sqrt+1) ≤ B ∧ sumsAt d n+(size S+1) ≤ B ∧ tagsAt d n S+n.sqrt ≤ B := by
  have ha := h.array
  unfold endTags tagsAt sumsAt at *
  omega

variable (h : Space d n S B)
include h

theorem small_raw (s : Mem) (ht : Tables m d n S) (hr : r < n.sqrt) :
    Runs m (push (tagRegs s d n S) r) B 36 (raw S (r+1)) smallRaw := by
  let u := push (tagRegs s d n S) r
  have hb := h.tables.1
  have ha := slot_ok m 0 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  have x := add_ok ha (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  have l := index_ok (s:=u) (i:=8) hb rfl ht.logs x (by omega) ((log_le _).trans (by omega))
  have aux : RawRegs u S (sumsAt d n) 6 5 7 := ⟨rfl,rfl,rfl⟩
  exact raw_ok h.budget h.resolution h.tables.2.1 aux ht.sums x l (Nat.succ_pos _)
    (hr.trans_le (Nat.sqrt_le_self n))

theorem tagA_ok (s : Mem) (ht : Tables m d n S) (hr : r < n.sqrt) :
    Runs m (push (tagRegs s d n S) r) B 45 (inputTag S (r+1)) tagA := by
  have e := small_raw h s ht hr
  have u := lit_ok m (push (tagRegs s d n S) r) (Nat.zero_le B)
  have a := label_ok h.budget e u u h.resolution (by omega) (hr.trans_le (Nat.sqrt_le_self n))
    (Nat.zero_le _)
  rw [Nat.zero_add] at a
  exact a

theorem tagC_ok (s : Mem) (ht : Tables m d n S) (hr : r < n.sqrt) :
    Runs m (push (tagRegs s d n S) r) B 45 (outputTag n S (r+1)) tagC := by
  let u := push (tagRegs s d n S) r
  have e := small_raw h s ht hr
  have cap := (space_four n S).trans h.budget
  have ht := threshold_le n S
  have hn := raw_le h.resolution h.input (le_refl n)
  have a := slot_ok m 4 (s:=u) (x:=16*cutoff n S) rfl (show 16*cutoff n S ≤ B by omega)
  have c := slot_ok m 3 (s:=u) (x:=raw S n) rfl (show raw S n ≤ B by omega)
  exact label_ok h.budget e a c h.resolution (by omega) (hr.trans_le (Nat.sqrt_le_self n)) le_rfl

omit h in
theorem tables_left (ht : Tables m d n S) {v : Mem} {a i : ℕ}
    (hk : Keeps a i m v) (hl : tagsAt d n S ≤ a) : Tables v d n S := by
  unfold tagsAt at hl
  exact ⟨ht.logs.left hk (by unfold sumsAt at *; omega),ht.sums.left hk hl⟩

theorem write_tags (s : Mem) (ht : Tables m d n S) :
    ∃ w, Cmd.Runs m (tagRegs s d n S) B (6+104*n.sqrt) w writeTags ∧
      Keeps (tagsAt d n S) (n.sqrt+n.sqrt) m w ∧ Tags w d n S := by
  let u := tagRegs s d n S
  have hl := h.tables.2.2
  have hu := h.array
  unfold endTags at hu
  obtain ⟨v,hv,hk,ha⟩ := stream_data (m:=m) (s:=u) (i:=1) (j:=8) (e:=tagA) (t:=45)
    hl rfl rfl (fun i => inputTag S (i+1))
    (fun i hi w hw _ => tagA_ok h s (tables_left ht hw le_rfl) hi)
  have ht' := tables_left ht hk le_rfl
  obtain ⟨w,hw,hk',hc⟩ := stream_data (m:=v) (s:=u) (i:=0) (j:=8) (e:=tagC) (t:=45)
    hu rfl rfl (fun i => outputTag n S (i+1))
    (fun i hi v' hw _ => tagC_ok h s (tables_left ht' hw (Nat.le_add_right ..)) hi)
  exact ⟨w,(Cmd.seq_ok hv hw).mono (by omega),hk.adjacent hk',ha.left hk' le_rfl,hc⟩

end BSV2.RAM.Lookup
