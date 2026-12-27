import BSV2.LunaEdgesLabelsUnit

/-! Unit-step queries on the resident label table, and reachable input registers. -/
namespace BSV2.RAM.Lookup.UnitLabels
open Grid Expr Machine Machine.UnitStep FiniteWords
variable {n d S x K R : ℕ}

private theorem query_run {e : Expr} {t z : ℕ} (hk : 60 ≤ K) (hr : Machine.slots (Machine.compile
    (Cmd.store (address 2) e)) ≤ R) (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2)
    (w : Data (wordSize n K) R)
    (hw : ∀ i : Fin R, (w.regs i).val = frame 0 [x,S,d,n] i.val)
    (h : MidReady (liftMem w.mem) d n)
    (he : Expr.Runs (liftMem w.mem) (frame 0 [x,S,d,n]) (2^wordBits n K-1) t z e) :
    ∃ a ≤ 160*(12+(t+1)), ∃ v,
      StopsAfter (Machine.compile (Cmd.store (address 2) e)) w v a ∧
      liftMem v.mem = write (liftMem w.mem) (d+labelSpace n) z := by
  have hb0 : (n+2)^60 ≤ labelBits n := Nat.le_sub_one_of_lt (word_fits n (by decide))
  obtain ⟨_,ha,_⟩ := label_room hn hd hb0
  have hb : d+labelSpace n ≤ 2^wordBits n K-1 := by
    have hh := ha.trans (bits_bound n hk)
    unfold labelSpace
    omega
  have haddr := address_ok h (show frame 0 [x,S,d,n] 2 = d from rfl) hb
  have hcmd := Cmd.store_ok haddr he
  obtain ⟨a,ha',v,hv,hout,_⟩ := execute_memory
    (q:=Cmd.store (address 2) e) (bits:=wordBits n K)
    (modulus_lt_word n K 5 (by omega)) hr hw hcmd
  exact ⟨a,ha',v,hv,hout⟩

theorem input_run (hk : 60 ≤ K) (hr : Machine.slots (Machine.compile input) ≤ R)
    (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (hs : 32 ≤ S) (hs' : S ≤ n.sqrt)
    (hx : 0 < x) (hx' : x ≤ n.sqrt)
    (w : Data (wordSize n K) R)
    (hw : ∀ i : Fin R, (w.regs i).val = frame 0 [x,S,d,n] i.val)
    (h : MidReady (liftMem w.mem) d n) :
    ∃ a ≤ 160*287, ∃ v, StopsAfter (Machine.compile input) w v a ∧
      liftMem v.mem = write (liftMem w.mem) (d+labelSpace n)
        ((concreteMidLabels n S hs hs').A x) := by
  have hb0 : (n+2)^60 ≤ labelBits n := Nat.le_sub_one_of_lt (word_fits n (by decide))
  obtain ⟨_,ha,hb⟩ := label_room hn hd hb0
  have he := midInputTag_ok (i:=0) (j:=1) (l:=2) (liftMem w.mem) (frame 0 [x,S,d,n]) hs hs' hx hx'
    (ha.trans (bits_bound n hk)) (hb.trans (bits_bound n hk)) h rfl rfl rfl
  exact query_run hk hr hn hd w hw h he

theorem output_run (hk : 60 ≤ K) (hr : Machine.slots (Machine.compile output) ≤ R)
    (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (hs : 32 ≤ S) (hs' : S ≤ n.sqrt)
    (hx : 0 < x) (hx' : x ≤ n.sqrt)
    (w : Data (wordSize n K) R)
    (hw : ∀ i : Fin R, (w.regs i).val = frame 0 [x,S,d,n] i.val)
    (h : MidReady (liftMem w.mem) d n) :
    ∃ a ≤ 160*568, ∃ v, StopsAfter (Machine.compile output) w v a ∧
      liftMem v.mem = write (liftMem w.mem) (d+labelSpace n)
        ((concreteMidLabels n S hs hs').C x) := by
  have hb0 : (n+2)^60 ≤ labelBits n := Nat.le_sub_one_of_lt (word_fits n (by decide))
  obtain ⟨_,ha,hb⟩ := label_room hn hd hb0
  have he := midOutputTag_ok (i:=0) (j:=1) (l:=2) (v:=3) (liftMem w.mem) (frame 0 [x,S,d,n]) hs hs' hx hx'
    (ha.trans (bits_bound n hk)) (hb.trans (bits_bound n hk)) h rfl rfl rfl rfl
  exact query_run hk hr hn hd w hw h he

theorem registers {bits R : ℕ} (mem : WMem (2^bits)) (xs : List ℕ)
    (hr : xs.length ≤ R) (hx : ∀ x ∈ xs, x < 2^bits) :
    ∃ w : Data (2^bits) R, w.mem = mem ∧
      ∀ i : Fin R, (w.regs i).val = frame 0 xs i.val := by
  obtain ⟨u,_,_,hu⟩ := initial_exists hr hx
  exact ⟨⟨mem,u.regs⟩,rfl,hu⟩

end BSV2.RAM.Lookup.UnitLabels


