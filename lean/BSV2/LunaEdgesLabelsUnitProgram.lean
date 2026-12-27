import BSV2.LunaEdgesLabelsUnitQuery
import BSV2.UnitStepStandalone

/-! One fixed program handles table construction and both label queries. The
first register selects the operation and the other four carry its arguments. -/
namespace BSV2.RAM.Lookup.UnitLabels
open Grid Expr Machine Machine.UnitStep FiniteWords
variable {n d S x K R : ℕ} {m : Mem}

def args (mode x S d n : ℕ) : Mem := frame 0 [mode,x,S,d,n]
def query (e : Expr) : Cmd := .store (address 3) e
def program : Cmd :=
  .branch (.reg 0)
    (.branch (.op .eq (.reg 0) (.lit 1))
      (query (midInputTagE 1 2 3)) (query (midOutputTagE 1 2 3 4)))
    (midHeader 4 3)

private theorem mode_ok (m : Mem) (mode x S d n B : ℕ) (h : mode ≤ B) :
    Expr.Runs m (args mode x S d n) B 1 mode (.reg 0) :=
  slot_ok m 0 rfl h

private theorem eq_mode_ok (m : Mem) (mode x S d n B : ℕ) (h : mode ≤ B) (hB : 1 ≤ B) :
    Expr.Runs m (args mode x S d n) B 3 (if mode = 1 then 1 else 0)
      (.op .eq (.reg 0) (.lit 1)) :=
  eq_ok (mode_ok m mode x S d n B h) (lit_ok m _ hB) hB

private theorem query_ok {e : Expr} {t z B : ℕ} (mode : ℕ)
    (h : MidReady m d n) (hb : d+labelSpace n ≤ B)
    (he : Expr.Runs m (args mode x S d n) B t z e) :
    Cmd.Runs m (args mode x S d n) B (12+(t+1))
      (write m (d+labelSpace n) z) (query e) := by
  exact Cmd.store_ok (address_ok h (show args mode x S d n 3 = d from rfl) hb) he

private theorem header_ok (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2)
    (hb : (n+2)^60 ≤ B) :
    ∃ z, Cmd.Runs m (args 0 0 0 d n) B (midHeaderTime n+2) z program ∧
      Keeps d (labelSpace n) m z ∧ MidReady z d n := by
  have hp : 0 < n := Nat.sqrt_pos.mp (by omega)
  obtain ⟨hB,ha,hc⟩ := label_room hn hd hb
  have h6 : (midSize n+2)^6 ≤ B :=
    (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 30)).trans hc
  obtain ⟨z,hz,hk,hz'⟩ := mid_header_ok (n:=n) (d:=d) (i:=4) (j:=3) m
    (s:=args 0 0 0 d n) rfl rfl hp hB ha h6
  refine ⟨z,?_,hk,hz'⟩
  have hmode := mode_ok m 0 0 0 d n B (by omega)
  exact (Cmd.no_ok hmode _ hz).mono (by omega)

private theorem input_ok (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2)
    (hs : 32 ≤ S) (hs' : S ≤ n.sqrt) (hx : 0 < x) (hx' : x ≤ n.sqrt)
    (h : MidReady m d n) (hb : (n+2)^60 ≤ B) :
    Cmd.Runs m (args 1 x S d n) B 293
      (write m (d+labelSpace n) ((concreteMidLabels n S hs hs').A x)) program := by
  obtain ⟨hB,ha,hc⟩ := label_room hn hd hb
  have hroom : d+labelSpace n ≤ B := by unfold labelSpace; omega
  have he := midInputTag_ok (i:=1) (j:=2) (l:=3) m (args 1 x S d n)
    hs hs' hx hx' ha hc h rfl rfl rfl
  have hq := query_ok 1 h hroom he
  have hmode := mode_ok m 1 x S d n B (by omega)
  have heq := eq_mode_ok m 1 x S d n B (by omega) (by omega)
  have hi := Cmd.yes_ok heq (by decide : (if 1=1 then 1 else 0) ≠ 0) hq
    (query (midOutputTagE 1 2 3 4))
  exact (Cmd.yes_ok hmode (by decide : (1:ℕ) ≠ 0) hi _).mono (by decide)

private theorem output_ok (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2)
    (hs : 32 ≤ S) (hs' : S ≤ n.sqrt) (hx : 0 < x) (hx' : x ≤ n.sqrt)
    (h : MidReady m d n) (hb : (n+2)^60 ≤ B) :
    Cmd.Runs m (args 2 x S d n) B 574
      (write m (d+labelSpace n) ((concreteMidLabels n S hs hs').C x)) program := by
  obtain ⟨hB,ha,hc⟩ := label_room hn hd hb
  have hroom : d+labelSpace n ≤ B := by unfold labelSpace; omega
  have he := midOutputTag_ok (i:=1) (j:=2) (l:=3) (v:=4) m (args 2 x S d n)
    hs hs' hx hx' ha hc h rfl rfl rfl rfl
  have hq := query_ok 2 h hroom he
  have hmode := mode_ok m 2 x S d n B (by omega)
  have heq := eq_mode_ok m 2 x S d n B (by omega) (by omega)
  have hi := Cmd.no_ok heq (query (midInputTagE 1 2 3)) hq
  exact (Cmd.yes_ok hmode (by decide : (2:ℕ) ≠ 0) hi _).mono (by decide)

theorem run_header (hk : 60 ≤ K) (hr : Machine.slots (Machine.compile program) ≤ R)
    (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (w : Data (wordSize n K) R)
    (hw : ∀ i : Fin R, (w.regs i).val = args 0 0 0 d n i.val) :
    ∃ a ≤ 160*(midHeaderTime n+2), ∃ v, StopsAfter (Machine.compile program) w v a ∧
      Keeps d (labelSpace n) (liftMem w.mem) (liftMem v.mem) ∧
      MidReady (liftMem v.mem) d n := by
  have hb0 : (n+2)^60 ≤ labelBits n := Nat.le_sub_one_of_lt (word_fits n (by decide))
  obtain ⟨z,hz,hkz,hz'⟩ := header_ok (m:=liftMem w.mem) hn hd hb0
  have he := hz.expand (bits_bound n hk)
  obtain ⟨a,ha,v,hv,hout,_⟩ := execute_memory (q:=program) (bits:=wordBits n K)
    (modulus_lt_word n K 5 (by omega)) hr hw he
  exact ⟨a,ha,v,hv,by rw [hout]; exact hkz,by rw [hout]; exact hz'⟩

theorem run_input (hk : 60 ≤ K) (hr : Machine.slots (Machine.compile program) ≤ R)
    (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (hs : 32 ≤ S) (hs' : S ≤ n.sqrt)
    (hx : 0 < x) (hx' : x ≤ n.sqrt) (w : Data (wordSize n K) R)
    (hw : ∀ i : Fin R, (w.regs i).val = args 1 x S d n i.val)
    (hm : MidReady (liftMem w.mem) d n) :
    ∃ a ≤ 160*293, ∃ v, StopsAfter (Machine.compile program) w v a ∧
      liftMem v.mem = write (liftMem w.mem) (d+labelSpace n)
        ((concreteMidLabels n S hs hs').A x) := by
  have hb0 : (n+2)^60 ≤ labelBits n := Nat.le_sub_one_of_lt (word_fits n (by decide))
  have he := (input_ok hn hd hs hs' hx hx' hm hb0).expand (bits_bound n hk)
  obtain ⟨a,ha,v,hv,hout,_⟩ := execute_memory (q:=program) (bits:=wordBits n K)
    (modulus_lt_word n K 5 (by omega)) hr hw he
  exact ⟨a,ha,v,hv,hout⟩

theorem run_output (hk : 60 ≤ K) (hr : Machine.slots (Machine.compile program) ≤ R)
    (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (hs : 32 ≤ S) (hs' : S ≤ n.sqrt)
    (hx : 0 < x) (hx' : x ≤ n.sqrt) (w : Data (wordSize n K) R)
    (hw : ∀ i : Fin R, (w.regs i).val = args 2 x S d n i.val)
    (hm : MidReady (liftMem w.mem) d n) :
    ∃ a ≤ 160*574, ∃ v, StopsAfter (Machine.compile program) w v a ∧
      liftMem v.mem = write (liftMem w.mem) (d+labelSpace n)
        ((concreteMidLabels n S hs hs').C x) := by
  have hb0 : (n+2)^60 ≤ labelBits n := Nat.le_sub_one_of_lt (word_fits n (by decide))
  have he := (output_ok hn hd hs hs' hx hx' hm hb0).expand (bits_bound n hk)
  obtain ⟨a,ha,v,hv,hout,_⟩ := execute_memory (q:=program) (bits:=wordBits n K)
    (modulus_lt_word n K 5 (by omega)) hr hw he
  exact ⟨a,ha,v,hv,hout⟩

end BSV2.RAM.Lookup.UnitLabels

