import BSV2.BundlePost

/-! At a positive rank the old word is read twice. Its address is
strictly above both destinations, so the second read is still valid. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
variable {n b d a f v i B : ℕ} {m s w : Mem}

def dispatch : Cmd :=
  .seq (postCell (reg 10) lowerLoc (op .shr (load thisLoc) (op .mul (reg 12) jumpE)))
    (.seq (postCell (reg 10) upperLoc (load thisLoc)) (.store thisLoc (lit 0)))

def reducer (n b f : ℕ) (m : Mem) :=
  ArrayAt m f (packetLimit n) (Radix.trim (base n) b)

theorem Cursor.renew (h : Cursor n b d a f v i B m s)
    (hp : Factors.Complete w d n 0 n.sqrt) : Cursor n b d a f v i B w s :=
  { h with book := hp _ h.good.pos (mem_initial.mp h.good.1).2 }

theorem dispatch_ok (h : Cursor n b d a f v (i+1) B m s) (he : f+packetLimit n ≤ a)
    (hp : Factors.Complete m d n 0 n.sqrt) (hf : reducer n b f m) (ha : Account b n a m) :
    Cmd.Runs m s B 155 (transfer b n a v i m) dispatch ∧
    Keeps a (capacity n) m (transfer b n a v i m) := by
  let x := m (location a n v (i+1))
  let w := post b n a (lower v i) (down v i) (splitWord n v i x) m
  let y := post b n a v i x w
  have l := h.room.large
  have hv := h.good
  have hx := ha _ _ hv
  have eb := he.trans ((Nat.le_add_right ..).trans h.room.area)
  have xb : x ≤ B := hx.1.le.trans ((Nat.le_add_left ..).trans eb)
  have X := load_ok (h.address h.V h.R hv) xb
  have J := right_ok X h.reverse_shift
  rw [Nat.shiftRight_eq_div_pow,pow_mul] at J
  have L := post_ok l ha hv.down eb hf h.lowerRun J
    (slot_ok _ _ h.input h.room.input) (hx.right (jump n v i))
  have hw : Keeps a (capacity n) m w := post_keeps hv.down a b (splitWord n v i x) m
  have yw : Keeps a (capacity n) w y := post_keeps hv.prev a b x w
  have hh := h.renew (Preparation.complete_left hp (Nat.sqrt_le_self _) hw h.room.factors)
  have hh' := h.renew (Preparation.complete_left hp (Nat.sqrt_le_self _) (hw.trans yw) h.room.factors)
  have hx' : w (location a n v (i+1)) = x := ite_eq_right (lower_before hv (a:=a)).ne'
  have X' := read_ok (hh.address hh.V hh.R hv) hx' xb
  have ha' : Account b n a w := (ha.posted l hv.down (hx.right (jump n v i))).1
  have U := post_ok l ha' hv.prev eb (ArrayAt.left hf hw he) hh.upper X'
    (slot_ok _ _ hh.input h.room.input) hx
  have Z := Cmd.store_ok (hh'.address hh'.V hh'.R hv) (lit_ok _ _ (Nat.zero_le _))
  exact ⟨Cmd.seq_ok L (Cmd.seq_ok U Z),
    (hw.trans yw).trans (Keeps.write_at (hv.location a).1 (hv.location a).2 _)⟩

end BSV2.RAM.Prefix
