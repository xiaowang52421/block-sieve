import BSV2.BoundarySizes

/-!
Explicit local keys, mixed-width bitfields, lookup correctness and enumeration
counts. All bit lengths below are natural numbers, not set cardinalities used
as a proxy for an unavailable encoder.
-/
namespace BSV2.Boundary

open Finset

abbrev Word (bits : ℕ) := Fin (2^bits)
abbrev Slots (size width : ℕ) := Fin size → Word width

namespace Word

variable {a b : ℕ}

def join (x : Word a) (y : Word b) : Word (a+b) :=
  ⟨x.val + 2^a*y.val, by
    have hl := x.isLt
    have hu := Nat.mul_le_mul_left (2^a) (show y.val+1 ≤ 2^b from y.isLt)
    rw [Nat.mul_succ] at hu
    rw [pow_add]
    omega⟩

def low (a b : ℕ) (z : Word (a+b)) : Word a :=
  ⟨z.val % 2^a,Nat.mod_lt _ (by positivity)⟩

def high (a b : ℕ) (z : Word (a+b)) : Word b :=
  ⟨z.val / 2^a,Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact z.isLt)⟩

theorem low_join (x : Word a) (y : Word b) : low a b (join x y) = x := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt x.isLt)

theorem high_join (x : Word a) (y : Word b) : high a b (join x y) = y := by
  apply Fin.ext
  exact (Nat.add_mul_div_left x.val y.val (by positivity : 0 < 2^a)).trans
    (by rw [Nat.div_eq_of_lt x.isLt,zero_add])

theorem join_low_high (a b : ℕ) (z : Word (a+b)) : join (low a b z) (high a b z) = z := by
  exact Fin.ext (Nat.mod_add_div z.val (2^a))

/-- Least-significant coefficient first. -/
def digits (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x + base * digits base xs

theorem digits_lt {base : ℕ} (xs : List ℕ) (hx : ∀ x ∈ xs, x < base) :
    digits base xs < base^xs.length := by
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    have ht := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hx0 := hx x (by simp)
    have h1 := Nat.mul_le_mul_left base (show digits base xs + 1 ≤ base^xs.length from ht)
    rw [Nat.mul_succ] at h1
    rw [digits, List.length_cons, pow_succ', Nat.add_comm]
    omega

theorem digit_at {base : ℕ} (hn : 0 < base) (xs : List ℕ) (hx : ∀ x ∈ xs, x < base)
    (i : ℕ) (hi : i < xs.length) :
    (digits base xs / base^i) % base = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    have hxs : ∀ y ∈ xs, y < base := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    cases i with
    | zero =>
      rw [digits,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx0]
      rfl
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      rw [digits,pow_succ',← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
          Nat.div_eq_of_lt hx0,zero_add,ih hxs i hi']
      rfl

def pack (x : Slots a b) : Word (a*b) :=
  ⟨digits (2^b) (List.ofFn fun i => (x i).val), by
    have h := digits_lt (base:=2^b)
      (List.ofFn fun i => (x i).val) (by
        intro v hv
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
        exact (x i).isLt)
    rw [List.length_ofFn, ← pow_mul, mul_comm] at h
    exact h⟩

def unpack (a b : ℕ) (x : Word (a*b)) : Slots a b :=
  fun i => ⟨(x.val/(2^b)^i.val)%2^b,Nat.mod_lt _ (by positivity)⟩

theorem unpack_pack (x : Slots a b) : unpack a b (pack x) = x := by
  funext i
  apply Fin.ext
  have h := digit_at (by positivity : 0 < 2^b) (List.ofFn fun j => (x j).val) (by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact (x j).isLt) i.val (by simp)
  rw [List.getElem_ofFn] at h
  exact h

end Word

/-- 30 ell prime exponents, 8 indices or labels, and 4 vectors of tagged slots.
Inactive entries are padded with zeros. Exponents do not include the primes. -/
abbrev PacketKey (b H ell : ℕ) :=
  (Slots (30*ell) (ell+7) × Slots 8 (64*ell)) ×
    Slots (4*(stride ell*packetCap H ell)) (slotBits b+6)

abbrev PairKey (b H : ℕ) :=
  Slots (lanes b H) (slotBits b) × Slots (lanes b H) (slotBits b)

def pairBits (b H : ℕ) := lanes b H * slotBits b + lanes b H * slotBits b

variable {n m W H ell b : ℕ}

def encodePacket (b H ell : ℕ) (x : PacketKey b H ell) : Word (packetBits b H ell) :=
  Word.join (Word.join (Word.pack x.1.1) (Word.pack x.1.2)) (Word.pack x.2)

def decodePacket (b H ell : ℕ) (z : Word (packetBits b H ell)) : PacketKey b H ell :=
  let body := 4 * (stride ell*packetCap H ell) * (slotBits b + 6)
  let hdr := Word.low (headerBits ell) body z
  ((Word.unpack (30*ell) (ell+7) (Word.low _ _ hdr),
    Word.unpack 8 (64*ell) (Word.high _ _ hdr)),
    Word.unpack _ _ (Word.high (headerBits ell) body z))

theorem packet_roundtrip (b H ell : ℕ) (x : PacketKey b H ell) :
    decodePacket b H ell (encodePacket b H ell x) = x := by
  simp only [decodePacket, encodePacket, headerBits, Word.low_join, Word.high_join, Word.unpack_pack]

def encodePair (b H : ℕ) (x : PairKey b H) : Word (pairBits b H) :=
  Word.join (Word.pack x.1) (Word.pack x.2)

def decodePair (b H : ℕ) (z : Word (pairBits b H)) : PairKey b H :=
  (Word.unpack _ _ (Word.low _ _ z), Word.unpack _ _ (Word.high _ _ z))

theorem pair_roundtrip (b H : ℕ) (x : PairKey b H) :
    decodePair b H (encodePair b H x) = x := by
  simp only [decodePair,encodePair,Word.low_join,Word.high_join,Word.unpack_pack]

theorem pairBits_le (hb : 2 ≤ b) (hsize : 8*slotBits b ≤ H) :
    pairBits b H ≤ H/4 := by
  rw [pairBits, ← two_mul, ← mul_assoc]
  exact packed_pair_bits hb hsize

/-- Explicitly build all rows, not just those touched by a particular input. -/
def cache {α β : Type} {w : ℕ} (decode : Word w → α) (f : α → β) : Array β :=
  Array.ofFn (fun z => f (decode z))

theorem cache_size {α β : Type} {w : ℕ} (decode : Word w → α) (f : α → β) :
    (cache decode f).size = 2^w := Array.size_ofFn

theorem cache_lookup {α β : Type} {w : ℕ} (encode : α → Word w)
    (decode : Word w → α) (h : ∀ x, decode (encode x) = x) (f : α → β) (x : α) :
    (cache decode f)[(encode x).val]'(by rw [cache_size]; exact (encode x).isLt) = f x := by
  unfold cache
  rw [Array.getElem_ofFn]
  exact congrArg f (h x)

theorem packet_lookup {β : Type} (b H ell : ℕ) (f : PacketKey b H ell → β)
    (x : PacketKey b H ell) :
    (cache (decodePacket b H ell) f)[(encodePacket b H ell x).val]'(by
      rw [cache_size]; exact (encodePacket b H ell x).isLt) = f x :=
  cache_lookup (encodePacket b H ell) _ (packet_roundtrip b H ell) _ _

theorem pair_lookup {β : Type} (b H : ℕ) (f : PairKey b H → β)
    (x : PairKey b H) :
    (cache (decodePair b H) f)[(encodePair b H x).val]'(by
      rw [cache_size]; exact (encodePair b H x).isLt) = f x :=
  cache_lookup (encodePair b H) _ (pair_roundtrip b H) _ _

/-- One residue accompanied by a six-bit tag. -/
def tagged {b : ℕ} (x : Fin b) (r : Fin 64) : Word (slotBits b+6) :=
  Word.join (a:=slotBits b) (b:=6) ⟨x.val,x.val_lt_of_le (slot_valid b)⟩ r

theorem tagged_value (x : Fin b) (r : Fin 64) :
    (Word.low (slotBits b) 6 (tagged x r)).val = x.val := by
  rw [tagged,Word.low_join]

theorem tagged_phase (x : Fin b) (r : Fin 64) :
    Word.high (slotBits b) 6 (tagged x r) = r := by
  rw [tagged,Word.high_join]

def exponents (v : ℕ) : List ℕ := (v.primeFactors.sort (· ≤ ·)).map (v.factorization ·)

theorem exponent_list_fits {v : ℕ} (hell : ell = Nat.clog 2 H + 1)
    (hv : v ∈ regular n m W H ell) :
    (exponents v).length ≤ 30*ell ∧ ∀ a ∈ exponents v, a < 2^(ell+7) := by
  constructor
  · simpa [exponents] using regular_distinct_le hell hv
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact ((mem_regular.mp hv).2.2 p ((mem_sort _).mp hp)).trans_lt (exponent_fits _)

/-- An index covering every input or output offset of the row polynomial,
including the two-fold product, fits one of the eight header fields. -/
theorem offset_fits {v j : ℕ} (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hv : v ∈ regular n m W H ell) (hj : j ≤ 2 * operandLength ell v) :
    j < 2^(64*ell) := by
  exact (hj.trans (Nat.mul_le_mul_left 2 (bucket_cover ..))).trans_lt
    (index_fits hell he hv)

/-- Cost of an explicit full row loop, for any nonnegative body toll. -/
def fillCost (w : ℕ) (f : Word w → ℕ) : ℕ := ∑ i : Word w, f i

theorem fillCost_le {w d : ℕ} (hH : H = Nat.log 2 m + 1) (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hd : d ≤ ell) (hw : w ≤ H/4)
    (f : Word w → ℕ) (hf : ∀ i, f i ≤ H^d) :
    H * fillCost w f ≤ m := by
  have hsum : fillCost w f ≤ 2^w * H^d := by
    calc
      _ ≤ ∑ _i : Word w, H^d := sum_le_sum fun i _ => hf i
      _ = _ := by simp [Word, smul_eq_mul]
  exact (Nat.mul_le_mul_left H (hsum.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)))).trans
    (preparation_le hH hell he hd)

/-- Entry-level loop counts. They include all 8 control fields, a rectangular
scan of all exponent values, four packed vectors and four position-by-position
mixed-radix scans, plus an arithmetic pass through a whole pair of words. -/
def entryVisits (b H ell : ℕ) : ℕ :=
  8 + (30*ell)*(80*ell+1) + 4*(stride ell * packetCap H ell) +
      4*(packetCap H ell*(30*ell+1)) + 2*lanes b H

/-- A conservative allocation of H² bit operations at each visited field. -/
def entryBudget (b H ell : ℕ) := entryVisits b H ell * H^2

def tableFillWork (b H ell : ℕ) : ℕ :=
  fillCost (pairBits b H) (fun _ => entryBudget b H ell) +
    fillCost (packetBits b H ell) (fun _ => entryBudget b H ell)

theorem entryVisits_le (hb : 2 ≤ b) (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hp : 300000*(slotBits b+6) ≤ ell^4) :
    entryVisits b H ell ≤ H^3 := by
  have hbig := big_height hell he
  have h8 := ell_power_le_height hell he
  have h1 : 30*ell ≤ H := by
    have h' : 30*ell ≤ ell^8 := by
      calc
        _ ≤ ell^7*ell := Nat.mul_le_mul_right _ ((by decide : 30 ≤ 64^7).trans
          (Nat.pow_le_pow_left he 7))
        _ = _ := (pow_succ _ 7).symm
    exact h'.trans h8
  have h2 : 80*ell+1 ≤ H := by
    have h' : 81*ell ≤ ell^8 := by
      calc
        _ ≤ ell^7*ell := Nat.mul_le_mul_right _ ((by decide : 81 ≤ 64^7).trans
          (Nat.pow_le_pow_left he 7))
        _ = _ := (pow_succ _ 7).symm
    omega
  have h3 : 4*(stride ell * packetCap H ell) ≤ H := by
    have hi := packetBits_le hell he hp
    have hh := Nat.le_mul_of_pos_right (4*(stride ell * packetCap H ell))
      (show 0 < slotBits b + 6 by omega)
    unfold packetBits at hi
    omega
  have h4 : packetCap H ell ≤ H := Nat.div_le_self _ _
  have h5 := lanes_le_height hb (bit_capacity hell he hp)
  have ha := Nat.mul_le_mul h1 h2
  have ht := Nat.mul_le_mul h4 (by omega : 30*ell+1 ≤ H)
  have hq := Nat.mul_le_mul_right (H^2) (by omega : 16 ≤ H)
  unfold entryVisits
  nlinarith

theorem entryBudget_le (hb : 2 ≤ b) (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hp : 300000*(slotBits b+6) ≤ ell^4) :
    entryBudget b H ell ≤ H^5 := by
  rw [show H^5 = H^3 * H^2 from pow_add H 3 2]
  exact Nat.mul_le_mul_right _ (entryVisits_le hb hell he hp)

theorem tableFillWork_le (hb : 2 ≤ b) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hp : 300000*(slotBits b+6) ≤ ell^4) : H*tableFillWork b H ell ≤ 2*m := by
  have hentry := entryBudget_le hb hell he hp
  have hpair := pairBits_le hb (bit_capacity hell he hp)
  have hpack : packetBits b H ell ≤ H/4 := (packetBits_le hell he hp).trans (by omega)
  rw [tableFillWork,mul_add,two_mul m]
  exact Nat.add_le_add
    (fillCost_le hH hell he (by omega : 5 ≤ ell) hpair _ (fun _ => hentry))
    (fillCost_le hH hell he (by omega : 5 ≤ ell) hpack _ (fun _ => hentry))

end BSV2.Boundary
