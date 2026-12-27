import BSV2.Combinators
import BSV2.BoundaryTables

/-! Bit-level packing for a vector of residues and an exact binary table lookup. -/
namespace BSV2.Packed
open Boundary
variable {b h : ℕ} [NeZero b]

abbrev Lane (b h : ℕ) := Fin (lanes b h)
abbrev Vec (b h : ℕ) := Lane b h → ZMod b
abbrev Slice (b h : ℕ) := Slots (lanes b h) (slotBits b)
abbrev Block (b h : ℕ) := Word (lanes b h * slotBits b)

def digits (x : Vec b h) : Slice b h :=
  fun j => ⟨(x j).val, (ZMod.val_lt _).trans_le (slot_valid b)⟩

def values (x : Slice b h) : Vec b h := fun j => (x j).val

theorem values_digits (x : Vec b h) : values (digits x) = x :=
  funext fun j => ZMod.natCast_zmod_val (x j)

def writeVec (x : Vec b h) : Block b h := Word.pack (digits x)
def readVec (x : Block b h) : Vec b h := values (Word.unpack _ _ x)

theorem roundtrip (x : Vec b h) : readVec (writeVec x) = x := by
  rw [readVec,writeVec, Word.unpack_pack,values_digits]

def row (f : ZMod b → ZMod b → ZMod b) (q : PairKey b h) : Block b h :=
  writeVec (fun j => f (values q.1 j) (values q.2 j))

/-- The two arguments occupy adjacent bit fields of a single table index. -/
def table (h : ℕ) (f : ZMod b → ZMod b → ZMod b) :=
  cache (decodePair b h) (row f)

theorem table_size (h : ℕ) (f : ZMod b → ZMod b → ZMod b) :
    (table h f).size = 2^pairBits b h := cache_size ..

def op (f : ZMod b → ZMod b → ZMod b) (x y : Block b h) : Block b h :=
  (table h f)[(Word.join x y).val]'(by rw [table_size]; exact (Word.join x y).isLt)

theorem op_eq (f : ZMod b → ZMod b → ZMod b) (x y : Vec b h) :
    op f (writeVec x) (writeVec y) = writeVec (fun j => f (x j) (y j)) := by
  have he := pair_lookup b h (row f) (digits x,digits y)
  exact he.trans (by simp only [row,values_digits])

def add (x y : Block b h) := op (· + ·) x y
def mul (x y : Block b h) := op (· * ·) x y

@[simp] theorem add_eq (x y : Vec b h) :
    add (writeVec x) (writeVec y) = writeVec (x+y) := op_eq (· + ·) _ _

@[simp] theorem mul_eq (x y : Vec b h) :
    mul (writeVec x) (writeVec y) = writeVec (x*y) := op_eq (· * ·) _ _

omit [NeZero b] in
theorem bits (hb : 2 ≤ b) (hw : 8*slotBits b ≤ h) (x y : Block b h) :
    (Word.join x y).val < 2^(h/4) :=
  (Word.join x y).isLt.trans_le (Nat.pow_le_pow_right (by decide) (pairBits_le hb hw))

theorem tables_fit (hb : 2 ≤ b) (hw : 8*slotBits b ≤ h) :
    (table h (fun x y : ZMod b => x+y)).size +
    (table h (fun x y : ZMod b => x*y)).size ≤ 2 * 2^(h/4) := by
  rw [table_size,table_size,← two_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (pairBits_le hb hw))

end BSV2.Packed

namespace BSV2.Net
variable {R S I O : Type} [CommRing R] [CommRing S]

def specialize {I : Type} (P : Net R I O) (φ : R →+* S) : Net S I O :=
  match P with
  | .finish f => .finish f
  | .gate g p => .gate ⟨φ g.a,g.left,φ g.b,g.right⟩ (p.specialize φ)

@[simp] theorem size_specialize (P : Net R I O) (φ : R →+* S) :
    (P.specialize φ).size = P.size := by
  induction P with
  | finish => rfl
  | gate g p ih => rw [specialize,size,size,ih]

theorem read_map (φ : R →+* S) (x : I → R) (i : Option I) :
    read (φ ∘ x) i = φ (read x i) := by cases i <;> simp

theorem run_specialize (P : Net R I O) (φ : R →+* S) (x : I → R) :
    (P.specialize φ).run (φ ∘ x) = φ ∘ P.run x := by
  induction P with
  | finish f => exact funext (fun i => read_map φ x (f i))
  | gate g p ih =>
    rw [specialize,run,run,← ih]
    congr 1
    funext i
    cases i <;> simp [Gate.run,read_map]

def broadcast {R J : Type} [CommRing R] : R →+* (J → R) where
  toFun a _ := a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def lane {R J : Type} [CommRing R] (j : J) : (J → R) →+* R where
  toFun a := a j
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem at_broadcast {J : Type} (P : Net R I O) (j : J) :
    (P.specialize (broadcast (J:=J))).specialize (lane j) = P := by
  induction P with
  | finish => rfl
  | gate g p ih => rw [specialize,specialize,ih]; rfl

theorem run_broadcast {J : Type} (P : Net R I O) (x : I → J → R) (o : O) (j : J) :
    (P.specialize broadcast).run x o j = P.run (fun i => x i j) o := by
  have hh := (P.specialize broadcast).run_specialize (lane j) x
  rw [at_broadcast] at hh
  exact congrFun hh.symm o

end BSV2.Net

