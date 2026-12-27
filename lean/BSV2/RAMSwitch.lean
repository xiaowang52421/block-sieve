import BSV2.RAMRadixFour
import BSV2.RAMTileFill
import BSV2.Unstripe

/-! Tile order is level, row group, frequency group, basis coefficient.
The two destination formats omit the unused outer words of a partial tile. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary
variable {b n S : ℕ} {P : Layout S}

abbrev width (b n : ℕ) := lanes b (H n)
abbrev depth (b n : ℕ) := laneExp b (H n)
def lines (b n : ℕ) (P : Layout S) := chunks P.r (width b n)
def groups (b n : ℕ) (P : Layout S) := chunks P.N (width b n)
def tiles (b n : ℕ) (P : Layout S) := (H n+3)*lines b n P*groups b n P*P.e
def area (b n : ℕ) (P : Layout S) := tiles b n P * Tile.cellSize (depth b n)
def bands (b n : ℕ) (P : Layout S) := groups b n P*P.len n*P.e
abbrev Box (b n : ℕ) (P : Layout S) := Axis4 (H n+3) (lines b n P) (groups b n P) P.e
abbrev Data (b n : ℕ) (P : Layout S) := Site n P (width b n) → ZMod b
abbrev Spectrum (b n : ℕ) (P : Layout S) := Frequencies n P → ZMod b

def band (d : Group b (H n) P.N) (w : Fin (P.len n)) (a : Fin P.e) : Fin (bands b n P) :=
  digit (digit d w) a

def Striped (m : Mem) (u : ℕ) (y : Spectrum b n P) :=
  ∀ d w a, Rep (packGroup y d (w,a)) (m (u+(band (P:=P) (n:=n) d w a).val))

theorem Striped.left {m v : Mem} {u a k : ℕ} {y : Spectrum b n P} (h : Striped m u y)
    (hk : Keeps a k m v) (he : u+bands b n P ≤ a) : Striped v u y := by
  intro d w j
  rw [hk _ (Or.inl ((Nat.add_lt_add_left (band (P:=P) (n:=n) d w j).isLt _).trans_le he))]
  exact h _ _ _

theorem Striped.right {m v : Mem} {u a k : ℕ} {y : Spectrum b n P} (h : Striped m u y)
    (hk : Keeps a k m v) (he : a+k ≤ u) : Striped v u y := by
  intro d w j
  rw [hk _ (Or.inr (he.trans (Nat.le_add_right ..)))]
  exact h _ _ _

def fromRow (x : Data b n P) (z : Box b n P) (s : Lane b (H n)) : V b (width b n) :=
  if hk : index (N:=P.N) z.2.2.1 s < P.N then
    fun r => x (z.1,r,z.2.1,⟨_,hk⟩,z.2.2.2) else 0

def fromBand (y : Spectrum b n P) (z : Box b n P) (s : Lane b (H n)) : V b (width b n) :=
  if hu : index (N:=P.r) z.2.1 s < P.r then
    packGroup y z.2.2.1 (row (P:=P) z.1 z.2.1 s hu,z.2.2.2) else 0

def grid (M : Box b n P → Lane b (H n) → V b (width b n)) :
    Tile.Stack (tiles b n P) b (depth b n) := fun t => M (parts t)

def forwardBox (d : Group b (H n) P.N) (w : Fin (P.len n)) (a : Fin P.e) : Box b n P :=
  (high w,line (lanes_pos ..) w,d,a)

def backwardBox (j : Level n) (u : WordIx P (width b n)) : Box b n P :=
  (j,u.1,major b (H n) u.2.1,u.2.2)

end BSV2.RAM.Switch
