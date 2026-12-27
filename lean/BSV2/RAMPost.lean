import BSV2.RAMFactorFrame

/-! Five stores per hit. Explicit local indices allow the same block of
code to create the sentinel, update a power, or append the large factor. -/
namespace BSV2.RAM.Factors
open Expr
variable {m s : Mem} {A L i j a c x y p e X Y P E B z : ℕ}

def lineE (i j : ℕ) := op .add (nextE i) (op .mul (lit 4) (reg j))
def field (k i : ℕ) : Cmd := .store (op .add (reg 0) (lit k)) (reg (i+1))
def post (i j X Y P E : ℕ) : Cmd :=
  .save (lineE i j) (.seq (.store (reg (i+1)) (reg (j+1)))
    (.seq (field 0 X) (.seq (field 1 Y) (.seq (field 2 P) (field 3 E)))))

theorem line_ok (m : Mem) (hi : s i = A) (hj : s j = a) (hb : line A a+4 ≤ B) :
    Runs m s B 7 (line A a) (lineE i j) := by
  unfold line at hb
  have x := slot_ok m i hi (show A ≤ B by omega)
  have y := slot_ok m j hj (show a ≤ B by omega)
  exact add_ok (add_ok x (lit_ok _ _ (by omega : 1 ≤ B)) (by omega))
    (mul_ok (lit_ok _ _ (show 4 ≤ B by omega)) y (by omega)) (by omega)

theorem field_ok (m : Mem) (hi : s i = z) (hz : z ≤ B) (hc : L+c ≤ B) :
    Cmd.Runs m (push s L) B 5 (write m (L+c) z) (field c i) := by
  have l := slot_ok m 0 (s:=push s L) (x:=L) rfl (by omega : L ≤ B)
  have f := slot_ok m (i+1) (s:=push s L) hi hz
  exact Cmd.store_ok (add_ok l (lit_ok _ _ (by omega : c ≤ B)) hc) f

theorem post_ok (m : Mem) (hi : s i = A) (hj : s j = a) (hx : s X = x) (hy : s Y = y)
    (hp : s P = p) (he : s E = e) (hb : line A a+4 ≤ B)
    (bx : x ≤ B) (by' : y ≤ B) (bp : p ≤ B) (be : e ≤ B) :
    ∃ w, Cmd.Runs m s B 31 w (post i j X Y P E) ∧ Posted m w A a x y p e := by
  let L := line A a
  have hu : L+4 ≤ B := hb
  have l := line_ok m hi hj hb
  have h : A+a ≤ B := by unfold line at hb; omega
  have start := Cmd.store_ok (slot_ok m (i+1) (s:=push s L) hi (by omega : A ≤ B))
    (slot_ok m (j+1) (s:=push s L) hj (by omega : a ≤ B))
  let u := write m A a
  let v := write u L x
  let r := write v (L+1) y
  let q := write r (L+2) p
  have a₀ := field_ok u hx bx (by omega : L+0 ≤ B)
  have a₁ := field_ok v hy by' (by omega : L+1 ≤ B)
  have a₂ := field_ok r hp bp (by omega : L+2 ≤ B)
  have a₃ := field_ok q he be (by omega : L+3 ≤ B)
  exact ⟨_,Cmd.save_ok l (Cmd.seq_ok start (Cmd.seq_ok a₀
    (Cmd.seq_ok a₁ (Cmd.seq_ok a₂ a₃)))),write_posted m A a x y p e⟩

end BSV2.RAM.Factors
