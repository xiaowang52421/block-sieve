import BSV2.RecoverSum

/-! Form a class-restricted input vector from a precomputed label
column. The field of a tag is reduced before the equality test. -/
namespace BSV2.RAM.Recovery
open Expr Finset Packets
open Prefix (Input)
variable {n b B S x y g i j k t : ℕ} {s m u : Mem} {F : ℕ → ZMod b} {L : Labels n S}

def Tags (m : Mem) (n g : ℕ) (A : ℕ → ℕ) :=
  ArrayAt m g n.sqrt (fun i => A (i+1))

theorem label_bounds (z : Scale n b B) (L : Labels n S) :
    cap n S ≤ B ∧ cutoff n S ≤ B := by
  have hh := height_le L.posN
  have hs := L.large
  have hu := Nat.sqrt_le_self n
  have hv := z.tables.words
  have he := Nat.mul_le_mul (hh.trans hu) (hs.trans hu)
  unfold cap cutoff
  constructor <;> nlinarith [Nat.zero_le (n^3)]

def readVector (i j : ℕ) := load (op .add (reg i) (reg j))
def tagMod (i j : ℕ) := op .mod (readVector i j) (lit 64)

theorem tag_ok (z : Scale n b B) {A : ℕ → ℕ} (h : Tags m n g A)
    (hg : g+n.sqrt ≤ B) (hv : s i=g) (hj : s j=k) (hk : k<n.sqrt) (ha : A (k+1)≤B) :
    Runs m s B 6 (A (k+1)%64) (tagMod i j) := by
  have hb := z.limits
  have H := read_ok (pair_ok m hv hj (by omega : g+k≤B)) (h _ hk) ha
  exact mod_ok H (lit_ok _ _ (by omega : 64≤B)) (by decide)

def maskRegs (s : Mem) (n x y g i : ℕ) := frame s [n.sqrt,x,y,g,i]
def maskOne := branch (op .eq (tagMod 6 1) (reg 7)) (readVector 5 0) (lit 0)
def mask : Cmd := fill 1 0 maskOne

theorem mask_ok [NeZero b] (z : Scale n b B) (hf : Input m n y F)
    (ht : Tags m n g L.A) (hg : g+n.sqrt≤x) (hy : y+n.sqrt≤x) (hx : x+n.sqrt+1≤B)
    (hi : i<64) (s : Mem) :
    ∃ u, Cmd.Runs m (maskRegs s n x y g i) B (fillTime n 13) u mask ∧
      Keeps (x+1) n.sqrt m u ∧ Input u n x (masked n.sqrt L.A F i) := by
  let f := maskRegs s n x y g i
  have hh := z.limits
  refine fill_ok (s:=f) (x:=x) (n:=n) (i:=1) (j:=0) rfl rfl hx (masked n.sqrt L.A F i) ?_
  intro k hk u hu _
  let v := atIndex f x k
  have hp := mem_initial.mpr ⟨Nat.succ_pos k,hk⟩
  have T := tag_ok (s:=v) (i:=6) (j:=1) (k:=k) z (A:=L.A)
    (ArrayAt.left ht hu (by omega)) (by omega) rfl rfl hk
    ((A_lt_cap L hp).le.trans (label_bounds z L).1)
  have I := slot_ok u 7 (s:=v) (x:=i) rfl (by omega : i≤B)
  have H := eq_ok T I (by omega)
  have V := pair_ok u (s:=v) (i:=5) (j:=0) (a:=y) (b:=k+1) rfl rfl (by omega : y+(k+1)≤B)
  have R := read_ok V (hf.left hu (by omega) _ hp) (val_fits z.tables.modulus _)
  simp only [masked,show k+1 ≤ n.sqrt from hk,true_and]
  split
  · next h => rw [ite_eq_left h] at H; exact yes_ok H one_ne_zero R _
  · next h =>
    rw [ite_eq_right h] at H
    rw [ZMod.val_zero]
    exact (no_ok H _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)

theorem mask_small (L : Labels n S) (F : ℕ → ZMod b) (i : ℕ) :
    Bundle.SmallInput n (masked n.sqrt L.A F i) :=
  fun _ hi => ite_eq_right (fun h => hi.not_ge h.1)

end BSV2.RAM.Recovery
