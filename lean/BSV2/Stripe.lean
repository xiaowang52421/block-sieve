import BSV2.Invoke

/-! Packing across frequencies. Each block is obtained by the word transpose
algorithm, so a row of B scalars is never unpacked in a scalar loop. -/
namespace BSV2.Wave
open Packed FourierData
open Boundary (chunks lanes laneExp lanes_pos)
variable {n S b N h : ℕ} {P : Layout S} {I : Type}

abbrev Rows (b n : ℕ) (P : Layout S) := Level n → WordIx P (lanes b (H n)) → Block b (H n)
abbrev Group (b h N : ℕ) := Fin (chunks N (lanes b h))
abbrev Strips (b h N : ℕ) (I : Type) := Group b h N → I → Block b h

def major (b h : ℕ) (k : Fin N) : Group b h N :=
  ⟨k.val/lanes b h, packedIndex_bound k.isLt⟩

def minor (b h : ℕ) (k : Fin N) : Lane b h :=
  ⟨k.val%lanes b h,Nat.mod_lt _ (lanes_pos ..)⟩

def index (d : Group b h N) (j : Lane b h) := d.val * lanes b h + j.val

theorem index_eq (b h : ℕ) (k : Fin N) : index (major b h k) (minor b h k) = k.val := by
  unfold index major minor
  rw [Nat.mul_comm,Nat.div_add_mod]

variable [NeZero b]

def packRows (x : Site n P (lanes b (H n)) → ZMod b) : Rows b n P :=
  fun j i => writeVec (fun s => x (j,s,i))

def packGroup (f : Fin N × I → ZMod b) (d : Group b h N) (i : I) (s : Lane b h) :=
  if hk : index d s < N then f (⟨_,hk⟩,i) else 0

def stripe (h : ℕ) (f : Fin N × I → ZMod b) : Strips b h N I :=
  fun d => writeVec ∘ packGroup f d

theorem stripe_eq (f : Fin N × I → ZMod b) (k : Fin N) (i : I) :
    readVec (stripe h f (major b h k) i) (minor b h k) = f (k,i) := by
  simp only [stripe,Function.comp_apply,roundtrip,packGroup,index_eq,dite_eq_left k.isLt]

theorem transpose_vec (M : Lane b h → Vec b h) (i : Lane b h) :
    sweeps (writeVec ∘ M) (laneExp b h) i = writeVec (fun j => M j i) := by
  exact tile_transpose (fun j => digits (M j)) i

def tileIn (x : Rows b n P) (j : Level n) (u : Group b (H n) P.r)
    (d : Group b (H n) P.N) (a : Fin P.e) (s : Lane b (H n)) :=
  if hk : index d s < P.N then x j (u,⟨_,hk⟩,a) else writeVec 0

def tileOut (x : Rows b n P) (j : Level n) (u : Group b (H n) P.r)
    (d : Group b (H n) P.N) (a : Fin P.e) :=
  sweeps (tileIn x j u d a) (laneExp b (H n))

def rotate (x : Rows b n P) : Strips b (H n) P.N (Slots P n) :=
  fun d z => tileOut x (high z.1) (line (lanes_pos ..) z.1) d z.2 (slot (lanes_pos ..) z.1)

theorem rotate_eq (x : Site n P (lanes b (H n)) → ZMod b) :
    rotate (packRows x) = stripe (H n) (x ∘ site (lanes_pos ..)) := by
  funext d ⟨w,a⟩
  let v : Lane b (H n) → Vec b (H n) := fun s =>
    if hk : index d s < P.N then
      fun r => x (high w,r,line (lanes_pos ..) w,⟨_,hk⟩,a) else 0
  have ht : tileIn (packRows x) (high w) (line (lanes_pos ..) w) d a = writeVec ∘ v := by
    funext i
    simp only [tileIn,packRows,Function.comp_apply,v]
    split <;> rfl
  simp only [rotate,tileOut,ht,transpose_vec,stripe,Function.comp_apply]
  apply congrArg writeVec
  funext s
  simp only [packGroup,v]
  split <;> rfl

end BSV2.Wave
