import BSV2.Unstripe

/-! Executed word versions of both directions of the long transform. -/
namespace BSV2.Wave
open FourierData
open Boundary (lanes lanes_pos)
open Packed (Block Lane Vec Output invoke invoke_eq writeVec readVec roundtrip traffic)
variable {n S b : ℕ} {P : Layout S}
abbrev Tapes (b n : ℕ) (P : Layout S) := Bank (ZMod b) n P (lanes b (H n))

variable [NeZero b]
noncomputable section
def execute (Q : Tapes b n P) (x : Rows b n P) : Rows b n P := fun j => (invoke (Q j) (x j)).data

theorem execute_eq (Q : Tapes b n P) (x : Site n P (lanes b (H n)) → ZMod b) :
    execute Q (packRows x) = packRows (run Q x) := by
  funext j
  exact invoke_eq (Q j) (fun i u => x (j,u,i))

def front (A : Tags n S) (Q : Tapes b n P) (x : Small n → ZMod b) :=
  rotate (execute Q (packRows (send A (lanes_pos ..) x)))

def retrieve (A : Tags n S) (x : Rows b n P) (i : Small n) :=
  let z := site (lanes_pos b (H n)) (A.address P i)
  readVec (x z.1 z.2.2) z.2.1

def rear (A : Tags n S) (Q : Tapes b n P) (x : Strips b (H n) P.N (Slots P n)) :=
  retrieve A (execute (back Q) (restore x))

theorem front_eq (A : Tags n S) (Q : Tapes b n P) (x : Small n → ZMod b) :
    front A Q x = stripe (H n) (forward A (lanes_pos ..) Q x) := by
  rw [front,execute_eq,rotate_eq]
  rfl

theorem rear_eq (A : Tags n S) (Q : Tapes b n P) (y : Frequencies n P → ZMod b) :
    rear A Q (stripe (H n) y) = reverse A (lanes_pos ..) Q y := by
  rw [rear,restore_eq,execute_eq]
  funext i
  simp only [retrieve,packRows,roundtrip]
  rfl

theorem replay_pair (A : Tags n S) (Q : Tapes b n P) (x : Small n → ZMod b)
    (y : Frequencies n P → ZMod b) :
    pairing (fun z : Frequencies n P =>
      readVec (front A Q x (major b (H n) z.1) z.2) (minor b (H n) z.1)) y =
        pairing x (rear A Q (stripe (H n) y)) := by
  simp only [front_eq,stripe_eq,rear_eq]
  exact forward_pair A (lanes_pos ..) Q x y

end
end BSV2.Wave
