import BSV2.WaveBank

/-! Costed packed calls. The precompiled program is replayed with a dense
input area starting at address 1. Zero is reserved for the null operand.
Counts include input and output movement as well as the four fields of a
linear instruction. We count data, table and tape transfers, not bit steps. -/
namespace BSV2.Packed
open Boundary (lanes)
variable {b h : ℕ} {I J O : Type}

structure Output (b h : ℕ) (O : Type) where
  data : O → Block b h
  moves : ℕ

def Events.total (u : Events) := u.lookup + u.readData + u.writeData + u.readTape

variable [NeZero b]
noncomputable section

variable [Fintype I] [Fintype O]

def initialMem (x : I → Block b h) : Mem b h
  | 0 => writeVec 0
  | k+1 => if hk : k < Fintype.card I then x ((Fintype.equivFin I).symm ⟨k,hk⟩)
    else writeVec 0

def position (i : I) := ((Fintype.equivFin I) i).val + 1

theorem pos_safe : safe (@position I _) (Fintype.card I+1) :=
  ⟨by omega,fun i => Nat.succ_lt_succ ((Fintype.equivFin I) i).isLt⟩

theorem initial_ok (x : I → Vec b h) :
    represents (initialMem (writeVec ∘ x)) position x := by
  refine ⟨rfl,fun i => ?_⟩
  simp only [position, initialMem, dite_eq_left (Fin.isLt _), Fin.eta,
    Equiv.symm_apply_apply,Function.comp_apply]

def invoke (P : Net (ZMod b) I O) (x : I → Block b h) : Output b h O :=
  let d := Fintype.card I+1
  let t := compile (P.specialize (Net.broadcast (J:=Lane b h))) position d
  let r := replay (allocate b h) t.1 d (initialMem x)
  ⟨fun o => r.1 (t.2 o), 2*Fintype.card I + r.2.total + 3*Fintype.card O⟩

def traffic (P : Net (ZMod b) I O) := 2*Fintype.card I + 10*P.size + 3*Fintype.card O

theorem moves_invoke (P : Net (ZMod b) I O) (x : I → Block b h) :
    (invoke P x).moves = traffic P := by
  simp only [invoke,events,Events.total,compile_size,Net.size_specialize,traffic]
  omega

theorem invoke_eq (P : Net (ZMod b) I O) (x : I → Vec b h) :
    (invoke P (writeVec ∘ x)).data = writeVec ∘ (P.specialize Net.broadcast).run x := by
  funext o
  simp only [invoke,replay_eq,Function.comp_apply]
  exact (execute_correct _ pos_safe (initial_ok x)).2 o

theorem invoke_slot (P : Net (ZMod b) I O) (x : I → Vec b h) (o : O) (j : Lane b h) :
    readVec ((invoke P (writeVec ∘ x)).data o) j = P.run (fun i => x i j) o := by
  rw [invoke_eq,Function.comp_apply,roundtrip,Net.run_broadcast]

variable [Fintype J]

def pairCall (P : BiNet (ZMod b) I J O) (x : I → Block b h) (y : J → Block b h) :
    Output b h O :=
  let u := invoke P.left x
  let v := invoke P.right y
  let z := invoke P.finish (fun i => mul (u.data i) (v.data i))
  ⟨z.data, u.moves + v.moves + 4*Fintype.card P.nodes + z.moves⟩

def biTraffic (P : BiNet (ZMod b) I J O) :=
  traffic P.left + traffic P.right + 4*Fintype.card P.nodes + traffic P.finish

theorem moves_pairCall (P : BiNet (ZMod b) I J O) (x : I → Block b h) (y : J → Block b h) :
    (pairCall P x y).moves = biTraffic P := by simp only [pairCall,biTraffic,moves_invoke]

omit [NeZero b] in
theorem biTraffic_le (P : BiNet (ZMod b) I J O) :
    biTraffic P ≤ 2*Fintype.card I + 2*Fintype.card J + 12*P.size + 3*Fintype.card O := by
  unfold biTraffic traffic BiNet.size
  omega

theorem pairCall_eq (P : BiNet (ZMod b) I J O) (x : I → Vec b h) (y : J → Vec b h) :
    (pairCall P (writeVec ∘ x) (writeVec ∘ y)).data =
      writeVec ∘ (P.batch (Lane b h)).run x y := by
  simp only [pairCall,invoke_eq]
  let z := fun i => (P.left.specialize Net.broadcast).run x i *
    (P.right.specialize Net.broadcast).run y i
  have he : (fun i => mul ((writeVec ∘ (P.left.specialize Net.broadcast).run x) i)
      ((writeVec ∘ (P.right.specialize Net.broadcast).run y) i)) = writeVec ∘ z := by
    funext i
    exact mul_eq _ _
  rw [he,invoke_eq]
  rfl

end
end BSV2.Packed
