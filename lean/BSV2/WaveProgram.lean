import BSV2.WaveWeights

/-! The complete packed main term. Both forward passes execute the same
compiled tapes. One reverse pass produces all of the requested coefficients. -/
namespace BSV2.Wave
open FourierData
open Boundary (lanes_pos)
variable {b n S : ℕ} {P : Layout S} {E : Type}
variable [CommRing E] [Algebra (ZMod b) E] (D : FourierData (ZMod b) E P)

structure Program (L : Labels n S) where
  inputs : Tapes b n P
  outputs : Tapes b n P
  kernel : LocalKernel (PowerVec.ofData D) (P.len n)
  input_ok : Correct D (first L) inputs
  output_ok : Correct D (last L) outputs

namespace Program
variable {D} {L : Labels n S} (M : Program D L) [NeZero b]

noncomputable section
def partials (f g : ℕ → ZMod b) :=
  localGroups M.kernel
    (front (first L) M.inputs (onSmall n f)) (front (first L) M.inputs (onSmall n g))
    (constants D n)

def main (f g : ℕ → ZMod b) :=
  offSmall (rear (last L) M.outputs (M.partials f g))

theorem partials_eq (f g : ℕ → ZMod b) :
    M.partials f g = stripe (H n) (D.withoutThird L M.kernel f g) := by
  rw [partials,front_eq,front_eq,forward_eq D _ _ M.input_ok,constants_eq,localGroups_eq]
  congr 1
  funext i
  simp only [allWaves_eq,first,weights,withoutThird,adjRow]

theorem main_eq (hN : P.N < 2^H n) (f g : ℕ → ZMod b) :
    ∀ t ∈ initial n.sqrt, M.main f g t = mainPart L f g t := by
  apply D.transpose_spec
  intro z
  have hh := forward_pair (last L) (lanes_pos b (H n)) M.outputs (onSmall n z)
    (D.withoutThird L M.kernel f g)
  rw [forward_eq D _ _ M.output_ok,pairing_small] at hh
  change pairing (D.allWaves n L.C _) _ = _ at hh
  rw [D.withoutThird_eq _ _ _ _ _ hN] at hh
  rw [main,M.partials_eq,rear_eq]
  exact (Finset.sum_congr rfl (fun i _ => mul_comm _ (z i))).trans hh.symm

def result (F G : ℕ → ZMod b) (q : ℕ) :=
  let x := mass n F
  let y := mass n G
  join n F G (M.main x y) (Mixed.mixedFix (strideOf n) (ordinary n) L x y) (n/q)

theorem exact_table (hN : P.N < 2^H n) {F G f g : ℕ → ZMod b}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (M.result F G) (pref (dirMul f g)) := by
  intro q hq
  unfold result
  rw [join_eq hf hg (dual_closed hq),mass_reduction _ _ (dual_closed hq),
    dual_involutive hq,pref_dir]
  intro i hi
  rw [M.main_eq hN _ _ i hi, Mixed.mixedFix_eq _ _ _ (ordinary_stride n S),
    shortRepairs_eq _ _ _ (mem_initial.mp hi).1, ← fastMain_eq,core_exact _ _ _ hi]

end
end Program
end BSV2.Wave
