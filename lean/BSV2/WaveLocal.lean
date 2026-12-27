import BSV2.WaveReplay

/-! Execute both polynomial product circuits one packed group at a time,
with the second tape in right-transposed form. The unused slots evaluate to zero. -/
namespace BSV2
open FourierData
open Boundary (lanes lanes_pos)
open Packed (Block Lane Vec Output invoke invoke_eq writeVec readVec roundtrip traffic
  pairCall pairCall_eq biTraffic)
variable {n S b e s h N : ℕ} {R E : Type} [CommRing R] [CommRing E] {P : Layout S}

theorem Net.run_zero {I O : Type} (Q : Net R I O) : Q.run 0 = 0 := by
  induction Q with
  | finish f =>
    funext o
    rw [run,wires]
    cases f o <;> rfl
  | gate g q ih =>
    have he : g.next 0 = 0 := by
      funext i
      cases i
      · rw [Gate.next_gate,Gate.run]
        cases g.left <;> cases g.right <;> simp
      · rfl
    rw [run,he,ih]

namespace Wave
variable [NeZero b] [Algebra (ZMod b) E] {B : PowerVec (ZMod b) E e}
variable (K : LocalKernel B s)
noncomputable section

def middle (x y : Plane s e → Block b h) (w : Plane (2*(2*s)) e → Block b h) :
    Output b h (Plane s e) :=
  let v := pairCall K.first x y
  let z := pairCall K.second.backNet v.data w
  ⟨PowerVec.crop z.data, v.moves + z.moves⟩

def middleTraffic := biTraffic K.first + biTraffic K.second.backNet

theorem moves_middle (x y : Plane s e → Block b h) (w : Plane (2*(2*s)) e → Block b h) :
    (middle K x y w).moves = middleTraffic K := by
  simp only [middle,middleTraffic,Packed.moves_pairCall]

omit [NeZero b] in
theorem mid_le : middleTraffic K ≤ 12*K.gates + 28*(s*e) := by
  have h₁ := Packed.biTraffic_le K.first
  have h₂ := Packed.biTraffic_le K.second.backNet
  simp only [Plane,Fintype.card_prod,Fintype.card_fin] at h₁ h₂
  unfold middleTraffic
  change _ ≤ 12*(K.first.size+K.second.backNet.size) + _
  nlinarith only [h₁,h₂]

theorem middle_eq (x y : Plane s e → Vec b h) (w : Plane (2*(2*s)) e → Vec b h) :
    (middle K (writeVec ∘ x) (writeVec ∘ y) (writeVec ∘ w)).data =
      writeVec ∘ K.many x y w := by
  simp only [middle,pairCall_eq]
  rfl

omit [NeZero b] in
theorem act_zero (x y : Plane s e → ZMod b) (i : Plane s e) : K.act x y 0 i = 0 := by
  simp only [LocalKernel.act,BiNet.back,Net.run_zero,Pi.zero_apply,mul_zero]
  exact congrFun (Net.run_zero K.second.right.transpose) _

def localGroups (x y : Strips b h N (Plane s e))
    (w : Strips b h N (Plane (2*(2*s)) e)) : Strips b h N (Plane s e) :=
  fun d => (middle K (x d) (y d) (w d)).data

theorem localGroups_eq (x y : Fin N × Plane s e → ZMod b)
    (w : Fin N × Plane (2*(2*s)) e → ZMod b) :
    localGroups K (stripe h x) (stripe h y) (stripe h w) =
      stripe h (fun z => K.act (fun i => x (z.1,i)) (fun i => y (z.1,i))
        (fun i => w (z.1,i)) z.2) := by
  funext d a
  simp only [localGroups,stripe,middle_eq,Function.comp_apply]
  apply congrArg writeVec
  funext i
  rw [LocalKernel.many_spec]
  by_cases hi : index d i < N
  · simp only [packGroup,dite_eq_left hi]
  · simp only [packGroup,dite_eq_right hi]
    exact act_zero K _ _ _

end
end Wave
end BSV2
