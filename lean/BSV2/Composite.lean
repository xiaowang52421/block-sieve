import BSV2.DeviceLedger

/-! Prime-power schedules and their assembly at a fixed composite modulus. -/
namespace BSV2.Cost
open Finset Filter Supply Wave
variable {b n L S t c k : ℕ} {α : ℝ}

theorem part_min (q : Part b) : 2 ≤ Part.modulus q :=
  (Part.prime q).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem part_pos (q : Part b) : NeZero (q.val^(Part.exponent q+1)) :=
  ⟨(Nat.pow_pos (Part.prime q).pos).ne'⟩

def baseOps (b n : ℕ) :=
  (quotients n).card * (2 * Fintype.card (Part b) + b * (Fintype.card (Part b)+1) + 2)

def baseCap (b : ℕ) := 2*(2*b + b*(b+1) + 2)

theorem baseOps_le (b n : ℕ) : baseOps b n ≤ baseCap b * n.sqrt := by
  unfold baseOps baseCap
  rw [Nat.mul_right_comm 2 _ n.sqrt]
  gcongr
  · exact quotient_card_le n
  · exact parts_le b
  · exact parts_le b

def exponentCap (b t : ℕ) := baseCap b + univ.sup (fun q : Part b => need (Part.modulus q) t)

theorem exponent_ge (b t : ℕ) : baseCap b ≤ exponentCap b t := Nat.le_add_right _ _

theorem needs (q : Part b) (t : ℕ) : Ceiling (Part.modulus q) t (exponentCap b t) :=
  ceiling_of_need ((le_sup (f:=fun q : Part b => need (Part.modulus q) t) (mem_univ q)).trans
    (Nat.le_add_left ..))

structure Composite (b n S : ℕ) where
  L : ℕ
  smooth : Smooth n L
  resolution : Resolution n S
  plans : DesignFamily b n L S
  devices : ∀ q, Device (plans q) (Grid.labels n S resolution.1 resolution.2.1)

namespace Composite
variable (A : Composite b n S)

noncomputable def ledger (t c : ℕ) (α : ℝ) : Ledger b n S :=
  ⟨A.L,A.smooth,A.resolution,A.plans,baseOps b n,fun q => (A.devices q).schedule t c α⟩

noncomputable def residues (F G : ℕ → ZMod b) (z : ℕ) (q : Part b) : ZMod (Part.modulus q) :=
  letI := part_pos q
  (A.devices q).program.result (Part.project q ∘ F) (Part.project q ∘ G) z

noncomputable def run (F G : ℕ → ZMod b) (z : ℕ) := Part.reassemble (A.residues F G z)

theorem correct [NeZero b] {F G f g : ℕ → ZMod b}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (A.run F G) (pref (dirMul f g)) := by
  intro z hz
  apply Part.reassemble_eq
  intro q
  have := part_pos q
  exact ((A.devices q).exact A.resolution (project_input hf q) (project_input hg q) z hz).trans
    (project_output f g q z)

theorem within (h : ∀ q, Fits (A.plans q) α k (prepPower t c) ((A.devices q).schedule t c α))
    (hk : baseCap b ≤ k) : (A.ledger t c α).Within α k (prepPower t c) :=
  ⟨(baseOps_le _ _).trans (Nat.mul_le_mul_right _ (load_linear _ (by omega))),h⟩

end Composite

structure Room (b n t c : ℕ) : Prop where
  ready : ∀ q : Part b, Ready n (Part.modulus q) t 2
  width : ∀ q : Part b, 8*Boundary.slotBits (Part.modulus q) ≤ H n
  start : ∀ q : Part b, Boundary.cutoff (Part.modulus q) c ≤ n
  parts : 6*b ≤ n.sqrt
  padding : ∀ S L, Resolution n S → Smooth n L → Supply.padding n * (18*(L+1)^2) ≤ S
  long : ∀ p d L S (D : Design p d n L S), Resolution n S → Smooth n L →
    2^(3*ell n^8) ≤ D.layout.N

theorem room_eventually (b t c : ℕ) : ∀ᶠ n in atTop, Room b n t c := by
  have hv (q : Part b) : ∀ᶠ n in atTop, 8*Boundary.slotBits (Part.modulus q) ≤ H n :=
    H_to_top.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_all.mpr (fun q : Part b => ready_eventually (part_min q) t
    (show 2 ≤ 2 from le_rfl)),eventually_all.mpr hv,
    eventually_all.mpr (fun q : Part b => eventually_ge_atTop (Boundary.cutoff (Part.modulus q) c)),
    sqrt_to_top.eventually (eventually_ge_atTop (6*b)),budget_ready,enough_frequencies 3]
    with n ha hw hs hm hp hn
  exact ⟨ha,hw,hs,hm,hp,hn⟩

end BSV2.Cost
