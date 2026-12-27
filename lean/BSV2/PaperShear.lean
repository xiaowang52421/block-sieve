import BSV2.ShearUnit
import BSV2.PaperResolution

/-! For every fixed prime power the ordinary shear hypothesis has a physical generator. Each component may use its own finite constants. The reduction uses the same tables after converting the storage convention. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open Appendix.Gen.Emit.Bank
attribute [local instance] part_ne

theorem shear {p : ℕ} (hp : p.Prime) (ν : ℕ) (hl : 1/2 < α) (hu : α ≤ 1) :
    letI : NeZero (p^(ν+1)) := ⟨(pow_pos hp.pos _).ne'⟩
    ∃ (U : GeneratedShear (p^(ν+1)) α) (V : UniformShear (p^(ν+1)) α) (K R : ℕ),
      V.table = U.table ∧ V.factor = U.factor ∧ Fixed K R (compile U.body) ∧
      ∀ j, (U.table j).Good (Tensor.shearPower j) ∧
        ((U.table j).count:ℝ) ≤ U.factor*(2:ℝ)^j*((j:ℝ)+1)^α ∧
        4*(U.table j).count+2^j < wordSize (2^j) K ∧
        ∃ m, Output (compile U.body) K R (2^j) [j] (160*(2^j*(j+2)^U.degree)) m ∧
          Listing (U.table j) m := by
  let : NeZero (p^(ν+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨U⟩ := prime_power_listing hp ν hl
  obtain ⟨V,ht,hf⟩ := U.uniform hu
  obtain ⟨K,R,hc,hm⟩ := U.unit hu
  exact ⟨U,V,K,R,ht,hf,hc,hm⟩

theorem listings (b : ℕ) (hl : 1/2 < α) : Main.GeneratedKernels b α := by
  intro i
  obtain ⟨U⟩ := shear_part i hl
  obtain ⟨V,_⟩ := U.listed
  exact ⟨V⟩

theorem strict_exponents (hb : 2 ≤ b) (hl : 1/2 < α) (hh : α ≤ 1) :
    Exponent b (α-1/2) ∧ Exponent b ((α-1/2)/2) ∧
    ∃ (q : Cmd) (k : ℕ), Variable b α k q :=
  ⟨transfer hb (listings b hl) hl.le hh,balance hb (listings b hl) hl.le hh,
    resolution hb (listings b hl) hl.le hh⟩

end BSV2.Paper
