import BSV2.PaperROM

/-! Equality of all observed stopping times, including their maximum, for the concrete read-only arrays. Existence of legal initial states, correctness and uniqueness are all part of this contract. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open StaticROM
variable {im : Image P}

def ROMSolves (b : ℕ) (h : StoredImage K R P im) : Prop :=
  ∀ n, IsGreatest (runtimeSet b h n) (runtime b h n) ∧ ∀ F G : ℕ → ZMod b,
    (∃ w : Data (wordSize n K) R, Loaded [n] w ∧ Stored w n 0 F ∧ Stored w n 1 G) ∧
    ∀ w : Data (wordSize n K) R, Loaded [n] w → Stored w n 0 F → Stored w n 1 G →
      ∃ t ≤ runtime b h n, ∃ v, StopsROM im (h.room n) w v t ∧
        Stored v n 2 (tableConvolution n F G) ∧
        ∀ t' v', StopsROM im (h.room n) w v' t' → t'=t ∧ v'=v

theorem rom_iff (b : ℕ) (h : StoredImage K R P im) :
    ROMSolves b h ↔ Solves b K R P := by
  rw [tables_iff, and_iff_right h.1]
  simp only [ROMSolves,TableSolvesAt,runtime,runtimeSet_eq,tableTime,stopsROM_iff]

theorem fixed_arrays (b : ℕ) (hs : Solves b (Machine.width b k P) R P) :
    ∃ h : StoredImage (Machine.width b k P) R P (image P),
      ROMSolves b h ∧ runtime b h = worstTime b (Machine.width b k P) R P := by
  let h := stored_image (by unfold Machine.width; omega) hs.1
  exact ⟨h,(rom_iff b h).mpr hs,runtime_eq b h⟩

end BSV2.Paper
