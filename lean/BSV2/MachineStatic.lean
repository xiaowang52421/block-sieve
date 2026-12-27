import BSV2.MachineResolution
import BSV2.MachineCertified
import BSV2.LunaScaleMachineFields

/-! A single enlarged word constant covers the entire fixed program, all registers and the ROM at every input, including size zero. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {b K c n S R : ℕ} {q : Cmd} {xs : List ℕ}
open AtResolution

def width (b c : ℕ) (P : List Instr) := c + room P + b + 8

def Fits (K R : ℕ) (P : List Instr) :=
  slots P ≤ R ∧ ∀ n, R < wordSize n K ∧ P.length < wordSize n K ∧
    ∀ a ∈ P, ∀ x ∈ a.fields, x < wordSize n K

theorem fits_width (b c : ℕ) (P : List Instr) (hl : slots P ≤ R) (hu : R ≤ slots P+2) :
    Fits (width b c P) R P := by
  have hk : room P ≤ width b c P := by unfold width; omega
  exact ⟨hl,fun n => ⟨hu.trans_lt (slots_add_lt_word P n _ hk),length_lt_word P n _ hk,
    fun _ ha => fields_lt_word P n _ hk ha⟩⟩

theorem solve_cmd [NeZero b] {T : ℕ → ℕ} (h : TablesWithin b c T q) :
    let P := compile q
    let K := width b c P
    Fits K (slots P+1) P ∧ Solves b K (slots P+1) P (fun n => 40*T n) := by
  refine ⟨fits_width b c _ (Nat.le_succ _) (Nat.le_succ _),?_⟩
  exact Compiles.solves (compile_ok q) (tablesWithin_word_mono h (Nat.le_add_right c (room (compile q))))

theorem paper_widen {T : ℕ → ℕ → ℕ} (h : PaperSolves b c T q) (hc : c ≤ K) :
    PaperSolves b K T q := by
  refine ⟨h.1.trans_le hc,?_⟩
  intro n S hs f g m s hi
  obtain ⟨w,hw,ho⟩ := h.2 n S hs f g m s hi
  exact ⟨w,hw.expand
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (wordBits_mono n hc)) _),ho⟩

theorem solve_at [NeZero b] {T : ℕ → ℕ → ℕ} (h : PaperSolves b c T q) :
    let P := compile q
    let K := width b c P
    Fits K (slots P+2) P ∧ SolvesAt b K (slots P+2) P (fun n S => 40*T n S) := by
  refine ⟨fits_width b c _ (Nat.le_add_right ..) le_rfl,?_⟩
  exact Compiles.resolution (compile_ok q) (paper_widen h (Nat.le_add_right c (room (compile q))))

end BSV2.RAM.Machine
