import BSV2.MachineWord
import BSV2.LunaMovesFiniteResult

/-! Static word bounds for the complete flat program, including instructions
that are not reached by a particular execution. -/
namespace BSV2.RAM.Machine
open Lower

/-- Every numeric operand in an instruction, including constants and jump targets. -/
def Instr.fields : Instr → List ℕ
  | .lit d x => [d,x]
  | .mov d a | .load d a | .store d a => [d,a]
  | .op d _ a b => [d,a,b]
  | .bz t target => [t,target]
  | .jump target => [target]

/-- Include the program counter, the register bank and every instruction operand. -/
def romSize (P : List Instr) : ℕ :=
  max P.length (max (slots P+2) ((P.flatMap Instr.fields).foldr max 0))

def room (P : List Instr) : ℕ := Nat.log 2 (romSize P)+1

theorem rom_fits (P : List Instr) (n K : ℕ) (hk : room P ≤ K) :
    romSize P < wordSize n K := by
  have hb : K ≤ wordBits n K := Nat.le_mul_of_pos_left K (Nat.succ_pos _)
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (romSize P)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hk.trans hb))

private theorem mem_le_fold_max {x z : ℕ} {l : List ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max z := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem length_lt_word (P : List Instr) (n K : ℕ) (hk : room P ≤ K) :
    P.length < wordSize n K :=
  (le_max_left _ _).trans_lt (rom_fits P n K hk)

theorem slots_add_lt_word (P : List Instr) (n K : ℕ) (hk : room P ≤ K) :
    slots P+2 < wordSize n K :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (rom_fits P n K hk)

theorem field_lt_word (P : List Instr) (n K : ℕ) (hk : room P ≤ K)
    {a : Instr} (ha : a ∈ P) {x : ℕ} (hx : x ∈ a.fields) :
    x < wordSize n K := by
  have h : x ∈ P.flatMap Instr.fields := List.mem_flatMap.mpr ⟨a,ha,hx⟩
  exact ((mem_le_fold_max h).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans_lt (rom_fits P n K hk)

theorem fields_lt_word (P : List Instr) (n K : ℕ) (hk : room P ≤ K)
    {a : Instr} (ha : a ∈ P) :
    ∀ x ∈ a.fields, x < wordSize n K :=
  fun _ hx => field_lt_word P n K hk ha hx

end BSV2.RAM.Machine
