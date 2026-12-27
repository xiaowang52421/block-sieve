import BSV2.LunaScaleMachineFields

/-! Fixed programs fit in every sufficiently large input word. -/
namespace BSV2.RAM.Machine
open FiniteWords

private theorem field_le_fold {x z : ℕ} {l : List ℕ} (hx : x∈l) :
    x ≤ l.foldr max z := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem field_le_rom {P : List Instr} {a : Instr} (ha : a∈P) {x : ℕ} (hx : x∈a.fields) :
    x ≤ romSize P := by
  have h : x ∈ P.flatMap Instr.fields := List.mem_flatMap.mpr ⟨a,ha,hx⟩
  exact (field_le_fold h).trans ((le_max_right ..).trans (le_max_right ..))

/-- All static machine operands and the register file fit at this input size. -/
def StaticAt (P : List Instr) (R n K : ℕ) : Prop :=
  slots P ≤ R ∧ R < wordSize n K ∧ P.length < wordSize n K ∧
    ∀ a∈P, ∀ x∈a.fields, x < wordSize n K

theorem staticAt_of_large (P : List Instr) (R n K : ℕ) (hK : 0<K)
    (hs : slots P ≤ R) (hn : max (romSize P) R ≤ n) : StaticAt P R n K := by
  have hw := input_lt_word n K hK
  have hp : romSize P < wordSize n K := ((le_max_left ..).trans hn).trans_lt hw
  exact ⟨hs, ((le_max_right ..).trans hn).trans_lt hw,
    (le_max_left ..).trans_lt hp,
    fun _ ha _ hx => (field_le_rom ha hx).trans_lt hp⟩

end BSV2.RAM.Machine
