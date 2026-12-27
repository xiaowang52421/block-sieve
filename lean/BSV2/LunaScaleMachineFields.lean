import BSV2.LunaScaleMachineRoom

namespace BSV2.RAM.Machine
open Lower
variable {P : List Instr} {n K : ℕ} (hk : room P ≤ K)

include hk

theorem lit_fields_lt {d x : ℕ} (h : Instr.lit d x ∈ P) :
    d < wordSize n K ∧ x < wordSize n K :=
  ⟨field_lt_word P n K hk h (by simp [Instr.fields]),
    field_lt_word P n K hk h (by simp [Instr.fields])⟩

theorem mov_fields_lt {d a : ℕ} (h : Instr.mov d a ∈ P) :
    d < wordSize n K ∧ a < wordSize n K :=
  ⟨field_lt_word P n K hk h (by simp [Instr.fields]),
    field_lt_word P n K hk h (by simp [Instr.fields])⟩

theorem load_fields_lt {d a : ℕ} (h : Instr.load d a ∈ P) :
    d < wordSize n K ∧ a < wordSize n K :=
  ⟨field_lt_word P n K hk h (by simp [Instr.fields]),
    field_lt_word P n K hk h (by simp [Instr.fields])⟩

theorem store_fields_lt {a v : ℕ} (h : Instr.store a v ∈ P) :
    a < wordSize n K ∧ v < wordSize n K :=
  ⟨field_lt_word P n K hk h (by simp [Instr.fields]),
    field_lt_word P n K hk h (by simp [Instr.fields])⟩

theorem op_fields_lt {d a b : ℕ} {o : Op} (h : Instr.op d o a b ∈ P) :
    d < wordSize n K ∧ a < wordSize n K ∧ b < wordSize n K :=
  ⟨field_lt_word P n K hk h (by simp [Instr.fields]),
    field_lt_word P n K hk h (by simp [Instr.fields]),
    field_lt_word P n K hk h (by simp [Instr.fields])⟩

theorem bz_fields_lt {t target : ℕ} (h : Instr.bz t target ∈ P) :
    t < wordSize n K ∧ target < wordSize n K :=
  ⟨field_lt_word P n K hk h (by simp [Instr.fields]),
    field_lt_word P n K hk h (by simp [Instr.fields])⟩

theorem jump_field_lt {target : ℕ} (h : Instr.jump target ∈ P) :
    target < wordSize n K :=
  field_lt_word P n K hk h (by simp [Instr.fields])

end BSV2.RAM.Machine

