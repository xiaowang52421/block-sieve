import BSV2.Synchronize

/-! An even program index selects the monomial of its tick. The next
index selects the shear and uses the matching at that same tick. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.Sync BSV2.Tensor
variable {G : ℕ} {I : Fin G → Type} {E : Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]


private theorem section_sync_even_opt (P : ∀ i, ℕ → Tick E (I i)) (d j : ℕ)
    (hj : j < d) :
    (synchronize P d)[2*j]? = some (.mono (fun i => (P i j).asMono)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    have he : synchronize P (d+1) = synchronize P d ++
        [.mono (fun i => (P i d).asMono), .shear (fun i => (P i d).combine.paired)] := rfl
    by_cases h : j < d
    · have hh : 2*j < (synchronize P d).length := by rw [synchronize_len]; omega
      rw [he, List.getElem?_append_left hh, ih h]
    · have : j = d := by omega
      subst j
      have hh : (synchronize P d).length ≤ 2*d := by rw [synchronize_len]
      rw [he, List.getElem?_append_right hh, synchronize_len, Nat.sub_self]
      rfl


private theorem section_sync_odd_opt (P : ∀ i, ℕ → Tick E (I i)) (d j : ℕ)
    (hj : j < d) :
    (synchronize P d)[2*j+1]? = some (.shear (fun i => (P i j).combine.paired)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    have he : synchronize P (d+1) = synchronize P d ++
        [.mono (fun i => (P i d).asMono), .shear (fun i => (P i d).combine.paired)] := rfl
    by_cases h : j < d
    · have hh : 2*j+1 < (synchronize P d).length := by rw [synchronize_len]; omega
      rw [he, List.getElem?_append_left hh, ih h]
    · have : j = d := by omega
      subst j
      have hh : (synchronize P d).length ≤ 2*d+1 := by rw [synchronize_len]; omega
      have hi : 2*d+1 - (synchronize P d).length = 1 := by rw [synchronize_len]; omega
      rw [he, List.getElem?_append_right hh, hi]
      rfl

theorem section_sync_even (P : ∀ i, ℕ → Tick E (I i)) (d j : ℕ) (hj : j < d) :
    (synchronize P d)[2*j]'(by rw [synchronize_len]; omega) =
      .mono (fun i => (P i j).asMono) := by
  have h := section_sync_even_opt P d j hj
  rw [List.getElem?_eq_getElem (show 2*j < (synchronize P d).length by
    rw [synchronize_len]; omega)] at h
  exact Option.some.inj h

theorem section_sync_odd (P : ∀ i, ℕ → Tick E (I i)) (d j : ℕ) (hj : j < d) :
    (synchronize P d)[2*j+1]'(by rw [synchronize_len]; omega) =
      .shear (fun i => (P i j).combine.paired) := by
  have h := section_sync_odd_opt P d j hj
  rw [List.getElem?_eq_getElem (show 2*j+1 < (synchronize P d).length by
    rw [synchronize_len]; omega)] at h
  exact Option.some.inj h

end BSV2.RAM.Main.Job.WideJob


