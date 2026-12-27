import BSV2.ShearDirectory
import BSV2.ShearListedPage
import BSV2.LunaSpaceListBounds
import BSV2.LunaSectionListPage
import BSV2.LunaSpaceFiniteHeap

/-! Compile the ordinary generator into the scratch-preserving generator used at every resolution. The actual gate table and gate-count factor are unchanged. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes
variable {b : ℕ} [NeZero b] {α : ℝ}

theorem GeneratedShear.uniform (U : GeneratedShear b α) (hu : α ≤ 1) :
    ∃ V : UniformShear b α, V.table=U.table ∧ V.factor=U.factor := by
  obtain ⟨d,hd,h⟩ := ordinary_budget U.degree
  apply uniform_of_zero U.factor d hd (.seq U.body (listPage U.factor)) U.table U.good U.count
  intro k
  obtain ⟨m,hr,hL⟩ := U.generate k
  obtain ⟨hB,h4,hT⟩ := h U.factor k
  have hr' : Cmd.Runs 0 (push 0 k) (virtLimit U.factor k d) (2^k*(k+2)^U.degree) m U.body :=
    ⟨hr.1,hr.2.1,hr.2.2.1.trans hB,hr.2.2.2⟩
  have hv := (FiniteWords.runs_heap (fun _ _ => Nat.zero_le _) hr').1
  have hf := ordinary_fit hu (U.count k)
  have hfit : 4*m 0+2^k ≤ span U.factor k := by rw [hL.count]; exact hf
  obtain ⟨w,hw,hc,hp⟩ := listPage_ok h4 (span_le_virtLimit _ _ _ hd) hfit hv
  exact ⟨w,(Cmd.seq_ok hr' hw).mono hT,hL.stored hf hc hp⟩

theorem GeneratedShear.source (U : GeneratedShear b α) (hu : α ≤ 1) :
    Nonempty (UniformShear b α) :=
  let ⟨V,_⟩ := U.uniform hu
  ⟨V⟩

end BSV2.Appendix.Gen.Emit.Bank
