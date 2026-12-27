import BSV2.LunaRateVDenseHeadersRun
import BSV2.LunaSpaceListBounds

/-! The generated pages cover every cube of a retained layout. -/
namespace BSV2.Appendix.Gen.Emit.Bank

open RAM SparseCount
noncomputable section

theorem dense_table_fit {b : ℕ} [NeZero b] {α : ℝ}
    (U : UniformShear b α) (hu : α ≤ 1) (k : ℕ) :
    4*(U.table k).count+2^k ≤ span U.factor k :=
  ordinary_fit hu (U.count k)

namespace UniformShear

variable {b G g H t B : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  (D : BSV2.Appendix.Gen.Emit.Grid.Layout I) {J : Finset (Fin G)} {s m : Mem}

theorem fill_layout_sharp (hc : confined D.pairs J) (hg : J.card ≤ g) (hh : g ≤ H)
    (hV : 0 < D.V) (hb : t+U.bankWords (denseK g D.V) ≤ B)
    (hw : ceiling t U.factor (denseK g D.V) U.degree ≤ B) :
    ∃ w, Cmd.Runs m (inputs s t U.factor (denseK g D.V) U.tag) B
        (5+84*D.V*((U.factor+1)*(H+2))^U.degree) w U.fill ∧
      Keeps t (U.bankWords (denseK g D.V)) m w ∧
      ∀ z : D.Node, U.Present t (denseK g D.V) (dim D.pairs z.val) w := by
  obtain ⟨w,hr,hk,hp⟩ := U.fill_sharp s m hb hw
  have hd := U.sharpDuration_le (denseK g D.V) D.V g rfl hV
  have ht : 5+84*D.V*((U.factor+1)*(g+2))^U.degree ≤
      5+84*D.V*((U.factor+1)*(H+2))^U.degree := by gcongr
  exact ⟨w,hr.mono (hd.trans ht),hk,
    fun z => hp _ (layout_width_le D hc hg z)⟩

omit [∀ i, DecidableEq (I i)] in
theorem layout_bank_le (hh : g ≤ H) (hV : 0 < D.V) :
    U.bankWords (denseK g D.V) ≤
      8*(U.factor+1)*D.V*(H+2)^3 + D.V*((U.factor+1)*(H+2))^U.degree := by
  exact (dense_bank_le U _ _ _ (min_le_left ..) (denseK_pow g D.V hV)).trans (by gcongr)
end UniformShear
end
end BSV2.Appendix.Gen.Emit.Bank


