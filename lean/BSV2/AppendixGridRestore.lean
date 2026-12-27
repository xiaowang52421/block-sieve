import BSV2.AppendixGridScatter

/-! A compact selected result has an exact dense realization.
Unselected words are overwritten even when V is zero. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Moves
variable {X : Coding.Cell I e → V b L}
variable [NeZero b]

theorem scatter_ok (s : Mem) (hm : Mapping D m v a) (hs : Planes.Space b L B)
    (hx : Packed D m d X) (hz : Padded D X)
    (ha : a+mapSize (total I) ≤ u) (hu : u+e*total I ≤ B) (hd : d+e*D.V ≤ B)
    (hsep : u+e*total I ≤ d ∨ d+e*D.V ≤ u) :
    ∃ w, Cmd.Runs m (scatterRegs s (total I) D.V d u v a L e) B
        (scatterTime e (total I)) w scatter ∧ Keeps u (e*total I) m w ∧
      Physical D.letters w u X := by
  let f := scatterRegs s (total I) D.V d u v a L e
  let z := denseWord b L m (total I) D.V d v a
  have step (i : ℕ) (hi : i<e*total I) (w : Mem) (hk : Keeps u i m w)
      (_ : ArrayAt w u i z) : Runs w (push f i) B 22 (z i) scatterItem := by
    obtain ⟨j,x,rfl⟩ := physical_cover D hi
    have hb := hm.transfer (w:=w) (fun i hi => hk i (Or.inl (hi.trans_le ha)))
    have hp := hx.transfer (w:=w) (fun i h => hk _ (by omega))
    have he := scatterItem_ok s j x hb hs hp (by omega) hu hd
    unfold z
    rw [dense_at hm]
    rw [dense_at hb] at he
    by_cases h : x ∈ D.selected
    · rw [dite_eq_left h]
      rw [dite_eq_left h] at he
      have ht := flat_lt j.isLt (show (D.index ⟨x,h⟩).val < D.V from Fin.isLt _)
      rw [hk _ (by omega)] at he
      exact he
    · rw [dite_eq_right h]
      rw [dite_eq_right h] at he
      exact he
  obtain ⟨w,hw,hk,hy⟩ := stream_data (s:=f) (i:=3) (j:=7) hu rfl rfl z step
  refine ⟨w,hw.mono (by unfold scatterTime;exact le_of_eq (by ring)),hk,fun j x => ?_⟩
  change Rep (X (x,j)) (w (u+j.val*total I+D.siteKey x))
  rw [Nat.add_assoc,hy _ (flat_lt j.isLt (show D.siteKey x < total I from Fin.isLt _))]
  unfold z
  rw [dense_at hm]
  by_cases h : x ∈ D.selected
  · rw [dite_eq_left h]
    exact hx.atSite j ⟨x,h⟩
  · rw [dite_eq_right h,hz j x h]
    exact uniform_rep L (0:ZMod b)

end Moves
end BSV2.Appendix.Gen.Emit.Grid
