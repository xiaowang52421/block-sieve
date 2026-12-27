import BSV2.AppendixGridRanks

/-! Sparse-to-full map produced in one pass. Only its first V words
are defined. Later data collection touches exactly the live volume. -/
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

def Back (D : Layout I) (m : Mem) (d : ℕ) :=
  ∀ x : D.Site, m (d+(D.index x).val)=D.siteKey x.val

omit [∀ i, DecidableEq (I i)] in
theorem Back.transfer (hx : Back D m d) (hk : ∀ i < d+total I, w i=m i) :
    Back D w d := by
  intro x
  have hi := (D.index x).isLt.trans_le D.size_le
  rw [hk _ (by omega),hx]

def backRegs (s : Mem) (v a d N : ℕ) := frame s [v,a,d,N]
def backStep := Cmd.branch (indexE 1 (reg 0))
  (.store (op .add (reg 3) (indexE 2 (reg 0))) (reg 0)) .skip
def backCode := Cmd.repeatN (reg 3) backStep
def backTime (N : ℕ) := 3+N*16

theorem backCode_ok (s : Mem) (hm : Mask D m v c) (hr : Ranks D m a) (hc : c ≤ a)
    (ha : a+total I+1 ≤ d) (hd : d+total I ≤ B) :
    ∃ w, Cmd.Runs m (backRegs s v a d (total I)) B (backTime (total I)) w backCode ∧
      Keeps d (total I) m w ∧ Back D w d := by
  let u := backRegs s v a d (total I)
  let Inv (i : ℕ) (w : Mem) := Keeps d (total I) m w ∧
    ∀ x : D.Site, D.siteKey x.val < i → w (d+(D.index x).val) = D.siteKey x.val
  have init : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have step (i : ℕ) (hi : i<total I) (w : Mem) (hw : Inv i w) :
      ∃ w', Cmd.Runs w (push u i) B 13 w' backStep ∧ Inv (i+1) w' := by
    obtain ⟨x,hx⟩ := D.code.surjective ⟨i,hi⟩
    have he : D.siteKey x=i := congrArg Fin.val hx
    subst i
    let f := push u (D.siteKey x)
    have h₁ := hm.room
    have h₀ := Expr.slot_ok w 0 (s:=f) (x:=D.siteKey x) rfl (show D.siteKey x ≤ B by omega)
    have hv := Expr.slot_ok w 1 (s:=f) (x:=v) rfl (show v ≤ B by omega)
    have h₂ := hm.transfer (w:=w) (fun i hi => hw.1 i (Or.inl (by omega)))
    have h₃ := Expr.read_ok (add_ok hv h₀ (by omega)) (h₂.atSite x) (by split <;> omega)
    by_cases hs : x ∈ D.selected
    · let X : D.Site := ⟨x,hs⟩
      rw [ite_eq_left hs] at h₃
      have ha' := Expr.slot_ok w 2 (s:=f) (x:=a) rfl (show a ≤ B by omega)
      have hd' := Expr.slot_ok w 3 (s:=f) (x:=d) rfl (show d ≤ B by omega)
      have hr' := hr.transfer (w:=w) (fun i hi => hw.1 i (Or.inl (hi.trans_le ha)))
      have hb := (D.index X).isLt.trans_le D.size_le
      have he' := Expr.read_ok (add_ok ha' h₀ (by omega)) (hr'.index X) (by omega)
      have hs' := Cmd.store_ok (add_ok hd' he' (by omega)) h₀
      refine ⟨_,Cmd.yes_ok h₃ one_ne_zero hs' _,fun j hj => ?_,fun y hy => ?_⟩
      · rw [RAM.write,ite_eq_right (by omega),hw.1 _ hj]
      rcases eq_or_ne y X with h|h
      · subst y
        rw [RAM.write,ite_eq_left rfl]
      have hne : (D.index y).val ≠ (D.index X).val :=
        fun e => h (D.index_bijective.1 (Fin.ext e))
      have hxy : D.siteKey y.val ≠ D.siteKey x :=
        fun e => h (Subtype.ext (D.siteInj e))
      rw [RAM.write,ite_eq_right (by omega),hw.2 _ (by omega)]
    · rw [ite_eq_right hs] at h₃
      refine ⟨w,(Cmd.no_ok h₃ _ (Cube.skip_ok w f B)).mono (by decide),hw.1,fun y hy => ?_⟩
      have hxy : D.siteKey y.val ≠ D.siteKey x :=
        fun e => hs ((D.siteInj e) ▸ y.property)
      exact hw.2 _ (by omega)
  have hn := Expr.slot_ok m 3 (s:=u) (x:=total I) rfl (show total I ≤ B by omega)
  obtain ⟨w,hw,hk,hv⟩ := Cmd.repeat_const hn Inv init step
  exact ⟨w,hw.mono (by unfold backTime;omega),hk,fun x => hv x (Fin.isLt _)⟩

end Moves
end BSV2.Appendix.Gen.Emit.Grid
