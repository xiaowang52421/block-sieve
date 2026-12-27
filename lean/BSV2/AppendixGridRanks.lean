import BSV2.AppendixGridClockRates

/-! Prefix ranks and physical positioning. For an unrestricted ledger
the compact order is exactly the original mixed-radix order. -/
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

omit [∀ i, DecidableEq (I i)] in
theorem all_count (h : D.selected = univ) (hi : i ≤ total I) : D.siteCount i=i := by
  induction i with
  | zero => exact Prefix.begin_count ..
  | succ i ih =>
    obtain ⟨x,hx⟩ := D.code.surjective ⟨i,hi⟩
    have he : D.siteKey x=i := congrArg Fin.val hx
    rw [← he,D.site_next _ (by rw [h];exact mem_univ _),he,ih (by omega)]

omit [∀ i, DecidableEq (I i)] in
theorem all_index (h : D.selected = univ) (x : D.Site) :
    (D.index x).val=D.siteKey x.val := all_count h (Fin.isLt _).le

omit [∀ i, DecidableEq (I i)] in
theorem all_size (h : D.selected = univ) : D.V=total I := by
  rw [Layout.V,h,card_univ]

def Ranks (D : Layout I) (m : Mem) (a : ℕ) :=
  ArrayAt m a (total I+1) D.siteCount

omit [∀ i, DecidableEq (I i)] in
theorem Ranks.transfer (hx : Ranks D m a) (hk : ∀ i < a+total I+1, w i=m i) :
    Ranks D w a := fun i hi => (hk _ (by omega)).trans (hx _ hi)

omit [∀ i, DecidableEq (I i)] in
theorem Ranks.index (hx : Ranks D m a) (x : D.Site) :
    m (a+D.siteKey x.val)=(D.index x).val := hx _ (Nat.lt_succ_of_lt (Fin.isLt _))

def rankRegs (s : Mem) (v a N : ℕ) := frame s [v,a,N+1]
def indexPrev := op .sub (reg 0) (lit 1)
def rankItem := branch (reg 0) (op .add (indexE 2 indexPrev) (indexE 1 indexPrev)) (lit 0)
def rankCode := stream 1 2 rankItem
def rankTime (N : ℕ) := 3+(N+1)*24

theorem rankCode_ok (s : Mem) (hm : Mask D m v c) (hc : c ≤ a)
    (ha : a+total I+1 ≤ B) :
    ∃ w, Cmd.Runs m (rankRegs s v a (total I)) B (rankTime (total I)) w rankCode ∧
      Keeps a (total I+1) m w ∧ Ranks D w a := by
  let u := rankRegs s v a (total I)
  have step (i : ℕ) (hi : i<total I+1) (w : Mem) (hk : Keeps a i m w)
      (hw : ArrayAt w a i D.siteCount) :
      Runs w (push u i) B 17 (D.siteCount i) rankItem := by
    let f := push u i
    have h₀ := Expr.slot_ok w 0 (s:=f) (x:=i) rfl (show i ≤ B by omega)
    cases i with
    | zero =>
      have he : D.siteCount 0 = 0 := Prefix.begin_count ..
      rw [he]
      exact (no_ok h₀ _ (lit_ok _ _ (Nat.zero_le _))).mono (by decide)
    | succ i =>
      have hi' : i<total I := by omega
      obtain ⟨x,hx⟩ := D.code.surjective ⟨i,hi'⟩
      have he : D.siteKey x = i := congrArg Fin.val hx
      have hr := hm.transfer (w:=w) (fun j hj => hk j (Or.inl (hj.trans_le hc)))
      have hv := hr.atSite x
      rw [he] at hv
      have h₁ := hr.room
      have hp := sub_ok h₀ (lit_ok _ _ (show 1 ≤ B by omega))
      rw [Nat.succ_sub_one] at hp
      have hz := Expr.slot_ok w 1 (s:=push u (i+1)) (x:=v) rfl (show v ≤ B by omega)
      have hy := Expr.slot_ok w 2 (s:=push u (i+1)) (x:=a) rfl (show a ≤ B by omega)
      have hb := Expr.read_ok (add_ok hy hp (by omega)) (hw i (Nat.lt_succ_self _))
        (((D.count_bounds i).1.trans D.size_le).trans (by omega))
      have ht := Expr.read_ok (add_ok hz hp (by omega)) hv (by split <;> omega)
      have hn : D.siteCount (i+1) = D.siteCount i + (if x ∈ D.selected then 1 else 0) := by
        rw [← he]
        split
        · next h => exact D.site_next x h
        · next h => rw [D.site_miss x h,Nat.add_zero]
      have hh := ((D.count_bounds (i+1)).1.trans D.size_le).trans (by omega : total I ≤ B)
      rw [hn] at hh ⊢
      exact yes_ok h₀ (Nat.succ_ne_zero _) (add_ok hb ht hh) _
  exact stream_data (s:=u) (i:=1) (j:=2) (show a+(total I+1) ≤ B by omega)
    rfl rfl D.siteCount step

end Moves
end BSV2.Appendix.Gen.Emit.Grid
