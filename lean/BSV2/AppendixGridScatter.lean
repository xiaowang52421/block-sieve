import BSV2.AppendixGridGather

/-! Restore a dense packed image including the omitted zeros.
A zero in ZMod b has a nonzero physical bit-plane word when L>0. -/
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

def scatterRegs (s : Mem) (N V d u v a L e : ℕ) := frame s [V,N,d,u,v,a,L,e*N]
def scatterItem := branch (indexE 5 site)
  (Expr.load (op .add sourceRow (indexE 6 site))) (broadcast 7 (lit 0))
def scatter := stream 3 7 scatterItem
def scatterTime (e N : ℕ) := 3+29*e*N

def denseWord (b L : ℕ) [NeZero b] (m : Mem) (N V d v a i : ℕ) :=
  if m (v+i%N)=0 then uniform L (0:ZMod b) else m (d+i/N*V+m (a+i%N))

def Padded (D : Layout I) (X : Coding.Cell I e → V b L) :=
  ∀ j : Fin e, ∀ x ∉ D.selected, X (x,j)=0

theorem dense_at (hm : Mapping D m v a) (j : Fin e) (x : Address I) (d L b : ℕ) [NeZero b] :
    denseWord b L m (total I) D.V d v a (j.val*total I+D.siteKey x) =
      if h : x ∈ D.selected then m (d+j.val*D.V+(D.index ⟨x,h⟩).val) else uniform L (0:ZMod b) := by
  have h₁ : (j.val*total I+D.siteKey x)/total I = j.val := (flat_parts j.val (D.code x)).1
  have h₂ : (j.val*total I+D.siteKey x)%total I = D.siteKey x := (flat_parts j.val (D.code x)).2
  rw [denseWord,h₁,h₂,hm.mask.atSite]
  by_cases h : x ∈ D.selected
  · rw [ite_eq_left h,dite_eq_left h,ite_eq_right one_ne_zero,hm.ranks.index ⟨x,h⟩]
  · rw [ite_eq_right h,dite_eq_right h,ite_eq_left rfl]

theorem scatterItem_ok (s : Mem) (j : Fin e) (x : Address I)
    (hm : Mapping D m v a) (hs : Planes.Space b L B) (hx : Packed D m d X)
    (ha : a+mapSize (total I) ≤ B) (hu : u+e*total I ≤ B) (hd : d+e*D.V ≤ B) :
    Runs m (push (scatterRegs s (total I) D.V d u v a L e) (j.val*total I+D.siteKey x))
      B 22 (denseWord b L m (total I) D.V d v a (j.val*total I+D.siteKey x)) scatterItem := by
  let f := push (scatterRegs s (total I) D.V d u v a L e) (j.val*total I+D.siteKey x)
  have hi : D.siteKey x < total I := Fin.isLt _
  have hv := hm.mask.room
  have hz := D.size_le
  have ht := flat_lt j.isLt hi
  have h₀ := Expr.slot_ok m 0 (s:=f) (x:=j.val*total I+D.siteKey x) rfl
    (show j.val*total I+D.siteKey x ≤ B by omega)
  have h₂ := Expr.slot_ok m 2 (s:=f) (x:=total I) rfl (show total I ≤ B by omega)
  have h₅ := Expr.slot_ok m 5 (s:=f) (x:=v) rfl (show v ≤ B by omega)
  have hr := mod_ok h₀ h₂ (by omega)
  have hrem : (j.val*total I+D.siteKey x)%total I = D.siteKey x := (flat_parts j.val (D.code x)).2
  rw [hrem] at hr
  have hsw := Expr.read_ok (add_ok h₅ hr (by omega)) (hm.mask.atSite x) (by split <;> omega)
  rw [dense_at hm]
  by_cases h : x ∈ D.selected
  · rw [ite_eq_left h] at hsw
    rw [dite_eq_left h]
    let y : D.Site := ⟨x,h⟩
    have h₁ := Expr.slot_ok m 1 (s:=f) (x:=D.V) rfl (show D.V ≤ B by omega)
    have h₃ := Expr.slot_ok m 3 (s:=f) (x:=d) rfl (show d ≤ B by omega)
    have h₆ := Expr.slot_ok m 6 (s:=f) (x:=a) rfl (show a ≤ B by omega)
    have hq := div_ok h₀ h₂ (by omega)
    have hdiv : (j.val*total I+D.siteKey x)/total I = j.val := (flat_parts j.val (D.code x)).1
    rw [hdiv] at hq
    have hxy : (D.index y).val < D.V := Fin.isLt _
    have hj := flat_lt j.isLt hxy
    unfold mapSize at ha
    have hh := Expr.read_ok (add_ok h₆ hr (by omega)) (hm.ranks.index y) (by omega)
    have hg := add_ok h₃ (mul_ok hq h₁ (by omega)) (by omega)
    have he := load_ok (add_ok hg hh (by omega)) ((hx.atSite j y).1.le.trans hs.fits)
    exact yes_ok hsw one_ne_zero he _
  · rw [ite_eq_right h] at hsw
    rw [dite_eq_right h]
    have hh : Runs m f B 1 (0:ZMod b).val (lit 0) := by
      rw [ZMod.val_zero]
      exact lit_ok _ _ (Nat.zero_le B)
    exact (no_ok hsw _ (broadcast_ok hs (k:=7) rfl hh)).mono (by decide)

end Moves
end BSV2.Appendix.Gen.Emit.Grid
