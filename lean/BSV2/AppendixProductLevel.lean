import BSV2.AppendixProductMerge

/-! The extension, its basis and its phase are local to the proof.
The whole algorithm interface contains only base-ring data. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}
open ShortCost

structure Level (l u n c w k : ℕ) : Prop where
  small : l=2 ∨ l=3
  power : n=l^k
  stages : 0<k
  degree : c=(l-1)*(n/l)
  half : c≤2*w
  room : Short.Room u w n c

def enter (l u : ℕ) (X : Grid R) :=
  down u (halfWidth l u) (radix l u) (degree l u) l (radixExp l u) X
def leave (l u : ℕ) (z : R) (Z : Grid R) :=
  up (halfWidth l u) (radix l u) (degree l u) l (radixExp l u) (z^radixExp l u) Z

theorem level (hl : l=2 ∨ l=3) (hu : 0<u) :
    Level l u (radix l u) (degree l u) (halfWidth l u) (radixExp l u) :=
  ⟨hl,rfl,radixExp_pos hl hu,rfl,by unfold halfWidth;omega,
    half_pos hl hu,no_wrap_inner hl hu,no_wrap_outer hl hu⟩

theorem level_merge [Nontrivial R] (h : Level l u n c w k) (z : R) (hz : z*(l:R)=1)
    (X Y : Grid R) (p : ℕ) (i : Fin (2*u)) :
    up w n c l k (z^k) (convolve c (down u w n c l k X) (down u w n c l k Y)) p i.val =
      convolve u X Y p i.val := by
  obtain ⟨hl,rfl,hk,hd,hw,hH⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp : 0<l := by omega
  rw [pow_succ,Nat.mul_div_cancel _ hp] at hd
  let P := Short.relation R l (l^j)
  have hm : P.Monic := (Short.ordinary_relation _ hl (Nat.pow_pos hp)).1
  let B := PowerVec.ofBasis (AdjoinRoot.powerBasis' hm)
  have hdim : (AdjoinRoot.powerBasis' hm).dim = (l-1)*l^j :=
    (Short.ordinary_relation (R:=R) _ hl (Nat.pow_pos hp)).2
  have hdc : c=(AdjoinRoot.powerBasis' hm).dim := hd.trans hdim.symm
  clear hd
  subst c
  have hg : (AdjoinRoot.powerBasis' hm).dim + l^j = l^(j+1) := by
    rw [hdim,pow_succ]
    rcases hl with rfl|rfl <;> omega
  have he : Short.law l (l^j) B.T := Short.law_root R _ _
  have ha : algebraMap R (AdjoinRoot P) z * (l:AdjoinRoot P)=1 := by
    rw [← map_natCast (algebraMap R (AdjoinRoot P)),← map_mul,hz,map_one]
  obtain ⟨F,hF,hz'⟩ := Short.build_phase hl B.T he _ ha
  have ha' : Auxiliary l (l^(j+1)) _ B :=
    ⟨hl,by rw [← hg,Nat.add_sub_cancel_left];exact hdim,by omega,
      by rw [← hF];exact F.periodic,by rw [← hg,Nat.add_sub_cancel_left];exact he⟩
  exact ha'.up_eq hH hw F hF (z^(j+1)) (by rw [map_pow];exact hz') rfl X Y p i

theorem merge [Nontrivial R] (hl : l=2 ∨ l=3) (hu : 0<u) (z : R) (hz : z*(l:R)=1)
    (X Y : Grid R) (p : ℕ) (hi : i<2*u) :
    leave l u z (convolve (degree l u) (enter l u X) (enter l u Y)) p i =
      convolve u X Y p i :=
  level_merge (level hl hu) z hz X Y p ⟨i,hi⟩


end BSV2.Appendix.Product
