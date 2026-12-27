import BSV2.AppendixAmplify

/-!
An explicit monic quotient contains both the b-th root for the skew matrix
and a set of W interpolation points whose pairwise differences are units.
A field extension of the whole coefficient ring is not required.
-/
namespace BSV2.Appendix
open Finset
variable {K E J : Type} [CommRing K] [CommRing E] {b l M n : ℕ}

def period (l M : ℕ) := l^(Nat.clog l (span M+1))

theorem period_lower (hl : 2 ≤ l) (M : ℕ) : span M+1 ≤ period l M :=
  Nat.le_pow_clog hl _

theorem period_upper (hl : 2 ≤ l) (M : ℕ) : period l M ≤ l*(span M+1) := by
  have ht : 1 < span M+1 := by unfold span; omega
  have h := Nat.clog_pos hl ht
  have h' := Nat.pow_pred_clog_lt_self l ht
  calc
    _ = l*l^((Nat.clog l (span M+1)).pred) := by
      rw [period,← pow_succ',show (Nat.clog l (span M+1)).pred+1 = Nat.clog l (span M+1)
        from Nat.succ_pred_eq_of_pos h]
    _ ≤ _ := Nat.mul_le_mul_left _ h'.le

def subphase (F : Phase E n) (hb : 0 < b) (hd : b ∣ n) : Phase E b where
  pos := hb
  root := F.root^(n/b)
  inv := F.inv*(↑(n/b:ℕ):E)
  periodic := by rw [← pow_mul,Nat.div_mul_cancel hd,F.periodic]
  sep := by
    intro j hj hjb
    have hp : 0 < n/b := Nat.div_pos (Nat.le_of_dvd F.pos hd) hb
    rw [← pow_mul]
    exact F.sep _ (Nat.mul_pos hp hj)
      ((Nat.mul_lt_mul_of_pos_left hjb hp).trans_eq (Nat.div_mul_cancel hd))
  scale := by rw [mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel hd,F.scale]

def Separated (z : J → E) := ∀ i j, i ≠ j → IsUnit (z i - z j)

theorem many_points [Fintype J] (F : Phase E n) (hj : Fintype.card J ≤ n) :
    ∃ z : J → E, Separated z := by
  let e := Fintype.equivFin J
  refine ⟨fun j => Coding.points F (Fintype.card J) (e j),?_⟩
  exact fun i j h => Coding.separated_points F (by omega) _ _ (fun he => h (e.injective he))

structure Lift (K J : Type) [CommRing K] (b : ℕ) where
  extension : Type
  ring : CommRing extension
  alg : Algebra K extension
  rank : ℕ
  pos : 0 < rank
  basis : PowerVec K extension rank
  phase : Phase extension b
  points : J → extension
  sep : Separated points

attribute [instance] Lift.ring Lift.alg

theorem lift_exists [Fintype J] [Nontrivial K] (F : Phase K l) (hl : l=2 ∨ l=3)
    (M : ℕ) : Nonempty (Lift K J (period l M)) := by
  let h := Nat.clog l (span M+1)
  let u := h + Fintype.card J
  let P := Short.relation K l (l^u)
  let E := AdjoinRoot P
  have hl2 : 2 ≤ l := by omega
  have hmon : P.Monic := (Short.ordinary_relation _ hl (by positivity)).1
  let B := AdjoinRoot.powerBasis' hmon
  have hp : 0 < B.dim := by
    have hd : B.dim = (l-1)*l^u := (Short.ordinary_relation (R:=K) l hl (by positivity)).2
    rw [hd]
    exact Nat.mul_pos (by omega) (by positivity)
  have hb : 0 < period l M := (Nat.succ_pos _).trans_le (period_lower hl2 M)
  have hd : period l M ∣ l^(u+1) :=
    Nat.pow_dvd_pow l (by unfold u h; omega)
  have hn : Fintype.card J ≤ l^(u+1) := by
    have h1 : Fintype.card J < 2^(Fintype.card J) := Nat.lt_two_pow_self
    exact h1.le.trans ((Nat.pow_le_pow_left hl2 _).trans
      (Nat.pow_le_pow_right (by omega) (by unfold u; omega)))
  have hs : algebraMap K E F.inv * (l:E) = 1 := by
    rw [← map_natCast (algebraMap K E),← map_mul,F.scale,map_one]
  obtain ⟨G,_,_⟩ := Short.build_phase hl (AdjoinRoot.root P) (Short.law_root ..) _ hs
  obtain ⟨z,hz⟩ := many_points G hn
  exact ⟨⟨E,inferInstance,inferInstance,B.dim,hp,PowerVec.ofBasis B,subphase G hb hd,z,hz⟩⟩

theorem Lift.finite [Finite K] (L : Lift K J b) : Finite L.extension :=
  Finite.of_injective L.basis.encode L.basis.encode_injective

end BSV2.Appendix
