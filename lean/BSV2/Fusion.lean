import BSV2.LocalKernel

/-! Recover all third-leg coefficients in a single reverse execution. -/
namespace BSV2
open Finset
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {n S : ℕ}

abbrev Small (n : ℕ) := ↥(initial n.sqrt)

def onSmall (n : ℕ) (x : ℕ → R) (i : Small n) := x i.val
def offSmall (x : Small n → R) (i : ℕ) := if h : i ∈ initial n.sqrt then x ⟨i,h⟩ else 0

theorem off_on (x : ℕ → R) {i : ℕ} (hi : i ∈ initial n.sqrt) :
    offSmall (onSmall n x) i = x i := by rw [offSmall,dite_eq_left hi]; rfl

theorem pairing_small (x : ℕ → R) (y : Small n → R) :
    pairing (onSmall n x) y = ∑ i ∈ initial n.sqrt, x i * offSmall y i := by
  unfold pairing onSmall
  rw [← sum_attach (initial n.sqrt)]
  refine sum_congr rfl fun i _ => ?_
  rw [offSmall,dite_eq_left i.property]

namespace FourierData
variable {P : Layout S} (D : FourierData R E P)
noncomputable section

abbrev Frequencies (n : ℕ) (P : Layout S) := Fin P.N × Slots P n

def allWaves (n : ℕ) (A : ℕ → ℕ) (x : Small n → R) (i : Frequencies n P) :=
  D.scanWord n A (offSmall x) i.1.val i.2

theorem allWaves_eq (A : ℕ → ℕ) (x : ℕ → R) (i : Frequencies n P) :
    D.allWaves n A (onSmall n x) i = D.scanWord n A x i.1.val i.2 := by
  have he (w c : ℕ) : D.raw (initial n.sqrt) A (offSmall (onSmall n x)) w c =
      D.raw (initial n.sqrt) A x w c := by
    unfold raw
    refine sum_congr rfl fun j hj => ?_
    rw [off_on _ hj]
  simp only [allWaves,scanWord,series,sample,wave,Phase.forward,PowerVec.pack,he]

def withoutThird (L : Labels n S) (K : LocalKernel (PowerVec.ofData D) (P.len n))
    (f g : ℕ → R) (i : Frequencies n P) := D.adjRow L K f g i.1.val i.2

theorem withoutThird_eq (L : Labels n S) (K : LocalKernel (PowerVec.ofData D) (P.len n))
    (f g z : ℕ → R) (hn : P.N < 2^H n) :
    pairing (D.allWaves n L.C (onSmall n z)) (D.withoutThird L K f g) = D.spectral L f g z := by
  rw [pairing,Fintype.sum_prod_type,spectral,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  simp only [allWaves_eq,withoutThird]
  exact D.adjRow_spec L K f g z hn k

def reverseMain (L : Labels n S) (K : LocalKernel (PowerVec.ofData D) (P.len n))
    (Q : Net R (Small n) (Frequencies n P)) (f g : ℕ → R) :=
  offSmall (Q.transpose.run (D.withoutThird L K f g))

theorem reverseMain_eq (L : Labels n S) (K : LocalKernel (PowerVec.ofData D) (P.len n))
    (Q : Net R (Small n) (Frequencies n P)) (hq : Q.run = D.allWaves n L.C)
    (hn : P.N < 2^H n) (f g : ℕ → R) :
    ∀ i ∈ initial n.sqrt, D.reverseMain L K Q f g i = mainPart L f g i := by
  apply D.transpose_spec
  intro z
  unfold reverseMain
  have h := Q.transpose_pair (onSmall n z) (D.withoutThird L K f g)
  rw [hq, D.withoutThird_eq L K f g z hn,pairing_small] at h
  exact (sum_congr rfl (fun i _ => mul_comm _ (z i))).trans h.symm

theorem full_reverse_exact (L : Labels n S) (K : LocalKernel (PowerVec.ofData D) (P.len n))
    (Q : Net R (Small n) (Frequencies n P)) (hq : Q.run = D.allWaves n L.C)
    (hn : P.N < 2^H n) {F G f g : ℕ → R}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (fun u =>
      join n F G (D.reverseMain L K Q (mass n F) (mass n G))
        (Mixed.mixedFix (strideOf n) (ordinary n) L (mass n F) (mass n G)) (n/u))
      (pref (dirMul f g)) := by
  intro u hu
  dsimp only
  rw [join_eq hf hg (dual_closed hu),mass_reduction _ _ (dual_closed hu),
    dual_involutive hu,pref_dir]
  intro i hi
  rw [D.reverseMain_eq L K Q hq hn _ _ i hi,
    Mixed.mixedFix_eq _ _ _ (ordinary_stride n S),shortRepairs_eq _ _ _ (mem_initial.mp hi).1,
    ← fastMain_eq,core_exact _ _ _ hi]

end
end FourierData
end BSV2

