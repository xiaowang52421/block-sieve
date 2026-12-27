import BSV2.AppendixRecipe
import BSV2.TernaryPivot

/-!
Count the leaves of a single fixed recipe for a shear, independently of
any certificate search. In particular both Fourier directions and every
diagonal normalization have been included.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset Kernel
variable {R X Y : Type} [CommRing R] {l a b : ℕ} [NeZero l] {F : Phase R l}
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {M N : Matrix X X R} {j i : X} {u : R}

def Realizes {R X : Type} [CommRing R] {l : ℕ} [NeZero l] (F : Phase R l)
    [Fintype X] [DecidableEq X] [Nonempty X] (a : ℕ) (M : Matrix X X R) :=
  ∃ p : Recipe F M, p.charge 1 = a

namespace Realizes

theorem forward (F : Phase R l) : Realizes F 1 F.forwardMatrix := ⟨.focal,rfl⟩

theorem diag (F : Phase R l) (v : X → R) : Realizes F 1 (diagonal v) :=
  ⟨.diag (Fintype.equivFin X) v,rfl⟩

theorem scale_cost (F : Phase R l) (i : X) (a : R) : Realizes F 1 (scale i a) :=
  diag F _

theorem mul (h : Realizes F a M) (k : Realizes F b N) : Realizes F (a+b) (M*N) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := k
  exact ⟨.mul p q,add_comm _ _⟩

theorem reindex (h : Realizes F a M) (r s : Y ≃ X) : Realizes F a (M.submatrix r s) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨.relabel p r s,rfl⟩

theorem pad (h : Realizes F a M) : Realizes F a (padded M) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨.pad p,rfl⟩

theorem backward (F : Phase R l) : Realizes F 2 F.backwardMatrix := by
  let e := (negIndex_inv F.pos).toPerm
  have he : F.backwardMatrix = diagonal (fun _ => F.inv) *
      F.forwardMatrix.submatrix e (Equiv.refl _) := by
    ext i j
    rw [diagonal_mul,submatrix_apply]
    change F.inv * F.rev j.val i.val =
      F.inv * F.χ ((l-i.val)%l) j.val
    rw [F.χ_swap,F.χ_mod]
    rfl
  rw [he]
  exact (diag F _).mul ((forward F).reindex _ _)

theorem spike_cost (hM : Realizes F a M) (hN : Realizes F b N) (i : X) (z : R) :
    Realizes F (a+1+b) (spike i z M N) :=
  (hM.mul (scale_cost F i z)).mul hN

theorem normalize (hne : j ≠ i) (h : Realizes F a (elementary j i u)) (hu : IsUnit u) :
    Realizes F (1+a+1) (elementary j i (1:R)) := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  rw [← normalized hne hv]
  exact ((scale_cost F j _).mul h).mul (scale_cost F j _)

theorem synthesize (hM : Realizes F a M) (hN : Realizes F b N)
    (hm : M*N=1) (hne : j ≠ i) (hi : M i i = 0) (hj : IsUnit (M j i)) (hn : IsUnit (N i i))
    (ha : IsUnit u) (ha' : IsUnit (u-1)) :
    Realizes F (4*(a+b)+10) (elementary j i (1:R)) := by
  obtain ⟨v,hv⟩ := ha.exists_right_inv
  have hP := hM.spike_cost hN i u
  have hQ := hM.spike_cost hN i v
  have hU := hP.spike_cost hQ i v
  have hV := hP.spike_cost hQ i u
  have h := (hU.spike_cost hV j u).mul (scale_cost F j v)
  have he := isolated hne hv hm hi
  dsimp only at he
  rw [he] at h
  have hh := normalize hne h (((ha'.pow 3).mul hj).mul hn)
  convert hh using 1
  ring

theorem rename_shear (h : Realizes F a (elementary j i u)) (f : Y ≃ X)
    {j' i' : Y} (hj : f j'=j) (hi : f i'=i) :
    Realizes F a (elementary j' i' u) := by
  subst j i
  have he : (elementary (f j') (f i') u).submatrix f f = elementary j' i' u := by
    ext r s
    simp only [submatrix_apply,elementary,of_apply,f.injective.eq_iff]
  rw [← he]
  exact h.reindex f f

theorem relocate (h : Realizes F a (elementary j i u)) (hne : j ≠ i)
    {j' i' : X} (h' : j' ≠ i') : Realizes F a (elementary j' i' u) := by
  let f := Equiv.swap j' j
  have he : f j'=j := Equiv.swap_apply_left _ _
  have hv : j ≠ f i' := fun hu => h' (f.injective (he.trans hu))
  exact rename_shear h (f.trans (Equiv.swap (f i') i))
    (by rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hv hne])
    (Equiv.swap_apply_left _ _)

theorem add_wire (h : Realizes F a (elementary j i u)) :
    Realizes F a (elementary (some j) (some i) u) := by
  have he : padded (elementary j i u) = elementary (some j) (some i) u := by
    ext r s
    cases r <;> cases s <;> simp [elementary,padded]
  rw [← he]
  exact h.pad

end Realizes
end BSV2.Appendix.Gen
