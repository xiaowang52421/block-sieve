import BSV2.SeedOrbit

/-! The coefficient sieve. A nonzero marker can be refined, one
prime-field digit at a time, using only ring operations and a zero test. -/
namespace BSV2.Seed
open Polynomial
variable {p J d i : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  {Q : (ZMod p)[X]} {v w : AdjoinRoot Q}

noncomputable def entry (Q : (ZMod p)[X]) (d i : ℕ) :=
  (orbit p d (AdjoinRoot.root Q)).coeff i

noncomputable def screen (w : AdjoinRoot Q) (d i : ℕ) (a : ZMod p) :=
  w * (1 - (entry Q d i - AdjoinRoot.of Q a)^(p-1))

structure Agrees (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (J d : ℕ) {Q : (ZMod p)[X]} (w : AdjoinRoot Q) (i : ℕ) (a : ℕ → ZMod p) : Prop
    extends Live K J w where
  deg : ∀ x : Fiber K Q, x.atRoot w ≠ 0 → (minpoly (ZMod p) x.val).natDegree=d
  matches' : ∀ x : Fiber K Q, x.atRoot w ≠ 0 → ∀ j < i, (minpoly (ZMod p) x.val).coeff j = a j

theorem Live.agrees (h : Live K J v) (hj : 0<J) (hd : Period p v (AdjoinRoot.root Q) d) :
    Agrees K J d v 0 0 :=
  ⟨h,h.degree hj hd,fun _ _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

omit [Fintype K] in
theorem eval_orbit (x : Fiber K Q) :
    (orbit p d (AdjoinRoot.root Q)).map x.atRoot = orbit p d x.val := by
  simp only [orbit,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
  simp only [map_pow,Fiber.root]

theorem eval_entry (x : Fiber K Q) (hd : (minpoly (ZMod p) x.val).natDegree=d) (j : ℕ) :
    x.atRoot (entry Q d j) = algebraMap _ K ((minpoly (ZMod p) x.val).coeff j) := by
  rw [entry,← coeff_map,eval_orbit,orbit_eq x.val hd,coeff_map]

omit [Fintype K] [Algebra (ZMod p) K] in
theorem delta (c a : ZMod p) :
    1 - (c-a)^(p-1) = if c=a then (1:ZMod p) else 0 := by
  split
  next h =>
    rw [h,sub_self,zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne',sub_zero]
  next h =>
    have he := FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h)
    rw [ZMod.card] at he
    rw [he,sub_self]

theorem eval_screen (x : Fiber K Q) (hd : (minpoly (ZMod p) x.val).natDegree=d)
    (a : ZMod p) (j : ℕ) :
    x.atRoot (screen w d j a) =
      if (minpoly (ZMod p) x.val).coeff j=a then x.atRoot w else 0 := by
  rw [screen,map_mul,map_sub,map_pow,map_sub,Fiber.scalar,eval_entry x hd,map_one]
  rw [← map_sub,← map_pow,← map_one (algebraMap (ZMod p) K),← map_sub,delta]
  split <;> simp

namespace Agrees
variable {a : ℕ → ZMod p} (h : Agrees K J d w i a)
include h

theorem possible : ∃ j < p, screen w d i (j:ZMod p) ≠ 0 := by
  obtain ⟨x,hx⟩ := h.toSplit.nonzero.mp h.nonempty
  let c := (minpoly (ZMod p) x.val).coeff i
  refine ⟨c.val,ZMod.val_lt _,h.toSplit.nonzero.mpr ⟨x,?_⟩⟩
  rw [ZMod.natCast_zmod_val,eval_screen x (h.deg _ hx),ite_eq_left rfl]
  exact hx

theorem refine_at {c : ZMod p} (hc : screen w d i c ≠ 0) :
    Agrees K J d (screen w d i c) (i+1) (Function.update a i c) := by
  have H (x : Fiber K Q) (hx : x.atRoot (screen w d i c) ≠ 0) :
      x.atRoot w ≠ 0 ∧ (minpoly (ZMod p) x.val).coeff i=c := by
    have hw : x.atRoot w ≠ 0 := by
      rw [screen,map_mul] at hx
      exact left_ne_zero_of_mul hx
    refine ⟨hw,?_⟩
    by_contra he
    rw [eval_screen x (h.deg _ hw),ite_eq_right he] at hx
    exact hx rfl
  refine ⟨⟨h.toSplit,hc,fun x hx => h.primitive x (H x hx).1⟩,
    fun x hx => h.deg x (H x hx).1,fun x hx j hj => ?_⟩
  by_cases he : j=i
  · rw [he,Function.update_self]
    exact (H x hx).2
  · rw [Function.update_of_ne he]
    exact h.matches' _ (H x hx).1 _ (by omega)

end Agrees
end BSV2.Seed
