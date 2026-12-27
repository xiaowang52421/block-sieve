import BSV2.PolyTapePlan
import BSV2.Bilinear

/-! Finite linear networks for rectangular polynomial tapes. -/
namespace BSV2.Appendix.Product.Tape
open Finset
variable {R : Type} [CommRing R]

def clip {W : ℕ} (x : Fin W → R) (i : ℕ) := if h : i < W then x ⟨i,h⟩ else 0

def finiteRun (W : ℕ) (L : ℕ → Layer R) (n : ℕ)
    (x : Fin W → R) (o : Fin W) := run W L (clip x) n o.val

theorem act_agree {W : ℕ} {L : Layer R} {x y : ℕ → R}
    (h : ∀ i, i < W → x i = y i) (o : ℕ) : act W L x o = act W L y o := by
  unfold act
  apply sum_congr rfl
  intro j _
  unfold Tap.eval
  by_cases hj : (L o j).src < W
  · simp only [hj,ite_true,h _ hj]
  · simp only [hj,ite_false]

theorem run_agree {W : ℕ} {L : ℕ → Layer R} {x y : ℕ → R}
    (h : ∀ i, i < W → x i = y i) (n : ℕ) (o : ℕ) (ho : o < W) :
    run W L x n o = run W L y n o := by
  induction n generalizing o with
  | zero => exact h o ho
  | succ n ih =>
    change act W (L n) (run W L x n) o = act W (L n) (run W L y n) o
    exact act_agree (fun i hi => ih i hi) o

theorem layer_feasible (W : ℕ) (L : Layer R) :
    Feasible (fun (x : Fin W → R) (o : Fin W) => act W L (clip x) o.val) (W*6) := by
  let src (o : Fin W) (j : ℕ) : Option (Fin W) :=
    if h : (L o.val j).src < W then some ⟨(L o.val j).src,h⟩ else none
  have hh := Feasible.sparse_rows (fun _ : Fin W => range 6)
    (fun o j => (L o.val j).coeff) src
  have he (x : Fin W → R) (o : Fin W) :
      (∑ j ∈ range 6, (L o.val j).coeff * read x (src o j)) =
        act W L (clip x) o.val := by
    unfold act
    apply sum_congr rfl
    intro j _
    by_cases hj : (L o.val j).src < W
    · simp only [src,hj,dite_true,read,Option.elim_some,Tap.eval,ite_true,clip]
    · simp only [src,hj,dite_false,read,Option.elim_none,Tap.eval,ite_false,clip,mul_zero]
  refine (hh.congr he).mono ?_
  simp

theorem run_feasible (W : ℕ) (L : ℕ → Layer R) (n : ℕ) :
    Feasible (finiteRun W L n) (n*(W*6)) := by
  induction n with
  | zero =>
    refine ((Feasible.permute (R:=R) (id : Fin W → Fin W)).congr ?_).mono (by omega)
    intro x o
    simp only [id_eq,finiteRun,run,clip,o.isLt,dite_true]
  | succ n ih =>
    have he (x : Fin W → R) (o : Fin W) :
        act W (L n) (clip (finiteRun W L n x)) o.val = finiteRun W L (n+1) x o := by
      change act W (L n) (clip (finiteRun W L n x)) o.val =
        act W (L n) (run W L (clip x) n) o.val
      apply act_agree
      intro j hj
      simp only [clip,hj,dite_true,finiteRun]
    exact ((ih.seq (layer_feasible W (L n))).congr he).mono (by rw [Nat.succ_mul])

end BSV2.Appendix.Product.Tape

