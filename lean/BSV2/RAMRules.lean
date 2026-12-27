import BSV2.RAM

/-! Compositional verification rules for the fixed syntax. Bounds are
proved about the evaluator rather than supplied to the interpreter. -/
namespace BSV2.RAM
open Trace
variable {m m' m'' s : Mem} {B x y z k t u t' : ℕ}

namespace Expr
variable {a b e f : Expr} {o : Op}

abbrev Runs (m s : Mem) (B t x : ℕ) (e : Expr) := Good B t x (eval m s e)

theorem lit_ok (m s : Mem) (h : x ≤ B) : Runs m s B 1 x (lit x) := good_pay x h _

theorem reg_ok (m : Mem) (i : ℕ) (h : s i ≤ B) :
    Runs m s B 1 (s i) (reg i) := good_pay _ h _

theorem load_ok (h : Runs m s B t x a) (hv : m x ≤ B) :
    Runs m s B (t+1) (m x) (load a) :=
  h.bind (good_pay _ hv _)

theorem op_ok (o : Op) (ha : Runs m s B t x a) (hb : Runs m s B u y b)
    (hr : o.run x y ≤ B) (hl : o.legal y = true := by rfl) :
    Runs m s B (t+(u+o.time)) (o.run x y) (op o a b) :=
  ha.bind (hb.bind ⟨rfl,le_rfl,hr,hl⟩)

theorem lt_ok (ha : Runs m s B t x a) (hb : Runs m s B u y b) (hB : 1 ≤ B) :
    Runs m s B (t+(u+1)) (if x < y then 1 else 0) (op .lt a b) :=
  op_ok .lt ha hb (by simp only [Op.run]; split <;> omega)

theorem eq_ok (ha : Runs m s B t x a) (hb : Runs m s B u y b) (hB : 1 ≤ B) :
    Runs m s B (t+(u+1)) (if x = y then 1 else 0) (op .eq a b) :=
  op_ok .eq ha hb (by simp only [Op.run]; split <;> omega)

theorem yes_ok (ha : Runs m s B t x a) (hx : x ≠ 0) (he : Runs m s B u y e) (f : Expr) :
    Runs m s B (t+(1+u)) y (branch a e f) := by
  unfold Runs
  rw [eval]
  apply ha.bind
  apply (good_pay () (Nat.zero_le B) 1).bind
  rwa [ite_eq_right hx]

theorem no_ok (ha : Runs m s B t 0 a) (e : Expr) (hf : Runs m s B u y f) :
    Runs m s B (t+(1+u)) y (branch a e f) := by
  unfold Runs
  rw [eval]
  apply ha.bind
  apply (good_pay () (Nat.zero_le B) 1).bind
  exact hf

theorem save_ok (ha : Runs m s B t x a) (he : Runs m (push s x) B u y e) :
    Runs m s B (t+(1+u)) y (save a e) := by
  unfold Runs
  rw [eval]
  exact ha.bind ((good_pay () (Nat.zero_le B) 1).bind he)

theorem fold_ok (ha : Runs m s B t k a) (hb : Runs m s B u z b)
    (hk : k ≤ B) (v : ℕ → ℕ) (hz : v 0 = z)
    (hs : ∀ i < k, Runs m (push (push s i) (v i)) B t' (v (i+1)) e) :
    Runs m s B (t+(u+(2+k*(t'+3)))) (v k) (fold a b e) := by
  unfold Runs
  rw [eval]
  exact ha.bind (hb.bind (good_loop v hz hk hs))

theorem seek_ok (ha : Runs m s B t k a) (hx : x ≤ k) (hb : x ≤ B)
    (hs : ∀ i ≤ x, Runs m (push s i) B u (if i < x then 1 else 0) e) :
    Runs m s B (t+(1+(x*(u+3)+(u+2)))) x (seek a e) := by
  unfold Runs
  rw [eval]
  apply ha.bind
  apply (good_pay () (Nat.zero_le B) 1).bind
  simpa only [Nat.sub_zero] using good_seek (test:=fun i => eval m (push s i) e)
    (Nat.zero_le x) (k:=k) (by omega) hb (fun j _ => hs j)

theorem result_le (h : Runs m s B t x a) : x ≤ B := by
  have step (e : Expr) (s : Mem) : (eval m s e).out ≤ (eval m s e).peak := by
    induction e generalizing s with
    | lit | reg => exact le_rfl
    | load => exact le_max_right _ _
    | op => exact (le_max_right _ _).trans (le_max_right _ _)
    | branch _ l r _ ihl ihr =>
      rw [eval]
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      simp only [Trace.bind,Trace.pay]
      split
      · exact ihr s
      · exact ihl s
    | save _ _ _ ih => exact (ih _).trans ((le_max_right _ _).trans (le_max_right _ _))
    | seek a e _ _ =>
      rw [eval]
      exact (seek_le _ _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    | fold a b e _ ihb ihe =>
      rw [eval]
      let f := fun i v => eval m (push (push s i) v) e
      let z := (eval m s b).out
      have hv (i : ℕ) : (loop f z i).out ≤ max (eval m s b).peak (loop f z i).peak := by
        induction i with
        | zero => exact (ihb _).trans (le_max_left _ _)
        | succ i _ =>
          rw [loop]
          refine le_trans ?_ ((le_max_left _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))
          exact ihe _
      exact (hv _).trans (le_max_right _ _)
  rw [← h.1]
  exact (step _ _).trans h.2.2.1

end Expr

namespace Cmd
variable {a v : Expr} {c d : Cmd}

abbrev Runs (m s : Mem) (B t : ℕ) (m' : Mem) (c : Cmd) := Good B t m' (eval m s c)

theorem store_ok (ha : Expr.Runs m s B t x a) (hv : Expr.Runs m s B u y v) :
    Runs m s B (t+(u+1)) (write m x y) (store a v) := by
  unfold Runs
  rw [eval]
  exact ha.bind (hv.bind (good_pay _ (Nat.zero_le B) _))

theorem seq_ok (hc : Runs m s B t m' c) (hd : Runs m' s B u m'' d) :
    Runs m s B (t+u) m'' (seq c d) := by
  unfold Runs
  rw [eval]
  exact hc.bind hd

theorem save_ok (ha : Expr.Runs m s B t x a) (he : Runs m (push s x) B u m' c) :
    Runs m s B (t+(1+u)) m' (save a c) := by
  unfold Runs
  rw [eval]
  exact ha.bind ((good_pay () (Nat.zero_le B) 1).bind he)

theorem repeat_ok (ha : Expr.Runs m s B t k a) (f : ℕ → Mem) (hz : f 0 = m)
    (hs : ∀ i < k, Runs (f i) (push s i) B u (f (i+1)) c) :
    Runs m s B (t+(2+k*(u+3))) (f k) (repeatN a c) := by
  unfold Runs
  rw [eval]
  exact ha.bind (good_loop f hz (Expr.result_le ha) hs)

end Cmd

end BSV2.RAM
