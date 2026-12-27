import BSV2.RAMRules

namespace BSV2.RAM.FiniteWords
open Trace

def Agree (B : ℕ) (m n : Mem) := ∀ a, a ≤ B → m a = n a

theorem expr_out_le (e : Expr) (m s : Mem) :
    (Expr.eval m s e).out ≤ (Expr.eval m s e).peak := by
  induction e generalizing s with
  | lit | reg => exact le_rfl
  | load => exact le_max_right _ _
  | op => exact (le_max_right _ _).trans (le_max_right _ _)
  | branch _ _ _ _ ihl ihr =>
    rw [Expr.eval]
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    simp only [Trace.bind,Trace.pay]
    split
    · exact ihr s
    · exact ihl s
  | save _ _ _ ih => exact (ih _).trans ((le_max_right _ _).trans (le_max_right _ _))
  | seek a e _ _ =>
    rw [Expr.eval]
    exact (seek_le _ _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  | fold a b e _ ihb ihe =>
    rw [Expr.eval]
    let f := fun i v => Expr.eval m (push (push s i) v) e
    let z := (Expr.eval m s b).out
    have hv (i : ℕ) : (loop f z i).out ≤ max (Expr.eval m s b).peak (loop f z i).peak := by
      induction i with
      | zero => exact (ihb _).trans (le_max_left _ _)
      | succ i _ =>
        rw [loop]
        refine le_trans ?_ ((le_max_left _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
        exact ihe _
    exact (hv _).trans (le_max_right _ _)

theorem bind_ext {α β : Type} {x : Trace α} {f g : α → Trace β}
    (h : f x.out = g x.out) : x.bind f = x.bind g := by
  simp only [Trace.bind,h]

theorem loop_ext {α : Type} {f g : ℕ → α → Trace α} {z : α} {B : ℕ}
    (h : ∀ i v, (f i v).peak ≤ B → f i v = g i v) (k : ℕ) :
    (loop f z k).peak ≤ B → loop f z k = loop g z k := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hb
    have hk : (loop f z k).peak ≤ B := (le_max_left _ _).trans hb
    have hs : (f k (loop f z k).out).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    change (loop f z k).bind _ = (loop g z k).bind _
    rw [← ih hk]
    apply bind_ext
    rw [← h k _ hs]

theorem seek_ext {f g : ℕ → Trace ℕ} {B : ℕ}
    (h : ∀ i, (f i).peak ≤ B → f i = g i) (i k : ℕ) :
    (seek f i k).peak ≤ B → seek f i k = seek g i k := by
  induction k generalizing i with
  | zero => intro _; rfl
  | succ k ih =>
    intro hb
    have ht : (f i).peak ≤ B := by
      simp only [seek,Trace.bind,Trace.pay] at hb
      split at hb <;> omega
    have he := h i ht
    by_cases hz : (f i).out = 0
    · simp only [seek,Trace.bind,Trace.pay,← he,hz,ite_true]
    · have hn : (seek f (i+1) k).peak ≤ B := by
        simp only [seek,Trace.bind,Trace.pay,hz,ite_false] at hb
        omega
      simp only [seek,Trace.bind,Trace.pay,← he,hz,ite_false]
      rw [ih _ hn]

theorem expr_ext (e : Expr) (m n : Mem) {B : ℕ} (hm : Agree B m n) :
    ∀ s, (Expr.eval m s e).peak ≤ B → Expr.eval m s e = Expr.eval n s e := by
  induction e with
  | lit | reg => intro s hb; rfl
  | load a ih =>
    intro s hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hi : (Expr.eval m s a).out ≤ B := (expr_out_le a m s).trans ha
    simp only [Expr.eval,← ih s ha,Trace.bind,Trace.pay,← hm _ hi]
  | op o a b ia ib =>
    intro s hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hc : (Expr.eval m s b).peak ≤ B :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    simp only [Expr.eval,← ia s ha,← ib s hc]
  | branch a b c ia ib ic =>
    intro s hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    rw [Expr.eval,Expr.eval,← ia s ha]
    by_cases hz : (Expr.eval m s a).out = 0
    · have hc : (Expr.eval m s c).peak ≤ B := by
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_true] at hb
        omega
      apply bind_ext
      simp only [hz,ite_true,Trace.bind,Trace.pay,← ic s hc]
    · have hc : (Expr.eval m s b).peak ≤ B := by
        simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_false] at hb
        omega
      apply bind_ext
      simp only [hz,ite_false,Trace.bind,Trace.pay,← ib s hc]
  | save a b ia ib =>
    intro s hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hc : (Expr.eval m (push s (Expr.eval m s a).out) b).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    rw [Expr.eval,Expr.eval,← ia s ha]
    apply bind_ext
    simp only [Trace.bind,Trace.pay,← ib _ hc]
  | fold a b c ia ib ic =>
    intro s hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hd : (Expr.eval m s b).peak ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
    have hl : (loop (fun i v => Expr.eval m (push (push s i) v) c)
          (Expr.eval m s b).out (Expr.eval m s a).out).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    have he := loop_ext (fun i v hv => ic (push (push s i) v) hv) _ hl
    rw [Expr.eval,Expr.eval,← ia s ha]
    apply bind_ext
    rw [← ib s hd]
    apply bind_ext
    exact he
  | seek a b ia ib =>
    intro s hb
    have ha : (Expr.eval m s a).peak ≤ B := (le_max_left _ _).trans hb
    have hl : (seek (fun i => Expr.eval m (push s i) b) 0 (Expr.eval m s a).out).peak ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    have he := seek_ext (fun i hi => ib (push s i) hi) 0 _ hl
    rw [Expr.eval,Expr.eval,← ia s ha]
    apply bind_ext
    simpa only [Trace.bind,Trace.pay] using congrArg (fun v => (pay () 1 0).bind (fun _ => v)) he

end BSV2.RAM.FiniteWords

