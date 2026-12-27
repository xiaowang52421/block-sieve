import BSV2.RAMRules

/-! Passing arguments to finite programs. The operand expressions are
written in the caller's context. Renaming under binders costs nothing
at run time, while evaluating and saving every operand is charged. -/
namespace BSV2.RAM

def reindex : Expr → (ℕ → ℕ) → Expr
  | .lit x, _ => .lit x
  | .reg i, r => .reg (r i)
  | .load a, r => .load (reindex a r)
  | .op o a b, r => .op o (reindex a r) (reindex b r)
  | .branch a b c, r => .branch (reindex a r) (reindex b r) (reindex c r)
  | .save a e, r => .save (reindex a r) (reindex e (push (Nat.succ ∘ r) 0))
  | .fold a b e, r =>
    .fold (reindex a r) (reindex b r) (reindex e (push (Nat.succ ∘ push (Nat.succ ∘ r) 0) 0))
  | .seek a e, r => .seek (reindex a r) (reindex e (push (Nat.succ ∘ r) 0))

theorem push_reindex {v s r : Mem} (h : ∀ i, v (r i) = s i) (x : ℕ) :
    ∀ i, push v x (push (Nat.succ ∘ r) 0 i) = push s x i
  | 0 => rfl
  | i+1 => h i

theorem reindex_eval (e : Expr) (m v s r : Mem) (h : ∀ i, v (r i) = s i) :
    (reindex e r).eval m v = e.eval m s := by
  induction e generalizing v s r with
  | lit => rfl
  | reg i => simp only [reindex,Expr.eval,h]
  | load a ih => rw [reindex,Expr.eval,Expr.eval,ih v s r h]
  | op _ _ _ ha hb => simp only [reindex,Expr.eval,ha v s r h,hb v s r h]
  | branch _ _ _ ha hb hc => simp only [reindex,Expr.eval,ha v s r h,hb v s r h,hc v s r h]
  | save _ _ ha hb =>
    have H := fun x => hb _ _ _ (push_reindex h x)
    simp only [reindex,Expr.eval,ha v s r h,H]
  | fold _ _ _ ha hb hc =>
    have H := fun x y => hc _ _ _ (push_reindex (push_reindex h x) y)
    simp only [reindex,Expr.eval,ha v s r h,hb v s r h,H]
  | seek _ _ ha hb =>
    have H := fun x => hb _ _ _ (push_reindex h x)
    simp only [reindex,Expr.eval,ha v s r h,H]

def frame (s : Mem) : List ℕ → Mem
  | [] => s
  | x::xs => push (frame s xs) x

theorem frame_get (s : Mem) (xs : List ℕ) (i : ℕ) : frame s xs (i+xs.length) = s i := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

def Cmd.call : List Expr → Cmd → Cmd
  | [], c => c
  | a::as, c => call as (.save (reindex a (fun i => i+as.length)) c)

inductive Args (m s : Mem) (B : ℕ) : ℕ → List ℕ → List Expr → Prop
  | nil : Args m s B 0 [] []
  | cons {x xs t u a as} : Expr.Runs m s B t x a → Args m s B u xs as →
      Args m s B (t+1+u) (x::xs) (a::as)

variable {m s w : Mem} {B t u : ℕ} {xs : List ℕ} {es : List Expr} {c : Cmd}

theorem Args.length (h : Args m s B t xs es) : es.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem Cmd.call_ok (h : Args m s B t xs es) (hc : Cmd.Runs m (frame s xs) B u w c) :
    Cmd.Runs m s B (t+u) w (.call es c) := by
  induction h generalizing u c with
  | nil => rw [Nat.zero_add]; exact hc
  | @cons x xs t v a as ha hs ih =>
    have e : Expr.Runs m (frame s xs) B t x (reindex a (fun i => i+as.length)) := by
      unfold Expr.Runs
      rw [reindex_eval a _ _ s _ (by rw [hs.length]; exact frame_get s xs)]
      exact ha
    exact (ih (Cmd.save_ok e hc)).mono (by omega)

end BSV2.RAM
