import BSV2.RAMArgs
import BSV2.RAMInvariant
import BSV2.RAMPlaneCode

/-! Register renaming and finite execution fragments with a live
memory counter. Fragments compose even when one leaves a live counter. -/
namespace BSV2.RAM
variable {m w y v s r : Mem} {B t k j i a : ℕ} {c : Cmd}

def Cmd.rename : Cmd → Mem → Cmd
  | .skip, _ => .skip
  | .store a e, r => .store (reindex a r) (reindex e r)
  | .seq c d, r => .seq (c.rename r) (d.rename r)
  | .branch a c d, r => .branch (reindex a r) (c.rename r) (d.rename r)
  | .save a c, r => .save (reindex a r) (c.rename (push (Nat.succ ∘ r) 0))
  | .repeatN a c, r => .repeatN (reindex a r) (c.rename (push (Nat.succ ∘ r) 0))

theorem Cmd.rename_eval (c : Cmd) (m v s r : Mem) (h : ∀ i, v (r i) = s i) :
    (c.rename r).eval m v = c.eval m s := by
  induction c generalizing m v s r with
  | skip => rfl
  | store => simp only [rename,eval,reindex_eval _ _ _ _ _ h]
  | seq _ _ hc hd => simp only [rename,eval,hc _ _ _ _ h,hd _ _ _ _ h]
  | branch _ _ _ hc hd =>
    simp only [rename,eval,reindex_eval _ _ _ _ _ h,hc _ _ _ _ h,hd _ _ _ _ h]
  | save _ _ hc =>
    simp only [rename,eval,reindex_eval _ _ _ _ _ h,hc _ _ _ _ (push_reindex h _)]
  | repeatN _ _ hc =>
    simp only [rename,eval,reindex_eval _ _ _ _ _ h,hc _ _ _ _ (push_reindex h _)]

theorem Cmd.rebind (h : Cmd.Runs m s B t w c) (hr : ∀ i, v (r i) = s i) :
    Cmd.Runs m v B t w (c.rename r) := by
  unfold Cmd.Runs
  rwa [Cmd.rename_eval _ _ _ _ _ hr]

inductive Chain (a : ℕ) (s : Mem) (B t : ℕ) (c : Cmd) : ℕ → Mem → Mem → Prop
  | nil (m : Mem) : Chain a s B t c 0 m m
  | cons {k : ℕ} {m v w : Mem} : 0 < m a → m a ≤ B → Cmd.Runs m s B t v c →
      Chain a s B t c k v w → Chain a s B t c (k+1) m w

theorem Chain.single (hp : 0 < m a) (hb : m a ≤ B) (h : Cmd.Runs m s B t w c) :
    Chain a s B t c 1 m w := .cons hp hb h (.nil _)

theorem Chain.trans (h : Chain a s B t c k m v) (g : Chain a s B t c j v w) :
    Chain a s B t c (k+j) m w := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | cons hp hb he _ ih =>
    rw [Nat.succ_add]
    exact .cons hp hb he (ih g)

theorem Chain.empty (h : Chain a s B t c 0 m w) : m=w := by cases h; rfl

theorem Chain.enabled (h : Chain a s B t c k m w) (hk : 0<k) : 0<m a ∧ m a ≤ B := by
  cases h with
  | nil => omega
  | cons hp hb => exact ⟨hp,hb⟩

end BSV2.RAM
