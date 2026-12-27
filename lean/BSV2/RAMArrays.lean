import BSV2.RAMStream

/-! Array intervals and frame rules. Adjacent passes can be combined
without any assumption on the initial contents of a scratch interval. -/
namespace BSV2.RAM
open Expr
variable {a b i j k l d t N n u x B : ℕ} {s m v w : Mem} {f : ℕ → ℕ}

def ArrayAt (m : Mem) (a N : ℕ) (f : ℕ → ℕ) := ∀ i < N, m (a+i) = f i

theorem ArrayAt.left (h : ArrayAt m a N f) (hk : Keeps b n m w) (hp : a+N ≤ b) :
    ArrayAt w a N f := by
  intro i hi
  rw [hk _ (Or.inl (by omega)),h i hi]

theorem ArrayAt.right (h : ArrayAt m a N f) (hk : Keeps b n m w) (hp : b+n ≤ a) :
    ArrayAt w a N f := by
  intro i hi
  rw [hk _ (Or.inr (by omega)),h i hi]

theorem Keeps.adjacent (h : Keeps a i m v) (g : Keeps (a+i) j v w) :
    Keeps a (i+j) m w := by
  intro r hr
  rw [g _ (by omega),h _ (by omega)]

theorem Keeps.trans (h : Keeps a i m v) (g : Keeps a i v w) : Keeps a i m w :=
  fun _ hr => (g _ hr).trans (h _ hr)

theorem Keeps.subset (h : Keeps a i m v) (l : b ≤ a) (r : a+i ≤ b+j) : Keeps b j m v :=
  fun _ hr => h _ (by omega)

theorem stream_data {e : Expr} (h : a+N ≤ B) (hl : s i = a) (hn : s j = N)
    (f : ℕ → ℕ)
    (step : ∀ r < N, ∀ v, Keeps a r m v → ArrayAt v a r f → Runs v (push s r) B t (f r) e) :
    ∃ w, Cmd.Runs m s B (3+N*(t+7)) w (stream i j e) ∧ Keeps a N m w ∧ ArrayAt w a N f :=
  stream_ok h hl hn (fun i x => x = f i) (fun r hr v hk hv => ⟨_,step r hr v hk hv,rfl⟩)

def indexE (i : ℕ) (e : Expr) := load (op .add (reg i) e)

theorem index_ok {e : Expr} (h : a+N ≤ B) (hl : s i = a) (hf : ArrayAt m a N f)
    (he : Runs m s B t x e) (hx : x < N) (hb : f x ≤ B) :
    Runs m s B (t+3) (f x) (indexE i e) := by
  have ha := slot_ok m i hl (show a ≤ B by omega)
  exact (read_ok (add_ok ha he (by omega)) (hf x hx) hb).mono (by omega)

def roots (i j : ℕ) := op .add (reg i) (reg j)

theorem pair_ok (m : Mem) (ha : s i = a) (hb : s j = b) (h : a+b ≤ B) :
    Runs m s B 3 (a+b) (roots i j) :=
  add_ok (slot_ok m i ha (by omega)) (slot_ok m j hb (by omega)) h

def zeros (i j : ℕ) := stream i j (lit 0)

theorem zeros_ok (m : Mem) (ha : s i = a) (hb : s j = N) (h : a+N ≤ B) :
    ∃ w, Cmd.Runs m s B (3+N*8) w (zeros i j) ∧ Keeps a N m w ∧ ArrayAt w a N (fun _ => 0) :=
  stream_data h ha hb _ (fun _ _ _ _ _ => lit_ok _ _ (Nat.zero_le _))

end BSV2.RAM
