import BSV2.RAMAccess

/-! Direct quotient evaluation. Every read is either zero at the
sentinel or a supplied entry. This also supplies the finite fallback. -/
namespace BSV2.RAM
open Expr Trace
variable {n b B i j k l x t q c : ℕ} {s m : Mem} {F G : ℕ → ZMod b}

theorem div_mem_or_zero (n d : ℕ) : n/d = 0 ∨ n/d ∈ quotients n := by
  rcases eq_or_ne d 0 with rfl|hd
  · exact Or.inl (Nat.div_zero _)
  rcases le_or_gt d n with h|h
  · exact Or.inr (dual_mem (mem_initial.mpr ⟨Nat.pos_of_ne_zero hd,h⟩))
  · exact Or.inl (Nat.div_eq_of_lt h)

def previousE (i k : ℕ) := op .div (reg i) (op .add (op .div (reg i) (reg k)) (lit 1))

def massE (b i j k c : ℕ) :=
  minus b (load (cellE c (keyE i j (reg k)))) (lookupE i j c (previousE i k))

def termE (b i j k l : ℕ) :=
  times b (massE b i j k 0)
    (lookupE i j 1 (op .div (reg i) (op .mul (reg k) (reg l))))

def nextE (k : ℕ) := op .add (reg k) (lit 1)

def directE (b i j l : ℕ) :=
  sumMod b (slotsE i j)
    (save (entryE (i+2) (j+2) (nextE 1)) (termE b (i+3) (j+3) 0 (l+3)))

variable (h : FitsTables b n B)
include h

theorem previous_ok (m : Mem) (hs : Context s n i j) (hk : s k = x)
    (hx : x ∈ quotients n) : Runs m s B 7 (previous n x) (previousE i k) := by
  have a := slot_ok m i hs.input h.size
  have r := slot_ok m k hk ((mem_initial.mp (quotient_initial hx)).2.trans h.size)
  have u := div_ok a r (quotient_pos hx)
  have hb := (scale_small h.words).2.2
  have v := add_ok u (lit_ok _ _ h.one) (by have := Nat.div_le_self n x; omega)
  exact div_ok a v (Nat.succ_pos _)

theorem next_ok (m : Mem) (hk : s k = x) (hx : x < slots n) :
    Runs m s B 3 (x+1) (nextE k) :=
  add_ok (slot_ok m k hk (hx.le.trans h.count)) (lit_ok _ _ h.one) (hx.trans_le h.count)

variable [NeZero b]

theorem mass_ok (hc : c < 3) (hf : Holds n c F m) (hs : Context s n i j)
    (hk : s k = x) (hx : x ∈ quotients n) : Runs m s B 54 (mass n F x).val (massE b i j k c) := by
  have r := slot_ok m k hk ((mem_initial.mp (quotient_initial hx)).2.trans h.size)
  have a := load_table h hc hf hs r hx
  have d := lookup_ok h hc hf hs (previous_ok h m hs hk hx) (previous_mem hx)
  exact minus_ok h.modulus a d

theorem term_ok (hm : Inputs n F G m) (hs : Context s n i j)
    (hk : s k = x) (hl : s l = t) (hx : x ∈ quotients n) (ht : t ∈ quotients n) :
    Runs m s B 85 (mass n F x * readAt G (n/(x*t))).val (termE b i j k l) := by
  have ha := (mem_initial.mp (quotient_initial hx)).2
  have hb := (mem_initial.mp (quotient_initial ht)).2
  have a := slot_ok m i hs.input h.size
  have r := slot_ok m k hk (ha.trans h.size)
  have v := slot_ok m l hl (hb.trans h.size)
  have e := mul_ok r v ((Nat.mul_le_mul ha hb).trans h.square)
  have d := div_ok a e (Nat.mul_pos (quotient_pos hx) (quotient_pos ht))
  exact times_ok h.modulus (mass_ok h (by decide) hm.1 hs hk hx)
    (lookup_ok h (by decide) hm.2 hs d (div_mem_or_zero _ _))

theorem direct_ok (hm : Inputs n F G m) (hs : Context s n i j)
    (hl : s l = t) (ht : t ∈ quotients n) :
    Runs m s B (10+slots n*107) (direct n F G t).val (directE b i j l) := by
  let f (x : ℕ) := mass n F x * readAt G (n/(x*t))
  rw [show direct n F G t = ∑ r ∈ Finset.range (slots n), f (entry n (r+1))
    from (sum_entries n f).symm]
  apply sum_ok h.modulus (slots_ok h m hs) _ (u:=100)
  intro r hr z
  let w := push (push s r) z.val
  have ctx : Context w n (i+2) (j+2) := ⟨hs.input,hs.root⟩
  have a := entry_ok h ctx (next_ok h m (s:=w) (k:=1) rfl hr)
  have hx := entry_mem (mem_initial.mpr ⟨Nat.succ_pos _,hr⟩)
  have ctx' : Context (push w (entry n (r+1))) n (i+3) (j+3) := ⟨hs.input,hs.root⟩
  exact save_ok a (term_ok h hm ctx' (k:=0) (l:=l+3) rfl hl hx ht) |>.mono (by omega)

end BSV2.RAM
