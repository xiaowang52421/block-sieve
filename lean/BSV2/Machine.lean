import BSV2.Packed

/-! A packed execution kernel with an actual list of instructions, word addresses and writes. -/
namespace BSV2.Packed
variable {b h : ℕ} {I O : Type}

structure Inst (b h : ℕ) where
  left : ℕ
  right : ℕ
  a : Block b h
  bcoef : Block b h

abbrev Mem (b h : ℕ) := ℕ → Block b h

def addr (ρ : I → ℕ) (x : Option I) := x.elim 0 ρ
def grow (ρ : I → ℕ) (d : ℕ) (x : Option I) := x.elim d ρ

theorem addr_some (ρ : I → ℕ) (i : I) : addr ρ (some i) = ρ i := rfl
theorem addr_none (ρ : I → ℕ) : addr ρ none = 0 := rfl

def safe (ρ : I → ℕ) (d : ℕ) := 0 < d ∧ ∀ i, ρ i < d

theorem safe_addr {ρ : I → ℕ} {d : ℕ} (hs : safe ρ d) (i : Option I) :
    addr ρ i < d := by
  cases i
  · exact hs.1
  · exact hs.2 _

theorem safe_grow {ρ : I → ℕ} {d : ℕ} (hs : safe ρ d) : safe (grow ρ d) (d+1) := by
  refine ⟨Nat.succ_pos _,?_⟩
  rintro (_|i)
  · exact Nat.lt_succ_self _
  · exact (hs.2 i).trans (Nat.lt_succ_self _)

variable [NeZero b]

def instr (g : Gate (Vec b h) I) (ρ : I → ℕ) : Inst b h :=
  ⟨addr ρ g.left,addr ρ g.right,writeVec g.a,writeVec g.b⟩

/-- Each instruction makes two multiplies and one add by table,
followed by exactly one store. Register 0 is a permanent all-zero word. -/
def step (d : ℕ) (m : Mem b h) (g : Inst b h) : Mem b h :=
  Function.update m d (add (mul g.a (m g.left)) (mul g.bcoef (m g.right)))

def execute : List (Inst b h) → ℕ → Mem b h → Mem b h
  | [],_,m => m
  | g::gs,d,m => execute gs (d+1) (step d m g)

def compile {I : Type} (P : Net (Vec b h) I O) (ρ : I → ℕ) (d : ℕ) :
    List (Inst b h) × (O → ℕ) :=
  match P with
  | .finish f => ([],fun o => addr ρ (f o))
  | .gate g p =>
    let tail := compile p (grow ρ d) (d+1)
    (instr g ρ :: tail.1,tail.2)

theorem compile_size (P : Net (Vec b h) I O) (ρ : I → ℕ) (d : ℕ) :
    (compile P ρ d).1.length = P.size := by
  induction P generalizing d with
  | finish => rfl
  | gate g p ih => simp only [compile,List.length_cons,ih,Net.size]

def clean : ℕ → List (Inst b h) → Prop
  | _,[] => True
  | d,g::gs => g.left < d ∧ g.right < d ∧ clean (d+1) gs

theorem compile_clean (P : Net (Vec b h) I O) {ρ : I → ℕ} {d : ℕ} (hs : safe ρ d) :
    clean d (compile P ρ d).1 ∧ safe (compile P ρ d).2 (d+P.size) := by
  induction P generalizing d with
  | finish f => exact ⟨trivial,hs.1,fun i => safe_addr hs _⟩
  | gate g p ih =>
    obtain ⟨hh,he⟩ := ih (safe_grow hs)
    simp only [compile,clean,Net.size]
    rw [show d+(p.size+1) = d+1+p.size by omega]
    exact ⟨⟨safe_addr hs _,safe_addr hs _,hh⟩,he⟩

def represents (m : Mem b h) (ρ : I → ℕ) (x : I → Vec b h) :=
  m 0 = writeVec (0 : Vec b h) ∧ ∀ i, m (ρ i) = writeVec (x i)

theorem operand {m : Mem b h} {ρ : I → ℕ} {x : I → Vec b h} (hx : represents m ρ x)
    (i : Option I) : m (addr ρ i) = writeVec (read x i) := by
  cases i
  · exact hx.1
  · exact hx.2 _

theorem step_correct {m : Mem b h} {ρ : I → ℕ} {x : I → Vec b h} {d : ℕ}
    (hs : safe ρ d) (hx : represents m ρ x) (g : Gate (Vec b h) I) :
    represents (step d m (instr g ρ)) (grow ρ d) (g.next x) := by
  constructor
  · rw [step,Function.update_of_ne hs.1.ne]
    exact hx.1
  · rintro (_|i)
    · change step _ _ _ d = writeVec (g.run x)
      rw [step,Function.update_self]
      simp only [instr,operand hx,mul_eq,add_eq,Gate.run]
    · change step _ _ _ (ρ i) = writeVec (x i)
      rw [step,Function.update_of_ne (hs.2 i).ne]
      exact hx.2 _

theorem execute_correct (P : Net (Vec b h) I O)
    {m : Mem b h} {ρ : I → ℕ} {x : I → Vec b h} {d : ℕ}
    (hs : safe ρ d) (hx : represents m ρ x) :
    represents (execute (compile P ρ d).1 d m) (compile P ρ d).2 (P.run x) := by
  induction P generalizing d m with
  | finish f => exact ⟨hx.1,fun o => operand hx (f o)⟩
  | gate g p ih =>
    simp only [compile,execute,Net.run]
    exact ih (safe_grow hs) (step_correct hs hx g)

theorem batch_correct (P : Net (ZMod b) I O)
    {m : Mem b h} {ρ : I → ℕ} {x : I → Vec b h} {d : ℕ}
    (hs : safe ρ d) (hx : represents m ρ x) :
    let tape := compile (P.specialize Net.broadcast) ρ d
    tape.1.length = P.size ∧ clean d tape.1 ∧
      (∀ o j, readVec (execute tape.1 d m (tape.2 o)) j = P.run (fun i => x i j) o) := by
  let Q := P.specialize (Net.broadcast (J:=Lane b h))
  have h1 := execute_correct Q hs hx
  exact ⟨(compile_size Q ρ d).trans (P.size_specialize _), (compile_clean Q hs).1,
    fun o j => by
      change readVec (execute (compile Q ρ d).1 d m ((compile Q ρ d).2 o)) j = _
      rw [h1.2 o,roundtrip,Net.run_broadcast]⟩

end BSV2.Packed

