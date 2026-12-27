import BSV2.LunaEdgesLowerBasic

namespace BSV2.RAM.Lower

def Below (n : ℕ) (ρ : Mem) (d : ℕ) : Prop := ∀ i < n, ρ i < d
def Agree (n : ℕ) (ρ s : Mem) (c : Cfg) : Prop := ∀ i < n, c.regs (ρ i) = s i

/-- A compiled expression preserves the heap and the registers below the
scratch base, and returns the source value at the scratch base. -/
structure Sim (d : ℕ) (s : Cfg) (v : Trace ℕ) (u : Trace Cfg) : Prop where
  mem : u.out.mem = s.mem
  keep : ∀ i < d, u.out.regs i = s.regs i
  value : u.out.regs d = v.out
  ticks : u.ticks ≤ 10*v.ticks
  peak : u.peak ≤ v.peak
  valid : u.valid = v.valid

@[simp] theorem Cfg.set_mem (s : Cfg) (d x : ℕ) : (s.set d x).mem = s.mem := rfl
@[simp] theorem Cfg.set_same (s : Cfg) (d x : ℕ) : (s.set d x).regs d = x := by
  simp [Cfg.set,write]
theorem Cfg.set_other (s : Cfg) {d i x : ℕ} (h : i ≠ d) :
    (s.set d x).regs i = s.regs i := by
  simp [Cfg.set,write,h]

theorem Agree.mono {n k : ℕ} {ρ s : Mem} {c : Cfg}
    (h : Agree n ρ s c) (hk : k ≤ n) : Agree k ρ s c :=
  fun i hi => h i (hi.trans_le hk)

theorem Below.mono {n k d : ℕ} {ρ : Mem}
    (h : Below n ρ d) (hk : k ≤ n) : Below k ρ d :=
  fun i hi => h i (hi.trans_le hk)

theorem Agree.keep {n d : ℕ} {ρ s : Mem} {c c' : Cfg}
    (h : Agree n ρ s c) (hb : Below n ρ d) (hk : ∀ i < d, c'.regs i = c.regs i) :
    Agree n ρ s c' :=
  fun i hi => (hk _ (hb i hi)).trans (h i hi)

theorem Agree.push {n : ℕ} {ρ s : Mem} {c : Cfg} {x a : ℕ}
    (h : Agree n ρ s c) (hx : c.regs x = a) :
    Agree (n+1) (BSV2.RAM.push ρ x) (BSV2.RAM.push s a) c := by
  intro i hi
  cases i with
  | zero => exact hx
  | succ i => exact h i (by omega)

theorem Below.push {n d x : ℕ} {ρ : Mem} (h : Below n ρ d) (hx : x < d) :
    Below (n+1) (BSV2.RAM.push ρ x) d := by
  intro i hi
  cases i with
  | zero => exact hx
  | succ i => exact h i (by omega)

end BSV2.RAM.Lower

