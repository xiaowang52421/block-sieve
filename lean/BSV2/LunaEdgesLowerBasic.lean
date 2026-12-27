import BSV2.RAMRules

/-! A structured instruction machine with fixed register names. All values
accessed by a primitive contribute to its peak. -/
namespace BSV2.RAM.Lower

structure Cfg where
  mem : Mem
  regs : Mem

def Cfg.set (s : Cfg) (d x : ℕ) : Cfg := { s with regs := write s.regs d x }
def Cfg.put (s : Cfg) (a x : ℕ) : Cfg := { s with mem := write s.mem a x }

inductive Code where
  | lit (d x : ℕ)
  | mov (d a : ℕ)
  | load (d a : ℕ)
  | store (a v : ℕ)
  | op (d : ℕ) (o : Op) (a b : ℕ)
  | seq (a b : Code)
  | branch (t : ℕ) (yes no : Code)
  | loop (t : ℕ) (body : Code)

def pre (k p : ℕ) (u : Trace Cfg) : Trace Cfg :=
  ⟨u.out,k+u.ticks,max p u.peak,u.valid⟩

inductive Exec : Code → Cfg → Trace Cfg → Prop where
  | lit (s : Cfg) (d x : ℕ) :
      Exec (.lit d x) s (Trace.pay (s.set d x) 1 x)
  | mov (s : Cfg) (d a : ℕ) :
      Exec (.mov d a) s (Trace.pay (s.set d (s.regs a)) 1 (s.regs a))
  | load (s : Cfg) (d a : ℕ) :
      Exec (.load d a) s
        (Trace.pay (s.set d (s.mem (s.regs a))) 1
          (max (s.regs a) (s.mem (s.regs a))))
  | store (s : Cfg) (a v : ℕ) :
      Exec (.store a v) s
        (Trace.pay (s.put (s.regs a) (s.regs v)) 1
          (max (s.regs a) (s.regs v)))
  | op (s : Cfg) (d : ℕ) (o : Op) (a b : ℕ) :
      Exec (.op d o a b) s
        ⟨s.set d (o.run (s.regs a) (s.regs b)),o.time,
          max (s.regs a) (max (s.regs b) (o.run (s.regs a) (s.regs b))),
          o.legal (s.regs b)⟩
  | seq {a b : Code} {s : Cfg} {u v : Trace Cfg} :
      Exec a s u → Exec b u.out v →
      Exec (.seq a b) s (u.bind fun _ => v)
  | yes {t : ℕ} {a b : Code} {s : Cfg} {u : Trace Cfg} :
      s.regs t ≠ 0 → Exec a s u → Exec (.branch t a b) s (pre 1 (s.regs t) u)
  | no {t : ℕ} {a b : Code} {s : Cfg} {u : Trace Cfg} :
      s.regs t = 0 → Exec b s u → Exec (.branch t a b) s (pre 1 (s.regs t) u)
  | done {t : ℕ} {b : Code} {s : Cfg} :
      s.regs t = 0 → Exec (.loop t b) s (Trace.pay s 1 (s.regs t))
  | step {t : ℕ} {b : Code} {s : Cfg} {u v : Trace Cfg} :
      s.regs t ≠ 0 → Exec b s u → Exec (.loop t b) u.out v →
      Exec (.loop t b) s (pre 1 (s.regs t) (u.bind fun _ => pre 1 0 v))

/-- A counted loop, using a counter, accumulator and comparison flag. -/
def foldCode (d : ℕ) (count init step : Code) : Code :=
  .seq count <| .seq init <| .seq (.lit (d+2) 0) <|
  .seq (.op (d+3) .lt (d+2) d) <|
  .seq (.loop (d+3) (.seq step <| .seq (.mov (d+1) (d+3)) <|
    .seq (.lit (d+4) 1) <| .seq (.op (d+2) .add (d+2) (d+4))
      (.op (d+3) .lt (d+2) d))) (.mov d (d+1))

/-- A bounded search, stopping on the first zero test. -/
def seekCode (d : ℕ) (bound test : Code) : Code :=
  .seq bound <| .seq (.lit (d+1) 0) <| .seq (.op (d+2) .lt (d+1) d) <|
  .seq (.loop (d+2) (.seq test <|
    .branch (d+2)
      (.seq (.lit (d+3) 1) <| .seq (.op (d+1) .add (d+1) (d+3))
        (.op (d+2) .lt (d+1) d))
      (.lit (d+2) 0))) (.mov d (d+1))

end BSV2.RAM.Lower

