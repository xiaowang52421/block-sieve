import BSV2.UnitStepMachine

/-! Simulation of a primitive arithmetic block by the unit-step machine. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords

variable {P : List Instr} {bits R i j d : ℕ} {o : Op}
  {w u : WordState P bits R} {v : Data (2^bits) R} {x y : Fin (2^bits)}

private theorem arrayRun_none_at_end {s : Primitive.State bits}
    {t : ℕ} (ht : 0 < t) (h : s.pc.val = (code bits o).size) :
    Primitive.arrayRun (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) t s = none := by
  cases t with
  | zero => omega
  | succ t =>
    have he : (code bits o)[s.pc.val]? = none := by rw [h]; simp
    simp [Primitive.arrayRun, Primitive.arrayStep, he]

private theorem step_inside {s z : Primitive.State bits}
    (hf : P.toArray[w.1.val]? = some (.op d o i j))
    (hx : w.2.read i = some x) (hy : w.2.read j = some y)
    (he : Primitive.arrayStep (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) s = some z) :
    step (w, .inside s) =
      if z.pc.val = (code bits o).size then
        (w.2.set d z.out.toNat).bind (advance P (w.1.val+1))
      else some (w, .inside z) := by
  simp [step, hf, dispatch, hx, hy, arithmetic, he]

private theorem step_ready
    (hf : P.toArray[w.1.val]? = some (.op d o i j))
    (hx : w.2.read i = some x) (hy : w.2.read j = some y)
    (hl : o.legal y.val = true) {z : Primitive.State bits}
    (he : Primitive.arrayStep (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) (first bits) = some z) :
    step (enter w) =
      if z.pc.val = (code bits o).size then
        (w.2.set d z.out.toNat).bind (advance P (w.1.val+1))
      else some (w, .inside z) := by
  simp [step, enter, hf, dispatch, hx, hy, hl, arithmetic, he]

/-- If a nonempty successful primitive run ends at the block boundary, each
step is simulated inside the block. No further step can fetch at the boundary. -/
private theorem resume {s z : Primitive.State bits} {t : ℕ}
    (hf : P.toArray[w.1.val]? = some (.op d o i j))
    (hx : w.2.read i = some x) (hy : w.2.read j = some y)
    (hs : w.2.set d z.out.toNat = some v)
    (ha : advance P (w.1.val+1) v = some (enter u))
    (ht : 0 < t)
    (hr : Primitive.arrayRun (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) t s = some z)
    (hz : z.pc.val = (code bits o).size) :
    run t (w, .inside s) = some (enter u) := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    cases he : Primitive.arrayStep (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) s with
    | none => simp [Primitive.arrayRun, he] at hr
    | some s' =>
      have hr' : Primitive.arrayRun (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) t s' = some z := by
        simpa [Primitive.arrayRun, he] using hr
      by_cases hend : s'.pc.val = (code bits o).size
      · have ht0 : t = 0 := by
          by_contra hn
          have hh := arrayRun_none_at_end (x:=x) (y:=y) (o:=o) (Nat.pos_of_ne_zero hn) hend
          rw [hh] at hr'
          contradiction
        subst t
        have heq : s' = z := Option.some.inj (by simpa [Primitive.arrayRun] using hr')
        subst s'
        have hh : step (w, .inside s) = some (enter u) := by
          simp [step_inside hf hx hy he, hz, hs, ha]
        simp [run, hh]
      · have ht' : 0 < t := by
          by_contra hn
          have ht0 : t = 0 := by omega
          subst t
          have heq : s' = z := Option.some.inj (by simpa [Primitive.arrayRun] using hr')
          exact hend (heq ▸ hz)
        have hh : step (w, .inside s) = some (w, .inside s') := by
          simp [step_inside hf hx hy he, hend]
        simpa [run, hh] using ih ht' hr'

/-- Start a block from the ready phase, then use the interior simulation. -/
theorem simulate_arithmetic {z : Primitive.State bits} {t : ℕ}
    (hf : P.toArray[w.1.val]? = some (.op d o i j))
    (hx : w.2.read i = some x) (hy : w.2.read j = some y)
    (hl : o.legal y.val = true)
    (hs : w.2.set d z.out.toNat = some v)
    (ha : advance P (w.1.val+1) v = some (enter u))
    (ht : 0 < t)
    (hr : Primitive.arrayRun (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) t (first bits) = some z)
    (hz : z.pc.val = (code bits o).size) :
    run t (enter w) = some (enter u) := by
  cases t with
  | zero => omega
  | succ t =>
    cases he : Primitive.arrayStep (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) (first bits) with
    | none => simp [Primitive.arrayRun, he] at hr
    | some s' =>
      have hr' : Primitive.arrayRun (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) t s' = some z := by
        simpa [Primitive.arrayRun, he] using hr
      by_cases hend : s'.pc.val = (code bits o).size
      · have ht0 : t = 0 := by
          by_contra hn
          have hh := arrayRun_none_at_end (x:=x) (y:=y) (o:=o) (Nat.pos_of_ne_zero hn) hend
          rw [hh] at hr'
          contradiction
        subst t
        have heq : s' = z := Option.some.inj (by simpa [Primitive.arrayRun] using hr')
        subst s'
        have hh : step (enter w) = some (enter u) := by
          simp [step_ready hf hx hy hl he, hz, hs, ha]
        simp [run, hh]
      · have ht' : 0 < t := by
          by_contra hn
          have ht0 : t = 0 := by omega
          subst t
          have heq : s' = z := Option.some.inj (by simpa [Primitive.arrayRun] using hr')
          exact hend (heq ▸ hz)
        have hh : step (enter w) = some (w, .inside s') := by
          simp [step_ready hf hx hy hl he, hend]
        simpa [run, hh] using resume hf hx hy hs ha ht' hr' hz

end BSV2.RAM.Machine.UnitStep


