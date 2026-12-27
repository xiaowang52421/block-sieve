import BSV2.LunaMovesPrimitiveBranch

/-! Correctness and exact cost of the finite-word macro expansion. -/
namespace BSV2.RAM.Machine.BitCost.Primitive

theorem leaf_run {w base : ℕ} {rom : List (Instr w)} {x y z : BitVec w}
    {i : Instr w} (h : At rom base [i]) (hb : base+1 < 2^w)
    (hp : ∀ s : State w, (act x y s i).pc = next s)
    (ho : ∀ s : State w, (act x y s i).out = z)
    (s : State w) (hs : s.pc.val = base) :
    ∃ v, run rom x y 1 s = some v ∧ v.pc.val = base+1 ∧ v.out = z := by
  have hh : rom[base]? = some i := h.head
  refine ⟨act x y s i, run_one (by simpa only [hs] using hh), ?_, ho s⟩
  simp only [hp, next, hs]
  exact addr_val hb

theorem branch_yes {w base na nb : ℕ} {rom yes no : List (Instr w)} {test : Test}
    (h : At rom base (branch w base test na nb yes no)) : At rom (base+2) yes := by
  have hh : At rom base ([.cmp test, .brFalse (addr w (base+3+na))] ++
      (yes ++ ([.jump (addr w (base+3+na+nb))] ++ no))) := by
    simpa only [branch, List.append_assoc] using h
  simpa only [List.length_cons, List.length_nil, Nat.add_zero] using hh.right.left

theorem branch_no {w base na nb : ℕ} {rom yes no : List (Instr w)} {test : Test}
    (hy : yes.length = na)
    (h : At rom base (branch w base test na nb yes no)) : At rom (base+3+na) no := by
  have hh : At rom base ([.cmp test, .brFalse (addr w (base+3+na))] ++
      (yes ++ ([.jump (addr w (base+3+na+nb))] ++ no))) := by
    simpa only [branch, List.append_assoc] using h
  have he : base + [Instr.cmp test, .brFalse (addr w (base+3+na))].length +
      yes.length + [Instr.jump (addr w (base+3+na+nb))].length = base+3+na := by
    simp only [List.length_cons, List.length_nil, hy]
    omega
  have hn := hh.right.right.right
  rw [he] at hn
  exact hn
theorem compile_run {w : ℕ} (c : Code) (x y : BitVec w) :
    ∀ {rom : List (Instr w)} {base : ℕ},
    base+size c < 2^w → At rom base (compile w base c) →
    ∀ s : State w, s.pc.val = base →
    ∃ v, run rom x y (c.cost x y) s = some v ∧
      v.pc.val = base+size c ∧ v.out = c.eval x y := by
  induction c with
  | prim op =>
    intro rom base hb h s hs
    exact leaf_run h hb (fun _ => rfl) (fun _ => primValue_eq op x y) s hs
  | copyX =>
    intro rom base hb h s hs
    exact leaf_run h hb (fun _ => rfl) (fun _ => rfl) s hs
  | copyY =>
    intro rom base hb h s hs
    exact leaf_run h hb (fun _ => rfl) (fun _ => rfl) s hs
  | zero =>
    intro rom base hb h s hs
    exact leaf_run h hb (fun _ => rfl) (fun _ => rfl) s hs
  | one =>
    intro rom base hb h s hs
    exact leaf_run h hb (fun _ => rfl) (fun _ => rfl) s hs
  | ifLtXY a b ia ib =>
    intro rom base hb h s hs
    have hb' : base+3+size a+size b < 2^w := by
      simp only [size] at hb
      omega
    have ha : base+2+size a < 2^w := by omega
    have hd : base+3+size a+size b < 2^w := hb'
    have hr := branch_run (compile_length w (base+2) a)
      (compile_length w (base+3+size a) b) hb' h
      (fun s hs => ia ha (branch_yes h) s hs)
      (fun s hs => ib hd (branch_no (compile_length w (base+2) a) h) s hs) s hs
    simpa only [compile, size, Code.cost, Code.eval, testValue, decide_eq_true_eq,
      Nat.add_assoc] using hr
  | ifLtYX a b ia ib =>
    intro rom base hb h s hs
    have hb' : base+3+size a+size b < 2^w := by
      simp only [size] at hb
      omega
    have ha : base+2+size a < 2^w := by omega
    have hd : base+3+size a+size b < 2^w := hb'
    have hr := branch_run (compile_length w (base+2) a)
      (compile_length w (base+3+size a) b) hb' h
      (fun s hs => ia ha (branch_yes h) s hs)
      (fun s hs => ib hd (branch_no (compile_length w (base+2) a) h) s hs) s hs
    simpa only [compile, size, Code.cost, Code.eval, testValue, decide_eq_true_eq,
      Nat.add_assoc] using hr
  | ifEq a b ia ib =>
    intro rom base hb h s hs
    have hb' : base+3+size a+size b < 2^w := by
      simp only [size] at hb
      omega
    have ha : base+2+size a < 2^w := by omega
    have hd : base+3+size a+size b < 2^w := hb'
    have hr := branch_run (compile_length w (base+2) a)
      (compile_length w (base+3+size a) b) hb' h
      (fun s hs => ia ha (branch_yes h) s hs)
      (fun s hs => ib hd (branch_no (compile_length w (base+2) a) h) s hs) s hs
    simpa only [compile, size, Code.cost, Code.eval, testValue, decide_eq_true_eq,
      Nat.add_assoc] using hr

theorem macro_size_le (o : Op) : size (macroCode o) ≤ 5 := by
  cases o <;> decide

theorem macro_run {w base : ℕ} (o : Op) (x y : BitVec w)
    {rom : List (Instr w)} (hb : base+size (macroCode o) < 2^w)
    (h : At rom base (compile w base (macroCode o)))
    (s : State w) (hs : s.pc.val = base) :
    ∃ v, run rom x y ((macroCode o).cost x y) s = some v ∧
      v.pc.val = base+size (macroCode o) ∧ v.out = wordOp o x y := by
  obtain ⟨v,hv,hp,ho⟩ := compile_run (macroCode o) x y hb h s hs
  exact ⟨v,hv,hp,ho.trans (macroCode_eval o x y)⟩

end BSV2.RAM.Machine.BitCost.Primitive

