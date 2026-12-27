import BSV2.LunaMovesPrimitiveCompile

/-! Execution of a compiled branch, including its actual control-flow cost. -/
namespace BSV2.RAM.Machine.BitCost.Primitive

theorem run_one {w : ℕ} {rom : List (Instr w)} {x y : BitVec w}
    {s : State w} {i : Instr w} (h : rom[s.pc.val]? = some i) :
    run rom x y 1 s = some (act x y s i) := by
  simp [run, step_at h]

theorem run_join {w : ℕ} {rom : List (Instr w)} {x y : BitVec w}
    {s v u : State w} {a b : ℕ}
    (h : run rom x y a s = some v) (g : run rom x y b v = some u) :
    run rom x y (a+b) s = some u := by
  rw [run_add, h]
  exact g

theorem branch_run {w base na nb ca cb : ℕ}
    {rom yes no : List (Instr w)} {test : Test}
    {x y va vb : BitVec w}
    (hy : yes.length = na) (hn : no.length = nb)
    (hb : base+3+na+nb < 2^w)
    (h : At rom base (branch w base test na nb yes no))
    (ha : ∀ s : State w, s.pc.val = base+2 →
      ∃ v, run rom x y ca s = some v ∧ v.pc.val = base+2+na ∧ v.out = va)
    (hd : ∀ s : State w, s.pc.val = base+3+na →
      ∃ v, run rom x y cb s = some v ∧ v.pc.val = base+3+na+nb ∧ v.out = vb)
    (s : State w) (hs : s.pc.val = base) :
    ∃ v, run rom x y (if testValue test x y then 3+ca else 2+cb) s = some v ∧
      v.pc.val = base+3+na+nb ∧ v.out = (if testValue test x y then va else vb) := by
  have h' : At rom base ([.cmp test, .brFalse (addr w (base+3+na))] ++
      (yes ++ ([.jump (addr w (base+3+na+nb))] ++ no))) := by
    simpa only [branch, List.append_assoc] using h
  have h0 : rom[base]? = some (.cmp test) := h'.left.head
  have h1 : rom[base+1]? = some (.brFalse (addr w (base+3+na))) := by
    exact h'.left 1 _ rfl
  have hj : rom[base+2+na]? = some (.jump (addr w (base+3+na+nb))) := by
    have hh := h'.right.right.left.head
    simpa only [List.length_cons, List.length_nil, Nat.add_zero, hy] using hh
  have hd' : At rom (base+3+na) no := by
    have hh := h'.right.right.right
    have he : base + [Instr.cmp test, .brFalse (addr w (base+3+na))].length +
        yes.length + [Instr.jump (addr w (base+3+na+nb))].length = base+3+na := by
      simp only [List.length_cons, List.length_nil, hy]
      omega
    rw [he] at hh
    exact hh
  let s1 := act x y s (.cmp test)
  let s2 := act x y s1 (.brFalse (addr w (base+3+na)))
  have h01 : run rom x y 1 s = some s1 := run_one (by simpa only [hs] using h0)
  have hp1 : s1.pc.val = base+1 := by
    exact (addr_val (show base+1 < 2^w by omega)) |> fun hh => by
      simpa only [s1, act, next, hs] using hh
  have hf1 : s1.flag = testValue test x y := rfl
  have h12 : run rom x y 1 s1 = some s2 := run_one (by simpa only [hp1] using h1)
  cases ht : testValue test x y with
  | true =>
    have hp2 : s2.pc.val = base+2 := by
      change (if s1.flag then next s1 else addr w (base+3+na)).val = base+2
      rw [hf1, ht]
      simp only [↓reduceIte, next, hp1]
      exact addr_val (by omega)
    obtain ⟨v, hv, hpv, hov⟩ := ha s2 hp2
    let u := act x y v (.jump (addr w (base+3+na+nb)))
    have hvu : run rom x y 1 v = some u :=
      run_one (by simpa only [hpv] using hj)
    have htotal := run_join (run_join (run_join h01 h12) hv) hvu
    refine ⟨u, ?_, ?_, ?_⟩
    · have he : 1+1+ca+1 = 3+ca := by omega
      rw [he] at htotal
      exact htotal
    · exact addr_val hb
    · simpa [u, act] using hov
  | false =>
    have hp2 : s2.pc.val = base+3+na := by
      change (if s1.flag then next s1 else addr w (base+3+na)).val = base+3+na
      rw [hf1, ht]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact addr_val (by omega)
    obtain ⟨v, hv, hpv, hov⟩ := hd s2 hp2
    have htotal := run_join (run_join h01 h12) hv
    refine ⟨v, ?_, hpv, ?_⟩
    · have he : 1+1+cb = 2+cb := by omega
      rw [he] at htotal
      exact htotal
    · simpa using hov

end BSV2.RAM.Machine.BitCost.Primitive


