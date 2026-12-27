import BSV2.LunaRateMachineCode

/-! A structured execution induces a bounded path in any containing program. -/
namespace BSV2.RAM.Machine
open Lower
variable {P : List Instr} {M base : ℕ} {s : Cfg} {v : Trace Cfg}

theorem flatten_path {c : Code} (h : Exec c s v) :
    ∀ {P : List Instr} {M base : ℕ}, v.peak < M → v.valid = true →
      AtBlock P base (flatten c base) →
      ∃ t, t ≤ 2*v.ticks ∧ Path P M t base s (base+codeSize c) v.out := by
  induction h with
  | lit s d x =>
    intro P M base hp hv hb
    exact ⟨1, by simp [Trace.pay], Path.one hb.head rfl hp hv⟩
  | mov s d a =>
    intro P M base hp hv hb
    exact ⟨1, by simp [Trace.pay], Path.one hb.head rfl hp hv⟩
  | load s d a =>
    intro P M base hp hv hb
    exact ⟨1, by simp [Trace.pay], Path.one hb.head rfl hp hv⟩
  | store s a v =>
    intro P M base hp hv hb
    exact ⟨1, by simp [Trace.pay], Path.one hb.head rfl hp hv⟩
  | op s d o a b =>
    intro P M base hp hv hb
    exact ⟨1, by cases o <;> simp [Op.time], Path.one hb.head rfl hp hv⟩
  | @seq a b s u v ha hb iha ihb =>
    intro P M base hp hv hblock
    change AtBlock P base (flatten a base ++ flatten b (base+codeSize a)) at hblock
    have ha' := hblock.left
    have hb' : AtBlock P (base+codeSize a) (flatten b (base+codeSize a)) := by
      simpa only [flatten_length] using hblock.right
    have hp' : u.peak < M ∧ v.peak < M := max_lt_iff.mp hp
    have hv' : u.valid = true ∧ v.valid = true := by simpa only [Trace.bind, Bool.and_eq_true] using hv
    obtain ⟨r,hr,hpr⟩ := iha hp'.1 hv'.1 ha'
    obtain ⟨t,ht,hpt⟩ := ihb hp'.2 hv'.2 hb'
    refine ⟨r+t, ?_, ?_⟩
    · change r+t ≤ 2*(u.ticks+v.ticks)
      omega
    · simpa only [codeSize, Nat.add_assoc, Trace.bind] using hpr.trans hpt
  | @yes t a b s u ht ha ih =>
    intro P M base hp hv hblock
    simp only [flatten, List.append_assoc] at hblock
    change AtBlock P base ([Instr.bz t (base+1+codeSize a+1)] ++
      (flatten a (base+1) ++ ([Instr.jump (base+1+codeSize a+1+codeSize b)] ++
      flatten b (base+1+codeSize a+1)))) at hblock
    have h0 := hblock.left.head
    have hrest : AtBlock P (base+1) (flatten a (base+1) ++
        ([Instr.jump (base+1+codeSize a+1+codeSize b)] ++ flatten b (base+1+codeSize a+1))) := by
      simpa only [List.length_singleton] using hblock.right
    have hj : P[base+1+codeSize a]? = some (.jump (base+1+codeSize a+1+codeSize b)) := by
      have hh := hrest.right.left.head
      simpa only [flatten_length] using hh
    have hp' : s.regs t < M ∧ u.peak < M := max_lt_iff.mp hp
    obtain ⟨r,hr,hpr⟩ := ih hp'.2 hv hrest.left
    have hstart : Path P M 1 base s (base+1) s :=
      Path.one (r:=Trace.pay s 1 (s.regs t)) h0 (by simp [Instr.step,ht]) hp'.1 rfl
    have hend : Path P M 1 (base+1+codeSize a) u.out
        (base+1+codeSize a+1+codeSize b) u.out :=
      Path.one (r:=Trace.pay u.out 1 0) hj rfl ((Nat.zero_le _).trans_lt hp'.1) rfl
    refine ⟨1+(r+1), ?_, ?_⟩
    · change 1+(r+1) ≤ 2*(1+u.ticks)
      omega
    · simpa only [codeSize, Nat.add_assoc, pre] using hstart.trans (hpr.trans hend)
  | @no t a b s u ht hb ih =>
    intro P M base hp hv hblock
    simp only [flatten, List.append_assoc] at hblock
    change AtBlock P base ([Instr.bz t (base+1+codeSize a+1)] ++
      (flatten a (base+1) ++ ([Instr.jump (base+1+codeSize a+1+codeSize b)] ++
      flatten b (base+1+codeSize a+1)))) at hblock
    have h0 := hblock.left.head
    have hrest : AtBlock P (base+1) (flatten a (base+1) ++
        ([Instr.jump (base+1+codeSize a+1+codeSize b)] ++ flatten b (base+1+codeSize a+1))) := by
      simpa only [List.length_singleton] using hblock.right
    have hno : AtBlock P (base+1+codeSize a+1) (flatten b (base+1+codeSize a+1)) := by
      simpa only [flatten_length, List.length_singleton, Nat.add_assoc] using hrest.right.right
    have hp' : s.regs t < M ∧ u.peak < M := max_lt_iff.mp hp
    obtain ⟨r,hr,hpr⟩ := ih hp'.2 hv hno
    have hstart : Path P M 1 base s (base+1+codeSize a+1) s :=
      Path.one (r:=Trace.pay s 1 (s.regs t)) h0 (by simp [Instr.step,ht]) hp'.1 rfl
    refine ⟨1+r, ?_, ?_⟩
    · change 1+r ≤ 2*(1+u.ticks)
      omega
    · simpa only [codeSize, Nat.add_assoc, pre] using hstart.trans hpr
  | @done t b s ht =>
    intro P M base hp hv hblock
    change AtBlock P base ([Instr.bz t (base+1+codeSize b+1)] ++
      (flatten b (base+1) ++ [Instr.jump base])) at hblock
    refine ⟨1, by simp [Trace.pay], ?_⟩
    have hh : Path P M 1 base s (base+1+codeSize b+1) s :=
      Path.one (r:=Trace.pay s 1 (s.regs t)) hblock.left.head (by simp [Instr.step,ht]) hp rfl
    simpa only [codeSize, Nat.add_assoc, Trace.pay] using hh
  | @step t b s u v ht hu hv hu' hv' =>
    intro P M base hp hv hblock
    change AtBlock P base ([Instr.bz t (base+1+codeSize b+1)] ++
      (flatten b (base+1) ++ [Instr.jump base])) at hblock
    have h0 := hblock.left.head
    have hrest : AtBlock P (base+1) (flatten b (base+1) ++ [Instr.jump base]) := by
      simpa only [List.length_singleton] using hblock.right
    have hj : P[base+1+codeSize b]? = some (.jump base) := by
      simpa only [flatten_length] using hrest.right.head
    have hp' : s.regs t < M ∧ u.peak < M ∧ 0 < M ∧ v.peak < M := by
      simpa only [pre,Trace.bind,Trace.pay,max_lt_iff] using hp
    have hv'' : u.valid = true ∧ v.valid = true := by
      simpa only [pre,Trace.bind,Trace.pay,Bool.true_and,Bool.and_eq_true] using hv
    obtain ⟨r,hr,hpr⟩ := hu' hp'.2.1 hv''.1 hrest.left
    obtain ⟨w,hw,hpw⟩ := hv' hp'.2.2.2 hv''.2 (by
      change AtBlock P base ([Instr.bz t (base+1+codeSize b+1)] ++
        (flatten b (base+1) ++ [Instr.jump base]))
      exact hblock)
    have hstart : Path P M 1 base s (base+1) s :=
      Path.one (r:=Trace.pay s 1 (s.regs t)) h0 (by simp [Instr.step,ht]) hp'.1 rfl
    have hend : Path P M 1 (base+1+codeSize b) u.out base u.out :=
      Path.one (r:=Trace.pay u.out 1 0) hj rfl ((Nat.zero_le _).trans_lt hp'.1) rfl
    refine ⟨1+(r+(1+w)), ?_, ?_⟩
    · change 1+(r+(1+w)) ≤ 2*(1+(u.ticks+(1+v.ticks)))
      omega
    · simpa only [codeSize, Nat.add_assoc, pre, Trace.bind] using
        hstart.trans (hpr.trans (hend.trans hpw))

theorem flatten_ok {c : Code} {s : Cfg} {v : Trace Cfg} {M : ℕ}
    (h : Exec c s v) (hp : v.peak < M) (hv : v.valid = true) :
    ∃ t, t ≤ 2*v.ticks ∧ Path (flatten c 0) M t 0 s (flatten c 0).length v.out := by
  simpa only [Nat.zero_add, flatten_length] using
    (flatten_path h hp hv (AtBlock.self (flatten c 0)))

end BSV2.RAM.Machine


