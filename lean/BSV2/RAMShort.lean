import BSV2.RAMShortTime

/-! A uniform convolution program. The parameter D is fixed once and
for all. Neither input length nor the modulus occurs in the program text. -/
namespace BSV2.RAM.Short
open BSV2.Dyadic DFT
variable {D : ℕ} {c : Cmd}

def step (c : Cmd) : Cmd := .call dimensions (.call layout
  (.seq (.call (forwardArgs 18 15) forward)
    (.seq (.call (forwardArgs 0 16) forward)
      (.seq (children c) (.call inverseArgs inverse)))))

def program : ℕ → Cmd
  | 0 => base
  | D+1 => .branch (.reg 2) (step (program D)) base

theorem step_ok (prev : Spec D c) : Spec (D+1) (.branch (.reg 2) (step c) base) := by
  intro J P B s m h x y f g
  have K := Expr.slot_ok m 2 (s:=J.regs s) (x:=J.k) rfl h.entries.2.2.1
  by_cases hk : J.k = 0
  · have h₀ : Valid J 0 P B := ⟨h.toFit,h.bits,h.length,by omega,h.left,h.right,h.output,
      by simpa only [space,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using
        (Nat.le_add_right _ _).trans h.work,h.bound⟩
    obtain ⟨w,hw,hw'⟩ := base_ok s m h₀ x y f g
    rw [hk] at K
    refine ⟨w,(Cmd.no_ok K (step c) hw).mono ?_,hw'⟩
    rw [h.length,hk,pow_zero]
    simp only [duration,factor,Nat.mul_one]
    nlinarith [Nat.zero_le (2*factor D*(J.h+2))]
  let v := J.outerRegs s
  have hh := J.buffer
  have hp := J.pitches
  have hu := h.output
  have hl := h.left
  have hr := h.right
  have he := h.reaches
  have hs := h.suffix
  have hx : J.w+fftSpan J.j J.T ≤ B := show J.p ≤ B by omega
  have hy : J.p+fftSpan J.j J.T ≤ B := show J.r ≤ B by omega
  have hz : J.r+fftSpan J.j (2*J.T) ≤ B := he
  obtain ⟨m₁,h₁,k₁,F⟩ := forward_ok v h.toFit J.block (Q:=J.Q) J.order h.divides
    (J.split h.length) (T:=J.T) rfl (by omega) hx f
  change Keeps J.w J.slab m m₁ at k₁
  have c₁ := Cmd.call_ok (forwardArgs_ok s m h (i:=18) (a:=15) (d:=J.w) (x:=J.a)
    rfl rfl (by omega) (by omega)) h₁
  obtain ⟨m₂,h₂,k₂,G⟩ := forward_ok v h.toFit J.block (Q:=J.Q) J.order h.divides
    (J.split h.length) (T:=J.T) rfl (by omega) hy (g.left k₁ (by omega))
  change Keeps J.p J.slab m₁ m₂ at k₂
  have c₂ := Cmd.call_ok (forwardArgs_ok s m₁ h (i:=0) (a:=16) (d:=J.p) (x:=J.b)
    rfl rfl (by omega) (by omega)) h₂
  change ArrayAt m₁ J.l₁ J.T _ at F
  change ArrayAt m₂ J.l₂ J.T _ at G
  obtain ⟨m₃,c₃,k₃,H⟩ := children_ok s h prev (F.left k₂ hh.1.le) G
  obtain ⟨w,h₄,k₄,A⟩ := inverse_ok v h.toFit J.block (Q:=J.Q) J.order h.divides
    (J.split h.length) (T:=J.T) rfl (u:=J.u) (by omega) hz H
  have c₄ := Cmd.call_ok (inverseArgs_ok s m₃ h) h₄
  have hc := Cmd.call_ok (dimensions_ok s m h) (Cmd.call_ok (layout_ok s m h)
    (Cmd.seq_ok c₁ (Cmd.seq_ok c₂ (Cmd.seq_ok c₃ c₄))))
  refine ⟨w,(Cmd.yes_ok K hk hc base).mono (stepTime_le h),?_,A⟩
  have ew : J.w+J.slab=J.p := rfl
  have ep : J.p+J.slab=J.r := rfl
  change Keeps J.u (J.last-J.u) m₃ w at k₄
  exact (k₁.subset (by omega) (by omega)).trans ((k₂.subset (by omega) (by omega)).trans
    ((k₃.subset (by omega) (by omega)).trans (k₄.subset le_rfl (by omega))))

theorem program_ok (D : ℕ) : Spec D (program D) := by
  induction D with
  | zero => exact base_ok
  | succ D ih => exact step_ok ih

end BSV2.RAM.Short
