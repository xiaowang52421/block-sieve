import BSV2.LunaScaleChoiceWork
import BSV2.GenLoop

/-! The number of proposed moves fits a fixed power of the input word bound. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
  {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {loc s : X → ℕ}

def moveCount (z : WideJob p d b) (β : ℕ) := (axes z+1)^β

theorem height_pow_bound (n : ℕ) : 2^H n ≤ (n+2)^2 := by
  have h : 2^(Nat.log 2 n.sqrt) ≤ n+1 := by
    by_cases hn : n.sqrt = 0
    · simp [hn]
    exact (Nat.pow_log_le_self 2 hn).trans ((Nat.sqrt_le_self _).trans (Nat.le_succ _))
  calc
    _ = 2^(Nat.log 2 n.sqrt)*2 := pow_succ ..
    _ ≤ (n+1)*2 := Nat.mul_le_mul_right _ h
    _ ≤ _ := by nlinarith

theorem moveCount_bound (z : WideJob p d b) (j : ℕ) :
    moveCount z (betaJ z j) ≤ (z.val.n+2)^2 := by
  have he := ell_pos z.val.n
  have hd : ell z.val.n+1 ≤ SparseCount.divisor (2*clockAt z) (ell z.val.n) := by
    unfold SparseCount.divisor
    calc
      _ ≤ 2*ell z.val.n := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hb : (ell z.val.n+1)*betaJ z j ≤ H z.val.n :=
    (Nat.mul_le_mul_right _ hd).trans ((SparseCount.b0_upper ..).trans (heightJ_le z j))
  have ha : axes z+1 ≤ 2^(ell z.val.n+1) := by
    have hh := height_lt z.val.n
    have hm := axes_le z
    rw [pow_succ]
    omega
  calc
    _ ≤ (2^(ell z.val.n+1))^(betaJ z j) := Nat.pow_le_pow_left ha _
    _ = 2^((ell z.val.n+1)*betaJ z j) := (pow_mul ..).symm
    _ ≤ 2^H z.val.n := Nat.pow_le_pow_right (by decide) hb
    _ ≤ _ := height_pow_bound _

theorem moveCount_wide (t : Live (frame p d b) Γ (fun y => (u y).val)) (j : X → ℕ) :
    Wide Γ (fun y => moveCount (u y) (betaJ (u y) (j y))) := by
  have h : Wide Γ (fun y => ((u y).val.n+2)^2) :=
    ((Bound.identity Γ.words).raised 2).congr fun y => congrArg (· ^ 2) (t.size y)
  exact h.mono fun y => moveCount_bound (u y) (j y)

theorem compile_count (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Quick Γ loc) (hs : Frozen Γ s) (bs : ∀ y, s y ≤ H (u y).val.n)
    (hw : Wide Γ (fun y => moveCount (u y) (s y))) :
    ∃ k, Work Γ (fun y => RAM.limit (u y).val.n^k) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ w (loc y) = moveCount (u y) (s y)) := by
  let L := (warm p d b).view t
  let z := L.openAt ha.wide
  let e := liftTo (u:=u) t ha.wide
  have cm : Calc z (fun y => axes (u y)) := (engine p d b).atlas.count.scope e
  have sh : Short z.toFrame (fun y => H (u y).val.n) :=
    e.short ((widen p d b).short (height_short (p:=p) (d:=d) (b:=b)))
  have cs : Calc z s := (L.read ha.wide hs).calc
  have cw : Calc z (fun y => moveCount (u y) (s y)) := by
    change Calc z (fun y => (axes (u y)+1)^(s y))
    apply cs.loop (F:=fun y i => (axes (u y)+1)^i)
      (W:=fun y => moveCount (u y) (s y)) (sh.mono bs) hw
      (fun y i hi => Nat.pow_le_pow_right (by omega : 0 < axes (u y)+1) hi)
      ((Calc.const 1).congr fun y => (pow_zero (axes (u y)+1)).symm)
    intro Y Δ f v i ci hi prev
    exact ((prev.mul ((cm.add (.const 1)).scope v))).congr fun y => (pow_succ ..).symm
  obtain ⟨k,q⟩ := L.execute ha (Strip.one cw).output
  exact ⟨k,q.post fun _ _ h => ⟨⟨_,h.1⟩,h.2⟩⟩

end
end BSV2.RAM.Main.Job.WideJob
