import BSV2.LunaSelectGridChoice

/-! Generate the scale weight and sparse-root decision on a running grid. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
  {u : X → WideJob p d b} {loc l s : X → ℕ}

theorem grid_ell_height (n : ℕ) : ell n ≤ H n := by
  have hp : 0 < H n := Nat.succ_pos _
  have hc : Nat.clog 2 (H n) ≤ H n - 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by
      have := Nat.lt_two_pow_self (n:=H n-1)
      omega)
  unfold ell
  omega

theorem grid_pow_ell_height (n : ℕ) : 2^ell n ≤ 4*H n := by
  have hc : Nat.clog 2 (H n) ≤ Nat.log 2 (H n) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hc
  have h' := Nat.pow_log_le_self 2 (show H n ≠ 0 from (Nat.succ_pos _).ne')
  unfold ell
  rw [pow_succ]
  rw [pow_succ] at h
  omega

theorem compile_weight (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Quick Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y ≤ H (u y).val.n) (hs0 : ∀ y, 0 < s y)
    (hi : ∀ y, l y ≤ ell (u y).val.n) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧
        w (loc y) = scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y)) := by
  let L := (warm p d b).view t
  let z := L.openAt ha.wide
  let e := liftTo t ha.wide
  have cm : Calc z (fun y => axes (u y)) := (engine p d b).atlas.count.scope e
  have sm : Short z.toFrame (fun y => axes (u y)) := e.short (engine p d b).atlas.short
  have ce : Calc z (fun y => ell (u y).val.n) :=
    (L.read ha.wide ((Job.WideJob.scale_reg b).scope t)).calc
  have sh : Short z.toFrame (fun y => H (u y).val.n) :=
    e.short ((Bound.identity (wideEnv p d b).toFrame.control).mono (fun x => limit_height x.val.n))
  have ss : Short z.toFrame s := sh.mono bs
  have sp : Short z.toFrame (fun y => 2^(ell (u y).val.n)) :=
    ((Bound.const 4).mul sh).mono fun y => grid_pow_ell_height _
  have cw := cm.scaleWeight ce (L.read ha.wide hs).calc sm
    (sh.mono fun y => grid_ell_height _) ss sp (fun _ => ell_pos _) hs0
    (L.read ha.wide hl).calc (fun y => hi y)
  obtain ⟨k,q⟩ := L.execute ha (Strip.one cw).output
  refine charge_setup (f:=fun y => (u y).val) h k
    (q.post fun _ _ h' => ⟨⟨_,h'.1⟩,h'.2⟩) ?_
  intro y
  exact (Nat.le_mul_of_pos_left _ (positive (u y))).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

theorem compile_root (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Quick Γ loc) (hs : Frozen Γ s)
    (_bs : ∀ y, s y ≤ H (u y).val.n) (hs0 : ∀ y, 0 < s y) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ w (loc y) = Appendix.Gen.bit
        (2^SparseCount.root (axes (u y)) (ell (u y).val.n) (s y) ≤ axes (u y))) := by
  let L := (warm p d b).view t
  let z := L.openAt ha.wide
  let e := liftTo t ha.wide
  have cm : Calc z (fun y => axes (u y)) := (engine p d b).atlas.count.scope e
  have sm : Short z.toFrame (fun y => axes (u y)) := e.short (engine p d b).atlas.short
  have ce : Calc z (fun y => ell (u y).val.n) :=
    (L.read ha.wide ((Job.WideJob.scale_reg b).scope t)).calc
  have sh : Short z.toFrame (fun y => H (u y).val.n) :=
    e.short ((Bound.identity (wideEnv p d b).toFrame.control).mono (fun x => limit_height x.val.n))
  have cs : Calc z s := (L.read ha.wide hs).calc
  have cd := Detect.sparseRootFits cm ce cs sm (sh.mono fun y => grid_ell_height _) hs0
  have cb : Calc z (fun y => Appendix.Gen.bit
      (2^SparseCount.root (axes (u y)) (ell (u y).val.n) (s y) ≤ axes (u y))) := by
    unfold Detect at cd
    exact cd.congr fun _ => rfl
  obtain ⟨k,q⟩ := L.execute ha (Strip.one cb).output
  refine charge_setup (f:=fun y => (u y).val) h k
    (q.post fun _ _ h' => ⟨⟨_,h'.1⟩,h'.2⟩) ?_
  intro y
  exact (Nat.le_mul_of_pos_left _ (positive (u y))).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

end
end BSV2.RAM.GridRun.Job.WideJob
