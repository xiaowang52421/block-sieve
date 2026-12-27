import BSV2.LunaScaleWork

/-! Compile the sparse-root guard into the live main-job frame. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Gen
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] {X : Type} {Γ : Frame X}
namespace WideJob
variable {u : X → WideJob p d b} {loc s : X → ℕ}

theorem compile_root (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Quick Γ loc) (hs : Frozen Γ s)
    (_bs : ∀ y, s y ≤ H (u y).val.n) (hs0 : ∀ y, 0 < s y) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ w (loc y) = Appendix.Gen.bit
        (2^SparseCount.root (axes (u y)) (ell (u y).val.n) (s y) ≤ axes (u y))) := by
  let L := (warm p d b).view t
  let z := L.openAt ha.wide
  let e := liftTo (u:=u) t ha.wide
  have cm : Calc z (fun y => axes (u y)) := (engine p d b).atlas.count.scope e
  have sm : Short z.toFrame (fun y => axes (u y)) := e.short (engine p d b).atlas.short
  have ce : Calc z (fun y => ell (u y).val.n) := (settings (p:=p) (d:=d) (b:=b)).ell.scope e
  have sh : Short z.toFrame (fun y => H (u y).val.n) :=
    e.short ((widen p d b).short (height_short (p:=p) (d:=d) (b:=b)))
  have se : Short z.toFrame (fun y => ell (u y).val.n) :=
    sh.mono fun y => by
      have hp : 0 < H (u y).val.n := Nat.succ_pos _
      have hc : Nat.clog 2 (H (u y).val.n) ≤ H (u y).val.n - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by
          have := Nat.lt_two_pow_self (n:=H (u y).val.n-1)
          omega)
      unfold ell
      omega
  have cs : Calc z (fun y => s y) := (L.read ha.wide hs).calc
  have cd := Detect.sparseRootFits cm ce cs sm se hs0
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

end WideJob
end
end BSV2.RAM.Main.Job
