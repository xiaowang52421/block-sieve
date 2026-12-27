import BSV2.LunaScaleWeights
import BSV2.RAMSheetGenerate

/-! Compile the sparse-count parameters into the live main-job frame. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Gen
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] {X : Type} {Γ : Frame X}
namespace WideJob
variable {u : X → WideJob p d b} {loc l s : X → ℕ}

private theorem ell_bound (n : ℕ) : ell n ≤ H n := by
  have hp : 0 < H n := Nat.succ_pos _
  have hc : Nat.clog 2 (H n) ≤ H n - 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by
      have := Nat.lt_two_pow_self (n:=H n-1)
      omega)
  unfold ell
  omega

private theorem pow_ell_bound (n : ℕ) : 2^ell n ≤ 4*H n := by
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
  let e := liftTo (u:=u) t ha.wide
  have cm : Calc z (fun y => axes (u y)) := (engine p d b).atlas.count.scope e
  have sm : Short z.toFrame (fun y => axes (u y)) := e.short (engine p d b).atlas.short
  have ce : Calc z (fun y => ell (u y).val.n) := (settings (p:=p) (d:=d) (b:=b)).ell.scope e
  have sh : Short z.toFrame (fun y => H (u y).val.n) :=
    e.short ((widen p d b).short (height_short (p:=p) (d:=d) (b:=b)))
  have ss : Short z.toFrame s := sh.mono bs
  have sp : Short z.toFrame (fun y => 2^(ell (u y).val.n)) :=
    ((Bound.const 4).mul sh).mono fun y => pow_ell_bound _
  have cw := cm.scaleWeight ce (L.read ha.wide hs).calc sm
    (sh.mono fun y => ell_bound _) ss sp (fun _ => ell_pos _) hs0
    (L.read ha.wide hl).calc (fun y => hi y)
  obtain ⟨k,q⟩ := L.execute ha (Strip.one cw).output
  refine charge_setup (f:=fun y => (u y).val) h k
    (q.post fun _ _ h' => ⟨⟨_,h'.1⟩,h'.2⟩) ?_
  intro y
  exact (Nat.le_mul_of_pos_left _ (positive (u y))).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

end WideJob
end
end BSV2.RAM.Main.Job
