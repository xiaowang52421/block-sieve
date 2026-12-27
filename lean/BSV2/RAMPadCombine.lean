import BSV2.RAMPadLine

/-! Pointwise in-place binary operation and explicit zeroing. Previously written cells are never read as original data. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

variable {K : X → ℕ} {A B : ∀ x, Rows b (L x) (k x) (N x) (U x)}
open PackedRows

theorem Work.map_rows (ha : Frozen Γ a) (hz : Frozen Γ z) (hk : Quick Γ k)
    (hn : Quick Γ N) (hu : Quick Γ U) (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (op : ZMod b → ZMod b → ZMod b)
    (hd : ∀ x, PackedRows (Γ.mem x) (a x) (A x))
    (he : ∀ x, PackedRows (Γ.mem x) (z x) (B x))
    (sd : ∀ x, Separate (a x) (k x*(N x*U x)) (z x) (k x*(N x*U x))) :
    Work Γ (fun x => k x*(N x*U x)) (fun x w =>
      Keeps (z x) (k x*(N x*U x)) (Γ.mem x) w ∧
      PackedRows w (z x) (fun i j r => op (B x i j r) (A x i j r))) := by
  let F x i j r := op (B x i j r) (A x i j r)
  refine (Work.fill (F:=fun x i => Rep (words (F x) i)) hz (hk.mul (hn.mul hu)) ?_).post
    fun _ _ h => ⟨h.1,line.mpr h.2⟩
  intro Y Δ f t i ci hi W
  let j y : Fin (k (f y)*(N (f y)*U (f y))) := ⟨_,hi y⟩
  have ca := PackedQuery.read (V:=fun y => words (A (f y)) (j y))
    ((ha t).add ci.num) (t.wide hs) (fun y => line.mp
      ((hd _).retain ((sd _).keep ((W y).subset le_rfl (Nat.add_le_add_left (hi y).le _)))) (j y))
  have cb := PackedQuery.read (V:=fun y => words (B (f y)) (j y))
    ((hz t).add ci.num) (t.wide hs) (fun y => by
      rw [W y _ (.inr le_rfl)]
      exact line.mp (he _) (j y))
  exact (PackedQuery.binary (hl t) (t.wide hs) op cb ca).emit

theorem Work.zero_rows (hz : Frozen Γ z) (hk : Quick Γ k)
    (hn : Quick Γ N) (hu : Quick Γ U) (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) :
    Work Γ (fun x => k x*(N x*U x)) (fun x w =>
      Keeps (z x) (k x*(N x*U x)) (Γ.mem x) w ∧
      PackedRows w (z x) (0 : Rows b (L x) (k x) (N x) (U x))) := by
  refine (Work.fill (F:=fun x _ => Rep (0 : V b (L x))) hz (hk.mul (hn.mul hu)) ?_).post
    fun _ _ h => ⟨h.1,line.mpr h.2⟩
  intro Y Δ f t i ci hi W
  exact (PackedQuery.blank (hl t) (t.wide hs)).emit

end BSV2.RAM
