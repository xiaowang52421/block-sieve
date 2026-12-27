import BSV2.RAMLongTouch

/-! Process layer j in place. Every earlier slice already stores the
requested image. Every later slice is still the original input. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
variable {m v w : Mem} {i j : ℕ} {rev : Bool} {A : x.Rows}

structure Stay (x : Job p d b) (i : ℕ) (m w : Mem) : Prop where
  region : Region x.n i m w
  after : ∀ z, block x.n (i+1) ≤ z → z<block x.n 13 → w z=m z

theorem Stay.refl (x : Job p d b) (i : ℕ) (m : Mem) : x.Stay i m m :=
  ⟨Region.refl _ _ _,fun _ _ _ => rfl⟩

theorem Stay.trans (h : x.Stay i m v) (g : x.Stay i v w) : x.Stay i m w :=
  ⟨h.region.trans g.region,fun z hl he => (g.after z hl he).trans (h.after z hl he)⟩

theorem Stay.right {Y : x.Rows} (h : x.Stay 11 m w) (hs : RowMem.Stored m (block x.n 12) Y) :
    RowMem.Stored w (block x.n 12) Y := by
  intro j a
  have e := (Nat.add_lt_add_left (RowMem.word (P:=x.P) (L:=x.lanes) j a).isLt
    (block x.n 12)).trans_le (x.row_room (by decide : 12<13))
  have ha := h.after _ (Nat.le_add_right ..) e
  exact (congrArg (Rep (fun l => Y (j,l,a))) ha).mpr (hs j a)

structure Changed (x : Job p d b) (i j : ℕ) (m w : Mem) : Prop where
  region : Region x.n i m w
  touch : x.Touch i j m w

theorem Changed.stay (h : x.Changed i j m w) (hj : j < H x.n+3) : x.Stay i m w := by
  refine ⟨h.region,fun z hl he => h.touch z he (Or.inr ?_)⟩
  exact (x.layer_end i ⟨j,hj⟩).trans ((x.row_room (Nat.lt_succ_self _)).trans hl)

structure Progress (x : Job p d b) (rev : Bool) (i : ℕ) (A : x.Rows)
    (m : Mem) (j : ℕ) (w : Mem) : Prop where
  stable : x.Stay i m w
  done : ∀ k : x.LayerIx, k.val < j → x.LayerStored w i k.val (x.slice (x.pass rev A) k)
  later : ∀ k : x.LayerIx, j ≤ k.val → x.LayerStored w i k.val (x.slice A k)

theorem initial_progress (rev : Bool) (h : RowMem.Stored m (block x.n i) A) :
    x.Progress rev i A m 0 m :=
  ⟨Stay.refl _ _ _,fun _ hk => False.elim (Nat.not_lt_zero _ hk),
    fun k _ => (x.all_layers m i A).mp h k⟩

theorem Progress.next (h : x.Progress rev i A m j v) (hi : i<13) (hj : j < H x.n+3)
    (hc : x.Changed i j v w)
    (ho : x.LayerStored w i j (x.applyRow rev j (x.slice A ⟨j,hj⟩))) :
    x.Progress rev i A m (j+1) w := by
  refine ⟨h.stable.trans (hc.stay hj),?_,?_⟩
  · intro k hk
    by_cases he : k.val=j
    · rw [show k=⟨j,hj⟩ from Fin.ext he]
      exact ho
    have hl : k.val < j := by omega
    exact hc.touch.retain k.isLt hi (h.done k hl)
      (Or.inl (Appendix.Product.Machine.Freq.row_end _ _ hl))
  intro k hk
  exact hc.touch.retain k.isLt hi (h.later k (by omega))
    (Or.inr (Appendix.Product.Machine.Freq.row_end _ _ hk))

theorem Progress.out (h : x.Progress rev i A m (H x.n+3) w) :
    RowMem.Stored w (block x.n i) (x.pass rev A) :=
  (x.all_layers ..).mpr fun k => h.done k k.isLt

end

end BSV2.RAM.Main.Job
