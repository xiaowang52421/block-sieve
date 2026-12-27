import BSV2.LunaReachGridInstallBudget
import BSV2.RAMWorkDirections
import BSV2.LunaSpaceGridShape

/-! Materialise the two identity direction tables and the axis count. The
original support bitmap lies below both tables. -/
namespace BSV2.RAM.GridRun.Job
open Cost Boundary Appendix.Gen.Emit Gen Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
namespace WideJob
variable {u : X → WideJob p d b} {j : X → ℕ} {rev : Bool}

theorem directions_left {z : WideJob p d b} {m w : Mem} {t l : ℕ}
    (q : Directions m (tableAt z) (chart z)) (hk : Keeps t l m w) (ht : countAt z ≤ t) :
    Directions w (tableAt z) (chart z) := by
  refine ⟨q.1.retain hk (.inl ?_),q.2.retain hk (.inl ?_)⟩
  · change tableAt z + (points z+points z) ≤ t at ht
    omega
  ·
    change tableAt z + (points z+points z) ≤ t at ht
    omega

theorem Mask.left {x : Job p d b} {m w : Mem} {rev : Bool} {j a t l : ℕ}
    (h : x.Mask rev j a m) (hk : Keeps t l m w) (he : a+x.P.N ≤ t) :
    x.Mask rev j a w := by
  intro i
  rw [hk _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le he)),h]

structure Installed (z : WideJob p d b) (rev : Bool) (j : ℕ) (m w : Mem) : Prop where
  work : Keeps (tableAt z) ((points z+points z)+1) m w
  flags : z.val.Mask rev j 0 w
  paths : Directions w (tableAt z) (chart z)
  count : w (countAt z) = axes z

theorem table_run (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Work Γ (fun y => (u y).val.P.N+(u y).val.P.N) (fun y w =>
      Keeps (tableAt (u y)) ((u y).val.P.N+(u y).val.P.N) (Γ.mem y) w ∧
      Directions w (tableAt (u y)) (chart (u y))) := by
  have q : Work Γ (fun y => (u y).val.P.N) (fun y w =>
      Keeps (tableAt (u y)) (u y).val.P.N (Γ.mem y) w ∧
      AddrTable w (tableAt (u y)) (chart (u y))) := by
    refine (Work.array (F:=fun _ i => i) (tables.scope t) (tables.scope t).num ?_).post ?_
    · intro Y Δ g v i ci hi hk
      exact ci.num
    · intro y w hw
      exact ⟨hw.1,fun i => hw.2 i.val i.isLt⟩
  refine q.seq ?_
  intro Y Δ g v H
  refine (Work.inverse (e:=fun y => chart (u (g y))) (tables.scope (t.trans v))
    ((tables.add tables).scope (t.trans v)) (tables.scope (t.trans v)).num
    (tables.scope (t.trans v)).num.wide (fun _ => le_rfl) (fun y => (H y).2)).post ?_
  intro y w hw
  exact ⟨(H y).1.adjacent hw.1,hw.2.1,hw.2.2⟩

theorem install (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hm : ∀ y, (u y).val.Mask rev (j y) 0 (Γ.mem y)) :
    Work Γ (fun y => (u y).val.cold h)
      (fun y w => Installed (u y) rev (j y) (Γ.mem y) w) := by
  have q : Work Γ (fun y => (u y).val.P.N+(u y).val.P.N)
      (fun y w => Installed (u y) rev (j y) (Γ.mem y) w) := by
    refine (table_run (u:=u) t).chain ?_
    intro Y Δ g v H
    refine (Work.store (P:=fun y w => Installed (u (g y)) rev (j (g y)) (Γ.mem (g y)) w)
      (cell.scope (t.trans v)).num ((axes_frozen b).scope (t.trans v)).num ?_).mono
      (fun _ => Nat.zero_le _)
    intro y
    let z := u (g y)
    have hk : Keeps (countAt z) 1 (Δ.mem y)
        (write (Δ.mem y) (countAt z) (axes z)) :=
      Keeps.write_at le_rfl (by omega) _
    have hw : Keeps (tableAt z) ((points z+points z)+1) (Γ.mem (g y))
        (write (Δ.mem y) (countAt z) (axes z)) := (H y).1.write_next _
    exact ⟨hw,Mask.left (hm (g y)) hw (by change 0+points z ≤ tableAt z; simp [tableAt]),
      directions_left (H y).2 hk le_rfl,by
        change write (Δ.mem y) (countAt z) (axes z) (countAt z) = axes z
        simp only [write,ite_true]⟩
  refine grid_charge (f:=fun y => (u y).val) h 0 q ?_
  intro y
  simp only [pow_zero,mul_one]
  omega

end WideJob
end
end BSV2.RAM.GridRun.Job




