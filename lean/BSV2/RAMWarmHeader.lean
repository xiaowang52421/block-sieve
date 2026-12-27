import BSV2.RAMWarmCapacity

/-! A complete raw input table is genuinely generated from the chosen design
and remains valid through the batch transfer. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}

variable [Fact (1<p^(d+1))]
variable {F : Provider (p^(d+1))} {c h : ℕ} {rev : Bool} {i : ℕ}

def Header (c : ℕ) (z : WideJob p d b) (m : Mem) :=
  BareSeed (ambient z) ((engine p d b).keys z) ((engine p d b).reference z 0)
    ((engine p d b).slice z 0 (2*clockAt z))
    (board (boardPos c z) (axes z) (strideAt z) (points z) (rankAt z)
      (2*clockAt z) z.val.packs) (strideAt z) (clockAt z) m

theorem Header.left {z : WideJob p d b} {m w : Mem} {len : ℕ} (q : Header c z m)
    (fits : Capacity F c h z) (hw : Keeps (arrayPos c z) len m w) : Header c z w :=
  BareSeed.retain q (fun _ hj => hw _ (.inl (hj.trans_le (before_buffer fits.location))))

theorem issue (c : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    ∃ k, Work Γ (fun y => limit (u y).val.n^k)
      (fun y w => Keeps (boardPos c (u y)) (limit (u y).val.n^k) (Γ.mem y) w ∧
        Header c (u y) w) := by
  obtain ⟨k,q⟩ := prepare_segment (u:=u) t (board_fast (u:=u) c t).num (.const 0)
    ((Frozen.const 2).mul (clock_frozen.scope t)) (.const 0)
    (fun _ => Nat.mul_pos (by decide) (Nat.add_pos_right _ (by decide : 0<489)))
  exact ⟨k,q.post fun y _ h => ⟨h.1,h.2 (points (u y)) (u y).val.packs⟩⟩

end WideJob
end

end BSV2.RAM.Main.Job
