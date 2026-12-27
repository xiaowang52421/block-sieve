import BSV2.PolyFixedRecord
import BSV2.LunaMovesFixedInputTransform

/-! Emit the circuit and precompute the left-hand transform in disjoint adjacent regions. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

variable {p : X → ℕ} {v : ∀ x, Fin (U x) → ZMod b}

theorem emitPage (hl : l=2 ∨ l=3) (z : ZMod b) (h : Live origin Γ U)
    (ha : Frozen Γ a) : Task Γ (fun _ => 1) (fun x m =>
      Keeps (a x) (page (U x)) (Γ.mem x) m ∧
      ArrayAt m (a x) (page (U x)) (circuit l z (U x)).datum) := by
  have hw := write_table (circuit_produced hl z) h ha
  have he (n : ℕ) : (circuit l z n).length = page n := by
    simp only [Plan.length,Plan.layerWords,circuit,page]
  simp only [he] at hw
  exact hw

private theorem assemble {pg : X → ℕ} {data : X → ℕ → ℕ}
    (hl : l=2 ∨ l=3) (h : Live origin Γ U)
    (ha : Frozen Γ a) (hs : Short Γ a) (hp : Frozen Γ p)
    (hv : ∀ x, Machine.Raw (Γ.mem x) (p x) (v x))
    (he : ∀ x, p x + U x ≤ a x) (hg : Frozen Γ pg) (ht : Short Γ pg)
    (hw : Task Γ (fun _ => 1) (fun x m => Keeps (a x) (pg x) (Γ.mem x) m ∧
      ArrayAt m (a x) (pg x) (data x))) :
    Task Γ (fun _ => 1) (fun x m => Keeps (a x) (pg x+bytes (U x)) (Γ.mem x) m ∧
      ArrayAt m (a x) (pg x) (data x) ∧
      VecAt m (slot (a x+pg x) (width (U x)) (depth (U x))) (width (U x))
        (result l (U x) (coefficient (U x) (v x)))) := by
  refine hw.chain ?_
  intro Y Δ f t hk
  have hx (y : Y) : Machine.Raw (Δ.mem y) (p (f y)) (v (f y)) :=
    (hv (f y)).transfer (hk y).1 (Or.inl (he _))
  have tr := transform (U:=fun y => U (f y)) (v:=fun y => v (f y))
    (a:=fun y => a (f y)+pg (f y)) (p₀:=fun y => p (f y))
    hl (h.trans t) ((ha.add hg).scope t) (t.short (hs.add ht)) (hp.scope t) hx
    (fun y => (he (f y)).trans (Nat.le_add_right ..))
  refine tr.weaken ?_
  intro y m hm
  exact ⟨(hk y).1.adjacent hm.1,(hk y).2.left hm.1 le_rfl,hm.2⟩

theorem build (hl : l=2 ∨ l=3) (z : ZMod b) (h : Live origin Γ U)
    (ha : Frozen Γ a) (hs : Short Γ a) (hp : Frozen Γ p)
    (hv : ∀ x, Machine.Raw (Γ.mem x) (p x) (v x))
    (he : ∀ x, p x + U x ≤ a x) :
    Task Γ (fun _ => 1) (fun x m => Keeps (a x) (room (U x)) (Γ.mem x) m ∧
      Recorded l z m (a x) (U x) (v x)) := by
  have hh := assemble (v:=v) hl h ha hs hp hv he (frozen_page h) (brief_page h).short
    (emitPage hl z h ha)
  simpa only [room,Recorded,base] using hh

end BSV2.Appendix.Product.Tape.Fixed
