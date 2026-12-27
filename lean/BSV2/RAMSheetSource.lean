import BSV2.RAMSheetRead

/-! The same table supplies activity bits and live matrix entries after any allowed output writes. -/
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
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]

variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

theorem sheet_source (t : Live (frame p d b) Γ (fun y => (u y).val)) (hs : Sizes Γ u q s)
    (ha : Frozen Γ loc)
    (path : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (tab : ∀ y, (e y).Stored (loc y) (Γ.mem y))
    (ht : ∀ y, countAt (u y) ≤ dst y)
    (hl : ∀ y, loc y + sheetSize (u y) (q y) (s y) ≤ dst y) :
    Mixer.Source Γ dst area (fun x => points (u x))
      (fun x => blockCount (u x) (q x) (s x))
      (fun x => samples (u x) (q x) * aux (u x) (q x))
      (fun x => enabled (u x) (q x) (s x) (l x)) (fun x => (e x).coefficientsAt) := by
  constructor
  · intro Y Δ f v j cj H
    let w y := (placeKey (u (f y)) (q (f y)) (s (f y))).symm ⟨0,(e (f y)).span_pos⟩
    have h := read_ticket (u:=fun y => u (f y)) (e:=fun y => e (f y)) (k:=j)
      (t.trans v) (hs.scope v) (ha v)
      (fun y => directions_left (path _) (H y) (ht _))
      (fun y => (tab _).retain (H y) (hl _)) cj (w:=w)
      ((Quick.const 0).congr fun y => by simp only [w,Equiv.apply_symm_apply])
    exact ((Quick.const 0).less h).congr fun y =>
      ((e (f y)).active _ _).trans (enabled_iff _).symm
  intro Y Δ f v j k r cj ck cr hj H
  have hh := cr.splitDigit (i:=r) (hs.rank v)
  have h := read_ticket (u:=fun y => u (f y)) (e:=fun y => e (f y)) (k:=j)
      (t.trans v) (hs.scope v) (ha v)
      (fun y => directions_left (path _) (H y) (ht _))
      (fun y => (tab _).retain (H y) (hl _)) cj
      (w:=fun y => (k y,(r y).divNat,(r y).modNat))
      ((hh.2.add ((hs.rank v).mul hh.1)).add (((hs.slots.mul hs.rank) v).mul ck))
  apply (h.sub (.const 1)).congr
  intro y
  unfold AtScale.coefficientsAt
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [(e _).payload _ ((enabled_iff _).mp (hj y))]
  exact ZMod.val_lt _

end WideJob
end

end BSV2.RAM.Main.Job
