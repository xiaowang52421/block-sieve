import BSV2.RAMRowFeed
import BSV2.RAMWorkCollect

/-! Reading one lane for each requested label. The result is exactly
the pullback on sites used in the transposed mathematical program. -/
namespace BSV2.RAM.RowMem
open Wave Boundary Planes Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S L a : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Tags (n x) (S x)} {v : ∀ x, BSV2.Small (n x) → ZMod b}

section Stability
variable {n S L a t k : ℕ} {P : Layout S} {m w : Mem} {u : Site n P L → ZMod b}

theorem Stored.left (h : Stored m a u) (hk : Keeps t k m w) (he : a+count n P L ≤ t) :
    Stored w a u := by
  intro j d
  rw [hk _ (Or.inl ((Nat.add_lt_add_left (word j d).isLt _).trans_le he))]
  exact h _ _

theorem Stored.right (h : Stored m a u) (hk : Keeps t k m w) (he : t+k ≤ a) :
    Stored w a u := by
  intro j d
  rw [hk _ (Or.inr (he.trans (Nat.le_add_right ..)))]
  exact h _ _

end Stability

variable {g t : X → ℕ} {u : ∀ x, Site (n x) (P x) (L x) → ZMod b}

theorem fetch [NeZero b] (h : Shape Γ n L P) (ha : Frozen Γ a) (hg : Frozen Γ g)
    (ht : Frozen Γ t) (hs : Wide Γ (fun x => 2^(b*L x)))
    (hA : ∀ x, Recovery.Tags (Γ.mem x) (n x) (g x) (A x).label)
    (hu : ∀ x, Stored (Γ.mem x) (a x) (u x))
    (eg : ∀ x, g x+(n x).sqrt ≤ t x+1) (et : ∀ x, t x+(n x).sqrt < a x) :
    Work Γ (fun x => (n x).sqrt)
      (fun x w => Keeps (t x+1) (n x).sqrt (Γ.mem x) w ∧
        Prefix.Input w (n x) (t x)
          (offSmall (u x ∘ site (h.pos x) ∘ (A x).address (P x)))) := by
  apply Work.collect ht h.root.num
  intro Y Δ f p i ci hk
  have ga y : Recovery.Tags (Δ.mem y) (n (f y)) (g (f y)) (A (f y)).label :=
    ArrayAt.left (hA _) (hk y) (eg _)
  have tv y : Stored (Δ.mem y) (a (f y)) (u (f y)) :=
    (hu _).right (hk y) (by have := (i y).isLt; have := et (f y); omega)
  let z y := site (h.pos (f y)) ((A (f y)).address (P (f y)) (small (n (f y)) (i y)))
  have R y := tv y (z y).1 (z y).2.2
  have r := h.scope p
  have c := r.number (i:=i) (A:=fun y => A (f y)) (r.readLabel (i:=i) (hg p) ga ci.num)
  have q := ((ha p).add c.1).loadRep (p.wide hs) R
  apply ((h.lane p).lane (i:=fun y => (z y).2.1) c.2 q R).congr
  intro y
  rw [offSmall,dite_eq_left (mem_initial.mpr ⟨Nat.succ_pos _,(i y).isLt⟩)]
  rfl

end BSV2.RAM.RowMem
