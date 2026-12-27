import BSV2.RAMRowShape
import BSV2.RecoverArea

/-! A compact source vector and tags in the preserved prefix.
Entries in the source may be residues for a larger modulus. -/
namespace BSV2.RAM.RowMem
open Wave Boundary Planes Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {n S L a : X → ℕ} {b : ℕ} {P : ∀ x, Layout (S x)}
  {A : ∀ x, Tags (n x) (S x)} {v : ∀ x, BSV2.Small (n x) → ZMod b}

variable {g t : X → ℕ} {c : ℕ} {F : X → ℕ → ZMod c}

theorem Shape.readLabel (h : Shape Γ n L P) (hg : Quick Γ g)
    (ht : ∀ x, Recovery.Tags (Γ.mem x) (n x) (g x) (A x).label)
    {i : ∀ x, Fin (n x).sqrt} (hi : Quick Γ (fun x => (i x).val)) :
    Quick Γ (fun x => (A x).label (small (n x) (i x)).val) := by
  apply (hg.add hi).read (fun x => ht x _ (i x).isLt)
  apply ((h.height.num.wide.add (.const 3)).mul h.resolution.num.wide).mono
  intro x
  exact ((Nat.div_lt_iff_lt_mul (A x).pos).mp
    (Nat.succ_le_succ ((A x).bounded _ (small (n x) (i x)).property))).le

def reduce (b : ℕ) (F : ℕ → ZMod c) (i : ℕ) : ZMod b := (F i).val

theorem readInput [NeZero c] [NeZero b] (ht : Quick Γ t)
    (hv : ∀ x, Prefix.Input (Γ.mem x) (n x) (t x) (F x))
    {i : ∀ x, Fin (n x).sqrt} (hi : Quick Γ (fun x => (i x).val)) :
    Quick Γ (fun x => (reduce b (F x) (small (n x) (i x)).val).val) := by
  have a := (ht.add (hi.add (.const 1))).read
    (b:=fun x => (F x (small (n x) (i x)).val).val)
    (fun x => hv x _ (small (n x) (i x)).property)
    ((Bound.const c).mono fun _ => (ZMod.val_lt _).le)
  exact (a.rem (.const b) (fun _ => NeZero.pos b)).congr fun _ => (ZMod.val_natCast ..).symm

theorem feed [NeZero c] [NeZero b] (h : Shape Γ n L P)
    (ha : Frozen Γ a) (hg : Frozen Γ g) (ht : Frozen Γ t)
    (hs : Wide Γ (fun x => 2^(b*L x)))
    (hA : ∀ x, Recovery.Tags (Γ.mem x) (n x) (g x) (A x).label)
    (hF : ∀ x, Prefix.Input (Γ.mem x) (n x) (t x) (F x))
    (eg : ∀ x, g x+(n x).sqrt ≤ a x) (et : ∀ x, t x+(n x).sqrt < a x) :
    Work Γ (fun x => count (n x) (P x) (L x)+(n x).sqrt)
      (fun x w => Keeps (a x) (count (n x) (P x) (L x)) (Γ.mem x) w ∧
        Stored (P:=P x) w (a x) (send (A x) (h.pos x) (onSmall (n x) (reduce b (F x))))) := by
  let s x := atLabel (P x) (A x) (h.pos x)
  let v x := onSmall (n x) (reduce b (F x)) ∘ small (n x)
  have src : Scatter.Source Γ a s v := by
    intro Y Δ f p i ci hk
    have ga y : Recovery.Tags (Δ.mem y) (n (f y)) (g (f y)) (A (f y)).label :=
      ArrayAt.left (hA _) (hk y) (eg _)
    have tv y : Prefix.Input (Δ.mem y) (n (f y)) (t (f y)) (F (f y)) :=
      (hF _).left (hk y) (et _)
    have r := h.scope p
    have k := r.number (i:=i) (A:=fun y => A (f y)) (r.readLabel (i:=i) (hg p) ga ci.num)
    exact ⟨k.1,k.2,readInput (i:=i) (ht p) tv ci.num⟩
  exact (Scatter.run ha h.root h.size.num h.lane hs src).post
    fun _ _ hw => ⟨hw.1,row_store hw.2⟩

end BSV2.RAM.RowMem
