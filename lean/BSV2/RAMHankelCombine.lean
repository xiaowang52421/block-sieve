import BSV2.RAMHankelSum
import BSV2.RAMHankelPrepare

/-! Apply the last diagonal and contract polynomial rows, with no restriction on the sign of the modulus residues. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable {D : ∀ x, Data b (L x) (P x).inputs (M x)}
variable [NeZero b]

omit [NeZero b] in
theorem read_above {a L Q U d k : ℕ} {A : Data b L Q U} (h : Vectors m a A)
    (s : Keeps d k m w) (hd : d+k≤a) : Vectors w a A := by
  intro i j
  rw [s _ (.inr ((hd.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)))]
  exact h i j

theorem combine (h : Ready Γ P cut) (ha : Frozen Γ a) (hm : Frozen Γ M)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x))) (hc : ∀ x, cut x≤a x)
    (hz : Frozen Γ src)
    {Z : ∀ x, Data b (L x) ((P x).size (M x)) (2*(P x).width)}
    (hd : ∀ x, Vectors (Γ.mem x) (src x) (Z x))
    (he : ∀ x, a x+(P x).outputs*M x ≤ src x) :
    Work Γ (fun x => (P x).outputs*M x*((P x).terms+1))
      (fun x w => Keeps (a x) ((P x).outputs*M x) (Γ.mem x) w ∧
        Vectors w (a x) ((P x).combine (Z x))) := by
  refine reduce (A:=fun x j g r l => (P x).post ((P x).atOutput j r) ((P x).shift j).val *
    Z x (digit ((P x).atOutput j r) g) ((P x).address j) l) ha h.outputs.num hm h.terms hl hs ?_
  intro Y Δ f t i j r ci cj cr H
  have ct := h.toIdx t (r:=i) (h:=r) ci cr
  have cs := h.idx t (r:=i) ci
  have cw := h.post t (fun y k hk => H y k (.inl (hk.trans_le (hc _))))
    (t:=fun y => (P (f y)).atOutput (i y) (r y)) ct cs
    (fun y => ((P (f y)).shift (i y)).isLt.trans_le (Nat.le_mul_of_pos_left _ (by decide)))
  have cv := read (A:=fun y => Z (f y))
    (i:=fun y => digit ((P (f y)).atOutput (i y) (r y)) (j y))
    (j:=fun y => (P (f y)).address (i y)) (hz t) ((Quick.const 2).mul (h.width t))
    (t.wide hs) ((ct.mul (hm t)).add cj) (((h.width t).sub (.const 1)).sub cs)
    (fun y => read_above (hd _) (H y) (he _))
  have ca := PackedQuery.broadcast (hl t) (t.wide hs)
    (r:=fun y => (P (f y)).post ((P (f y)).atOutput (i y) (r y))
      ((P (f y)).shift (i y)).val) cw
  exact PackedQuery.binary (hl t) (t.wide hs) (·*·) ca cv

end BSV2.RAM.Hankel
