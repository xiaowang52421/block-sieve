import BSV2.RAMHankelPlan
import BSV2.RAMWorkCall

/-! A single fixed call to the verified level-synchronous multiplication program, with explicit word and space bounds. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
open Appendix.Product (storage)

def ceiling (b L Q U a : ℕ) := b*b+2*b + 2^(b*L) + 2^32 + (144*U+144) + (a+storage Q U)

theorem ceiling_wide (hq : Wide Γ Q) (hu : Wide Γ U) (ha : Wide Γ a)
    (hs : Wide Γ (fun x => 2^(b*L x))) : Wide Γ (fun x => ceiling b (L x) (Q x) (U x) (a x)) :=
  ((((Bound.const (b*b+2*b)).add hs).add (.const (2^32))).add
    (((Bound.const 144).mul hu).add (.const 144))).add
      (ha.add ((Bound.const 9).mul (hq.mul ((hu.mul hu).mono fun x => (sq (U x)).le))))

theorem call [Fact (1<b)] {l : ℕ} (hl : l=2 ∨ l=3) (unit : IsUnit (l:ZMod b))
    (hL : Quick Γ L) (hq : Quick Γ Q) (hu : Quick Γ U)
    (ha : Quick Γ a) (hd : Quick Γ d) (hz : Quick Γ dst)
    (hs : Wide Γ (fun x => 2^(b*L x)))
    (pl : ∀ x, 0<L x) (pq : ∀ x, 0<Q x) (pu : ∀ x, 0<U x)
    (sa : ∀ x, a x+Q x*U x≤dst x) (sd : ∀ x, d x+Q x*U x≤dst x)
    {A B : ∀ x, Data b (L x) (Q x) (U x)}
    (hA : ∀ x, Vectors (Γ.mem x) (a x) (A x)) (hB : ∀ x, Vectors (Γ.mem x) (d x) (B x)) :
    Work Γ (fun x => Q x*(Appendix.Product.Machine.coefficient b*U x*(ShortCost.bits (U x))^32))
      (fun x w => Keeps (dst x) (storage (Q x) (U x)) (Γ.mem x) w ∧
        Vectors w (dst x) (fun i => linearProduct (U x) (A x i) (B x i))) := by
  refine Work.call (multiply b l) (.cons hL (.cons hq (.cons hu (.cons ha (.cons hd
    (.cons hz .nil)))))) (ceiling_wide hq.wide hu.wide hz.wide hs) ?_
  intro x
  let : NeZero (L x) := ⟨(pl x).ne'⟩
  have env : Arena b (L x) (ceiling b (L x) (Q x) (U x) (dst x)) (Q x) (U x) l (dst x) := by
    refine ⟨⟨?_,?_⟩,?_,pq x,pu x,hl,?_,?_,?_⟩ <;> unfold ceiling <;> try unfold ModFits
    all_goals generalize 2^(b*L x) = cap; omega
  exact env.multiply_ok _ unit (Sources.before (sa x) (sd x)
    ((Nat.le_add_right ..).trans env.peak)) (hA x) (hB x)

end BSV2.RAM.Hankel
