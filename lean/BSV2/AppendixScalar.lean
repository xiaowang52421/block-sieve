import BSV2.AppendixCoded

/-! Each unary and binary operation on the fixed finite ring is a
finite table. Products, sums and powers use explicit bounded folds. -/
namespace BSV2.Appendix.Gen.Emit
open RAM Finset
variable {K X Y : Type} {Γ : Frame X} {Δ : Frame Y}
  {q : ℕ} {c : K ≃ Fin q} {k : X → ℕ} {A : X → Type}

def Scalar (Γ : Frame X) (c : K ≃ Fin q) (a : X → K) := Coded Γ (fun _ => c) a

namespace Scalar
variable {a b : X → K}

theorem num (h : Scalar Γ c a) : Quick Γ (fun x => (c (a x)).val) := h

theorem const (z : K) : Scalar Γ c (fun _ => z) := Quick.const _

theorem scope (h : Scalar Γ c a) {f : Y → X} (p : View Γ Δ f) :
    Scalar Δ c (fun y => a (f y)) := h.num.scope p

theorem congr (h : Scalar Γ c a) (he : ∀ x, a x=b x) : Scalar Γ c b :=
  (funext he : a=b) ▸ h

theorem asCoded (h : Scalar Γ c a) : Coded Γ (fun _ => c) a := h

theorem equal (h : Scalar Γ c a) (g : Scalar Γ c b) : Test Γ (fun x => a x=b x) :=
  (h.num.equal g.num).congr (fun _ => (Fin.ext_iff.symm.trans c.injective.eq_iff))

theorem choose {P : X → Prop} [DecidablePred P] (hp : Test Γ P)
    (h : Scalar Γ c a) (g : Scalar Γ c b) : Scalar Γ c (fun x => if P x then a x else b x) :=
  (hp.choose h.num g.num).congr (b:=fun x => (c (if P x then a x else b x)).val)
    (fun x => by by_cases h : P x <;> simp [h])

variable [Fintype K]

theorem binary (op : K → K → K) (h : Scalar Γ c a) (g : Scalar Γ c b) :
    Scalar Γ c (fun x => op (a x) (b x)) :=
  Quick.finitePair a b (fun z => (c z).val) (fun z => (c z).val)
    (Fin.val_injective.comp c.injective) (Fin.val_injective.comp c.injective)
    h.num g.num (fun x y => (c (op x y)).val)

variable [CommRing K]

theorem add (h : Scalar Γ c a) (g : Scalar Γ c b) : Scalar Γ c (fun x => a x + b x) :=
  binary (· + ·) h g

theorem mul (h : Scalar Γ c a) (g : Scalar Γ c b) : Scalar Γ c (fun x => a x * b x) :=
  binary (· * ·) h g

omit [CommRing K] [Fintype K] in
theorem fold (hk : Brief Γ k) (v : X → ℕ → K)
    (hz : Scalar Γ c (fun x => v x 0))
    (hs : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : Y → ℕ}, Quick Δ i → (∀ y, i y < k (f y)) →
      Scalar Δ c (fun y => v (f y) (i y)) → Scalar Δ c (fun y => v (f y) (i y+1))) :
    Scalar Γ c (fun x => v x (k x)) :=
  hk.num.fold hk.short (fun x i => (c (v x i)).val)
    ⟨_,.const q,fun _ _ _ => Fin.isLt _ |>.le⟩ hz (fun {_ _ _} p {_} hi he hv => hs p hi he hv)

theorem pow (h : Scalar Γ c a) (hk : Brief Γ k) : Scalar Γ c (fun x => a x ^ k x) := by
  refine fold hk (fun x i => a x^i) ((const 1).congr (by simp)) ?_
  exact fun {_ _ _} p {_} _ _ hv => (hv.mul (h.scope p)).congr (fun _ => (pow_succ _ _).symm)

theorem sum [∀ x, Fintype (A x)] (hk : Brief Γ k) (e : ∀ x, A x ≃ Fin (k x))
    (v : ∀ x, A x → K)
    (hs : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, A (f y)}, Coded Δ (fun y => e (f y)) i →
      Scalar Δ c (fun y => v (f y) (i y))) :
    Scalar Γ c (fun x => ∑ i, v x i) := by
  let u (x : X) (i : ℕ) := if h : i < k x then v x ((e x).symm ⟨i,h⟩) else 0
  refine (fold hk (fun x n => ∑ i ∈ range n, u x i)
    ((const 0).congr (by simp)) ?_).congr ?_
  · intro Y Δ f p i hi he hv
    let z := fun y => (e (f y)).symm ⟨i y,he y⟩
    have hi' : Coded Δ (fun y => e (f y)) z :=
      hi.congr fun _ => by simp [z]
    refine (hv.add (hs p hi')).congr ?_
    intro y
    simp only [sum_range_succ,u,dite_eq_left (he y),z]
  · intro x
    rw [sum_range]
    exact Eq.trans (sum_congr rfl fun i _ => dite_eq_left i.isLt)
      (Equiv.sum_comp (e x).symm (v x))

theorem prod [∀ x, Fintype (A x)] (hk : Brief Γ k) (e : ∀ x, A x ≃ Fin (k x))
    (v : ∀ x, A x → K)
    (hs : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, A (f y)}, Coded Δ (fun y => e (f y)) i →
      Scalar Δ c (fun y => v (f y) (i y))) :
    Scalar Γ c (fun x => ∏ i, v x i) := by
  let u (x : X) (i : ℕ) := if h : i < k x then v x ((e x).symm ⟨i,h⟩) else 1
  refine (fold hk (fun x n => ∏ i ∈ range n, u x i)
    ((const 1).congr (by simp)) ?_).congr ?_
  · intro Y Δ f p i hi he hv
    let z := fun y => (e (f y)).symm ⟨i y,he y⟩
    have hi' : Coded Δ (fun y => e (f y)) z :=
      hi.congr fun _ => by simp [z]
    refine (hv.mul (hs p hi')).congr ?_
    intro y
    simp only [prod_range_succ,u,dite_eq_left (he y),z]
  · intro x
    rw [prod_range]
    exact Eq.trans (prod_congr rfl fun i _ => dite_eq_left i.isLt)
      (Equiv.prod_comp (e x).symm (v x))

end Scalar
end BSV2.Appendix.Gen.Emit
