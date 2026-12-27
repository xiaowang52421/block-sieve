import BSV2.AppendixDataCode

/-! Each unary and binary operation on the fixed finite ring is a
finite table. Products, sums and powers use explicit bounded folds. -/
namespace BSV2.Appendix.Gen
open RAM Finset
variable {K X Y : Type} {s : X → Mem} {r : Y → Mem}
  {q : ℕ} {c : K ≃ Fin q} {k : X → ℕ} {A : X → Type}

def Known (s : X → Mem) (c : K ≃ Fin q) (a : X → K) := Given s (fun _ => c) a

namespace Known
variable {a b : X → K}

theorem num (h : Known s c a) : Can s (fun x => (c (a x)).val) := h

theorem const (z : K) : Known s c (fun _ => z) := Can.const _

theorem scope (h : Known s c a) {f : Y → X} (p : Access s r f) :
    Known r c (fun y => a (f y)) := h.num.scope p

theorem congr (h : Known s c a) (he : ∀ x, a x=b x) : Known s c b :=
  (funext he : a=b) ▸ h

theorem equal (h : Known s c a) (g : Known s c b) : Check s (fun x => a x=b x) :=
  (h.num.equal g.num).congr (fun _ => (Fin.ext_iff.symm.trans c.injective.eq_iff))

theorem choose {P : X → Prop} [DecidablePred P] (hp : Check s P)
    (h : Known s c a) (g : Known s c b) : Known s c (fun x => if P x then a x else b x) :=
  (hp.choose h.num g.num).congr (b:=fun x => (c (if P x then a x else b x)).val)
    (fun x => by by_cases h : P x <;> simp [h])

variable [Fintype K]

theorem binary (op : K → K → K) (h : Known s c a) (g : Known s c b) :
    Known s c (fun x => op (a x) (b x)) :=
  Can.finitePair a b (fun z => (c z).val) (fun z => (c z).val)
    (Fin.val_injective.comp c.injective) (Fin.val_injective.comp c.injective)
    h.num g.num (fun x y => (c (op x y)).val)

variable [CommRing K]

theorem add (h : Known s c a) (g : Known s c b) : Known s c (fun x => a x + b x) :=
  binary (· + ·) h g

theorem mul (h : Known s c a) (g : Known s c b) : Known s c (fun x => a x * b x) :=
  binary (· * ·) h g

omit [CommRing K] [Fintype K] in
theorem fold (hk : Can s k) (v : X → ℕ → K)
    (hz : Known s c (fun x => v x 0))
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : Y → ℕ}, Can r i → (∀ y, i y < k (f y)) →
      Known r c (fun y => v (f y) (i y)) → Known r c (fun y => v (f y) (i y+1))) :
    Known s c (fun x => v x (k x)) :=
  hk.fold (fun x i => (c (v x i)).val) hz (fun {_ _ _} p {_} hi he hv => hs p hi he hv)

theorem pow (h : Known s c a) (hk : Can s k) : Known s c (fun x => a x ^ k x) := by
  refine fold hk (fun x i => a x^i) ((const 1).congr (by simp)) ?_
  exact fun {_ _ _} p {_} _ _ hv => (hv.mul (h.scope p)).congr (fun _ => (pow_succ _ _).symm)

theorem sum [∀ x, Fintype (A x)] (hk : Can s k) (e : ∀ x, A x ≃ Fin (k x))
    (v : ∀ x, A x → K)
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : ∀ y, A (f y)}, Given r (fun y => e (f y)) i →
      Known r c (fun y => v (f y) (i y))) :
    Known s c (fun x => ∑ i, v x i) := by
  let u (x : X) (i : ℕ) := if h : i < k x then v x ((e x).symm ⟨i,h⟩) else 0
  refine (fold hk (fun x n => ∑ i ∈ range n, u x i)
    ((const 0).congr (by simp)) ?_).congr ?_
  · intro Y r f p i hi he hv
    let z := fun y => (e (f y)).symm ⟨i y,he y⟩
    have hi' : Given r (fun y => e (f y)) z :=
      hi.congr fun _ => by simp [z]
    refine (hv.add (hs p hi')).congr ?_
    intro y
    simp only [sum_range_succ,u,dite_eq_left (he y),z]
  · intro x
    rw [sum_range]
    exact Eq.trans (sum_congr rfl fun i _ => dite_eq_left i.isLt)
      (Equiv.sum_comp (e x).symm (v x))

theorem prod [∀ x, Fintype (A x)] (hk : Can s k) (e : ∀ x, A x ≃ Fin (k x))
    (v : ∀ x, A x → K)
    (hs : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {i : ∀ y, A (f y)}, Given r (fun y => e (f y)) i →
      Known r c (fun y => v (f y) (i y))) :
    Known s c (fun x => ∏ i, v x i) := by
  let u (x : X) (i : ℕ) := if h : i < k x then v x ((e x).symm ⟨i,h⟩) else 1
  refine (fold hk (fun x n => ∏ i ∈ range n, u x i)
    ((const 1).congr (by simp)) ?_).congr ?_
  · intro Y r f p i hi he hv
    let z := fun y => (e (f y)).symm ⟨i y,he y⟩
    have hi' : Given r (fun y => e (f y)) z :=
      hi.congr fun _ => by simp [z]
    refine (hv.mul (hs p hi')).congr ?_
    intro y
    simp only [prod_range_succ,u,dite_eq_left (he y),z]
  · intro x
    rw [prod_range]
    exact Eq.trans (prod_congr rfl fun i _ => dite_eq_left i.isLt)
      (Equiv.prod_comp (e x).symm (v x))

end Known
end BSV2.Appendix.Gen
