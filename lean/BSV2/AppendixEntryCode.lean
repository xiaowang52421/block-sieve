import BSV2.AppendixCallCounter

/-! Arithmetic access to entries of diagonal, Fourier, sparse and
relabelling matrices, followed by the product rule for tensor powers. -/
namespace BSV2.Appendix.Gen
open RAM Matrix
variable {K X Y : Type} {s : X → Mem} {t : Y → Mem} {f : Y → X}
  {D : X → Type} {l q : ℕ} [NeZero l] {r : K ≃ Fin q} {n d : X → ℕ}
  {a : ∀ x, D x ≃ Fin (n x)}

def Entries (s : X → Mem) (r : K ≃ Fin q) (a : ∀ x, D x ≃ Fin (n x))
    (M : ∀ x, Matrix (D x) (D x) K) :=
  ∀ ⦃Y : Type⦄ ⦃t : Y → Mem⦄ ⦃f : Y → X⦄, Access s t f →
    ∀ {i j : ∀ y, D (f y)}, Given t (fun y => a (f y)) i → Given t (fun y => a (f y)) j →
    Known t r (fun y => M (f y) (i y) (j y))

namespace Entries
variable {M : ∀ x, Matrix (D x) (D x) K}

theorem scope (h : Entries s r a M) (p : Access s t f) :
    Entries t r (fun y => a (f y)) (fun y => M (f y)) :=
  fun _ _ _ q => h (p.trans q)

theorem table (hn : Can s n)
    (hm : Given s (fun x => matrixCode r (a x)) M) : Entries s r a M :=
  fun _ _ _ p {_ _} hi hj => (hm.scope p).entry (hn.scope p) hi hj

variable [CommRing K] [Fintype K]

theorem tensor (h : Entries s r a M) (hn : Can s n) (hd : Can s d) :
    Entries s r (fun x => funCode (Equiv.refl (Fin (d x))) (a x))
      (fun x => power (M x) (d x)) := by
  intro Y t f p i j hi hj
  refine Known.prod (hd.scope p) (fun y => Equiv.refl _)
    (fun y k => M (f y) (i y k) (j y k)) ?_
  intro Z u g q k hk
  exact h (p.trans q) ((hi.scope q).atArg hk (hn.scope (p.trans q)))
    ((hj.scope q).atArg hk (hn.scope (p.trans q)))

theorem digit (r : K ≃ Fin q) (F : Phase K l) :
    Entries s r (fun _ => (digitEquiv l).symm) (fun _ => digitMatrix F) := by
  intro Y t f p i j hi hj
  refine ((Known.const F.root).pow (hi.num.mul hj.num)).congr ?_
  exact fun _ => (χ_mul F _ _).symm

theorem chars (r : K ≃ Fin q) (F : Phase K l) (hd : Can s d) :
    Entries s r (fun x => alphabet l (d x)) (fun x => Appendix.chars F (Fin (d x))) := by
  have hh := (digit (s:=s) r F).tensor (.const l) hd
  intro Y t f p i j hi hj
  have he := hh p (i:=i) (j:=j) hi hj
  exact he.congr fun y => (χ_sum F Finset.univ (fun k => i y k * j y k)).symm

variable [∀ x, Fintype (D x)]
  {c : ∀ x, D x ≃ Fin (Fintype.card (D x))}

theorem along (r : K ≃ Fin q) (F : Phase K l)
    (hn : Can s (fun x => Fintype.card (D x))) {e : ∀ x, D x → Split (D x) l}
    (he : Given s (fun x => funCode (c x) (splitCode (D x) l)) e) :
    Entries s r c (fun x => (cartesian (1 : Matrix (Fin (Fintype.card (D x)/l)) _ K)
      (digitMatrix F)).submatrix (e x) (e x)) := by
  intro Y t f p i j hi hj
  have hu := (he.scope p).atArg hi ((hn.scope p).splitWidth l)
  have hv := (he.scope p).atArg hj ((hn.scope p).splitWidth l)
  have hc := Given.equal
    (Given.fst (c:=fun y => Equiv.refl (Fin (Fintype.card (D (f y))/l)))
      (d:=fun _ => (digitEquiv l).symm) (p:=fun y => e (f y) (i y)) hu (.const l))
    (Given.fst (c:=fun y => Equiv.refl (Fin (Fintype.card (D (f y))/l)))
      (d:=fun _ => (digitEquiv l).symm) (p:=fun y => e (f y) (j y)) hv (.const l))
  have hz := digit (s:=t) r F (Access.refl t)
    (i:=fun y => (e (f y) (i y)).2) (j:=fun y => (e (f y) (j y)).2)
    (Given.snd (c:=fun y => Equiv.refl (Fin (Fintype.card (D (f y))/l)))
      (d:=fun _ => (digitEquiv l).symm) (p:=fun y => e (f y) (i y)) hu (.const l))
    (Given.snd (c:=fun y => Equiv.refl (Fin (Fintype.card (D (f y))/l)))
      (d:=fun _ => (digitEquiv l).symm) (p:=fun y => e (f y) (j y)) hv (.const l))
  refine ((Known.choose hc (Known.const 1) (Known.const 0)).mul hz).congr ?_
  exact fun _ => by dsimp only;rw [submatrix_apply,cartesian,of_apply,Matrix.one_apply]

end Entries
end BSV2.Appendix.Gen
