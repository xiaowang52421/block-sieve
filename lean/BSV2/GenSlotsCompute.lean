import BSV2.GenMarksSum
import BSV2.GenSlotsPadded

/-! Generate the zero-extended row at any band and any auxiliary coordinate using the actual decoder algorithm. -/
namespace BSV2.RAM.Gen.Slots
open Appendix.Gen.Emit Finset Curve
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {n k : A → ℕ} {S : A → Finset ℕ} {p d : ℕ} [hp : Fact p.Prime]

theorem constant_run {J : ∀ x, Fin (k x) → Fin (n x)} (h : Picks Γ k n J)
    (s : Ready Γ n) (w : Ready Γ k) (hj : ∀ x, Function.Injective (J x))
    {a : ∀ x, Fin (k x)} {j : ∀ x, Fin (n x)} {r : ∀ x, Fin (rank p d (n x))}
    (ca : Calc Γ (fun x => (a x).val)) (cj : Calc Γ (fun x => (j x).val))
    (cr : Calc Γ (fun x => (r x).val)) :
    Residue Γ (fun x => padded (basis p d (n x)) (rank_pos p d _)
      (point p d (n x)) (J x) (a x) (j x,r x)) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  unfold padded
  apply Residue.finSum w.count w.small
  intro B Δ f t i ci
  have d0 : Detect Δ (fun y => J (f y) (i y)=j (f y)) :=
    ((h t (i:=i) ci).test (cj.scope t)).congr fun _ => Fin.ext_iff.symm
  have p0 : Picks Δ (fun y => k (f y)) (fun y => n (f y)) (fun y => J (f y)) :=
    fun _ _ _ u _ c => h (t.trans u) c
  exact Residue.ite d0 (p0.weight (s.scope t) (w.scope t) (fun _ => hj _)
    (a:=fun y => a (f y)) (i:=i) (r:=fun y => r (f y))
    (ca.scope t) ci (cr.scope t)) (.const 0)

end BSV2.RAM.Gen.Slots
