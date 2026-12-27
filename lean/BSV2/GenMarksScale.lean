import BSV2.GenMarksNeed

/-! Run the count and least-scale threshold on each dyadic band size permitted by the grid. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

variable {w : A → ℕ → ℤ} {a r j l : A → ℕ} {neg : A → Bool}
variable {β : A → ℕ}
variable {I : ∀ x, Fin (m x) → Type}
  {W : ∀ x i, I x i → ℤ} {Y : ∀ x, Address (I x)}

theorem Calc.dyadic (ca : Calc Γ a) (sm : Short Γ.toFrame m)
    (hm : ∀ x, 2^a x≤m x) : Calc Γ (fun x => 2^a x) :=
  (Calc.const 2).exp (fun _ => by decide) ca
    (sm.mono fun x => (Nat.lt_two_pow_self).le.trans (hm x)) ((sm.mono hm).larger Γ.le)

theorem Marks.qualifies (h : Marks Γ m (fun x => axisValue (W x) (Y x)))
    (cl : Calc Γ l) (cb : Calc Γ β) (sb : Short Γ.toFrame β) (hl : ∀ x, 0<l x)
    (ca : Calc Γ a) (ha : ∀ x, a x ≤ SparseCount.root (m x) (l x) (β x))
    (hm : ∀ x, 2^a x≤m x) :
    Detect Γ (fun x => a x ∈ scales (W x) (l x) (β x) (Y x)) := by
  have c := ca.dyadic h.small hm
  have hp x : 0<(2:ℕ)^a x := by positivity
  have s := h.hits_list c cl hp
  have t := cl.multiplicity cb sb c hl hp
  apply (((Calc.const 0).less ca).and (s.length.less t).neg).congr
  intro x
  rw [scales,mem_filter,mem_Icc,length_sort]
  have := ha x
  omega

end BSV2.RAM.Gen
