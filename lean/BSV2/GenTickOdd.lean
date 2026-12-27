import BSV2.GenTickTwoBanks

/-! Short odd-axis generator, in place with arbitrary borrowed
contents. This upgrades the earlier depth witness to computed ticks. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {Z : ∀ x, Phase (AdjoinRoot (Q x)) (n x)}
  {Y : ∀ x, Phase (AdjoinRoot (Q x)) (m x)} {l : ℕ} {k : A → ℕ}
variable [Fact (1<b)]

theorem Rotor.odd (h : Rotor E Z) (a : Rotor E Y) (e : UnitOps E) (hl : l=2 ∨ l=3)
    (ck : Calc Γ k) (hm : ∀ x, m x=l^k x)
    (ho : ∀ x, n x%2=1) (hs : ∀ x, 2*n x≤m x) (ht : ∀ x, m x<6*n x) :
    Room h.book E (fun x => 1920*k x+489) (fun x => 16*n x)
      (fun x => (Z x).forwardMatrix.mulVec) := by
  obtain ⟨hf,hi⟩ := h.adders a e hl ck hm ho hs ht
  let d x := 320*k x+80
  let c x := 16*n x
  let F x := (Z x).forwardMatrix
  let G x := (Z x).backwardMatrix
  have cd : Calc Γ d := ((Calc.const 320).mul ck).add (.const 80)
  have ct := ((Calc.const 3).mul cd).add (.const 3)
  have h₁ : Banks h.book E (fun x => 3*d x+3) c F G :=
    hf.paired hi cd (fun x => (Z x).product_inverse) (fun x => (Z x).inverse_product)
  have h₂ : Banks h.book E (fun x => 3*d x+3) c G F :=
    hi.paired hf cd (fun x => (Z x).inverse_product) (fun x => (Z x).product_inverse)
  have hd : Banks h.book E (fun _ => 1) c (fun x => (Z x).D) (fun _ => 1) :=
    Banks.diagonal h.entries c
  have u := h.normalize e ho
  have hw : h.book.Values E (fun x i => (Z x).normalize*(Z x).chirp i.val) :=
    fun _ _ _ t _ r => (u.scope t).mul (h.entries t r)
  have hg : Banks h.book E (fun _ => 1) c (fun x => (Z x).normalize • (Z x).D)
      (fun _ => 1) :=
    (Banks.diagonal hw c).change (fun x => by rw [Phase.D,← Matrix.diagonal_smul];rfl)
      (fun _ => rfl)
  have c₁ := (Calc.const 1).add ct
  have c₂ := c₁.add (.const 1)
  have c₃ := c₂.add ct
  have v := ((((hd.mul h₁).mul hd c₁).mul h₂ c₂).mul hg c₃).change
    (M':=F) (N':=fun _ => 1)
    (fun x => by simpa only [F,G,mul_assoc] using (Z x).synthesize (ho x))
    (fun x => by simp only [F,G,mul_one,one_mul,(Z x).product_inverse])
  have r := v.release (fun x => show n x+n x≤16*n x by omega)
  exact r.grow (fun x => by unfold d; omega) (c₃.add (.const 1))

end BSV2.RAM.Gen
