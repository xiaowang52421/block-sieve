import BSV2.GenTickCircular

/-! Both additive Fourier directions of an odd axis, with the
same 16n dirty storage and 320k+80 tick budget. -/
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
namespace Rotor

theorem adders (h : Rotor E Z) (a : Rotor E Y) (e : UnitOps E) (hl : l=2 ∨ l=3)
    (ck : Calc Γ k) (hm : ∀ x, m x=l^k x)
    (ho : ∀ x, n x%2=1) (hs : ∀ x, 2*n x≤m x) (ht : ∀ x, m x<6*n x) :
    Plus h.book h.book E (fun x => 320*k x+80) (fun x => 16*n x)
      (fun x => (Z x).forwardMatrix) ∧
    Plus h.book h.book E (fun x => 320*k x+80) (fun x => 16*n x)
      (fun x => (Z x).backwardMatrix) := by
  let i x : Fin (n x) ↪ Fin (m x) := ⟨Phase.leftPort (hs x),Phase.left_inj (hs x)⟩
  let j x : Fin (n x) ↪ Fin (m x) := ⟨Phase.rightPort (hs x),Phase.right_inj (hs x)⟩
  let u x (r : Fin (n x)) := (Z x).undo r.val
  have hi : h.book.Sends a.book (fun x => i x) :=
    fun _ _ _ t _ c => ((h.count.scope t).sub (.const 1)).add c.calc
  have hj : h.book.Sends a.book (fun x => j x) :=
    fun _ _ _ t _ c => ((h.count.scope t).sub (.const 1)).sub c.calc
  have h₁ := h.restricted a e hl ck hm (i:=i) (j:=j) hi hj h.undo h.undo hs ht
  let r x : Fin (n x) ↪ Fin (m x) :=
    ⟨i x ∘ (Z x).mirror,(i x).injective.comp (Z x).mirror_invol.injective⟩
  let v x (k : Fin (n x)) := (Z x).inv * u x ((Z x).mirror k)
  have hv : h.book.Values E v :=
    fun _ _ _ t _ c => ((h.inv e).scope t).mul (h.undo t (h.mirror t c))
  have h₂ := h.restricted a e hl ck hm (i:=r) (j:=j) (h.mirror.comp hi) hj hv h.undo hs ht
  constructor
  · have eq : (fun x => Sync.take (i x) (u x) * ((Y x).circular ((Z x).kernel (m x)) *
        (Sync.take (j x) (u x)).transpose)) = fun x => (Z x).forwardMatrix := by
      funext x
      ext y z
      rw [sandwich_entry]
      exact (Z x).chirp_submatrix (Y x) (ho x) (hs x) y z
    rw [← eq]
    exact h₁
  have eq : (fun x => Sync.take (r x) (v x) * ((Y x).circular ((Z x).kernel (m x)) *
      (Sync.take (j x) (u x)).transpose)) = fun x => (Z x).backwardMatrix := by
    funext x
    ext y z
    rw [sandwich_entry,(Z x).inverse_entry,← (Z x).chirp_submatrix (Y x) (ho x) (hs x)]
    simp only [v,mul_assoc]
    rfl
  rw [← eq]
  exact h₂

end Rotor

end BSV2.RAM.Gen
