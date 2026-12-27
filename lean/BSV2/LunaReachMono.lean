import BSV2.GenGridNumber
import BSV2.GenMultiply
import BSV2.Monomial

/-! The product of the scales in one monomial layer is generated one axis at a time. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit SparseCount Finset Sync
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A} {m n r : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {h : Atlas Γ U} {Y : ∀ x, Address (I x)}

namespace Atlas

theorem Visible.parallelScale (v : h.Visible E n P) (y : h.Point Y)
    (cr : Calc Γ r) (hr : ∀ x, r x < n x) :
    Elt E (fun x => (Tensor.Mono.parallel
      (fun i => (P x i (r x)).asMono)).scale (Y x)) := by
  let F (x : A) (j : ℕ) := ∏ i ∈ (univ : Finset (Fin (m x))).filter (fun i => i.val < j),
    (P x i (r x)).scale (Y x i)
  have H : Elt E (fun x => F x (m x)) := by
    apply Elt.loop (F:=F) E h.count h.short
    · exact (Elt.one E).congr fun x => by simp [F]
    intro B Δ f t i ci hi acc
    let j (z : B) : Fin (m (f z)) := ⟨i z, hi z⟩
    have cj : Calc Δ (fun z => (j z).val) := ci
    have hp : Elt (E.scope t) (fun z => (P (f z) (j z) (r (f z))).scale (Y (f z) (j z))) :=
      (v.atGroup t (j:=j) cj (.refl _) (cr.scope t) (fun z => hr (f z))
        (y t (j:=j) cj)).scale
    apply (acc.mul hp).congr
    intro z
    have hf : (univ : Finset (Fin (m (f z)))).filter (fun l => l.val < i z+1) =
        insert (j z) (univ.filter (fun l : Fin (m (f z)) => l.val < i z)) := by
      ext l
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
      dsimp only [j]
      omega
    have hn : j z ∉ (univ : Finset (Fin (m (f z)))).filter (fun l => l.val < i z) := by
      simp [j]
    dsimp only [F]
    rw [hf,prod_insert hn]
    exact mul_comm ..
  apply H.congr
  intro x
  change F x (m x) = ∏ i, (P x i (r x)).scale (Y x i)
  simp [F]

end Atlas
end BSV2.RAM.Gen
