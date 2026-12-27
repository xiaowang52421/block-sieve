import BSV2.AppendixIndexedShear

/-!
The rank of scalar restriction and the two finite alphabets are fixed.
A local table is indexed by the two extension coefficients and the
in-block position. Its two source vectors are routed by pointer cases.
-/
namespace BSV2.Appendix.Gen.Emit
variable {R E X : Type} {c d q b : ℕ} {r : E ≃ Fin q} {s : R ≃ Fin b}
  {Γ : Frame X} {I O : X → Type} {n m : X → ℕ}
  {u : ∀ x, I x ≃ Fin (n x)} {v : ∀ x, O x ≃ Fin (m x)}

theorem Pointer.port {p : ∀ x, Ref (I x)} (hp : Pointer Γ u p)
    (H : ScalarBlock R E c d) (hn : Quick Γ n)
    {j : X → Fin c} (hj : Quick Γ (fun x => (j x).val)) :
    Pointer Γ (fun x => prodCode (u x) (Equiv.refl (Fin c)))
      (fun x => H.port (p x) (j x)) := by
  have hnc := hn.mul (.const c)
  have hf := Quick.finite j Fin.val Fin.val_injective hj (fun i => (H.final i).val)
  unfold Pointer
  apply hp.cases hn
  · exact fun a he => (hnc.scope a).congr (fun _ => by dsimp only;rw [he];rfl)
  · intro Y Δ f a i hi he
    exact ((hj.scope a).add ((Quick.const c).mul hi.num)).congr (fun _ => by dsimp only;rw [he];rfl)
  · intro Y Δ f a k hk he
    have hw := ((Quick.const d).mul hk).add (hf.scope a)
    exact (((hnc.scope a).add (.const 1)).add hw).congr (fun _ => by dsimp only;rw [he];rfl)

abbrev legsCode (c : ℕ) : Legs c ≃ Fin (c+c) :=
  sumCode (Equiv.refl _) (Equiv.refl _)

theorem Fields.sources {g : ∀ x, Gate E (I x ⊕ ℕ)} (hg : Fields Γ r u g)
    (H : ScalarBlock R E c d) (hn : Quick Γ n) :
    Routing Γ (fun _ => legsCode c) (fun x => prodCode (u x) (Equiv.refl (Fin c)))
      (fun x => H.sources (g x)) := by
  intro Y Δ f p z hz
  unfold Pointer
  apply Coded.splitSum hz (.const c)
  · intro Z Ξ j a i hi he
    let t := p.trans a
    exact ((hg.left.scope t).port H (hn.scope t) (j:=i) hi).num.congr (fun _ => by dsimp only;rw [he];rfl)
  · intro Z Ξ j a i hi he
    let t := p.trans a
    exact ((hg.right.scope t).port H (hn.scope t) (j:=i) hi).num.congr (fun _ => by dsimp only;rw [he];rfl)

theorem Fields.localGate [Fintype E] {g : ∀ x, Gate E (I x ⊕ ℕ)} (hg : Fields Γ r u g)
    (H : ScalarBlock R E c d) {j : X → Fin d} (hj : Quick Γ (fun x => (j x).val)) :
    Fields Γ s (fun _ => legsCode c) (fun x => H.gate (g x).a (g x).b (j x)) := by
  let w := prodCode (prodCode r r) (Equiv.refl (Fin d))
  let z := fun x => (((g x).a,(g x).b),j x)
  have hx : Coded Γ (fun _ => Equiv.refl (Fin d)) j := hj
  have hz : Coded Γ (fun _ => w) z :=
    (hg.a.asCoded.pair hg.b.asCoded (.const q)).pair hx (.const d)
  have lookup := Quick.finite z (fun i => (w i).val) (Fin.val_injective.comp w.injective) hz
  let gate := fun i : (E × E) × Fin d => H.gate i.1.1 i.1.2 i.2
  exact ⟨lookup (fun i => (s (gate i).a).val),lookup (fun i => (s (gate i).b).val),
    lookup (fun i => RAM.Tape.offset (legsCode c) (gate i).left),
    lookup (fun i => RAM.Tape.offset (legsCode c) (gate i).right)⟩

end BSV2.Appendix.Gen.Emit
