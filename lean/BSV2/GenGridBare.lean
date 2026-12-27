import BSV2.GenGridRecords

/-! Write the complete seed in free memory. The proof is independent
of all unused suffix data and of the later replay batch size. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
namespace Atlas
open Appendix.Product.Machine
open Appendix.Product.Machine.Scale.Compact.Chain
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {h : Atlas Γ U} {T : ∀ x i, Match (I x i)} {r F : A → ℕ}
  (cf : Calc Γ F) (sf : Short Γ.toFrame F)
  (hf : ∀ x j, Fintype.card (I x j)≤F x)

include cf sf hf

theorem Visible.seed [Fact (1<b)] (v : h.Visible E n P) (z : h.Pairing T)
    (cn : Calc Γ n) (sn : Short Γ.toFrame n) :
    Build Γ (fun x w => ∀ N k, BareSeed (E.basis x) (U x) (T x) (P x)
      (board (Γ.free x) (m x) (F x) N (Q x).natDegree (2*n x) k) (F x) (n x) w) := by
  have a := ((E.poly.append h.directory).append (z.strip cf sf hf)).append
    (v.records cf sf hf cn sn)
  apply a.output.implies
  intro x w p N k
  obtain ⟨⟨⟨poly,ar⟩,matchRows⟩,clock⟩ := p
  simp only [← Nat.add_assoc] at matchRows clock
  constructor
  · refine ⟨⟨?_,hf x,ar⟩,le_rfl,matchRows⟩
    exact Nat.le_add_right _ _
  · exact poly
  intro r hr j i
  exact Payload.query (L:=P x) (d:=(board (Γ.free x) (m x) (F x) N
    (Q x).natDegree (2*n x) k).ports) (r:=r) (clock ⟨r,hr⟩) j i

end Atlas

end BSV2.RAM.Gen
