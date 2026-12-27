import BSV2.GenGridBare
import BSV2.GenTickCut

/-! Choose an independent reference matching and two endpoints by
computed indices. One command suffices for all legal arguments. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}

namespace Atlas
variable {h : Atlas Γ U} {a c d : A → ℕ}

theorem Visible.cut [Fact (1<b)] (v : h.Visible E n P) (ca : Calc Γ a) (cc : Calc Γ c) :
    h.Visible E n (fun x i j => cutTick (a x) (c x) j (P x i j)) :=
  Issued.cut v (ca.scope (Request.into Γ m)) (cc.scope (Request.into Γ m))

open Appendix.Product.Machine.Scale.Compact.Chain.Factory

theorem Visible.prepare [Fact (1<b)] (v : h.Visible E n P)
    {F : A → ℕ} (cf : Calc Γ F) (sf : Short Γ.toFrame F)
    (hf : ∀ x i, Fintype.card (I x i)≤F x)
    (cn : Calc Γ n) (sn : Short Γ.toFrame n)
    (ca : Calc Γ a) (cc : Calc Γ c) (cd : Calc Γ d) (hd : ∀ x, d x<n x) :
    Build Γ (fun x w => ∀ N k,
      BareSeed (E.basis x) (U x) (fun i => (P x i (d x)).combine)
        (fun i j => cutTick (a x) (c x) j (P x i j))
        (board (Γ.free x) (m x) (F x) N (Q x).natDegree (2*n x) k) (F x) (n x) w) :=
  (v.cut ca cc).seed cf sf hf (v.pairing cd hd) cn sn

end Atlas

end BSV2.RAM.Gen
