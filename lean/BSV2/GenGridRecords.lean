import BSV2.GenGridRecord

/-! Transfer the generated fields to the exact source, coefficient
and link addresses used by the installer. -/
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

theorem Payload.query {G Z s r : ℕ} {Y : Fin G → Type} [∀ i, Fintype (Y i)]
    {q : (ZMod b)[X]} {W : PowerVec (ZMod b) (AdjoinRoot q) Z}
    {C : Radix.Letters Y} {L : ∀ i, ℕ → Tick (AdjoinRoot q) (Y i)}
    {w : Mem} {d : Ports}
    (p : Payload W C (fun j => L j r)
      (d.input+r*(2*Factory.width G s Z)) s w) (j : Fin G) (i : Y j) :
    Query W C L d s r w j i := by
  have e : d.monoBase G s Z r=d.input+r*(2*Factory.width G s Z) := by
    unfold Ports.monoBase Ports.record
    rw [Nat.mul_comm 2,Nat.mul_assoc]
  have u : d.shearBase G s Z r=d.input+r*(2*Factory.width G s Z)+Factory.width G s Z := by
    unfold Ports.shearBase Ports.record
    rw [Nat.succ_mul,Nat.mul_comm 2,Nat.mul_assoc,← Nat.add_assoc]
  constructor
  · unfold Ports.srcAt
    rw [e]
    exact p.1 j i
  · unfold Ports.scaleAt
    rw [e]
    exact p.2.1 j i
  unfold Ports.linkAt
  rw [u]
  exact p.2.2 j i

include cf sf hf
theorem Visible.records (v : h.Visible E n P) (cn : Calc Γ n) (sn : Short Γ.toFrame n) :
    Strip Γ (fun x => n x*(2*Factory.width (m x) (F x) (Q x).natDegree))
      (fun x a w => ∀ r : Fin (n x), Payload (E.basis x) (U x) (fun j => P x j r.val)
        (a+r.val*(2*Factory.width (m x) (F x) (Q x).natDegree)) (F x) w) := by
  let t := Request.into Γ n
  have cg := h.count.mul cf
  have sg := h.short.mul sf
  have cw := ((Calc.const 1).add cg).add (cg.mul E.degree)
  have sw := ((Bound.const 1).add sg).add (sg.mul E.small)
  exact Strip.each cn sn ((Calc.const 2).mul cw) ((Bound.const 2).mul sw)
    (R:=fun u a w => Payload (E.basis u.1) (U u.1) (fun j => P u.1 j u.2.val)
      a (F u.1) w)
    ((v.scope t).fields (cf.scope t) (t.short sf) (fun _ => hf _)
      (Request.index cn.wide) (fun u => u.2.isLt))

end Atlas

end BSV2.RAM.Gen
