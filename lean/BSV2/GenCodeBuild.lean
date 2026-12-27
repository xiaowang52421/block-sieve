import BSV2.GenCodeLift

/-! Generate the lifted extension with polynomial work in the sample count. No point or irreducible polynomial is supplied. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

namespace Curve
open Polynomial Supply Lifting SparseCount
noncomputable section

structure Ready (Γ : Scope X) (n : X → ℕ) : Prop where
  count : Calc Γ n
  small : Short Γ.toFrame n

namespace Ready
variable (h : Ready Γ n)
include h

theorem scope (t : Link Γ Δ f) : Ready Δ (fun y => n (f y)) :=
  ⟨h.count.scope t,t.short h.small⟩

theorem degree (p : ℕ) [hp : Fact p.Prime] :
    Ready Γ (fun x => dim p (n x)) :=
  ⟨(Calc.const p).clog (fun _ => hp.out.one_lt) (h.count.add (.const 2))
    (h.small.add (.const 2)), (h.small.add (.const 2)).mono fun _ =>
      Nat.clog_le_of_le_pow (Nat.lt_pow_self hp.out.one_lt).le⟩

theorem order (p : ℕ) [hp : Fact p.Prime] :
    Ready Γ (fun x => period p (n x)) := by
  have hd := h.degree p
  have lim : Short Γ.toFrame (fun x => p^dim p (n x)) :=
    ((Bound.const p).mul (h.small.add (.const 2))).mono fun _ => size_le _ _
  exact ⟨((Calc.const p).exp (fun _ => hp.out.pos) hd.count hd.small (lim.larger Γ.le)).sub
    (.const 1),lim.mono (fun _ => Nat.sub_le ..)⟩

theorem field (p d : ℕ) [hp : Fact p.Prime] : Ext Γ (fun x => poly p d (n x)) := by
  let : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  have hd := h.degree p
  have ht := h.order p
  have hn x := (Nat.zero_le (n x)).trans_lt (fits p (n x))
  have E := (ht.count.chain ht.small hn).assemble p hd.count hd.small ht.small
    (fun x _ he => ⟨(chain_prime (hn x) he).1.pos,(chain_prime (hn x) he).2⟩)
  apply Ext.monicOf E.pos E.degree E.small
  intro Y Δ f t i ci hi
  exact (Residue.ofNat (b:=p^(d+1)) ((E.coeff.scope t).get ci hi).val).val

end Ready

end
end Curve

end BSV2.RAM.Gen
