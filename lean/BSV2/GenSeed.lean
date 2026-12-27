import BSV2.GenLog
import BSV2.SeedDesign

/-! The complete polynomial generator. Its only varying argument is
the selected smoothness parameter L. The prime and the lifting depth
are fixed parameters of the command. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Supply Seed Polynomial
variable {A : Type} {Γ : Scope A} {L : A → ℕ}

theorem Calc.exponent (p : ℕ) (c : Calc Γ L) (h : Short Γ.toFrame L) :
    Calc Γ (fun x => Nat.clog (base p) (6*(L x+1))) ∧
    Short Γ.toFrame (fun x => Nat.clog (base p) (6*(L x+1))) := by
  have ca := (Calc.const 6).mul (c.add (.const 1))
  have ha : Short Γ.toFrame (fun x => 6*(L x+1)) := (Bound.const 6).mul (h.add (.const 1))
  have hp := (base_bounds p).1
  exact ⟨(Calc.const (base p)).clog (fun _ => hp) ca ha,
    ha.mono fun _ => Nat.clog_le_of_le_pow (Nat.lt_pow_self hp).le⟩

theorem Calc.degree (p : ℕ) (c : Calc Γ L) (h : Short Γ.toFrame L) :
    Calc Γ (fun x => Supply.degree p (L x)) ∧
    Short Γ.toFrame (fun x => Supply.degree p (L x)) := by
  obtain ⟨e,he⟩ := c.exponent p h
  let d x := Nat.clog (base p) (6*(L x+1))
  have pos := (base_prime p).pos
  have s : Short Γ.toFrame (fun x => base p^(d x-1)) :=
    ((Bound.const 18).mul (h.add (.const 1))).mono fun x =>
      (Nat.pow_le_pow_right pos (Nat.sub_le (d x) 1)).trans (aux_bounds p (L x)).2.le
  have cp := (Calc.const (base p)).exp (fun _ => pos) (e.sub (.const 1))
    (he.mono (fun _ => Nat.sub_le ..)) (s.larger Γ.le)
  have H x : L x*(base p^(d x-1)*(base p-1))=Supply.degree p (L x) := by
    have hp : 0<d x := Nat.clog_pos (base_bounds p).1 (by omega)
    unfold Supply.degree aux
    rw [Nat.totient_prime_pow (base_prime p) hp]
  exact ⟨(c.mul (cp.mul (.const (base p-1)))).congr H,
    (h.mul (s.mul (.const (base p-1)))).congr H⟩

theorem Calc.factors (p : ℕ) (c : Calc Γ L) (h : Short Γ.toFrame L) :
    Seq Γ (fun x => Seed.factors p (L x)) := by
  obtain ⟨e,he⟩ := c.exponent p h
  exact (Seq.replicate e he (.const (base p))).append (c.usable p h)

theorem Calc.seed (p : ℕ) [Fact p.Prime] (c : Calc Γ L) (h : Short Γ.toFrame L) :
    Ext Γ (fun x => Seed.seed p (L x)) := by
  obtain ⟨d,hd⟩ := c.degree p h
  apply (c.factors p h).assemble p d hd (h.add (.const 3))
  intro x q hq
  have H := factors_prime p _ q hq
  exact ⟨H.1.pos,H.2⟩

theorem Calc.lifted (p d : ℕ) [hp : Fact p.Prime] (c : Calc Γ L) (h : Short Γ.toFrame L) :
    Ext Γ (fun x => Seed.lifted p d (L x)) := by
  have : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  have E := c.seed p h
  apply Ext.monicOf E.pos E.degree E.small
  intro B Δ f t i ci hi
  exact (Residue.ofNat (b:=p^(d+1)) ((E.coeff.scope t).get ci hi).val).val

end BSV2.RAM.Gen
