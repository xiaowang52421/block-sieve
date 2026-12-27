import BSV2.GenColumns

/-! The contiguous setup table. Four scalar header words are followed
by the lower coefficients, the root, the inverse and the axis primes. -/
namespace BSV2.RAM.Gen
open Polynomial Appendix.Gen.Emit Supply Seed
variable {A : Type} {Γ : Scope A} {p b : ℕ} {n L S : A → ℕ}
  {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {v : ∀ x, AdjoinRoot (Q x)}

theorem Elt.column (h : Elt E v) : Column Γ (fun x => (Q x).natDegree)
    (fun x i => (coord (E.monic x) (v x) i).val) :=
  ⟨E.degree,E.small,h⟩

theorem Ext.column (E : Ext Γ Q) : Column Γ (fun x => (Q x).natDegree)
    (fun x i => ((Q x).coeff i).val) := ⟨E.degree,E.small,E.coeff⟩

theorem at_one {a z : ℕ} {m : Mem} : ArrayAt m a 1 (fun _ => z) ↔ m a=z := by
  constructor
  · intro h
    exact h 0 (by decide)
  intro h i hi
  rwa [show i=0 by omega,Nat.add_zero]

variable [Fact p.Prime]

noncomputable def axes (p n L S : ℕ) [Fact p.Prime] := primes n p L S (rank p L)

def Plan {p n L S : ℕ} [Fact p.Prime] (h : Ready p n L S) (d a : ℕ) (m : Mem) :=
  let e := rank p L
  let N := period n p L S
  let hQ := (lifted_ok (p:=p) (d:=d) h.smooth.1).1
  m a=e ∧ m (a+1)=N ∧ m (a+2)=rows n p L S ∧ m (a+3)=(axes p n L S).length ∧
  ArrayAt m (a+4) e (fun i => ((lifted p d L).coeff i).val) ∧
  ArrayAt m (a+4+e) e (fun i => (coord hQ (twist p d L N) i).val) ∧
  ArrayAt m (a+4+e+e) e (fun i => (coord hQ (scale p d L N) i).val) ∧
  ArrayAt m (a+4+e+e+e) (axes p n L S).length (item (axes p n L S))

theorem Setup.output (h : Setup Γ p n L S) (d : ℕ) :
    Build Γ (fun x => Plan (h.ready x) d (Γ.free x)) := by
  have tail := (h.field d).column.append ((h.root d).column.append
    ((h.inv d).column.append h.list.column))
  have all := h.rank.single.append (h.period.single.append (h.rows.single.append
    (h.list.length.single.append tail)))
  apply all.output.implies
  intro x w hw
  have he : (lifted p d (L x)).natDegree = Seed.rank p (L x) :=
    (lifted_ok (h.ready x).smooth.1).2.1
  simp only [joined,at_one,he] at hw
  exact hw

theorem Setup.uniform (h : Setup Γ p n L S) (d : ℕ) :
    ∃ (c : Cmd) (k : ℕ), ∀ x, ∃ w,
      Cmd.Runs (Γ.mem x) (push (Γ.regs x) (Γ.free x))
        (Γ.words x^k) (Γ.control x^k) w c ∧
      Keeps (Γ.free x) (Γ.control x^k) (Γ.mem x) w ∧ Plan (h.ready x) d (Γ.free x) w :=
  (h.output d).uniform

end BSV2.RAM.Gen
