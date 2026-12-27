import BSV2.GenWeightWord

/-! Address arithmetic and the precise size of the packed table. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Boundary Planes
variable {A : Type} {Γ : Scope A} {p : ℕ} [hp : Fact p.Prime]
  {n L S : A → ℕ}

noncomputable def groups (p d n L S : ℕ) [Fact p.Prime] :=
  chunks (Seed.period n p L S) (lanes (p^(d+1)) (H n))

noncomputable def weightSize (p d n L S : ℕ) [Fact p.Prime] :=
  groups p d n L S * 12005 * Seed.rank p L

noncomputable def weights {p n L S : ℕ} [Fact p.Prime] (h : Seed.Ready p n L S)
    (d j : ℕ) :=
  let e := Seed.rank p L
  weightWord h d (j/e/12005) (j/e%12005) (j%e)

theorem Setup.groups (h : Setup Γ p n L S) (d : ℕ)
    (ch : Calc Γ (fun x => H (n x))) (hh : Short Γ.toFrame (fun x => H (n x))) :
    Calc Γ (fun x => Gen.groups p d (n x) (L x) (S x)) :=
  h.period.chunks (Calc.lanes (Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt) ch hh)
    (fun _ => lanes_pos ..)

theorem Setup.weightSize (h : Setup Γ p n L S) (d : ℕ)
    (ch : Calc Γ (fun x => H (n x))) (hh : Short Γ.toFrame (fun x => H (n x))) :
    Calc Γ (fun x => Gen.weightSize p d (n x) (L x) (S x)) :=
  ((h.groups d ch hh).mul (.const 12005)).mul h.rank

theorem Setup.weights (h : Setup Γ p n L S) (d : ℕ)
    (ch : Calc Γ (fun x => H (n x))) (hh : Short Γ.toFrame (fun x => H (n x)))
    (hw : Wide Γ.toFrame (fun x => 2^(p^(d+1)*lanes (p^(d+1)) (H (n x))))) :
    Table Γ (fun x => Gen.weightSize p d (n x) (L x) (S x))
      (fun x => Gen.weights (h.ready x) d) := by
  intro B Δ f t j cj _
  have e := h.rank.scope t
  have he y := (Seed.rank_bounds (p:=p) (h.ready (f y)).smooth.1).1
  have k := cj.quot e he
  exact (h.scope t).weightWord d (ch.scope t) (t.short hh) (t.wide hw)
    (k.quot (.const 12005) (fun _ => by decide)) (k.rem (.const 12005) (fun _ => by decide))
    (cj.rem e he) (fun y => Nat.mod_lt _ (he y))

section
variable {p n L S d g z i : ℕ} [Fact p.Prime]

theorem weight_index (h : Seed.Ready p n L S) (hz : z<12005) (hi : i<Seed.rank p L) :
    weights h d ((g*12005+z)*Seed.rank p L+i) = weightWord h d g z i := by
  unfold weights
  dsimp only
  rw [Nat.mul_comm (g*12005+z),Nat.mul_add_div (Nat.zero_lt_of_lt hi),
    Nat.div_eq_of_lt hi,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
    Nat.mul_comm g,Nat.mul_add_div (by decide : 0<12005),Nat.div_eq_of_lt hz,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hz]

theorem weight_read {a : ℕ} {m : Mem} (h : Seed.Ready p n L S)
    (hm : ArrayAt m a (weightSize p d n L S) (weights h d))
    (hg : g<groups p d n L S) (hz : z<12005) (hi : i<Seed.rank p L) :
    m (a+(g*12005+z)*Seed.rank p L+i) = weightWord h d g z i := by
  have hl : g*12005+z<groups p d n L S*12005 :=
    (Nat.add_lt_add_left hz _).trans_le
      ((Nat.succ_mul g 12005).ge.trans (Nat.mul_le_mul_right _ hg))
  have ht : (g*12005+z)*Seed.rank p L+i < weightSize p d n L S :=
    (Nat.add_lt_add_left hi _).trans_le
      ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ hl))
  rw [Nat.add_assoc,hm _ ht,weight_index h hz hi]

end
end BSV2.RAM.Gen
