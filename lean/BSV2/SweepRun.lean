import BSV2.SweepStep

/-! One actual loop gives the column of isolated products and the
sum of all reverse contributions, with the same asymptotic bound
on either interval. -/
namespace BSV2.RAM.Packets.Sweep
open BSV2.Bundle Expr Finset
open Prefix (Account total)
variable {P : Sweep} {n b B W : ℕ} {m u : Mem} {mode : Bool}
  {F : ℕ → ℕ → ZMod b} {G : ℕ → ZMod b}

def program (mode : Bool) (b : ℕ) : Cmd :=
  .repeatN (op .sub (reg 5) (reg 4)) (stepCmd mode b)

def column (F : ℕ → ℕ → ZMod b) (G : ℕ → ZMod b) (v : ℕ) := dirMul (F v) G v
def returned (P : Sweep) (F : ℕ → ℕ → ZMod b) (G : ℕ → ZMod b) (t : ℕ) :=
  ∑ v ∈ P.interval, contribution v (F v) G t

def Columns (P : Sweep) (u : Mem) (Q : ℕ → ZMod b) :=
  ∀ v ∈ P.interval, u (P.o+v) = (Q v).val

theorem Valid.time (z : P.Valid mode n b W B) :
    4+(2+∑ i ∈ range P.length, (45+pointTime n W (P.item i)+3)) ≤ 6+packetTime n W := by
  rw [← Nat.add_assoc]
  apply Nat.add_le_add_left
  refine le_trans ?_ ((sum_le_sum_of_subset z.region).trans (packet_sum z.scale.large z.width))
  rw [← item_sum]
  exact sum_le_sum fun i _ => by omega

theorem Valid.run [NeZero b] (z : P.Valid mode n b W B)
    (S : P.Source mode n F G m) (ha : Account b n P.a m) (s : Mem) :
    ∃ u, Cmd.Runs m (P.regs s n) B (6+packetTime n W) u (program mode b) ∧
      Keeps P.a (P.space n) m u ∧ Account b n P.a u ∧ P.Columns u (column F G) ∧
      ∀ t ≤ n.sqrt, total b n P.a u t = total b n P.a m t + P.returned F G t := by
  let f := P.regs s n
  have hb := z.bounds
  have hh := z.order
  have L := slot_ok m 4 (s:=f) (x:=P.lo) rfl (by omega : P.lo≤B)
  have H' := slot_ok m 5 (s:=f) (x:=P.hi) rfl (by omega : P.hi≤B)
  let I (k : ℕ) (u : Mem) := Keeps P.a (P.space n) m u ∧ Account b n P.a u ∧
    (∀ v ∈ P.interval, v≤P.lo+k → u (P.o+v) = (column F G v).val) ∧
    ∀ t ≤ n.sqrt, total b n P.a u t = total b n P.a m t +
      ∑ i ∈ range k, contribution (P.item i) (F (P.item i)) G t
  have h₀ : I 0 m := by
    refine ⟨Keeps.refl _ _ _,ha,fun v hv h => ?_,fun t _ => by simp⟩
    have h' := (mem_Ioc.mp hv).1
    omega
  let T (i : ℕ) := 45+pointTime n W (P.item i)
  have step (i : ℕ) (hi : i<P.length) (u : Mem) (hu : I i u) :
      ∃ g, Cmd.Runs u (push f i) B (T i) g (stepCmd mode b) ∧ I (i+1) g := by
    obtain ⟨g,U,hg⟩ := z.step_ok (S.left z hu.1) hu.2.1 hi s
    refine ⟨g,U,hu.1.trans hg.writes,hg.table,?_,?_⟩
    · intro v hv h
      rcases eq_or_ne v (P.item i) with rfl|he
      · exact hg.outer
      · rw [hg.other _ hv he,hu.2.2.1 v hv (by unfold item at he; omega)]
    · intro t ht
      rw [hg.sum t ht,hu.2.2.2 t ht,sum_range_succ,add_assoc]
  obtain ⟨u,U,hu,h₁,h₂,h₃⟩ := Cmd.repeat_inv (sub_ok H' L) I T h₀ step
  refine ⟨u,U.mono z.time,hu,h₁,?_,?_⟩
  · intro v hv
    exact h₂ v hv (by have := (mem_Ioc.mp hv).2; omega)
  · intro t ht
    rw [h₃ t ht,returned,← item_sum,length]

end BSV2.RAM.Packets.Sweep
