import BSV2.SweepPrefix

/-! An entire collection. Only the two immutable operands, the
reduction table and the factor pages have to be present initially. -/
namespace BSV2.RAM.Packets.Sweep
open Expr BSV2.Bundle Finset
open Prefix (capacity Account total scanTime)
variable {P : Sweep} {n b B W d : ℕ} {m u : Mem} {mode : Bool}
  {F : ℕ → ℕ → ZMod b} {G : ℕ → ZMod b}

def scan (rev : Bool) : Cmd :=
  .call (prefixArgs (reg 0) (reg 1) (reg 2) (reg 3) (reg 13) (reg 9)
    (if rev then reg 10 else lit 0)) (if rev then Prefix.drain else Prefix.zeroTable)

def fullRegs (P : Sweep) (s : Mem) (n d : ℕ) := P.regs (push s d) n

def collect (mode : Bool) (b : ℕ) : Cmd :=
  .seq (scan false) (.seq (program mode b) (scan true))

def duration (n W : ℕ) := 170+scanTime 11 n+packetTime n W+scanTime 157 n

theorem Valid.include_cells (z : P.Valid mode n b W B) : capacity n ≤ P.space n := by
  have ho := z.output
  have hw := z.work
  unfold space
  omega

theorem Valid.scan_ok (z : P.Valid mode n b W B) (hd : d+Factors.span n ≤ P.a)
    (rev : Bool) (m s : Mem) {t : ℕ} {u : Mem}
    (hc : Cmd.Runs m (Prefix.regs (P.fullRegs s n d) n d P.a (if rev then P.r else 0))
      B t u (if rev then Prefix.drain else Prefix.zeroTable)) :
    Cmd.Runs m (P.fullRegs s n d) B (82+t) u (scan rev) := by
  let f := P.fullRegs s n d
  have hb := z.bounds
  have hh := z.scale.limits
  have hl := Nat.sqrt_le_self n
  have N := slot_ok m 0 (s:=f) (x:=n) rfl (by omega : n≤B)
  have M := slot_ok m 1 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have L := slot_ok m 2 (s:=f) (x:=H n) rfl (by omega : H n≤B)
  have E := slot_ok m 3 (s:=f) (x:=ell n) rfl (by omega : ell n≤B)
  have D := slot_ok m 13 (s:=f) (x:=d) rfl (by omega : d≤B)
  have A := slot_ok m 9 (s:=f) (x:=P.a) rfl (by omega : P.a≤B)
  have X : Runs m f B 1 (if rev then P.r else 0) (if rev then reg 10 else lit 0) := by
    cases rev
    · exact lit_ok _ _ (Nat.zero_le _)
    · exact slot_ok m 10 (x:=P.r) rfl (by omega)
  exact z.scale.prefix_call N M L E D A X hc

theorem Valid.collect_full [NeZero b] (z : P.Valid mode n b W B)
    (S : P.Source mode n F G m) (hd : d+Factors.span n ≤ P.a)
    (hp : Factors.Complete m d n 0 n.sqrt) (s : Mem) :
    ∃ u, Cmd.Runs m (P.fullRegs s n d) B (duration n W) u (collect mode b) ∧
      Keeps P.a (P.space n) m u ∧ P.Columns u (column F G) ∧ Account b n P.a u ∧
      Prefix.Output u n P.a (P.returned F G) := by
  let f := P.fullRegs s n d
  have hb := z.bounds
  have ho := z.output
  have hw := z.work
  have hm := Nat.sqrt_le_self n
  have h₀ : Prefix.Space n b d P.a 0 B :=
    ⟨z.scale.large,z.scale.word,hd,by omega,Nat.zero_le _⟩
  have h₁ : Prefix.Space n b d P.a P.r B := ⟨h₀.large,h₀.word,hd,h₀.area,by omega⟩
  obtain ⟨u,U,hu,ha,he⟩ := Prefix.empty_ok f h₀ hp
  have X := z.scan_ok hd false m s U
  obtain ⟨q,Q,hq,hq',hC,hT⟩ := z.run (S.left z hu) ha (push s d)
  have hk := z.include_cells
  have H := (hu.subset (b:=P.a) (j:=P.space n) le_rfl (by omega)).trans hq
  have hp' := Preparation.complete_left hp hm H hd
  obtain ⟨g,G',hg,hg',_,hR⟩ := Prefix.drain_ok f h₁ hp' z.reduce (ArrayAt.left S.trim H z.reduce) hq'
  have Y := z.scan_ok hd true q s G'
  refine ⟨g,(Cmd.seq_ok X (Cmd.seq_ok Q Y)).mono (by unfold duration; omega),
    H.trans (hg.subset le_rfl (by omega)),?_,hg',?_⟩
  · intro v hv
    rw [hg _ (Or.inr (by omega)),hC _ hv]
  · intro t ht
    rw [hR t ht,hT t (mem_initial.mp ht).2,he t,zero_add]

theorem Valid.collect_ok [NeZero b] (z : P.Valid mode n b W B)
    (S : P.Source mode n F G m) (hd : d+Factors.span n ≤ P.a)
    (hp : Factors.Complete m d n 0 n.sqrt) (s : Mem) :
    ∃ u, Cmd.Runs m (P.fullRegs s n d) B (duration n W) u (collect mode b) ∧
      Keeps P.a (P.space n) m u ∧ P.Columns u (column F G) ∧
      Prefix.Output u n P.a (P.returned F G) := by
  obtain ⟨u,U,hk,hc,_,ho⟩ := z.collect_full S hd hp s
  exact ⟨u,U,hk,hc,ho⟩

end BSV2.RAM.Packets.Sweep
