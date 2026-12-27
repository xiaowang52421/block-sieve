import BSV2.RecoverTables

/-! Realize the four layouts used for the two intervals. The low
factor pages also support all prefix scans in a high sweep. -/
namespace BSV2.RAM.Recovery
open Packets Finset
open Prefix (Input Table capacity)
variable {n b S B i j k l : ℕ} {m : Mem} {F G : ℕ → ZMod b}
  {mode upper : Bool}

def plan (n S : ℕ) (upper : Bool) (k l : ℕ) : Sweep :=
  ⟨if upper then n-width n S else 0,if upper then n else n.sqrt,
    if upper then high n else low n,block n k,block n l,block n 11,block n 0,block n 12,block n 13⟩

theorem low_interval (n S k l : ℕ) : (plan n S false k l).interval = initial n.sqrt := by
  ext v
  rw [Sweep.interval,mem_Ioc,mem_initial]
  rfl

theorem high_interval (n S k l : ℕ) : (plan n S true k l).interval = window n S := rfl

theorem Space.plan_ok (z : Space n b S B) (hk : k<11) (hl : l<11) (upper mode : Bool) :
    (plan n S upper k l).Valid mode n b (width n S) B := by
  have hm := Nat.sqrt_le_self n
  have hp := block_mono n (by decide : 0≤11)
  have hd := before_blocks n
  have hx := block_room n hk
  have hh := block_room n (by decide : 12<13)
  have ht := gap_basic n
  refine ⟨z.toScale,?_,?_,?_,width_ge z.labels.posS z.upper,?_,?_,gap_table n hl,
    z.reduce_room (by decide : 0<11),gap_table n (by decide : 11<12),?_,z.scratch_room⟩
  · cases upper <;> simp [plan]
  · cases upper <;> simp [plan,Nat.sqrt_le_self]
  · cases upper with
    | false => rw [low_interval]; exact subset_union_right
    | true => exact subset_union_left
  · cases upper
    · exact hd.trans hp
    · exact (end_high n).le.trans hp
  · intro _
    cases upper <;> simp only [plan,Bool.false_eq_true,↓reduceIte] <;> omega
  · cases upper <;> simp only [plan,Bool.false_eq_true,↓reduceIte] <;> omega

theorem plan_pages (hp : Preparation.Ready m (scratch n) n S) (upper : Bool) (k l : ℕ) :
    let P := plan n S upper k l
    Factors.Complete m P.d n P.lo P.hi := by
  cases upper
  · exact hp.low
  · exact hp.high

def callList (upper : Bool) (k l : ℕ) :=
  [2,3,4,5,if upper then 12 else 13,if upper then 2 else 3,if upper then 11 else 10,
    k+14,l+14,25,14,26,27,10]

def sweep (mode upper : Bool) (b k l : ℕ) := route (callList upper k l) (Sweep.collect mode b)
def sweepTime (n S : ℕ) := 28+Sweep.duration n (width n S)

theorem callList_eq (s : Mem) (n S i j : ℕ) (hk : k<11) (hl : l<11) (upper : Bool) :
    selectRegs (env s n S i j) (callList upper k l) =
      (plan n S upper k l).fullRegs (env s n S i j) n (low n) := by
  simp only [callList,selectRegs,List.map_cons,List.map_nil,
    env_block s n S i j (by omega : k<14),env_block s n S i j (by omega : l<14)]
  cases upper <;> rfl

theorem Space.sweep_ok [NeZero b] {X : ℕ → ℕ → ZMod b} {Y : ℕ → ZMod b}
    (z : Space n b S B) (hp : Preparation.Ready m (scratch n) n S)
    (h : (plan n S upper k l).Source mode n X Y m)
    (hk : k<11) (hl : l<11) (hi : i<64) (hj : j<64) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S i j) B (sweepTime n S) u (sweep mode upper b k l) ∧
      Area n 11 m u ∧ (plan n S upper k l).Columns u (Sweep.column X Y) ∧
      Result u n (block n 11) ((plan n S upper k l).returned X Y) := by
  let f := env s n S i j
  have hd := (before_blocks n).trans (block_mono n (by decide : 0≤11))
  obtain ⟨u,U,hu,hc,ha,ho⟩ := (z.plan_ok hk hl upper mode).collect_full h
    (d:=low n) hd hp.low f
  change Cmd.Runs m ((plan n S upper k l).fullRegs (env s n S i j) n (low n)) _ _ _ _ at U
  rw [← callList_eq s n S i j hk hl upper] at U
  have hx : ∀ p ∈ callList upper k l, p<28 := by
    cases upper <;> simp [callList] <;> omega
  have he := z.scratch_fit
  have hl' := block_mono n (by decide : 11≤14)
  refine ⟨u,(z.env_bound s hi hj).call _ hx U,?_,hc,ha,ho⟩
  exact Area.of_keeps hu le_rfl (by change block n 11+(block n 13+scratchSize n-block n 11) ≤ block n 14; omega)

end BSV2.RAM.Recovery
