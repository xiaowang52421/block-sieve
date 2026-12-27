import BSV2.AppendixGridSweepInstall

/-! Compile one complete two-phase scan from the matching tables.
All future data packs use this same collection of tables. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]
variable {T : ∀ i, Sync.Match (I i)} {a' : ℕ}
variable {d l : ℕ} {J : Finset (Fin G)}

def maskE := op .add stop (op .mul (lit 2) (reg 5))
def indexE' := op .add ledgerE (op .add (op .mul (lit 9) volume) (lit 6))

def setupSweep := Cmd.seq compile
  (.call [next,stop,maskE,indexE',volume,reg 5] Sweep.install)

def setupSweepTime (N G F : ℕ) := buildTime N G F+(152+Sweep.installTime N G)
def setupSweepSize (N G F : ℕ) := buildSize N G F+Sweep.reserve N

def firstAt (h N G F : ℕ) := Sweep.start (h+buildSize N G F) N
def hitAt (h G F : ℕ) := Score.maskAt (past h G F) G

theorem split_at (h N G F : ℕ) :
    ledgerAt h N G F+reserved N = h+buildSize N G F := by
  unfold ledgerAt Score.cutAt Score.maskAt past buildSize Score.designSize
  omega

structure Installed (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i))
    (J : Finset (Fin G)) (l : ℕ) (m : Mem) (h F : ℕ) : Prop where
  ready : Ready C T M J l m h F
  stored : Sweep.Stored C (Clock.pairs M) (eligible_hits (Score.signs (Clock.pairs T)) J l) m
    (firstAt h (total I) G F) (ledgerAt h (total I) G F) (hitAt h G F)
    (h+buildSize (total I) G F)

theorem boundaries (h N G F : ℕ) :
    firstAt h N G F+storage N ≤ h+setupSweepSize N G F ∧
    ledgerAt h N G F+storage N ≤ h+setupSweepSize N G F ∧
    h+buildSize N G F+Moves.mapSize N ≤ h+setupSweepSize N G F := by
  have hx := Sweep.entry_le (h+buildSize N G F) N
  have hy := ledger_le h N G F
  unfold firstAt setupSweepSize
  omega

theorem Installed.transfer (hi : Installed C T M J l m h F)
    (hk : ∀ i < h+setupSweepSize (total I) G F, w i=m i) :
    Installed C T M J l w h F := by
  obtain ⟨h₁,h₂,h₃⟩ := boundaries h (total I) G F
  exact ⟨hi.ready.transfer (fun i hj => hk i (by omega)),
    hi.stored.transfer h₁ h₂ h₃ hk⟩

theorem setupSweep_ok (s : Mem) (hx : Rows C T m r a F c) (hy : Rows C M m r a' F c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ h)
    (hh : h+setupSweepSize (total I) G F ≤ B) (hb : Score.ceiling l G ≤ B)
    (hN : 0<total I) :
    ∃ w, Cmd.Runs m (compileRegs s r a a' F h G d j l) B
        (setupSweepTime (total I) G F) w setupSweep ∧
      Keeps h (setupSweepSize (total I) G F) m w ∧
      Installed C T M (chunk G d j) l w h F := by
  let u := compileRegs s r a a' F h G d j l
  let f := frame s [d,j,l]
  have hG : 0 < G := Nat.zero_lt_of_lt (hj.trans_le (Nat.div_le_self G d))
  have h₁ : h+buildSize (total I) G F+Sweep.reserve (total I) ≤ B := by
    unfold setupSweepSize at hh;omega
  have h₂ : h+buildSize (total I) G F ≤ B := (Nat.le_add_right ..).trans h₁
  have he := split_at h (total I) G F
  have h₃ : past h G F+2*G+total I+reserved (total I) = h+buildSize (total I) G F := he
  have hp : past h G F ≤ B := by omega
  have hc' : Score.cutAt (past h G F) G (total I) ≤ h+buildSize (total I) G F := by
    unfold Score.cutAt Score.maskAt
    omega
  obtain ⟨y,hr,hk,hw⟩ := compile_ok s hx hy hd hj hc h₂ hb hN
  have ha := (hw.both.replay.extend
    (show past h G F ≤ Score.cutAt (past h G F) G (total I) by
      unfold Score.cutAt Score.maskAt;omega)).forAxes (eligible_all (chunk G d j))
    (by unfold Score.cutAt Score.maskAt;omega) hw.design.marks.on
  obtain ⟨w,hr',hk',hw'⟩ := Sweep.install_ok u ha hw.design.mask hw.ledger hc'
    (ledger_le ..) h₁
  have hg := Expr.slot_ok y 5 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have h₄ := next_ok f y r a a' hG hp
  have h₅ : Runs y u B 21 (past h G F) stop := add_ok h₄ (sized_ok f y r a a' hG hp) hp
  have h₆ := add_ok h₅ (mul_ok (lit_ok y u (show 2 ≤ B by omega)) hg (by omega)) (by omega)
  have h₇ := volume_ok f r a a' hG hp hw.both hN (by omega)
  have h₈ := ledgerE_ok f r a a' hG h₂ hw.both hN
  have hB := (Score.ceiling_le l G).1.trans hb
  have h₉ : Runs y u B 23 (reserved (total I)) (op .add (op .mul (lit 9) volume) (lit 6)) := by
    unfold reserved at *
    exact add_ok (mul_ok (lit_ok _ _ (show 9 ≤ B by omega)) h₇ (by omega))
      (lit_ok _ _ (show 6 ≤ B by omega)) (by omega)
  have h₁₀ := add_ok h₈ h₉ (by omega)
  rw [he] at h₁₀
  have hrun := Cmd.call_ok (.cons h₄ (.cons h₅ (.cons h₆ (.cons h₁₀
    (.cons h₇ (.cons hg .nil)))))) hr'
  refine ⟨w,Cmd.seq_ok hr hrun,fun i hi => ?_,
    ⟨hw.transfer (fun i hi => hk' i (Or.inl hi)),hw'⟩⟩
  unfold setupSweepSize at hi
  rw [hk' _ (by omega),hk _ (by omega)]

end BSV2.Appendix.Gen.Emit.Grid.Clock
