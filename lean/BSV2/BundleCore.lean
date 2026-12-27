import BSV2.BundleCommit

/-! Three passes over the roots, one short convolution, and extraction
of the single outer coefficient. All calls and saved words are timed. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle
open Prefix (capacity Account total account_fixed)
variable {n b v D B a r w x y : ℕ} {m : Mem} {F G : ℕ → ZMod b}

def core (mode : Bool) : Cmd :=
  .seq (inputs mode) (.seq (.call toJob (Short.program 30)) commit)

def coreTime (n v : ℕ) := 114+inputTime n v+loadTime n v+Short.duration 30 (h n) (rows n v)+
  batchTime n v+singleTime n

structure Data (mode : Bool) (n v D x y a r : ℕ) (F G : ℕ → ZMod b) (m : Mem) : Prop where
  book : Factors.Book m D v v
  first : Supplied mode n a x F m
  second : Prefix.Table m n y G
  small : SmallInput n G
  before : y+capacity n ≤ a
  table : Account b n a m
  trim : Prefix.reducer n b r m

theorem Zone.core_ok [NeZero b] {mode : Bool} (z : Zone n b v D a r w B)
    (d : Data mode n v D x y a r F G m) (s : Mem) :
    ∃ u, Cmd.Runs m (panel s n v D x y a r w) B (coreTime n v) u (core mode) ∧
      Done n v a w F G m u := by
  obtain ⟨u,U,hu,hF,hG⟩ := z.inputs_ok d.book d.first d.second d.small d.before s
  obtain ⟨q,Q,hq,hR⟩ := z.multiply hF hG s x y
  have H := hu.trans hq
  have ha := z.cells
  have hd := z.page
  have hr := z.trim
  have hp := book_left d.book z.fit.reg.pos z.fit.reg.le H (by omega)
  have he := account_fixed d.table H ha
  have hf := ArrayAt.left d.trim H (by omega)
  obtain ⟨u',W,hw⟩ := z.commit_ok hp he.1 hf hR s x y
  have HH := (Twin.refl m a (capacity n) w (scratchSize n)).right H
  refine ⟨u',(Cmd.seq_ok U (Cmd.seq_ok Q W)).mono (by unfold coreTime; omega),
    HH.trans hw.writes,hw.pending,hw.outer,fun t ht => ?_⟩
  rw [hw.sum _ ht,he.2]

end BSV2.RAM.Packets
