import BSV2.BundlePanel

/-! The two loaded operands are multiplied by the actual depth-30
word program. The output interval contains exact natural coefficients. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n b v D B a r w x y : ℕ} {m : Mem} {F G : ℕ → ZMod b}

theorem Zone.multiply [NeZero b] (z : Zone n b v D a r w B)
    (hF : ArrayAt m w (rows n v) (row n v (front n v) F))
    (hG : ArrayAt m (second n v w) (rows n v) (row n v (front n v) G))
    (s : Mem) (x y : ℕ) :
    ∃ u, Cmd.Runs m (panel s n v D x y a r w) B (16+Short.duration 30 (h n) (rows n v)) u
      (.call toJob (Short.program 30)) ∧ Keeps w (scratchSize n) m u ∧
      haveRows n v (result n v w) F G u := by
  have hC := front_cut n z.fit.reg.pos
  have hl : Radix.Light (base n) (safe n) v.divisors (weights F) (weights G) :=
    z.fit.large.light z.fit.reg.count F G
  have ht := (z.fit.large.packed_square (span_le (front_fit z.fit.large v))).trans
    (Nat.le_succ _)
  obtain ⟨u,U,hu,hR⟩ := Short.exact_rows (panel s n v D x y a r w) z.job_ok
    (span_pos n hC.left) hl (e:=slot n v) (fun _ he => hC.range z.fit.reg.toOrdinary he) ht hF hG
  refine ⟨u,Cmd.call_ok (z.job_args m s x y) U,?_,hR⟩
  change Keeps (result n v w) (stackBase n w-result n v w) m u at hu
  have hh := z.addresses
  have hw : stackBase n w ≤ w+scratchSize n := by unfold stackBase scratchSize; omega
  exact hu.subset (by omega) (by omega)

def inputs (mode : Bool) : Cmd :=
  .seq (.call (toSheet 16 20 (lit 0)) (loadOperand mode))
    (.call (toSheet 17 21 (lit 0)) loadRows)

theorem Zone.inputs_ok [NeZero b] {mode : Bool} (z : Zone n b v D a r w B)
    (hp : Factors.Book m D v v) (hf : Supplied mode n a x F m)
    (ht : Prefix.Table m n y G) (hg : SmallInput n G)
    (hy : y+Prefix.capacity n ≤ a) (s : Mem) :
    ∃ u, Cmd.Runs m (panel s n v D x y a r w) B (64+inputTime n v+loadTime n v) u
      (inputs mode) ∧ Keeps w (scratchSize n) m u ∧
      ArrayAt u w (rows n v) (row n v (front n v) F) ∧
      ArrayAt u (second n v w) (rows n v) (row n v (front n v) G) := by
  let f := panel s n v D x y a r w
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := z.addresses
  have hw : stackBase n w+room n = w+scratchSize n := Nat.add_assoc ..
  have ha := z.cells
  have hd := z.page
  have hx := supplied_le (B:=B) hf z.fit.large (by omega) (by have := z.fit.n_le; omega)
  obtain ⟨u,U,hu,hF⟩ := load_operand z.fit hp hf hd (o:=w) (by omega) (by omega) f
  have X := z.sheet_call (i:=16) (j:=20) (s:=s) (x:=x) (y:=y) hp rfl rfl hx
    (by omega : w≤B) (lit_ok m f (Nat.zero_le _)) U
  have ku : Keeps w (scratchSize n) m u := hu.hull le_rfl (by omega) (by omega) hw.le
  have hp' := book_left hp z.fit.reg.pos z.fit.reg.le ku (by omega)
  obtain ⟨u',U',hu',hG⟩ := load_rows z.fit hp' (ht.left ku (by omega)) hg
    (o:=second n v w) (by omega) (by omega) (by omega) f
  have Y := z.sheet_call (i:=17) (j:=21) (s:=s) (x:=x) (y:=y) hp' rfl rfl
    (by omega : y≤B) (by omega : second n v w≤B) (lit_ok u f (Nat.zero_le _)) U'
  exact ⟨u',(Cmd.seq_ok X Y).mono (by omega),
    ku.trans (hu'.hull (by omega) (by omega) (by omega) hw.le),
    hF.left (hu'.prefix (by omega)) h₁,hG⟩

end BSV2.RAM.Packets
