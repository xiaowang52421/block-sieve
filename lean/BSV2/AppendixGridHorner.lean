import BSV2.AppendixGridQuery

/-! Three executable scans. Each takes at most 4+87*G steps and
uses no intermediate value larger than the table cutoff or the grid.
Registers [address, metadata, enabled axes, number of axes]. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
open Expr
variable {x : Address I} {l : Fin G}

namespace Query

def baseCode : Query → Expr
  | root => Probe.arity
  | width => lit 1
  | rank => op .shl (lit 1) (Probe.cell 1)

def elementCode : Query → Expr
  | root => Probe.cell 0
  | width => Probe.cell 1
  | rank => Probe.cell 2

def axis := op .sub (reg 5) (op .add (reg 1) (lit 1))
def step (q : Query) := Expr.save axis (op .add q.elementCode (op .mul q.baseCode (reg 1)))
def scan (q : Query) := fold (reg 3) (lit 0) q.step

theorem base_ok (q : Query) (p : Probe D m s B h g c x l) :
    Runs m s B 38 (q.radix D x l) q.baseCode := by
  have hh := p.axes.directory.frame.trans p.cutoff
  have hi := l.isLt
  cases q with
  | root => exact p.arity_ok.mono (by decide)
  | width => exact (lit_ok m s (show 1 ≤ B by omega)).mono (by decide)
  | rank =>
    have he : label D.letters D.pairs l (x l) 1 ≤ 1 :=
      (D.pairs l).dim_le _
    have hb : 2^(label D.letters D.pairs l (x l) 1) ≤ B :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (by norm_num;omega)
    exact exp_ok (p.cell_ok 1) hb

theorem element_ok (q : Query) (p : Probe D m s B h g c x l) :
    Runs m s B 36 (q.element D x l) q.elementCode := by
  cases q with
  | root => exact p.cell_ok 0
  | width => exact p.cell_ok 1
  | rank => exact p.cell_ok 2

theorem axis_ok (s m : Mem) (l : Fin G) (v : ℕ) (hs : s 3=G) (hg : G ≤ B) :
    Runs m (push (push s l.val) v) B 6 l.rev.val axis := by
  let u := push (push s l.val) v
  have hi := l.isLt
  have h₁ := Expr.slot_ok m 5 (s:=u) (x:=G) hs hg
  have h₂ := Expr.slot_ok m 1 (s:=u) (x:=l.val) rfl (hi.le.trans hg)
  rw [Fin.val_rev]
  exact sub_ok h₁ (add_ok h₂ (lit_ok _ _ (show 1 ≤ B by omega)) (by omega))

theorem scan_ok (q : Query) (ha : Axes D m h g c) (hc : c ≤ B) (hn : total I ≤ B)
    (hs : s 0=D.siteKey x) (hm : s 1=h) (hu : s 2=g) (hg : s 3=G) :
    Runs m s B (4+G*87) (q.value D x) q.scan := by
  have hG := (Nat.le_add_left _ _).trans (ha.gates.trans hc)
  have each (r : ℕ) (hr : r<G) :
      Runs m (push (push s r) (q.current D x r)) B 84 (q.current D x (r+1)) q.step := by
    let i : Fin G := ⟨r,hr⟩
    let v := q.current D x r
    let u := push (push (push s r) v) i.rev.val
    have p : Probe D m u B h g c x i.rev := ⟨ha,hc,hn,rfl,hs,hm,hu⟩
    have h₀ := axis_ok s m i v hg hG
    have h₁ := Expr.slot_ok m 1 (s:=u) (x:=v) rfl ((q.current_lt D x r).le.trans hn)
    have h₂ := (q.current_lt D x (i.val+1)).le.trans hn
    rw [q.next] at h₂
    have hm' := mul_ok (q.base_ok p) h₁ ((Nat.le_add_left ..).trans h₂)
    have hs' := add_ok (q.element_ok p) hm' h₂
    rw [← q.next] at hs'
    exact Expr.save_ok h₀ hs'
  have hb := fold_ok (Expr.slot_ok m _ hg hG) (lit_ok m s (Nat.zero_le B))
    hG (q.current D x) (q.start D x) each
  rw [q.finish] at hb
  exact hb.mono (by omega)

end Query
end BSV2.Appendix.Gen.Emit.Grid
