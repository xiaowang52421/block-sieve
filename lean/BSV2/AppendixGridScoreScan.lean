import BSV2.AppendixGridScore

/-! A single pass over the enabled score axes. This is run only once
per grid point at setup. Membership of disabled singleton axes is
never queried in the pairing table. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
open Expr
variable {o : ℕ} {x y : Address I}
variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score

def cell := branch (Probe.cell 1) (branch (Probe.cell 2) (lit 2) (lit 0)) (lit 1)
def step := Expr.save Query.axis (op .add cell (reg 1))
def scan := fold (reg 3) (lit 0) step

theorem cell_ok {i : Fin G} (p : Probe D m s B h g c x i) :
    Runs m s B 75 (item D.pairs x i) cell := by
  have hh := p.axes.directory.frame.trans p.cutoff
  have hi := i.isLt
  have h₁ := p.cell_ok 1
  have h₂ := p.cell_ok 2
  change Runs m s B 75
    (shifted (label D.letters D.pairs i (x i) 1) (label D.letters D.pairs i (x i) 2)) cell
  rw [shifted]
  split
  · next he =>
    rw [he] at h₁
    exact (no_ok h₁ _ (lit_ok _ _ (show 1 ≤ B by omega))).mono (by decide)
  · next he =>
    split
    · next hz =>
      rw [hz] at h₂
      exact yes_ok h₁ he (no_ok h₂ _ (lit_ok _ _ (Nat.zero_le B))) _
    · next hn =>
      exact yes_ok h₁ he (yes_ok h₂ hn (lit_ok _ _ (show 2 ≤ B by omega)) _) _

def count (T : Pairs I) (x : Address I) (r : ℕ) :=
  Radix.suffix (fun _ => 1) (item T x) (G-r)

omit [∀ i, Fintype (I i)] in
theorem count_bound (T : Pairs I) (x : Address I) (r : ℕ) : count T x r ≤ 2*G := by
  apply le_trans (Radix.suffix_nonexpanding (fun _ => le_rfl) _ _)
  rw [Radix.sum_digits]
  exact bound T x

omit [∀ i, Fintype (I i)] in
theorem count_next (T : Pairs I) (x : Address I) (i : Fin G) :
    count T x (i.val+1) = item T x i.rev + count T x i.val := by
  have hi := i.isLt
  have h₁ : G-(i.val+1) = i.rev.val := by rw [Fin.val_rev]
  have h₂ : G-i.val = i.rev.val+1 := by rw [Fin.val_rev];omega
  rw [count,count,h₁,h₂,Radix.suffix_step,one_mul]

theorem scan_ok (ha : Axes D m h g c) (hc : c ≤ B) (hn : total I ≤ B)
    (hs : s 0=D.siteKey x) (hm : s 1=h) (hu : s 2=g) (hg : s 3=G) :
    Runs m s B (4+G*87) (totalScore D.pairs x) scan := by
  have hh := ha.directory.frame.trans hc
  have hG : G ≤ B := by omega
  have h₂ : 2*G ≤ B := by omega
  have each (r : ℕ) (hr : r<G) :
      Runs m (push (push s r) (count D.pairs x r)) B 84 (count D.pairs x (r+1)) step := by
    let i : Fin G := ⟨r,hr⟩
    let v := count D.pairs x r
    let u := push (push (push s r) v) i.rev.val
    have p : Probe D m u B h g c x i.rev := ⟨ha,hc,hn,rfl,hs,hm,hu⟩
    have h₀ := Query.axis_ok s m i v hg hG
    have h₁ := Expr.slot_ok m 1 (s:=u) (x:=v) rfl ((count_bound D.pairs x r).trans h₂)
    have ht := (count_bound D.pairs x (i.val+1)).trans h₂
    rw [count_next] at ht
    have hy := add_ok (cell_ok p) h₁ ht
    rw [← count_next] at hy
    exact Expr.save_ok h₀ hy
  have hz : count D.pairs x 0 = 0 := Radix.suffix_end ..
  have hb := fold_ok (Expr.slot_ok m _ hg hG) (lit_ok m s (Nat.zero_le B))
    hG (count D.pairs x) hz each
  have he : count D.pairs x G = totalScore D.pairs x := by
    rw [count,Nat.sub_self,Radix.suffix_zero,Radix.sum_digits]
    rfl
  rw [he] at hb
  exact hb.mono (by omega)

end Score
end BSV2.Appendix.Gen.Emit.Grid
