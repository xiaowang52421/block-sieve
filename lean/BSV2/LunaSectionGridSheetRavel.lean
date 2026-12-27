import BSV2.LunaSectionGridSheetLayouts

/-! Regroup bands and extension coordinates without changing any cell. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset
open RowMem
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {a : ℕ} {m : Mem}

theorem digit_prod {M N : ℕ} (x : Fin M) (y : Fin N) :
    digit x y=finProdFinEquiv (x,y) :=
  Fin.ext (by change x.val*N+y.val=y.val+N*x.val; ac_rfl)

abbrev Expanded (z : WideJob p d b) (v : Request) := Series z (v.expand (aux z v))

def ravel (Y : Expanded z v) : Blocks z v (columns z v) :=
  fun c g => Y c.divNat (digit c.modNat g)

def layOut (D : Blocks z v (columns z v)) : Expanded z v :=
  fun j i => D (digit j i.divNat) i.modNat

theorem lay_ravel (Y : Expanded z v) : layOut (ravel Y) = Y := by
  funext (j : Fin (samples z v)) (i : Fin (aux z v * v.groups))
  simp only [layOut,ravel,(digit_split ..).1,(digit_split ..).2,digit_join]

theorem ravel_lay (D : Blocks z v (columns z v)) : ravel (layOut D) = D := by
  funext j g
  simp only [layOut,ravel,(digit_split ..).1,(digit_split ..).2,digit_join]

theorem expanded_cells (z : WideJob p d b) (v : Request) :
    cells z v (columns z v) = samples z v * volume z (v.expand (aux z v)) := by
  unfold cells columns volume Request.expand
  dsimp only
  simp only [Nat.mul_assoc]

theorem expanded_offset (j : Fin (samples z v)) (c : Fin (aux z v)) (g : Fin v.groups) :
    startAt z v a (digit j c).val + g.val*(points z*rankAt z) =
    startAt z (v.expand (aux z v)) a j.val + (digit c g).val*(points z*rankAt z) := by
  change a + (j.val * aux z v + c.val) * (v.groups * _) + _ =
    a + j.val * (aux z v * v.groups * _) + (c.val * v.groups + g.val) * _
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem stack_flat (Y : Expanded z v) :
    Stack z (v.expand (aux z v)) a Y m ↔ Tray z v a (ravel Y) m := by
  constructor
  · intro h u g
    obtain ⟨j,c,rfl⟩ : ∃ j c, digit j c=u := ⟨_,_,digit_join u⟩
    simp only [ravel,(digit_split ..).1,(digit_split ..).2,expanded_offset (z:=z) (v:=v)]
    exact h j (digit c g)
  intro h (j : Fin (samples z v)) u
  obtain ⟨c,g,rfl⟩ : ∃ c : Fin (aux z v), ∃ g : Fin v.groups, digit c g=u :=
    ⟨_,_,digit_join u⟩
  have h' := h (digit j c) g
  simp only [ravel,(digit_split ..).1,(digit_split ..).2,expanded_offset (z:=z) (v:=v)] at h'
  exact h'

end
end BSV2.RAM.GridRun.Job.WideJob