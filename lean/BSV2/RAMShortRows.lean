import BSV2.RAMShortBase

/-! The row loop charges each recursive run. Previous rows are
preserved, while the suffix can contain arbitrary stale data. -/
namespace BSV2.RAM.Short
open Expr BSV2.Dyadic DFT
variable {D P B X a z T L : ℕ} {J : Job} {c : Cmd} {m w : Mem} {x y : ℕ → Ring X}

theorem slice_read (h : ArrayAt m a T (values x)) (he : z*L+L ≤ T) :
    ArrayAt m (a+z*L) L (values (sliced L x z)) := by
  intro i hi
  rw [Nat.add_assoc,h _ (by omega)]
  rfl

theorem append_row (h : ArrayAt m a (z*(2*L)) (values (rows L x y)))
    (hk : Keeps (a+z*(2*L)) T m w)
    (f : ArrayAt w (a+z*(2*L)) (2*L) (values (product L (sliced L x z) (sliced L y z)))) :
    ArrayAt w a ((z+1)*(2*L)) (values (rows L x y)) := by
  intro i hi
  by_cases hi' : i < z*(2*L)
  · exact h.left hk le_rfl i hi'
  · rw [Nat.succ_mul] at hi
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi')
    have hr : r < 2*L := by omega
    rw [← Nat.add_assoc,f r hr,values,values,rows_at _ _ _ hr]

def children (c : Cmd) : Cmd := .repeatN (reg 6) (.call childArgs c)
def childrenTime (J : Job) (D : ℕ) := 3+J.N*(30+duration D J.h J.L+3)

theorem children_ok (s : Mem) (h : Valid J (D+1) P B) (prev : Spec D c)
    {x y : ℕ → Ring J.X} (f : ArrayAt m J.l₁ J.T (values x))
    (g : ArrayAt m J.l₂ J.T (values y)) :
    ∃ w, Cmd.Runs m (J.outerRegs s) B (childrenTime J D) w (children c) ∧
      Keeps J.r (P-J.r) m w ∧ ArrayAt w J.r (2*J.T) (values (rows J.L x y)) := by
  let I (z : ℕ) (v : Mem) := Keeps J.r (P-J.r) m v ∧
    ArrayAt v J.r (z*(2*J.L)) (values (rows J.L x y))
  have init : I 0 m := ⟨Keeps.refl _ _ _,fun i hi => False.elim (by omega)⟩
  have hb := J.buffer
  have hp := J.pitches
  have hs := h.suffix
  have step (z : ℕ) (hz : z < J.N) (v : Mem) (hv : I z v) :
      ∃ w, Cmd.Runs v (push (J.outerRegs s) z) B (30+duration D J.h J.L) w (.call childArgs c) ∧
        I (z+1) w := by
    obtain ⟨hc,hd⟩ := Job.row_le hz h.length
    have F := slice_read (f.left hv.1 (by omega)) hc
    have G := slice_read (g.left hv.1 (by omega)) hc
    obtain ⟨w,hw,hk,hf⟩ := prev (push (J.outerRegs s) z) v (h.child hz)
      (sliced J.L x z) (sliced J.L y z) F G
    refine ⟨w,Cmd.call_ok (childArgs_ok s v h hz) hw,hv.1.trans ?_,append_row hv.2 hk hf⟩
    change Keeps (J.r+z*(2*J.L)) (P-(J.r+z*(2*J.L))) v w at hk
    exact hk.subset (by omega) (by omega)
  have R := slot_ok m 6 (s:=J.outerRegs s) (x:=J.N) rfl h.outer.2.1
  obtain ⟨w,hw,hk,hf⟩ := Cmd.repeat_const R I init step
  rw [show J.N*(2*J.L) = 2*J.T by rw [J.doubled h.length]; ring] at hf
  exact ⟨w,hw.mono (le_of_eq (by unfold childrenTime; ring)),hk,hf⟩

end BSV2.RAM.Short
