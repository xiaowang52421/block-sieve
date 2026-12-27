import BSV2.RAMReplay

/-! Sequential data generation and indirect gathering. The previously
written part of the destination can be used to construct a later entry. -/
namespace BSV2.RAM
open Expr
variable {lo N t B i j a d : ℕ} {s m : Mem} {e : Expr}

def Filled (lo N : ℕ) (P : ℕ → ℕ → Prop) (w : Mem) : Prop := ∀ i < N, P i (w (lo+i))

def stream (i j : ℕ) (e : Expr) : Cmd :=
  .repeatN (reg j) (.store (op .add (reg (i+1)) (reg 0)) e)

theorem stream_ok (h : lo+N ≤ B) (hl : s i = lo) (hn : s j = N) (P : ℕ → ℕ → Prop)
    (step : ∀ r < N, ∀ v, Keeps lo r m v → Filled lo r P v →
      ∃ x, Runs v (push s r) B t x e ∧ P r x) :
    ∃ w, Cmd.Runs m s B (3+N*(t+7)) w (stream i j e) ∧ Keeps lo N m w ∧ Filled lo N P w := by
  let I (r : ℕ) (v : Mem) := Keeps lo r m v ∧ Filled lo r P v
  have base : I 0 m := ⟨Keeps.refl _ _ _,fun _ h' => False.elim (Nat.not_lt_zero _ h')⟩
  have hs (r : ℕ) (hr : r < N) (v : Mem) (hv : I r v) :
      ∃ w, Cmd.Runs v (push s r) B (t+4) w (.store (op .add (reg (i+1)) (reg 0)) e)
        ∧ I (r+1) w := by
    have x := slot_ok v (i+1) (s:=push s r) hl (show lo ≤ B by omega)
    have y := slot_ok v 0 (s:=push s r) (x:=r) rfl (show r ≤ B by omega)
    obtain ⟨u,hu,hp⟩ := step r hr v hv.1 hv.2
    refine ⟨_,(Cmd.store_ok (add_ok x y (by omega)) hu).mono (by omega),hv.1.write_next u,?_⟩
    intro k hk
    rw [write]
    split
    next he => exact (show r = k by omega) ▸ hp
    next he => exact hv.2 k (by omega)
  obtain ⟨w,hw,hp⟩ := Cmd.repeat_const (slot_ok m j hn (show N ≤ B by omega)) I base hs
  exact ⟨w,hw.mono (le_of_eq (by ring)),hp⟩

def gather : Cmd := stream 0 1 (load (op .add (reg 3) (load (op .add (reg 4) (reg 0)))))
def gatherRegs (s : Mem) (lo N d a : ℕ) := push (push (push (push s a) d) N) lo

theorem gather_ok (s : Mem) (h : lo+N ≤ B) (ha : a+N ≤ lo) (hd : d ≤ lo)
    (hsrc : ∀ r < N, d+m (a+r) < lo) (hdata : ∀ r < N, m (d+m (a+r)) ≤ B) :
    ∃ w, Cmd.Runs m (gatherRegs s lo N d a) B (3+N*14) w gather ∧
      Keeps lo N m w ∧ ∀ r < N, w (lo+r) = m (d+m (a+r)) := by
  let v := gatherRegs s lo N d a
  refine stream_ok (m:=m) (s:=v) (i:=0) (j:=1) (t:=7) h rfl rfl
    (fun r x => x = m (d+m (a+r))) ?_
  intro r hr w hw _
  have hx := hsrc r hr
  have l := slot_ok w 4 (s:=push v r) (x:=a) rfl (show a ≤ B by omega)
  have k := slot_ok w 0 (s:=push v r) (x:=r) rfl (show r ≤ B by omega)
  have b := slot_ok w 3 (s:=push v r) (x:=d) rfl (show d ≤ B by omega)
  have f := read_ok (add_ok l k (by omega)) (hw _ (Or.inl (by omega))) (by omega)
  exact ⟨_,read_ok (add_ok b f (by omega)) (hw _ (Or.inl hx)) (hdata r hr),rfl⟩

end BSV2.RAM
