import BSV2.LunaEdgesFlatCompile
import BSV2.LunaMovesFlatTranslate

/-! The concrete flat-memory relocation theorem. -/
namespace BSV2.RAM.Flat
open Trace

theorem relocate_sim {d t B P : ℕ} {m s r : Mem} {q : Cmd}
    (hB : t+B≤P) (h : Env d t s r)
    (hq : Good B (Cmd.eval (atBase t m) s q).ticks (Cmd.eval (atBase t m) s q).out
      (Cmd.eval (atBase t m) s q)) :
    Sim B t P m (Cmd.eval (atBase t m) s q) (Cmd.eval m r (relocate d q)) :=
  relocate_sim_with (fun hB h ha => translate_ok hB h ha) hB h hq

theorem relocate_ok {d t B P k : ℕ} {m s r v : Mem} {q : Cmd}
    (hB : t+B≤P) (h : Env d t s r) (hq : Cmd.Runs (atBase t m) s B k v q) :
    ∃ w, Cmd.Runs m r P (k*3) w (relocate d q) ∧
      atBase t w=v ∧ Keeps t (B+1) m w := by
  have hq' : Good B (Cmd.eval (atBase t m) s q).ticks (Cmd.eval (atBase t m) s q).out
      (Cmd.eval (atBase t m) s q) := ⟨rfl,le_rfl,hq.2.2⟩
  obtain ⟨w,hw,he,hk⟩ := relocate_sim hB h hq'
  exact ⟨w,hw.mono (Nat.mul_le_mul_right _ hq.2.1),he.trans hq.1,hk⟩

end BSV2.RAM.Flat
