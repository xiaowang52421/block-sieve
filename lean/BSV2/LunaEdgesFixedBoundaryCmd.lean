import BSV2.LunaEdgesFixedBoundary
import BSV2.RAMInvariant
import BSV2.RAMArgs

/-! Choose a physical division program only in the nontrivial case.
The zero and identity boundary outputs are interpreted as wires. -/
namespace BSV2.Poly.Fixed
open RAM RAM.Expr
variable {u d B t : ℕ} {m m' s : Mem} {q : Cmd}

def boundaryCmd (q : Cmd) : Cmd :=
  .branch (op .lt (reg 1) (reg 0)) (.branch (reg 1) q .skip) .skip

theorem boundaryCmd_ok (hu : s 0=u) (hd : s 1=d) (huB : u≤B) (hdB : d≤B)
    (hB : 1≤B) (hq : d<u → d≠0 → Cmd.Runs m s B t m' q) :
    Cmd.Runs m s B (7+t) (if d<u ∧ d≠0 then m' else m) (boundaryCmd q) := by
  have hu' := slot_ok m 0 hu huB
  have hd' := slot_ok m 1 hd hdB
  have ht := lt_ok hd' hu' hB
  have hs : Cmd.Runs m s B 1 m .skip := ⟨rfl,le_rfl,Nat.zero_le _,rfl⟩
  unfold boundaryCmd
  by_cases h : d<u
  · simp only [h,ite_true] at ht
    by_cases hz : d=0
    · simp only [hz,ne_eq,not_true_eq_false,and_false,ite_false]
      have hd0 : Expr.Runs m s B 1 0 (reg 1) := by simpa only [hz] using hd'
      exact (Cmd.yes_ok ht (by decide) (Cmd.no_ok hd0 q hs) .skip).mono (by omega)
    · simp only [h,hz,ne_eq,not_false_eq_true,and_true,ite_true]
      exact (Cmd.yes_ok ht (by decide) (Cmd.yes_ok hd' hz (hq h hz) .skip) .skip).mono (by omega)
  · simp only [h,ite_false] at ht
    simp only [h,false_and,ite_false]
    exact (Cmd.no_ok ht _ hs).mono (by omega)

end BSV2.Poly.Fixed
