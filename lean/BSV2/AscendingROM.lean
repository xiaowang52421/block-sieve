import BSV2.AscendingWrap
import BSV2.PaperStored

/-! Timed I/O on a single stored image. The predicate ranges over ordinary consecutive arrays in increasing quotient order. Neither the legal starting states nor the stopping-time set require a correct result. -/
namespace BSV2.RAM.Ascending
open Machine Machine.UnitStep FiniteWords
open Cost Asymptotics Filter
variable {b K n R c t k : ℕ} {P : List Instr} {q : Cmd} {T a : ℕ → ℕ}

open StaticROM
variable {im : Image P}

def durations (b : ℕ) (h : Paper.StoredImage K R P im) (n : ℕ) : Set ℕ :=
  {u | ∃ (F G : ℕ → ZMod b) (w v : Data (wordSize n K) R),
    Loaded [n] w ∧ HoldsSorted n 0 F (liftMem w.mem) ∧ HoldsSorted n 1 G (liftMem w.mem) ∧
    StopsROM im (h.room n) w v u}

noncomputable def runtime (b : ℕ) (h : Paper.StoredImage K R P im) (n : ℕ) :=
  sSup (durations b h n)

def SolvesROM (b : ℕ) (h : Paper.StoredImage K R P im) : Prop :=
  ∀ n, IsGreatest (durations b h n) (runtime b h n) ∧ ∀ F G : ℕ → ZMod b,
    (∃ w : Data (wordSize n K) R, Loaded [n] w ∧
      HoldsSorted n 0 F (liftMem w.mem) ∧ HoldsSorted n 1 G (liftMem w.mem)) ∧
    ∀ w : Data (wordSize n K) R, Loaded [n] w →
      HoldsSorted n 0 F (liftMem w.mem) → HoldsSorted n 1 G (liftMem w.mem) →
      ∃ u ≤ runtime b h n, ∃ v, StopsROM im (h.room n) w v u ∧
        HoldsSorted n 2 (tableConvolution n F G) (liftMem v.mem) ∧
        ∀ u' v', StopsROM im (h.room n) w v' u' → u'=u ∧ v'=v

theorem durations_eq (b : ℕ) (h : Paper.StoredImage K R P im) (n : ℕ) :
    durations b h n = elapsed b K R P n := by
  simp only [durations,elapsed,stopsROM_iff]

theorem runtime_eq (b : ℕ) (h : Paper.StoredImage K R P im) :
    runtime b h = maximum b K R P := by
  funext n
  rw [runtime,maximum,durations_eq]

theorem rom_iff (b : ℕ) (h : Paper.StoredImage K R P im) :
    SolvesROM b h ↔ ComputesAll b K R P := by
  rw [ComputesAll, and_iff_right h.1]
  simp only [SolvesROM,AnswersAt,runtime_eq,durations_eq,stopsROM_iff]

theorem stored [NeZero b] {e : Expr} (hb : 2 ≤ b)
    (ha : Denominator a e) (hc : ∀ i : Part b, Main.Staged a i) :
    ∃ (N K R k : ℕ) (p : Cmd),
      let P := compile (wrap (guarded N b (Recovery.assemble e b p)))
      ∃ h : Paper.StoredImage K R P (image P), SolvesROM b h ∧
        (∀ n, (quotients n).card ≤ runtime b h n) ∧ Budgeted a k (runtime b h) := by
  obtain ⟨N,K,R,k,p,hk,hs,ht⟩ := assemble hb ha hc
  let h := Paper.stored_image hk hs.1
  refine ⟨N,K,R,k,p,h,(rom_iff b h).mpr hs,?_⟩
  rwa [runtime_eq]

end BSV2.RAM.Ascending
