import BSV2.PaperBounds
import BSV2.LunaMovesStaticROMStep

/-! A fixed, pre-stored main array and thirteen constant microprograms suffice at every size. The running time of this machine is defined solely by its own stopping relation. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open StaticROM

theorem micro_room (hK : 6 ≤ K) (n : ℕ) : 13 < wordSize n K := by
  have hw : (n+2)^6 ≤ (n+2)^K := Nat.pow_le_pow_right (by omega) hK
  exact (show 13 < 2^6 by decide).trans_le
    ((Nat.pow_le_pow_left (by omega : 2 ≤ n+2) _).trans (hw.trans (word_fits n (by omega)).le))

def StoredImage (K R : ℕ) (P : List Instr) (im : Image P) : Prop :=
  Fixed K R P ∧ im.micros.size = 13 ∧
  (∀ o, opIndex o < 13 ∧ (micro o).size ≤ 5) ∧
  ∀ n, 13 < wordSize n K ∧ im.main.size < wordSize n K ∧ R < wordSize n K ∧
    ∀ i ∈ im.main.toList, ∀ x ∈ i.fields, x < wordSize n K

theorem stored_image (hw : 6 ≤ K) (h : Fixed K R P) : StoredImage K R P (image P) := by
  refine ⟨h,rfl,?_,fun n => ?_⟩
  · intro o
    cases o <;> decide
  · obtain ⟨hr,hp,hi⟩ := h.1.1.2 n
    rw [(image P).main_ok,(image P).main_eq,List.size_toArray]
    exact ⟨micro_room hw n,hp,hr,hi⟩

variable {im : Image P}

theorem StoredImage.room (h : StoredImage K R P im) (n : ℕ) : 8 ≤ wordSize n K :=
  (by decide : 8 ≤ 13).trans (h.2.2.2 n).1.le

def runtimeSet (b : ℕ) (h : StoredImage K R P im) (n : ℕ) : Set ℕ :=
  {t | ∃ (F G : ℕ → ZMod b) (w v : Data (wordSize n K) R),
    Loaded [n] w ∧ Stored w n 0 F ∧ Stored w n 1 G ∧ StopsROM im (h.room n) w v t}

noncomputable def runtime (b : ℕ) (h : StoredImage K R P im) (n : ℕ) :=
  sSup (runtimeSet b h n)

theorem runtimeSet_eq (b : ℕ) (h : StoredImage K R P im) (n : ℕ) :
    runtimeSet b h n = tableTimes b K R P n [n] := by
  simp only [runtimeSet,tableTimes,stopsROM_iff]

theorem runtime_eq (b : ℕ) (h : StoredImage K R P im) :
    runtime b h = worstTime b K R P := by
  refine funext fun n => ?_
  rw [runtime,runtimeSet_eq,worstTime_eq_tableTime,tableTime]

end BSV2.Paper
