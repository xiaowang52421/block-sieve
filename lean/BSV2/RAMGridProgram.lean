import BSV2.RAMLog

/-! Standalone preprocessing from the five registers d, floor(sqrt n),
S, H, n. No agreement with a pre-existing table is needed. -/
namespace BSV2.RAM.Lookup
open Expr Grid
variable {n d B S : ℕ} {m : Mem}

def buildTables : Cmd := .seq (logarithms 3 4) (sums 2 1)
def finish : Cmd := .save (op .add (reg 4) (nextE 3)) (.save (roots 0 7) writeTags)
def thresholdE := op .mul (op .mul (lit 2) (reg 6)) (reg 0)
def rawN := rawE 2 1 3 (reg 8) (floorE 8)
def useTables : Cmd := .save thresholdE (.save rawN finish)
def prepare : Cmd :=
  .save (op .add (reg 0) (nextE 1))
    (.save (op .mul (lit 256) (reg 3))
      (.save (op .mul (lit 16) (reg 4)) (.seq buildTables useTables)))

variable (h : Space d n S B)
include h

theorem build_tables (m s : Mem) :
    ∃ w, Cmd.Runs m (scalars s d n S) B (14+(n.sqrt+1)*19+(size S+1)*27) w buildTables ∧
      Keeps d ((n.sqrt+1)+(size S+1)) m w ∧ Tables w d n S := by
  let u := scalars s d n S
  obtain ⟨h₀,_,_,_,h₄,_⟩ := space_basic h.budget
  obtain ⟨v,hv,hk,hl⟩ := logs_ok m (s:=u) (i:=3) (j:=4) h.tables.1 (by omega) rfl rfl
  have hp : 0 < size S := Nat.mul_pos (by decide) h.resolution
  obtain ⟨w,hw,hk',hs⟩ := sums_ok v (s:=u) (i:=2) (j:=1) h.tables.2.1 hp h₄ rfl rfl
  exact ⟨w,(Cmd.seq_ok hv hw).mono (by omega),hk.adjacent hk',hl.left hk' le_rfl,hs⟩

theorem finish_ok (s : Mem) (ht : Tables m d n S) :
    ∃ w, Cmd.Runs m (constants s d n S) B (16+104*n.sqrt) w finish ∧
      Keeps (tagsAt d n S) (n.sqrt+n.sqrt) m w ∧ Tags w d n S := by
  let u := constants s d n S
  have hu := h.tables.2.1
  have a := slot_ok m 4 (s:=u) (x:=sumsAt d n) rfl (show sumsAt d n ≤ B by omega)
  have b := slot_ok m 3 (s:=u) (x:=size S) rfl (show size S ≤ B by omega)
  have y := add_ok a (add_ok b (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)) hu
  have z := pair_ok m (s:=push u (tagsAt d n S)) (i:=0) (j:=7) rfl rfl h.tables.2.2
  obtain ⟨w,hw,hk⟩ := write_tags h s ht
  exact ⟨w,(Cmd.save_ok y (Cmd.save_ok z hw)).mono (by omega),hk⟩

theorem use_tables (s : Mem) (ht : Tables m d n S) :
    ∃ w, Cmd.Runs m (scalars s d n S) B (100+136*n.sqrt) w useTables ∧
      Keeps (tagsAt d n S) (n.sqrt+n.sqrt) m w ∧ Tags w d n S := by
  let u := scalars s d n S
  have hc := (space_four n S).trans h.budget
  have hu := unit_power n S
  have h0 := unit_min n S
  have hn := input_le n S
  have hr := height_le h.input
  have hl := log_n_le h.input
  have hm := Nat.sqrt_le_self n
  have he : 2*H n*scale S = 16*cutoff n S := by unfold cutoff scale; ring
  have hth := threshold_le n S
  have t := mul_ok (lit_ok m u (by omega : 2 ≤ B))
    (slot_ok m 6 (s:=u) (x:=H n) rfl (by omega)) (by omega)
  have y := mul_ok t (slot_ok m 0 (s:=u) (x:=scale S) rfl (space_basic h.budget).2.2.1)
    (by rw [he]; omega)
  rw [he] at y
  let v := push u (16*cutoff n S)
  have a := slot_ok m 8 (s:=v) (x:=n) rfl (show n ≤ B by omega)
  have l := floor_ok m (s:=v) (i:=8) (x:=n) rfl h.input (by omega : 2*(n+2) ≤ B)
  have f : RawRegs v S (sumsAt d n) 2 1 3 := ⟨rfl,rfl,rfl⟩
  have r := raw_ok h.budget h.resolution h.tables.2.1 f ht.sums a l h.input le_rfl
  obtain ⟨w,hw,hk⟩ := finish_ok h s ht
  exact ⟨w,(Cmd.save_ok y (Cmd.save_ok r hw)).mono (by omega),hk⟩

theorem prepare_ok (m s : Mem) (hu : S ≤ n.sqrt) :
    ∃ w, Cmd.Runs m (params s d n S) B (7200*(n.sqrt+1)) w prepare ∧
      Keeps d (footprint n S) m w ∧ Tables w d n S ∧ Tags w d n S := by
  let u := params s d n S
  obtain ⟨h₀,h₁,h₂,_⟩ := space_basic h.budget
  have hd := h.tables.1
  have a := slot_ok m 0 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have b := slot_ok m 1 (s:=u) (x:=n.sqrt) rfl (show n.sqrt ≤ B by omega)
  have z := add_ok a (add_ok b (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)) hd
  let v := push u (sumsAt d n)
  have N := mul_ok (lit_ok m v h₀) (slot_ok m 3 (s:=v) (x:=S) rfl (by omega)) h₁
  let q := push v (size S)
  have L := mul_ok (lit_ok m q (show 16 ≤ B by omega))
    (slot_ok m 4 (s:=q) (x:=S) rfl (by omega)) h₂
  obtain ⟨w,hw,hk,ht⟩ := build_tables h m s
  obtain ⟨w',hw',hk',hg⟩ := use_tables h s ht
  have eq : tagsAt d n S = d+((n.sqrt+1)+(size S+1)) := Nat.add_assoc ..
  have hf := tables_left ht hk' le_rfl
  rw [eq] at hk'
  refine ⟨w',(Cmd.save_ok z (Cmd.save_ok N (Cmd.save_ok L (Cmd.seq_ok hw hw')))).mono ?_,
    hk.adjacent hk',hf,hg⟩
  unfold size
  omega

end BSV2.RAM.Lookup
