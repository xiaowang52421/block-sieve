import BSV2.RAMLabelLemma
import BSV2.UnitStepMemory
import BSV2.LunaMovesFiniteLayout

/-! The midpoint label tables and queries as fixed programs on the unit-step machine.
The query writes its answer in the word immediately following the table. -/
namespace BSV2.RAM.Lookup.UnitLabels
open Grid Expr Machine Machine.UnitStep FiniteWords
variable {n d S x B K R : ℕ} {m s : Mem}

def address (l : ℕ) : Expr :=
  .op .add (.reg l) (.op .add (.lit 3)
    (.op .mul (.lit 2) (.op .add (.load (.op .add (.reg l) (.lit 2))) (.lit 1))))

def input : Cmd := .store (address 2) (midInputTagE 0 1 2)
def output : Cmd := .store (address 2) (midOutputTagE 0 1 2 3)

theorem address_ok (h : MidReady m d n) (hi : s l = d) (hb : d+labelSpace n ≤ B) :
    Expr.Runs m s B 12 (d+labelSpace n) (address l) := by
  have hb' : d+3+2*(midSize n+1) ≤ B := by
    unfold labelSpace at hb
    omega
  have rd := slot_ok m l hi (show d ≤ B by omega)
  have a := add_ok rd (lit_ok m s (show 2 ≤ B by omega)) (show d+2 ≤ B by omega)
  have b := read_ok a h.size (show midSize n ≤ B by omega)
  have c := add_ok b (lit_ok m s (show 1 ≤ B by omega)) (show midSize n+1 ≤ B by omega)
  have e := mul_ok (lit_ok m s (show 2 ≤ B by omega)) c
    (show 2*(midSize n+1) ≤ B by omega)
  have f := add_ok (lit_ok m s (show 3 ≤ B by omega)) e
    (show 3+2*(midSize n+1) ≤ B by omega)
  have g := add_ok rd f (show d+(3+2*(midSize n+1)) ≤ B by omega)
  have he : d+(3+2*(midSize n+1)) = d+labelSpace n := by
    unfold labelSpace
    omega
  rw [he] at g
  exact g

theorem bits_bound (n : ℕ) (hk : 60 ≤ K) : labelBits n ≤ 2^wordBits n K-1 :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (wordBits_mono n hk)) 1

theorem header (hk : 60 ≤ K) (hr : Machine.slots (Machine.compile (midHeader 0 1)) ≤ R)
    (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (w : Data (wordSize n K) R)
    (hw : ∀ i : Fin R, (w.regs i).val = frame 0 [n,d] i.val) :
    ∃ a ≤ 160*midHeaderTime n, ∃ v, StopsAfter (compile (midHeader 0 1)) w v a ∧
      Keeps d (labelSpace n) (liftMem w.mem) (liftMem v.mem) ∧
      MidReady (liftMem v.mem) d n := by
  have hn' : 0 < n := Nat.sqrt_pos.mp (by omega)
  have hb0 : (n+2)^60 ≤ labelBits n := Nat.le_sub_one_of_lt (word_fits n (by decide))
  obtain ⟨hB,ha,hb⟩ := label_room hn hd hb0
  have hb' : (midSize n+2)^6 ≤ labelBits n :=
    (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 30)).trans hb
  obtain ⟨z,hz,hkz,hz'⟩ := mid_header_ok (i:=0) (j:=1) (liftMem w.mem)
    (s:=frame 0 [n,d]) rfl rfl hn' hB ha hb'
  have he : Cmd.Runs (liftMem w.mem) (frame 0 [n,d]) (2^wordBits n K-1)
      (midHeaderTime n) z (midHeader 0 1) := hz.expand (bits_bound n hk)
  obtain ⟨a,ha',v,hv,hv',_⟩ := execute_memory (q:=midHeader 0 1) (bits:=wordBits n K) (modulus_lt_word n K 5 (by omega)) hr hw he
  refine ⟨a,ha',v,hv,?_,?_⟩
  · rw [hv']
    exact hkz
  · rw [hv']
    exact hz'

end BSV2.RAM.Lookup.UnitLabels


