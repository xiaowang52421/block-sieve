import BSV2.RAMFallback

/-! Relate arbitrary quotient tables to the prefix-function contract. -/
namespace BSV2.RAM
open Finset

noncomputable section
variable {b n : ℕ}

/-- A difference sequence whose positive prefix sums recover the table. -/
def tableDelta (F : ℕ → ZMod b) (i : ℕ) := F i - readAt F (i-1)

theorem pref_tableDelta (F : ℕ → ZMod b) (q : ℕ) :
    pref (tableDelta F) q = readAt F q := by
  induction q with
  | zero => simp [readAt]
  | succ q ih =>
    have hs : pref (tableDelta F) (q+1) =
        pref (tableDelta F) q + tableDelta F (q+1) := by
      unfold pref initial
      rw [sum_Icc_succ_top (by omega)]
    rw [hs,ih]
    change readAt F q + (F (q+1) - readAt F q) = readAt F (q+1)
    simp only [readAt,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte]
    abel

theorem tableDelta_onTable (F : ℕ → ZMod b) :
    OnTable n F (pref (tableDelta F)) := by
  intro q hq
  rw [pref_tableDelta]
  simp only [readAt,(quotient_pos hq).ne',↓reduceIte]

/-- The convolution prefix at a quotient is the direct value at its dual. -/
def tableConvolution (n : ℕ) (F G : ℕ → ZMod b) (q : ℕ) :=
  direct n F G (n/q)

theorem tableConvolution_eq {F G f g : ℕ → ZMod b}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g))
    (hq : q ∈ quotients n) :
    tableConvolution n F G q = pref (dirMul f g) q := by
  rw [tableConvolution,direct_eq hf hg (dual_closed hq),
    mass_reduction _ _ (dual_closed hq),dual_involutive hq,pref_dir]

theorem tableConvolution_agree {F G F' G' : ℕ → ZMod b}
    (hf : OnTable n F F') (hg : OnTable n G G') {q : ℕ} (hq : q ∈ quotients n) :
    tableConvolution n F G q = tableConvolution n F' G' q := by
  have hF : OnTable n F (pref (tableDelta F')) :=
    fun x hx => (hf x hx).trans (tableDelta_onTable F' x hx)
  have hG : OnTable n G (pref (tableDelta G')) :=
    fun x hx => (hg x hx).trans (tableDelta_onTable G' x hx)
  exact (tableConvolution_eq hF hG hq).trans
    (tableConvolution_eq (tableDelta_onTable F') (tableDelta_onTable G') hq).symm

/-- A single program works for arbitrary supplied quotient tables. -/
def TablesWithin (b c : ℕ) (time : ℕ → ℕ) (program : Cmd) : Prop :=
  0 < c ∧ ∀ (n : ℕ) (F G : ℕ → ZMod b) (m s : Mem), Inputs n F G m →
    ∃ w, Cmd.Runs m (push s n) (2^wordBits n c-1) (time n) w program ∧
      Holds n 2 (tableConvolution n F G) w

theorem correctWithin_iff_tablesWithin {c : ℕ} {time : ℕ → ℕ} {program : Cmd} :
    CorrectWithin b c time program ↔ TablesWithin b c time program := by
  constructor
  · intro h
    refine ⟨h.1,fun n F G m s hi => ?_⟩
    have hf := tableDelta_onTable (n:=n) F
    have hg := tableDelta_onTable (n:=n) G
    have hm : Inputs n (pref (tableDelta F)) (pref (tableDelta G)) m :=
      ⟨fun q hq => (hi.1 q hq).trans (congrArg ZMod.val (hf q hq)),
        fun q hq => (hi.2 q hq).trans (congrArg ZMod.val (hg q hq))⟩
    obtain ⟨w,hw,hv⟩ := h.2 n (tableDelta F) (tableDelta G) m s hm
    refine ⟨w,hw,fun q hq => ?_⟩
    exact (hv q hq).trans (congrArg ZMod.val (tableConvolution_eq hf hg hq).symm)
  · intro h
    refine ⟨h.1,fun n f g m s hi => ?_⟩
    obtain ⟨w,hw,hv⟩ := h.2 n (pref f) (pref g) m s hi
    refine ⟨w,hw,fun q hq => ?_⟩
    have hf : OnTable n (pref f) (pref f) := fun _ _ => rfl
    have hg : OnTable n (pref g) (pref g) := fun _ _ => rfl
    exact (hv q hq).trans (congrArg ZMod.val (tableConvolution_eq hf hg hq))

end
end BSV2.RAM
