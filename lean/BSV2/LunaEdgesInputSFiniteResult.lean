import BSV2.LunaEdgesFiniteMain
import BSV2.ResolutionContracts

/-! Finite-word execution with the resolution in the second input register. -/
namespace BSV2.RAM.AtResolution
open FiniteWords Cost
variable {b c K n S : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd} {R : ℕ → ℕ → Prop}

def SolvesOn (R : ℕ → ℕ → Prop) (b c : ℕ) (T : ℕ → ℕ → ℕ) (q : Cmd) :=
  0 < c ∧ ∀ n S, R n S → ∀ (f g : ℕ → ZMod b) (m s : Mem),
    Inputs n (pref f) (pref g) m → ∃ w,
      Cmd.Runs m (frame s [n,S]) (2^wordBits n c-1) (T n S) w q ∧
      Holds n 2 (pref (dirMul f g)) w

def WordResult (T : ℕ → ℕ → ℕ) (q : Cmd) (n S K : ℕ) (F G : ℕ → ZMod b)
    (w : WordMemory n K) (v : WordRegisters n K q) (tr : Trace (WordMemory n K)) : Prop :=
  runWord q w (projectRegs q (frame (liftRegs v) [n,S])) = some tr ∧
    tr.ticks ≤ T n S ∧ tr.peak < wordSize n K ∧ tr.valid = true ∧
    Holds n 2 (tableConvolution n F G) (liftMem tr.out)

theorem wordResult_agree {S' : ℕ} {F G F' G' : ℕ → ZMod b}
    {w w' : WordMemory n K} {v v' : WordRegisters n K q}
    {tr tr' : Trace (WordMemory n K)} (hf : OnTable n F F') (hg : OnTable n G G')
    (h : WordResult T q n S K F G w v tr) (h' : WordResult T q n S' K F' G' w' v' tr') :
    ∀ x ∈ quotients n, liftMem tr.out (cell 2 (key n x)) =
      liftMem tr'.out (cell 2 (key n x)) := by
  intro x hx
  exact (h.2.2.2.2 x hx).trans
    ((congrArg ZMod.val (tableConvolution_agree hf hg hx)).trans (h'.2.2.2.2 x hx).symm)

theorem solvesOn_word_run (h : SolvesOn R b c T q) (hc : c ≤ K) (hK : 3 ≤ K)
    (hR : ∀ n S, R n S → S ≤ n.sqrt) (hs : R n S)
    (F G : ℕ → ZMod b) (w : WordMemory n K) (v : WordRegisters n K q)
    (hi : Inputs n F G (liftMem w)) : ∃ tr, WordResult T q n S K F G w v tr := by
  have hn := input_lt_word n K (h.1.trans_le hc)
  have hS : S < wordSize n K := ((hR n S hs).trans (Nat.sqrt_le_self _)).trans_lt hn
  have hf := tableDelta_onTable (n:=n) F
  have hg := tableDelta_onTable (n:=n) G
  have hm : Inputs n (pref (tableDelta F)) (pref (tableDelta G)) (liftMem w) :=
    ⟨fun x hx => (hi.1 x hx).trans (congrArg ZMod.val (hf x hx)),
      fun x hx => (hi.2 x hx).trans (congrArg ZMod.val (hg x hx))⟩
  obtain ⟨u,hu,ho⟩ := h.2 n S hs (tableDelta F) (tableDelta G) (liftMem w) (liftRegs v) hm
  have hb : 2^wordBits n c-1 ≤ wordSize n K-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) (wordBits_mono n hc)) _
  have hp : (Cmd.eval (liftMem w) (frame (liftRegs v) [n,S]) q).peak < wordSize n K :=
    (hu.2.2.1.trans hb).trans_lt (Nat.sub_lt (NeZero.pos _) (by decide))
  have hr : ∀ i < q.regCount, frame (liftRegs v) [n,S] i < wordSize n K := by
    intro i hi
    cases i with
    | zero => exact hn
    | succ i =>
      cases i with
      | zero => exact hS
      | succ i => exact liftRegs_bound v i
  obtain ⟨out,hout,hval⟩ := runWord_of_eval q w
    (projectRegs q (frame (liftRegs v) [n,S])) (liftMem w) (frame (liftRegs v) [n,S])
    (fun _ _ => rfl) (lift_project_regs _ hr) hp hu.2.2.2
  refine ⟨⟨out,(Cmd.eval (liftMem w) (frame (liftRegs v) [n,S]) q).ticks,
    (Cmd.eval (liftMem w) (frame (liftRegs v) [n,S]) q).peak,true⟩,
    hout,hu.2.1,hp,rfl,?_⟩
  intro x hx
  let a : Fin (wordSize n K) := ⟨cell 2 (key n x),cell_lt_word n K hK (by decide) hx⟩
  change liftMem out a.val = _
  rw [liftMem_at]
  exact (hval a).trans ((congrFun hu.1 a.val).trans
    ((ho x hx).trans (congrArg ZMod.val (tableConvolution_eq hf hg hx).symm)))

theorem solves_word_run (h : Solves b c T q) (hc : c ≤ K) (hK : 3 ≤ K) (hs : Resolution n S)
    (F G : ℕ → ZMod b) (w : WordMemory n K) (v : WordRegisters n K q)
    (hi : Inputs n F G (liftMem w)) : ∃ tr, WordResult T q n S K F G w v tr :=
  solvesOn_word_run h hc hK (fun _ _ hx => hx.2.1) hs F G w v hi

end BSV2.RAM.AtResolution
