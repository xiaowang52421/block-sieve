import BSV2.RAMEmit

/-! The complete fallback program and its word-RAM contract. A single
finite Cmd must work for every n, every pair of functions, every initial
scratch memory and every unused register. -/
namespace BSV2.RAM
open Expr Trace
variable {n b B : ℕ} {m : Mem} {f g F G : ℕ → ZMod b}

def CorrectWithin (b c : ℕ) (time : ℕ → ℕ) (program : Cmd) : Prop :=
  0 < c ∧ ∀ (n : ℕ) (f g : ℕ → ZMod b) (m s : Mem), Inputs n (pref f) (pref g) m →
    ∃ w, Cmd.Runs m (push s n) (2^wordBits n c-1) (time n) w program ∧
      Holds n 2 (pref (dirMul f g)) w

def directQuery (b : ℕ) := save (op .div (reg 3) (reg 0)) (directE b 4 3 0)
def fallback (b : ℕ) : Cmd := .save computeRoot (emit (directQuery b))

variable [NeZero b]

theorem direct_query_ok (h : FitsTables b n B) (s : Mem)
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g))
    (hm : Inputs n F G m) (i : ℕ) (hi : i < slots n) :
    Runs m (query s n i) B (14+slots n*107) (pref (dirMul f g) (entry n (i+1))).val
      (directQuery b) := by
  let q := entry n (i+1)
  let v := query s n i
  have hq : q ∈ quotients n := entry_mem (mem_initial.mpr ⟨by omega,hi⟩)
  have a := slot_ok m 3 (s:=v) rfl h.size
  have d := slot_ok m 0 (s:=v) rfl ((mem_initial.mp (quotient_initial hq)).2.trans h.size)
  have e := div_ok a d (quotient_pos hq)
  have ctx : Context (push v (n/q)) n 4 3 := ⟨rfl,rfl⟩
  have hd := direct_ok h hm ctx (l:=0) rfl (dual_closed hq)
  have he : direct n F G (n/q) = pref (dirMul f g) q := by
    rw [direct_eq hf hg (dual_closed hq),mass_reduction _ _ (dual_closed hq),
      dual_involutive hq,pref_dir]
  change Runs m (push v (n/q)) B _ (direct n F G (n/q)).val _ at hd
  rw [he] at hd
  exact (save_ok e hd).mono (by omega)

def directTime (n : ℕ) := 14*n.sqrt+25+slots n*(40+slots n*107)

theorem direct_time (n : ℕ) : directTime n ≤ 522*n+25 := by
  have h := slots_le n
  have h' := Nat.mul_le_mul h h
  have hm := Nat.sqrt_le_self n
  unfold directTime
  nlinarith [Nat.sqrt_le n]

theorem fallback_ok (h : FitsTables b n B) (s : Mem)
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) (hm : Inputs n F G m) :
    ∃ w, Cmd.Runs m (push s n) B (directTime n) w (fallback b) ∧
      Inputs n F G w ∧ Holds n 2 (pref (dirMul f g)) w := by
  obtain ⟨w,hw,hp⟩ := emit_ok h s (Inputs n F G) hm (fun _ hv => inputs_write hv)
    (pref (dirMul f g)) (fun i hi _ hv => direct_query_ok h s hf hg hv i hi)
  refine ⟨w,(Cmd.save_ok (root_ok m s (scale_small h.words).1) hw).mono ?_,hp⟩
  unfold directTime
  exact le_of_eq (by ring)

/-- Linear in n, quadratic in the number of supplied entries. -/
theorem fallback_correct (b : ℕ) [NeZero b] :
    CorrectWithin b (wordFactor b) (fun n => 522*n+25) (fallback b) := by
  refine ⟨by unfold wordFactor; omega,?_⟩
  intro n f g m s hm
  obtain ⟨w,hw,_,hp⟩ := fallback_ok (tables_fit n b) s
    (f:=f) (g:=g) (fun _ _ => rfl) (fun _ _ => rfl) hm
  exact ⟨w,hw.mono (direct_time n),hp⟩

end BSV2.RAM
