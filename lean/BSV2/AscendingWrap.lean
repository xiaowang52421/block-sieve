import BSV2.AscendingLower
import BSV2.LunaReachAscending

/-! The converters are real commands surrounding the original command in a single syntax tree. Their working storage may be overwritten by the inner algorithm. -/
namespace BSV2.RAM.Ascending
open Machine Machine.UnitStep FiniteWords
open Cost Asymptotics Filter
variable {b K n R c t k : ℕ} {P : List Instr} {q : Cmd} {T a : ℕ → ℕ}

def wrap (q : Cmd) := Cmd.seq unpack (.seq q pack)

def duration (T : ℕ → ℕ) (n : ℕ) := 10000*(n.sqrt+1)+(T n+10000*(n.sqrt+1))

theorem wrap_ok [NeZero b] (hb : 2 ≤ b) (h : TablesWithin b c T q) :
    Within b (c+b+10) (duration T) (wrap q) := by
  intro n F G m s hf hg
  let B := wordSize n (c+b+10)-1
  have hm : b ≤ B := Nat.le_sub_one_of_lt (modulus_lt_word n _ b (by omega))
  have ha : (n+2)^10 ≤ B :=
    (Nat.pow_le_pow_right (by omega : 0 < n+2) (by omega : 10 ≤ c+b+10)).trans
      (Nat.le_sub_one_of_lt (word_fits n (by omega)))
  have hw : wordSize n c-1 ≤ B := Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (wordBits_mono n (by omega : c ≤ c+b+10))) _
  obtain ⟨u,hu,hf',hg'⟩ := unpack_ok hb ha hm s hf hg
  obtain ⟨v,hv,ho⟩ := h.2 n F G u s ⟨hf',hg'⟩
  obtain ⟨w,hw',ho'⟩ := pack_ok hb ha hm s ho
  exact ⟨w,Cmd.seq_ok hu (Cmd.seq_ok (hv.expand hw) hw'),ho'⟩

theorem assemble [NeZero b] {e : Expr} (hb : 2 ≤ b)
    (ha : Denominator a e) (h : ∀ i : Part b, Main.Staged a i) :
    ∃ (N K R k : ℕ) (p : Cmd),
      let P := compile (wrap (guarded N b (Recovery.assemble e b p)))
      6 ≤ K ∧ ComputesAll b K R P ∧ (∀ n, (quotients n).card ≤ maximum b K R P n) ∧
      Budgeted a k (maximum b K R P) := by
  obtain ⟨N,c,k,p,T,hq,ht⟩ := body hb ha h
  obtain ⟨K,R,hh⟩ := compiled_rate hb (wrap_ok hb hq) (overhead 10000 10000 ht)
  exact ⟨N,K,R,k,p,hh⟩

end BSV2.RAM.Ascending
