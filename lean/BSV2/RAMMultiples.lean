import BSV2.RAMPreSieve

/-! A loop visits the multiples of d in (lo,hi], once each in increasing
order. Its invariant allows every update to have a different effect. -/
namespace BSV2.RAM.Sieve
open Expr Boundary Finset
variable {d lo hi v i B j k l t : ℕ} {m s : Mem} {c : Cmd}

def visits (lo hi d : ℕ) := hi/d - lo/d
def atVisit (lo d i : ℕ) := (lo/d+i+1)*d
def seen (lo d i v : ℕ) := d ∣ v ∧ v/d ≤ lo/d+i

theorem inside (hd : 0 < d) (hi' : i < visits lo hi d) :
    lo < atVisit lo d i ∧ atVisit lo d i ≤ hi := by
  unfold visits at hi'
  unfold atVisit
  exact ⟨(Nat.div_lt_iff_lt_mul hd).mp (by omega),(Nat.le_div_iff_mul_le hd).mp (by omega)⟩

theorem seen_start (hd : 0 < d) (hl : lo < v) : ¬ seen lo d 0 v := by
  rintro ⟨h1,h2⟩
  have h := (Nat.le_div_iff_mul_le hd).mp (show v/d ≤ lo/d by omega)
  rw [Nat.div_mul_cancel h1] at h
  omega

theorem seen_next (hd : 0 < d) :
    seen lo d (i+1) v ↔ seen lo d i v ∨ v = atVisit lo d i := by
  constructor
  · rintro ⟨hv,hq⟩
    rcases le_or_gt (v/d) (lo/d+i) with h|h
    · exact Or.inl ⟨hv,h⟩
    · right
      rw [atVisit,show lo/d+i+1 = v/d by omega,Nat.div_mul_cancel hv]
  · rintro (⟨hv,hq⟩|rfl)
    · exact ⟨hv,by omega⟩
    · unfold atVisit
      exact ⟨dvd_mul_left _ _,by rw [Nat.mul_div_cancel _ hd]; omega⟩

theorem seen_end (hu : v ≤ hi) : seen lo d (visits lo hi d) v ↔ d ∣ v := by
  have h := Nat.div_le_div_right (c:=d) hu
  unfold seen visits
  exact ⟨And.left,fun hv => ⟨hv,by omega⟩⟩

def countVisits (j k l : ℕ) :=
  op .sub (op .div (reg k) (reg l)) (op .div (reg j) (reg l))

def point (j l : ℕ) :=
  op .mul (op .add (op .add (op .div (reg (j+1)) (reg (l+1))) (reg 0)) (lit 1)) (reg (l+1))

def walk (j k l : ℕ) (body : Cmd) : Cmd :=
  .repeatN (countVisits j k l) (.save (point j l) body)

theorem walk_ok (hl : s j = lo) (hu : s k = hi) (he : s l = d)
    (h₁ : lo ≤ B) (h₂ : hi ≤ B) (h₃ : d ≤ B) (hd : 0 < d)
    (P : ℕ → Mem → Prop) (hz : P 0 m)
    (step : ∀ i < visits lo hi d, ∀ v, P i v →
      ∃ w, Cmd.Runs v (push (push s i) (atVisit lo d i)) B t w c ∧ P (i+1) w) :
    ∃ w, Cmd.Runs m s B (10+visits lo hi d*(t+13)) w (walk j k l c) ∧
      P (visits lo hi d) w := by
  have x := slot_ok m l he h₃
  have a := sub_ok (div_ok (slot_ok m k hu h₂) x hd) (div_ok (slot_ok m j hl h₁) x hd)
  have f (i : ℕ) (hi' : i < visits lo hi d) (v : Mem) (hv : P i v) :
      ∃ w, Cmd.Runs v (push s i) B (t+10) w (.save (point j l) c) ∧ P (i+1) w := by
    have hq := (inside hd hi').2.trans h₂
    have hy := (Nat.le_mul_of_pos_right (lo/d+i+1) hd).trans hq
    let u := push s i
    have z := slot_ok v (l+1) (s:=u) he h₃
    have g := div_ok (slot_ok v (j+1) (s:=u) hl h₁) z hd
    have b := slot_ok v 0 (s:=u) (x:=i) rfl (show i ≤ B from (Nat.le_add_left i (lo/d)).trans ((Nat.le_succ _).trans hy))
    have y := add_ok (add_ok g b ((Nat.le_succ _).trans hy)) (lit_ok _ _ (by omega : 1 ≤ B)) hy
    obtain ⟨w,hw,hp⟩ := step i hi' v hv
    exact ⟨w,(Cmd.save_ok (mul_ok y z hq) hw).mono (by omega),hp⟩
  obtain ⟨w,hw,hp⟩ := Cmd.repeat_const a P hz f
  exact ⟨w,hw.mono (by unfold visits; exact le_of_eq (by ring)),hp⟩

end BSV2.RAM.Sieve
