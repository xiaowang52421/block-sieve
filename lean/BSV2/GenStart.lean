import BSV2.GenPlanFrame

/-! Running both generators after the correction. The underlying
modulus of the two input columns can be composite. -/
namespace BSV2.RAM.Gen
open Cost Filter
open Recovery (context block gap Finished Area)

structure Tables {p n L S : ℕ} [Fact p.Prime] (h : Seed.Ready p n L S) (d : ℕ) (m : Mem) :
    Prop where
  design : Plan h d (block n 8) m
  functional : ArrayAt m (block n 9) (weightSize p d n L S) (weights h d)
  fits : weightSize p d n L S ≤ n.sqrt

theorem Tables.left {p n L S d : ℕ} [Fact p.Prime] {h : Seed.Ready p n L S} {m w : Mem}
    (t : Tables h d m) (hw : Area n 10 m w) : Tables h d w := by
  have ha := (Nat.add_le_add_left (plan_fit h) _).trans (Recovery.block_room n
    (by decide : 8<10))
  have hb := (Nat.add_le_add_left t.fits _).trans (Recovery.gap_vec n (by decide : 9<10)).le
  exact ⟨t.design.left hw ha,t.functional.left hw hb,t.fits⟩

def initialTime (n : ℕ) := designTime n + designTime n

theorem initial_budget (a : ℕ → ℕ) : Budgeted a 0 initialTime :=
  (design_budget a).add (design_budget a)

def StartsAt (p d k : ℕ) [Fact p.Prime] (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ → ℕ) (S : ℕ), Smooth n (parameter n) → Resolution n S →
    ∀ (B : ℕ), (n+2)^(50+k) ≤ B → ∀ (m s : Mem),
      ∃ (h : Seed.Ready p n (parameter n) S) (w : Mem),
        Cmd.Runs m (AtResolution.context s (a n) n S) B (initialTime n) w c ∧
        Area n 8 m w ∧ Tables h d w

theorem start_at (p d : ℕ) [Fact p.Prime] : ∃ (c : Cmd) (k : ℕ), StartsAt p d k c := by
  obtain ⟨c,i,H⟩ := generates_at p d
  obtain ⟨q,j,W⟩ := weight_exec_at p d
  refine ⟨.seq c q,max i j,?_⟩
  filter_upwards [H,W,Seed.ready p,Case.weight_fit_at p d] with n h₁ h₂ hr hf
  intro a S hs hl B hb m s
  have h := hr _ _ hs hl
  obtain ⟨u,U,hu,t⟩ := h₁ a S h B ((Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add_left (le_max_left i j) _)).trans hb) m s
  obtain ⟨w,V,hw,z⟩ := h₂ a S h B ((Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add_left (le_max_right i j) _)).trans hb) u s
  have ha : Area n 8 m u := Area.of_keeps hu le_rfl (Recovery.block_room _ (by decide))
  have hq : Area n 8 u w := Area.of_keeps hw (Recovery.block_mono _ (by decide))
    (Recovery.block_room _ (by decide))
  exact ⟨h,w,Cmd.seq_ok U V,ha.trans hq,t.at_block hw,z,hf S h⟩

def Starts (p d k : ℕ) [Fact p.Prime] (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ → ℕ), Smooth n (parameter n) → Resolution n (resolution a n) →
    ∀ (B : ℕ), (n+2)^(50+k) ≤ B → ∀ (m s : Mem),
      ∃ (h : Seed.Ready p n (parameter n) (resolution a n)) (w : Mem),
        Cmd.Runs m (context s a n) B (initialTime n) w c ∧
        Area n 8 m w ∧ Tables h d w

theorem start (p d : ℕ) [Fact p.Prime] : ∃ (c : Cmd) (k : ℕ), Starts p d k c := by
  obtain ⟨c,k,h⟩ := start_at p d
  refine ⟨c,k,?_⟩
  filter_upwards [h] with n hn
  exact fun a => hn a (resolution a n)

theorem Starts.run {p d k : ℕ} [Fact p.Prime] {c : Cmd} (h : Starts p d k c) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ → ℕ), Smooth n (parameter n) → Resolution n (resolution a n) →
      ∀ (b B : ℕ), (n+2)^(50+k) ≤ B → ∀ z : Recovery.Space n b (resolution a n) B,
      ∀ (F G : ℕ → ZMod b) (m s : Mem), Inputs n F G m → Finished m z.labels F G →
        ∃ (r : Seed.Ready p n (parameter n) (resolution a n)) (w : Mem),
          Cmd.Runs m (context s a n) B (initialTime n) w c ∧ Inputs n F G w ∧
          Finished w z.labels F G ∧ Tables r d w := by
  filter_upwards [h] with n hn
  intro a hs hl b B hb z F G m s hi hf
  obtain ⟨r,w,W,hw,ht⟩ := hn a hs hl B hb m s
  exact ⟨r,w,W,hw.raw hi,⟨hf.toStock.left z hw (by decide),
    hw.input hf.bigArgs (by decide),hw.input hf.correction (by decide)⟩,ht⟩

end BSV2.RAM.Gen
