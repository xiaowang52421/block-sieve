import BSV2.RAMMainJoin

/-! The entire middle stage. The first and last orientation both pack
rows. It uses no externally supplied coefficient arrays. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

def midTime (x : Job p d b) := x.turnIn + x.localTime

def merged (x : Job p d b) (A B : x.Rows) :=
  x.asRows (x.product (x.readBand A) (x.readBand B))

structure Single (x : Job p d b) (A : x.Rows) (w : Mem) : Prop where
  stable : Region x.n 10 x.m w
  stored : RowMem.Stored w (block x.n 11) A

theorem middle {A B : ∀ x, (f x).Rows} (t : Live (frame p d b) Γ f)
    (hs : ∀ x, (f x).PairRows (A x) (B x) (Γ.mem x)) :
    Work Γ (fun x => (f x).midTime) (fun x w =>
      (f x).Single ((f x).merged (A x) (B x)) w) := by
  apply Work.seq (S:=fun x => (f x).localTime) (route t hs)
  intro Y Δ g l hl
  exact (combine (t.trans l) hl).post fun _ _ h => ⟨h.1,h.2⟩

theorem inverse_limit (x : Job p d b) (hu : x.U ≤ Supply.padding x.n) :
    inverseTime x.U ≤ 51*x.S := by
  have h : Supply.padding x.n*x.U*x.P.N ≤ x.S := x.design.padOK
  have z := fun k => Nat.le_mul_of_pos_right k x.P.periodPos
  have he : x.U*x.U ≤ x.S :=
    (Nat.mul_le_mul_right _ hu).trans ((z _).trans h)
  have hp := x.rank_pos
  have hs : x.U ≤ x.S := (Nat.le_mul_of_pos_right _ hp).trans he
  unfold inverseTime
  nlinarith only [he,hs,hp]

theorem turn_limits (x : Job p d b) (hn : H x.n ≤ x.P.N) :
    x.turnIn ≤ Switch.rate (p^(d+1))*ell x.n*x.S ∧
    x.turnOut ≤ Switch.rate (p^(d+1))*ell x.n*x.S :=
  Switch.both (two ..) (padded_rows x.design) hn x.design.lengthHi

def midRate (q : ℕ) := 2*Switch.rate q+51+freqRate q

theorem mid_limit (x : Job p d b) (hu : x.U ≤ Supply.padding x.n) (hn : H x.n ≤ x.P.N) :
    x.midTime ≤ midRate (p^(d+1))*ell x.n^256*x.S := by
  have h := Nat.mul_le_mul_right x.S (Nat.mul_le_mul_left (Switch.rate (p^(d+1)))
    (ell_linear x.n (by decide : 1≤256)))
  have s := Nat.le_mul_of_pos_left x.S (Nat.pow_pos (n:=256) (ell_pos x.n))
  obtain ⟨h₁,h₂⟩ := x.turn_limits hn
  unfold midTime localTime midRate
  linarith only [h₁,h₂,h,s,x.inverse_limit hu,x.freq_limit hn]

open Filter in
theorem mid_eventual (p d b : ℕ) [Fact p.Prime] :
    ∀ᶠ n : ℕ in atTop, ∀ x : Job p d b, x.n=n →
      x.midTime ≤ midRate (p^(d+1))*ell x.n^256*x.S := by
  filter_upwards [enough p d b,Gen.limit_absorb 7] with n hn h
  rintro x rfl
  refine x.mid_limit (x.design.small_rank.trans ((rank_cap x.ok.smooth).trans ?_)) (hn x rfl)
  unfold limit at h
  rw [← pow_mul,Nat.mul_comm _ 7] at h
  exact h

end

end BSV2.RAM.Main.Job
