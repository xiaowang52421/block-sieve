import BSV2.LunaSelectKey
import BSV2.RAMWorkMark
import BSV2.RAMBatchBitmap

/-! Generate the complete exception bitmap in coded address order. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable [Fact (1<p^(d+1))]

theorem outlierFlags_of_bitmap (z : WideJob p d b) (v : Request) (β a : ℕ) (w : Mem)
    (h : RAM.Sieve.bitmap w a (points z) ((range z.val.P.N).image (outlierKey z v β))) :
    RAM.Flags w a (outlierCodes z v β) := by
  intro j
  have hw := h j.val (Nat.lt_succ_of_lt j.isLt)
  change w (a+j.val) = (if j.val ∈ (range z.val.P.N).image (outlierKey z v β) then 1 else 0) at hw
  simpa only [outlierKey_mem] using hw

theorem outlier_charge {N B k : ℕ} (hn : 1≤N) (hb : 2≤B) :
    (N+1)*B^k+(N+1+N) ≤ 3*(N*B^(k+2)) := by
  have hp : 1≤B^k := Nat.one_le_pow _ _ (by omega)
  have h₁ : (N+1)*B^k ≤ 2*(N*B^k) := by
    calc
      _ ≤ (2*N)*B^k := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have h₂ : N+1+N ≤ 3*(N*B^k) := by
    have := Nat.mul_le_mul_left N hp
    simp only [mul_one] at this
    omega
  have h₃ : 2≤B^2 := by nlinarith
  rw [pow_add]
  calc
    _ ≤ 5*(N*B^k) := by omega
    _ ≤ 6*(N*B^k) := by omega
    _ = 3*(N*(B^k*2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃))

variable {u : X → WideJob p d b} {q : X → Request} {s loc : X → ℕ}

theorem compile_outliers (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ha : Frozen Γ loc) (hs : Frozen Γ s)
    (_bs : ∀ y, s y ≤ H (u y).val.n) (before : ∀ y, (q y).ref < clockAt (u y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ RAM.Flags w (loc y) (outlierCodes (u y) (q y) (s y))) := by
  let a y := loc y + (points (u y)+1)
  have ha' : Frozen Γ a := ha.add ((point_count t).add (.const 1))
  let L := (warm p d b).view t
  have link := liftTo (u:=u) t ha'.num.wide
  have hn : Frozen Γ (fun y => (u y).val.P.N) :=
    fun _ _ _ r => shape.cols (t.trans r)
  have cn := (L.read ha'.num.wide hn).calc
  have cp : Calc (((warm p d b).view t).openAt ha'.num.wide) (fun y => points (u y)) :=
    cn.congr fun y => (number (u y)).symm
  let D := outlierKey_table link (L.read ha'.num.wide e.ref).calc before
    (L.read ha'.num.wide hs).calc cp
  obtain ⟨k,hk⟩ := L.array ha'.num D cn
  have Hwork : Work Γ (fun y => ((u y).val.P.N+1)*limit (u y).val.n^k +
      ((u y).val.P.N+1+(u y).val.P.N))
      (fun y w => Above (loc y) (Γ.mem y) w ∧
        RAM.Flags w (loc y) (outlierCodes (u y) (q y) (s y))) := by
    apply hk.seq
    intro Y Δ f v G
    have hr : Frozen Δ (fun y => (u (f y)).val.P.N) := hn.scope v
    have hn' : Quick Δ (fun y => (u (f y)).val.P.N) := hr.num
    apply (RAM.Work.mark (a:=fun y => loc (f y)) (key:=fun y => outlierKey (u (f y)) (q (f y)) (s (f y)))
      (ha.scope v) hn' hr ?_ ?_).post
    · intro y w hw
      refine ⟨⟨points (u (f y))+1+((u (f y)).val.P.N+1)*limit (u (f y)).val.n^k,?_⟩,
        outlierFlags_of_bitmap (u (f y)) (q (f y)) (s (f y)) (loc (f y)) w ?_⟩
      · intro j hj
        have he : a (f y) = loc (f y)+(points (u (f y))+1) := rfl
        have hn'' := number (u (f y))
        change j < loc (f y) ∨ loc (f y) + (points (u (f y))+1 +
          ((u (f y)).val.P.N+1)*limit (u (f y)).val.n^k) ≤ j at hj
        have h₁ := hw.1 j
        have h₂ := (G y).1 j
        rw [he] at h₂
        change (j < loc (f y)+(points (u (f y))+1) ∨
          loc (f y)+(points (u (f y))+1) + ((u (f y)).val.P.N+1)*limit (u (f y)).val.n^k ≤ j) → _ at h₂
        exact (h₁ (by omega)).trans (h₂ (by omega))
      · simpa only [number] using hw.2
    · intro Z Θ f' v' i ci hi K
      have cq := ((ha' (v.trans v')).add ci.num)
      apply cq.read
      · intro z
        have h₁ := K z (a (f (f' z))+i z) (.inr (by
          have hn'' := number (u (f (f' z)))
          change loc (f (f' z))+((u (f (f' z))).val.P.N+1) ≤ _
          dsimp [a]
          omega))
        exact h₁.trans ((G (f' z)).2 _ (hi z))
      · exact (((point_count t).scope (v.trans v')).num.wide).mono fun z => outlierKey_le _ _ _ _
    · intro y i hi
      exact (outlierKey_le (u (f y)) (q (f y)) (s (f y)) i).trans_eq (number _)
  apply charge_setup (f:=fun y => (u y).val) h (k+2) Hwork
  intro y
  have hb : 2≤limit (u y).val.n := Nat.one_lt_pow
    (by have := Cost.ell_pos (u y).val.n; positivity) (by decide)
  have hn : 1≤(u y).val.P.N := (Nat.pow_pos (by decide : 0<2)).trans_le (u y).property
  simpa only [number] using outlier_charge (k:=k) hn hb

end WideJob
end
end BSV2.RAM.Main.Job
