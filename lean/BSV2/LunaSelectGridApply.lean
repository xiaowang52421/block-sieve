import BSV2.LunaSelectGridKey
import BSV2.LunaSelectGridMask
import BSV2.RAMWorkMark
import BSV2.LunaEdgesGridCharge

/-! Materialize the complete exceptional bitmap and project a packed plate. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.RAM Finset
open Appendix.Product.Machine.Scale (Groups)
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}

theorem outlierFlags_of_bitmap (z : WideJob p d b) (v : Request) (β a : ℕ) (w : Mem)
    (h : Sieve.bitmap w a (points z) ((range (points z)).image (outlierKey z v β))) :
    Flags w a (outlierCodes z v β) := by
  intro j
  have hw := h j.val (Nat.lt_succ_of_lt j.isLt)
  change w (a+j.val) = (if j.val ∈ (range (points z)).image (outlierKey z v β) then 1 else 0) at hw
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

variable {q : X → Request} {s loc : X → ℕ}

theorem compile_outliers (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ha : Frozen Γ loc) (hs : Frozen Γ s)
    (_bs : ∀ y, s y ≤ H (u y).val.n) (before : ∀ y, (q y).ref < clockAt (u y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ Flags w (loc y) (outlierCodes (u y) (q y) (s y))) := by
  let a y := loc y + (points (u y)+1)
  have ha' : Frozen Γ a := ha.add ((point_count (u:=u) t).add (.const 1))
  let L := (warm p d b).view t
  have link := liftTo t ha'.num.wide
  have hn := point_count (u:=u) t
  have cn := (L.read ha'.num.wide hn).calc
  let D := outlierKey_table link (L.read ha'.num.wide e.ref).calc before
    (L.read ha'.num.wide hs).calc cn
  obtain ⟨k,hk⟩ := L.array ha'.num D cn
  have hw : Work Γ (fun y => (points (u y)+1)*limit (u y).val.n^k +
      (points (u y)+1+points (u y))) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ Flags w (loc y) (outlierCodes (u y) (q y) (s y))) := by
    apply hk.seq
    intro Y Δ f v G
    apply (Work.mark (a:=fun y => loc (f y)) (key:=fun y => outlierKey (u (f y)) (q (f y)) (s (f y)))
      (ha.scope v) ((hn.scope v).num) (hn.scope v) ?_ ?_).post
    · intro y w hh
      refine ⟨⟨points (u (f y))+1+(points (u (f y))+1)*limit (u (f y)).val.n^k,?_⟩,
        outlierFlags_of_bitmap (u (f y)) (q (f y)) (s (f y)) (loc (f y)) w ?_⟩
      · intro j hj
        have he : a (f y) = loc (f y)+(points (u (f y))+1) := rfl
        change j < loc (f y) ∨ loc (f y)+((points (u (f y))+1) +
          (points (u (f y))+1)*limit (u (f y)).val.n^k) ≤ j at hj
        have h₁ := hh.1 j
        have h₂ := (G y).1 j
        rw [he] at h₂
        change (j < loc (f y)+(points (u (f y))+1) ∨
          loc (f y)+(points (u (f y))+1) + (points (u (f y))+1)*limit (u (f y)).val.n^k ≤ j) → _ at h₂
        exact (h₁ (by omega)).trans (h₂ (by omega))
      · exact hh.2
    · intro Z Θ g w i ci hi K
      have cq := ((ha' (v.trans w)).add ci.num)
      apply cq.read
      · intro y
        have h₁ := K y (a (f (g y))+i y) (.inr (by
          dsimp [a]
          omega))
        exact h₁.trans ((G (g y)).2 _ (hi y))
      · exact (((hn.scope (v.trans w)).num).wide).mono fun y => outlierKey_le _ _ _ _
    · intro y i hi
      exact outlierKey_le _ _ _ _
  apply charge_setup (f:=fun y => (u y).val) h (k+2) hw
  intro y
  have hb : 2≤limit (u y).val.n := Nat.one_lt_pow
    (by have := ell_pos (u y).val.n; positivity) (by decide)
  have hn' : 1≤points (u y) := (positive (u y))
  exact outlier_charge hn' hb

variable [Fact (1 < p^(d+1))] {src dst : X → ℕ} {D : ∀ y, Plate (u y)}

theorem apply_outliers_keep (neg : Bool) (h : ℕ)
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (e : Express Γ q)
    (hs : Frozen Γ s) (ha : Frozen Γ src) (hd : Frozen Γ dst) (hl : Frozen Γ loc)
    (bound : ∀ y, s y ≤ H (u y).val.n) (before : ∀ y, (q y).ref < clockAt (u y))
    (sep : ∀ y, Separate (src y) (extent (u y)) (dst y) (extent (u y)))
    (src_bound : ∀ y, src y+extent (u y) ≤ loc y)
    (dst_bound : ∀ y, dst y+extent (u y) ≤ loc y)
    (stored : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y)) :
    Work Γ (fun y => (u y).val.cold h + extent (u y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (maskPlate neg (outliers (u y) (q y) (s y)) (D y)) ∧
      Groups (code (u y)) w (src y) (D y) ∧
      Flags w (loc y) (outlierCodes (u y) (q y) (s y))) := by
  refine (compile_outliers h t e hl hs bound before).seq (S:=fun y => extent (u y)) ?_
  intro Y Δ f v V
  have old : ∀ y, Groups (code (u (f y))) (Δ.mem y) (src (f y)) (D (f y)) :=
    fun y => (stored _).retain (fun _ _ hi => (V y).1.read (hi.trans_le (src_bound _)))
  have run := mask_plate neg (t.trans v) (ha.scope v) (hd.scope v) (hl.scope v)
    (fun y => outliers (u (f y)) (q (f y)) (s (f y))) (fun y => D (f y))
    old (fun y => (V y).2) (fun y => sep _) (fun y => .inr (dst_bound _))
  exact run.post fun y w hw =>
    ⟨⟨_,(V y).1,hw.1⟩,hw.2,
      (old y).retain ((sep _).keep hw.1),
      ((V y).2).retain hw.1 (.inr (dst_bound _))⟩

theorem apply_outliers (neg : Bool) (h : ℕ)
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (e : Express Γ q)
    (hs : Frozen Γ s) (ha : Frozen Γ src) (hd : Frozen Γ dst) (hl : Frozen Γ loc)
    (bound : ∀ y, s y ≤ H (u y).val.n) (before : ∀ y, (q y).ref < clockAt (u y))
    (sep : ∀ y, Separate (src y) (extent (u y)) (dst y) (extent (u y)))
    (src_bound : ∀ y, src y+extent (u y) ≤ loc y)
    (dst_bound : ∀ y, dst y+extent (u y) ≤ loc y)
    (stored : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y)) :
    Work Γ (fun y => (u y).val.cold h + extent (u y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (maskPlate neg (outliers (u y) (q y) (s y)) (D y))) :=
  (apply_outliers_keep neg h t e hs ha hd hl bound before sep src_bound dst_bound stored).post
    (fun _ _ hw => ⟨hw.1,hw.2.1⟩)

end
end BSV2.RAM.GridRun.Job.WideJob
