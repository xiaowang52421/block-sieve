import BSV2.RAMDotPacked
import BSV2.RAMWorkScatter
import BSV2.RAMWorkSeq

/-! A loop with one mutable packed accumulator. The count is read once, so an inactive row may use a zero-length loop. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

theorem Work.placePacked (ha : Quick Γ a) (hv : PackedQuery Γ v) :
    Work Γ (fun _ => 0) (fun x m =>
      Keeps (a x) 1 (Γ.mem x) m ∧ Rep (v x) (m (a x))) := by
  obtain ⟨z,cz,hz⟩ := hv.emit
  apply Work.store ha cz
  intro x
  refine ⟨Keeps.write_at le_rfl (Nat.lt_succ_self _) _,?_⟩
  rw [write,ite_eq_left rfl]
  exact hz x

theorem Work.accumulate {F : ∀ x, ℕ → V b (L x)} (ha : Frozen Γ a) (hn : Frozen Γ n)
    (hl : Frozen Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (term : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y<n (f y)) →
      (∀ y, Keeps (a (f y)) 1 (Γ.mem (f y)) (Δ.mem y)) →
      PackedQuery Δ (fun y => F (f y) (i y))) :
    Work Γ n (fun x m => Keeps (a x) 1 (Γ.mem x) m ∧
      Rep (∑ i ∈ range (n x), F x i) (m (a x))) := by
  conv => arg 2; rw [show n=(fun x => 0+n x) from funext fun _ => (zero_add _).symm]
  refine (Work.placePacked ha.num (PackedQuery.blank hl.num hs)).seq (S:=n) ?_
  intro Y Δ f t hm
  let I y k (m : Mem) := Keeps (a (f y)) 1 (Γ.mem (f y)) m ∧
    Rep (∑ i ∈ range k, F (f y) i) (m (a (f y)))
  have init y : I y 0 (Δ.mem y) := by simpa only [I,range_zero,sum_empty] using hm y
  refine (Work.scan (hn t) init ?_).post fun _ _ hw => hw
  intro Z Θ g q i ci hi H
  have e := t.trans q
  have u := PackedQuery.read (ha e) (e.wide hs) (fun z => (H z).2)
  have d := term e ci hi (fun z => (H z).1)
  refine (Work.placePacked (ha e) (PackedQuery.binary (hl e) (e.wide hs) (·+·) u d)).post ?_
  intro z w hw
  refine ⟨(H z).1.trans hw.1,?_⟩
  rw [sum_range_succ]
  exact hw.2

end BSV2.RAM
