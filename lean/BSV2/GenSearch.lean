import BSV2.GenDetect
import BSV2.SeedLocate

/-! Bounded first-success search, including the length sentinel when
the set of successful positions is empty. -/
namespace BSV2.Seed
open Finset Classical

theorem locate_bound (n : ℕ) (P : ℕ → Prop) : locate n P ≤ n :=
  min'_le _ _ (mem_insert_self _ _)

theorem locate_lt {n : ℕ} {P : ℕ → Prop} (h : locate n P < n) : P (locate n P) := by
  have hx : locate n P ∈ insert n ((range n).filter P) := min'_mem _ _
  exact (mem_filter.mp ((mem_insert.mp hx).resolve_left h.ne)).2

theorem locate_next {n i : ℕ} (P : ℕ → Prop) (h : i<n) :
    min (locate n P) (i+1) =
      if min (locate n P) i < i then min (locate n P) i
      else if P i then i else i+1 := by
  split
  · omega
  split
  · rename_i hp
    have := locate_le h hp
    omega
  rename_i hp
  have hne : locate n P ≠ i := by
    rintro rfl
    exact hp (locate_lt h)
  omega

end BSV2.Seed

namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed Classical
variable {X : Type} {Γ : Scope X} {n : X → ℕ} {P : X → ℕ → Prop}

theorem Calc.locate (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (s : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      ∀ {i : Y → ℕ}, Calc Δ i → (∀ y, i y < n (f y)) → Detect Δ (fun y => P (f y) (i y))) :
    Calc Γ (fun x => Seed.locate (n x) (P x)) := by
  let F x i := Min.min (Seed.locate (n x) (P x)) i
  have H : Calc Γ (fun x => F x (n x)) := by
    apply cn.loop (F:=F) hn cn.wide (fun x _ hj => (min_le_right ..).trans hj)
    · exact (Calc.const 0).congr fun _ => (Nat.min_zero _).symm
    intro Y Δ f p i ci hi last
    exact ((last.less ci).ite last ((s p ci hi).ite ci (ci.add (.const 1)))).congr
      fun y => (locate_next (P (f y)) (hi y)).symm
  exact H.congr fun _ => min_eq_left (locate_bound ..)

theorem Calc.some (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (s : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      ∀ {i : Y → ℕ}, Calc Δ i → (∀ y, i y < n (f y)) → Detect Δ (fun y => P (f y) (i y))) :
    Detect Γ (fun x => ∃ i < n x, P x i) :=
  ((cn.locate hn s).less cn).congr fun _ =>
    ⟨fun h => ⟨_,h,locate_lt h⟩,fun h => (locate_ok h).1⟩

end BSV2.RAM.Gen
