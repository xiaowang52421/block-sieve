import BSV2.GenPrefix

/-! Common parameters available to the setup program. In particular
the transform length need only fit a word; no loop enumerates it. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Supply Seed
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {p : ℕ} {n L S : A → ℕ}

structure Setup (Γ : Scope A) (p : ℕ) (n L S : A → ℕ) : Prop where
  ready : ∀ x, Ready p (n x) (L x) (S x)
  smooth : Calc Γ L
  small : Short Γ.toFrame L
  size : Calc Γ S
  ell : Calc Γ (fun x => BSV2.ell (n x))

namespace Setup

theorem scope (h : Setup Γ p n L S) (t : Link Γ Δ f) :
    Setup Δ p (fun y => n (f y)) (fun y => L (f y)) (fun y => S (f y)) :=
  ⟨fun _ => h.ready _,h.smooth.scope t,t.short h.small,h.size.scope t,h.ell.scope t⟩

theorem pad (h : Setup Γ p n L S) : Calc Γ (fun x => padding (n x)) := by
  have hw : Wide Γ.toFrame (fun x => padding (n x)) := by
    apply h.size.wide.mono
    intro x
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (h.ready x).room
  exact ((Calc.const 1).shl (h.ell.pow 8)
    (hw.congr fun _ => (one_mul _).symm)).congr fun _ => one_mul _

variable [Fact p.Prime]

theorem field (h : Setup Γ p n L S) (d : ℕ) :
    Ext Γ (fun x => Seed.lifted p d (L x)) := h.smooth.lifted p d h.small

theorem rank (h : Setup Γ p n L S) : Calc Γ (fun x => Seed.rank p (L x)) :=
  (h.smooth.seed p h.small).degree

theorem list (h : Setup Γ p n L S) :
    Seq Γ (fun x => primes (n x) p (L x) (S x) (Seed.rank p (L x))) :=
  (h.smooth.usable p h.small).prefix
    (fun _ _ hq => (good ((Finset.mem_sort _).mp hq)).1.pos) (h.pad.mul h.rank) h.size

theorem period (h : Setup Γ p n L S) :
    Calc Γ (fun x => Seed.period (n x) p (L x) (S x)) := by
  apply h.list.prod (fun _ _ hq => (good (chosen_mem hq)).1.pos)
  apply h.size.wide.mono
  intro x
  have ht : 0<padding (n x) := Nat.pow_pos (by decide)
  have he := (rank_bounds (p:=p) (h.ready x).smooth.1).1
  exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos ht he)).trans (h.ready x).length.2.2.1

theorem rows (h : Setup Γ p n L S) :
    Calc Γ (fun x => Seed.rows (n x) p (L x) (S x)) := by
  have z := h.rank.mul h.period
  exact ((((Calc.const 32).mul h.size).add z).sub (.const 1)).quot z fun x =>
    Nat.mul_pos (rank_bounds (h.ready x).smooth.1).1 (h.ready x).length.1

end Setup
end BSV2.RAM.Gen
