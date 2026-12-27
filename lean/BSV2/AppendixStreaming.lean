import BSV2.AppendixInterpreter

/-!
A driver is compilable when the update and final read are arithmetic,
uniformly over the changing finite type of live registers. The proof
below uses these local rules only on successfully parsed instructions.
-/
namespace BSV2.Appendix.Gen
open RAM
variable {K X Y : Type} [CommRing K] {s : X → Mem} {t : Y → Mem} {f : Y → X}
  {D O : X → Type} [∀ x, Fintype (D x)] {l q : ℕ} [NeZero l]
  {o : X → ℕ} {r : K ≃ Fin q} {a : ∀ x, D x ≃ Fin (Fintype.card (D x))}
  {w : ∀ x, O x ≃ Fin (o x)} {M : ∀ x, Driver K (D x) l (O x)}

structure Streams (s : X → Mem) (r : K ≃ Fin q)
    (a : ∀ x, D x ≃ Fin (Fintype.card (D x)))
    (w : ∀ x, O x ≃ Fin (o x)) (M : ∀ x, Driver K (D x) l (O x)) : Prop where
  alphabet : Can s (fun x => Fintype.card (D x))
  outSize : Can s o
  update : ∀ {Y : Type} {t : Y → Mem} {f : Y → X}, Access s t f →
    ∀ {I : Y → Type} {n : Y → ℕ} {e : ∀ y, I y ≃ Fin (n y)}
      {g : ∀ y, Instr K (D (f y)) l (I y)}
      {u : ∀ y, (M (f y)).Data (I y)}, Can t n →
      Ready t r (fun y => a (f y)) e g →
      Can t (fun y => (M (f y)).encode (e y) (u y)) →
      Can t (fun y => (M (f y)).encode (optCode (e y)) ((M (f y)).step (g y) (u y)))
  read : ∀ {Y : Type} {t : Y → Mem} {f : Y → X}, Access s t f →
    ∀ {I : Y → Type} {n : Y → ℕ} {e : ∀ y, I y ≃ Fin (n y)}
      {z : ∀ y, O (f y) → Option (I y)}
      {u : ∀ y, (M (f y)).Data (I y)}, Can t n →
      Given t (fun y => funCode (w (f y)) (optCode (e y))) z →
      Can t (fun y => (M (f y)).encode (e y) (u y)) →
      Can t (fun y => (M (f y)).finish (z y) (u y))

namespace Streams

theorem scope (h : Streams s r a w M) (p : Access s t f) :
    Streams t r (fun y => a (f y)) (fun y => w (f y)) (fun y => M (f y)) where
  alphabet := h.alphabet.scope p
  outSize := h.outSize.scope p
  update := fun q => h.update (p.trans q)
  read := fun q => h.read (p.trans q)

end Streams

theorem Can.live {u : X → Option ℕ} (hu : Can s (fun x => tagged (u x))) :
    Check s (fun x => (u x).isSome) :=
  (hu.equal (Can.const 0)).not.congr (fun _ => tagged_ne _)

theorem Can.onTag {I : X → Type} (u : ∀ x, Option (I x)) (c b : ∀ x, I x → ℕ)
    (hc : Can s (fun x => tagged ((u x).map (c x))))
    (ha : ∀ {Y : Type} {t : Y → Mem} {f : Y → X}, Access s t f →
       ∀ {z : ∀ y, I (f y)}, Can t (fun y => c (f y) (z y)) →
       Can t (fun y => b (f y) (z y))) :
    Can s (fun x => tagged ((u x).map (b x))) := by
  apply hc.live.casesOn
  · intro Y t f p hp
    have he (y : Y) : ∃ z, u (f y) = some z := by
      simpa only [Option.isSome_map,Option.isSome_iff_exists] using hp y
    choose z hz using he
    have hm := ((hc.scope p).sub (const 1)).congr (b:=fun y => c (f y) (z y)) (fun y => by
      rw [hz];rfl)
    exact ((ha p hm).add (const 1)).congr (fun y => by rw [hz];rfl)
  · intro Y t f _ hp
    refine (const 0).congr (fun y => ?_)
    have he : u (f y)=none := by simpa using hp y
    rw [he];rfl

end BSV2.Appendix.Gen
