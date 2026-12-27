import BSV2.AppendixDAGNet
import BSV2.AppendixInstructionCode

/-! To generate a scatter without scanning the full matrix, each
contribution is linked directly to the preceding contribution at its
destination. Jumps between consecutive elements of a product fibre can be
computed by the same division into a leading digit and a suffix. -/
namespace BSV2.Appendix.Gen
open Finset
variable {X Y Z W : Type} {n m : ℕ} {s : X ≃ Fin n} {r : Z ≃ Fin m}
  {t : X → Y} {u : Z → W}

def Top (s : X ≃ Fin n) (P : X → Prop) : Option X → Prop
  | none => ∀ x, ¬ P x
  | some a => P a ∧ ∀ x, P x → (s x).val ≤ (s a).val

structure Jump (s : X ≃ Fin n) (t : X → Y) where
  prev : X → Option X
  last : Y → Option X
  prev_spec : ∀ x, Top s (fun i => t i=t x ∧ (s i).val<(s x).val) (prev x)
  last_spec : ∀ y, Top s (fun i => t i=y) (last y)

def topScan (s : X ≃ Fin n) (P : X → Prop) [DecidablePred P] : Option X :=
  let w := univ.filter (fun i => P (s.symm i))
  if h : w.Nonempty then some (s.symm (w.max' h)) else none

theorem topScan_spec (s : X ≃ Fin n) (P : X → Prop) [DecidablePred P] :
    Top s P (topScan s P) := by
  let w := univ.filter (fun i => P (s.symm i))
  have hm (x : X) (hx : P x) : s x ∈ w :=
    mem_filter.mpr ⟨mem_univ _,by simpa using hx⟩
  unfold topScan
  dsimp only
  split
  · next h =>
    refine ⟨(mem_filter.mp (w.max'_mem h)).2,fun x hx => ?_⟩
    rw [Equiv.apply_symm_apply]
    exact w.le_max' (s x) (hm x hx)
  · next h => exact fun x hx => h ⟨s x,hm x hx⟩

def scan [DecidableEq Y] (s : X ≃ Fin n) (t : X → Y) : Jump s t where
  prev x := topScan s (fun i => t i=t x ∧ (s i).val<(s x).val)
  last y := topScan s (fun i => t i=y)
  prev_spec _ := topScan_spec .. 
  last_spec _ := topScan_spec ..

theorem prod_val (x : X) (z : Z) :
    (prodCode s r (x,z)).val = (r z).val+m*(s x).val := rfl

theorem prod_lt {x a : X} {z b : Z} :
    (prodCode s r (x,z)).val < (prodCode s r (a,b)).val ↔
      (s x).val < (s a).val ∨ (x=a ∧ (r z).val < (r b).val) := by
  rw [prod_val,prod_val]
  have h1 : ∀ i j : ℕ, i<j → m*i+m ≤ m*j := fun i j h => by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  have hx : (s x).val=(s a).val ↔ x=a :=
    ⟨fun h => s.injective (Fin.ext h),fun h => by rw [h]⟩
  have hm := (r b).isLt
  rcases lt_trichotomy (s x).val (s a).val with h|h|h
  · have := h1 _ _ h;omega
  · rw [h]
    exact ⟨fun _ => Or.inr ⟨hx.mp h,by omega⟩,by omega⟩
  · have := h1 _ _ h
    refine ⟨fun hp => False.elim (by omega),fun hp => ?_⟩
    rcases hp with hlt|⟨he,_⟩
    · exact (h.asymm hlt).elim
    · exact (h.ne (hx.mpr he).symm).elim

theorem prod_le {x a : X} {z b : Z} :
    (prodCode s r (x,z)).val ≤ (prodCode s r (a,b)).val ↔
      (s x).val < (s a).val ∨ (x=a ∧ (r z).val ≤ (r b).val) := by
  rw [le_iff_lt_or_eq,prod_lt]
  have he : (prodCode s r (x,z)).val = (prodCode s r (a,b)).val ↔ x=a ∧ z=b :=
    ⟨fun h => Prod.mk.inj ((prodCode s r).injective (Fin.ext h)),
      fun ⟨ha,hb⟩ => by rw [ha,hb]⟩
  have hz : (r z).val=(r b).val ↔ z=b := ⟨fun h => r.injective (Fin.ext h),by rintro rfl;rfl⟩
  rw [he,le_iff_lt_or_eq,hz,or_and_left]
  tauto

def pairOpt (i : Option X) (j : Option Z) : Option (X × Z) :=
  i.bind fun a => j.map fun b => (a,b)

theorem pair_top {P : X → Prop} {Q : Z → Prop} {a : Option X} {b : Option Z}
    (ha : Top s P a) (hb : Top r Q b) :
    Top (prodCode s r) (fun c => P c.1 ∧ Q c.2) (pairOpt a b) := by
  cases a with
  | none => exact fun x hx => ha x.1 hx.1
  | some a =>
    cases b with
    | none => exact fun x hx => hb x.2 hx.2
    | some b =>
      refine ⟨⟨ha.1,hb.1⟩,?_⟩
      rintro ⟨x,z⟩ ⟨hx,hz⟩
      refine prod_le.mpr ?_
      rcases (ha.2 x hx).lt_or_eq with h|h
      · exact .inl h
      · exact .inr ⟨s.injective (Fin.ext h),hb.2 z hz⟩

def stepPrev (a : Jump s t) (b : Jump r u) (x : X) (z : Z) : Option (X × Z) :=
  match b.prev z with
  | some j => some (x,j)
  | none => pairOpt (a.prev x) (b.last (u z))

theorem stepPrev_spec (a : Jump s t) (b : Jump r u) (x : X) (z : Z) :
    Top (prodCode s r) (fun j => (t j.1,u j.2)=(t x,u z) ∧
      (prodCode s r j).val < (prodCode s r (x,z)).val) (stepPrev a b x z) := by
  have h := b.prev_spec z
  unfold stepPrev
  cases he : b.prev z with
  | some j =>
    rw [he] at h
    refine ⟨⟨Prod.ext rfl h.1.1,prod_lt.mpr (.inr ⟨rfl,h.1.2⟩)⟩,?_⟩
    rintro ⟨i,k⟩ ⟨ht,hl⟩
    refine prod_le.mpr ?_
    rcases prod_lt.mp hl with hh|⟨hi,hk⟩
    · exact .inl hh
    · exact .inr ⟨hi,h.2 k ⟨(Prod.mk.inj ht).2,hk⟩⟩
  | none =>
    rw [he] at h
    have hp : (fun j : X × Z => (t j.1,u j.2)=(t x,u z) ∧
        (prodCode s r j).val < (prodCode s r (x,z)).val) =
        (fun j => (t j.1=t x ∧ (s j.1).val < (s x).val) ∧ u j.2=u z) := by
      funext ⟨i,k⟩
      simp only [Prod.mk.injEq,prod_lt]
      exact propext ⟨fun ⟨⟨hi,hk⟩,hl⟩ =>
        ⟨⟨hi,hl.resolve_right (fun v => h k ⟨hk,v.2⟩)⟩,hk⟩,
        fun ⟨⟨hi,hl⟩,hk⟩ => ⟨⟨hi,hk⟩,.inl hl⟩⟩
    rw [hp]
    exact pair_top (a.prev_spec x) (b.last_spec (u z))

def Jump.prod (a : Jump s t) (b : Jump r u) :
    Jump (prodCode s r) (fun j => (t j.1,u j.2)) where
  prev x := stepPrev a b x.1 x.2
  last y := pairOpt (a.last y.1) (b.last y.2)
  prev_spec x := stepPrev_spec a b x.1 x.2
  last_spec y := by
    simp only [Prod.ext_iff]
    exact pair_top (a.last_spec y.1) (b.last_spec y.2)

end BSV2.Appendix.Gen
