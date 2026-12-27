import BSV2.RAMQuickPacked
import BSV2.RAMRowIndex

/-! A row-major two-dimensional write loop. Pair decomposition
is charged, including when the number of columns varies. -/
namespace BSV2.RAM.RowMem

theorem digit_split {m n : ℕ} (i : Fin m) (j : Fin n) :
    (digit i j).divNat=i ∧ (digit i j).modNat=j := by
  have e : digit i j = finProdFinEquiv (i,j) :=
    Fin.ext (by change i.val*n+j.val=j.val+n*i.val; ac_rfl)
  rw [e]
  have h := finProdFinEquiv.symm_apply_apply (i,j)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem digit_join {m n : ℕ} (i : Fin (m*n)) : digit i.divNat i.modNat=i :=
  Fin.ext (by change i.val/n*n+i.val%n=i.val; rw [mul_comm,Nat.div_add_mod])

end BSV2.RAM.RowMem

namespace BSV2.Appendix.Gen.Emit.Quick
variable {X : Type} {Γ : Frame X} {m n : X → ℕ} {i : ∀ x, Fin (m x*n x)}

theorem splitDigit (hi : Quick Γ (fun x => (i x).val)) (hn : Quick Γ n) :
    Quick Γ (fun x => (i x).divNat.val) ∧ Quick Γ (fun x => (i x).modNat.val) :=
  let hp x := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (i x).isLt)
  ⟨hi.quot hn hp,hi.rem hn hp⟩

end BSV2.Appendix.Gen.Emit.Quick

namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
variable {X : Type} {Γ : Frame X} {a m n L : X → ℕ} {b : ℕ} [NeZero b]

theorem Work.matrix {V : ∀ x, Fin (m x) → Fin (n x) → Planes.V b (L x)}
    (ha : Frozen Γ a) (hm : Quick Γ m) (hn : Frozen Γ n)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : ∀ y, Fin (m (f y))⦄ ⦃j : ∀ y, Fin (n (f y))⦄,
      Quick Δ (fun y => (i y).val) → Quick Δ (fun y => (j y).val) →
      (∀ y, Keeps (a (f y)) (m (f y)*n (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      PackedQuery Δ (fun y => V (f y) (i y) (j y))) :
    Work Γ (fun x => m x*n x) (fun x w => Keeps (a x) (m x*n x) (Γ.mem x) w ∧
      ∀ i j, Rep (V x i j) (w (a x+(i.val*n x+j.val)))) := by
  refine (Work.fill (F:=fun x u => Rep (V x u.divNat u.modNat)) ha (hm.mul hn.num) ?_).post ?_
  · intro Y Δ f p v cv hv H
    let u y : Fin (m (f y)*n (f y)) := ⟨v y,hv y⟩
    obtain ⟨ci,cj⟩ := cv.num.splitDigit (i:=u) (hn p)
    exact (h p ci cj (fun y => (H y).subset le_rfl (Nat.add_le_add_left (hv y).le _))).emit
  intro x w hw
  refine ⟨hw.1,fun i j => ?_⟩
  have g := hw.2 (digit i j)
  rw [(digit_split i j).1,(digit_split i j).2] at g
  exact g

end BSV2.RAM
