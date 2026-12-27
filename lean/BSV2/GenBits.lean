import BSV2.GenWeightRun
import BSV2.RAMImage

/-! Generating one physical SIMD word by its lanes. The caller pays
for this loop, so its use is restricted to preparation of constants. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Planes
variable {A : Type} {Γ : Scope A} {n L : A → ℕ} {b : ℕ}
  {F : A → ℕ → Bool} {v : ∀ x, V b (L x)}

theorem Detect.nat {P : A → Prop} (h : Detect Γ P) {g : A → Bool}
    (he : ∀ x, g x=true ↔ P x) : Calc Γ (fun x => (g x).toNat) := by
  unfold Detect at h
  apply h.congr
  intro x
  rw [← he]
  cases g x <;> simp

theorem Calc.bits (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (hw : Wide Γ.toFrame (fun x => 2^n x))
    (h : ∀ {B : Type} {Δ : Scope B} {f : B → A}, Link Γ Δ f →
      ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y < n (f y)) →
        Calc Δ (fun y => (F (f y) (i y)).toNat)) :
    Calc Γ (fun x => Planes.bits (n x) (F x)) := by
  let G x i := Planes.bits i (fun j => F x (n x-i+j))
  have t : Calc Γ (fun x => G x (n x)) := by
    apply cn.loop (F:=G) hn hw (fun _ _ hi => (bits_lt ..).le.trans
      (Nat.pow_le_pow_right (by decide) hi)) (.const 0)
    intro B Δ f p i ci hi last
    have j := (cn.scope p).sub (ci.add (.const 1))
    have u := h p j (fun y => Nat.sub_lt (Nat.zero_lt_of_lt (hi y)) (Nat.succ_pos _))
    apply (((Calc.const 2).mul last).add u).congr
    intro y
    rw [show G (f y) (i y+1) =
      Planes.bits (i y+1) (fun k => F (f y) (n (f y)-(i y+1)+k)) from rfl,Planes.bits,Nat.bit_val]
    have eq k : n (f y)-(i y+1)+(k+1) = n (f y)-i y+k := by have := hi y; omega
    simp only [eq,G,Nat.add_zero]
  exact t.congr fun _ => by simp only [G,Nat.sub_self,Nat.zero_add]

theorem Calc.encode (cl : Calc Γ L) (hl : Short Γ.toFrame L) (hp : ∀ x, 0<L x)
    (hw : Wide Γ.toFrame (fun x => 2^(b*L x)))
    (h : ∀ {B : Type} {Δ : Scope B} {f : B → A}, Link Γ Δ f →
      ∀ {i : B → ℕ}, Calc Δ i → ∀ hi : ∀ y, i y < L (f y),
        Residue Δ (fun y => v (f y) ⟨i y,hi y⟩)) :
    Calc Γ (fun x => Planes.encode (v x)) := by
  unfold Planes.encode
  apply ((Calc.const b).mul cl).bits ((Bound.const b).mul hl) hw
  intro B Δ f p i ci _
  have j := ci.rem (cl.scope p) (fun y => hp (f y))
  have k := ci.quot (cl.scope p) (fun y => hp (f y))
  have hj y := Nat.mod_lt (i y) (hp (f y))
  apply ((h p j hj).val.test k).nat
  intro y
  simp only [hj y,↓reduceDIte,decide_eq_true_eq]

end BSV2.RAM.Gen
