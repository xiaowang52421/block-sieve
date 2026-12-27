import BSV2.GenUnitOps

/-! Numbering a varying finite set in a generator. Its size and
every index fit in a polynomial in the control base. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

structure Book (Γ : Scope A) (I : A → Type) where
  size : A → ℕ
  key : ∀ x, I x ≃ Fin (size x)
  count : Calc Γ size
  short : Short Γ.toFrame size

namespace Book

def fin (c : Calc Γ n) (h : Short Γ.toFrame n) : Book Γ (fun x => Fin (n x)) :=
  ⟨n,fun _ => Equiv.refl _,c,h⟩

def fixed (n : ℕ) : Book Γ (fun _ => Fin n) := fin (.const n) (.const n)

def scope (D : Book Γ I) (t : Link Γ Δ f) : Book Δ (fun y => I (f y)) :=
  ⟨fun y => D.size (f y),fun y => D.key (f y),D.count.scope t,t.short D.short⟩

def num (D : Book Γ I) (x : A) (i : I x) := (D.key x i).val

theorem num_lt (D : Book Γ I) (x : A) (i : I x) : D.num x i < D.size x :=
  (D.key x i).isLt

theorem num_inj (D : Book Γ I) (x : A) : Function.Injective (D.num x) :=
  fun _ _ e => (D.key x).injective (Fin.ext e)

theorem card (D : Book Γ I) (x : A) [Fintype (I x)] : Fintype.card (I x) = D.size x :=
  (Fintype.card_congr (D.key x)).trans (Fintype.card_fin _)

def Known (D : Book Γ I) (i : ∀ x, I x) := Calc Γ (fun x => D.num x (i x))

variable {D : Book Γ I} {i j : ∀ x, I x}

theorem Known.scope (h : D.Known i) (t : Link Γ Δ f) :
    (D.scope t).Known (fun y => i (f y)) := Calc.scope h t

theorem Known.calc (h : D.Known i) : Calc Γ (fun x => D.num x (i x)) := h

theorem index_short (D : Book Γ I) (i : ∀ x, I x) : Short Γ.toFrame (fun x => D.num x (i x)) :=
  D.short.mono fun x => (D.num_lt x _).le

theorem Known.congr (h : D.Known i) (e : ∀ x, i x=j x) : D.Known j :=
  (funext e : i=j) ▸ h

theorem Known.test (h : D.Known i) (k : D.Known j) : Detect Γ (fun x => i x=j x) :=
  (h.calc.test k.calc).congr fun x => (D.num_inj x).eq_iff

theorem decode (D : Book Γ I) (c : Calc Γ n) (h : ∀ x, n x<D.size x) :
    D.Known (fun x => (D.key x).symm ⟨n x,h x⟩) :=
  c.congr fun _ => by simp [num]

end Book

end BSV2.RAM.Gen
