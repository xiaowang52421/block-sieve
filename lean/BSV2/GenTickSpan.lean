import BSV2.GenTickBorrow
import BSV2.GenTickCycles

/-! A subinterval of the numbered fibres can be processed in
parallel without assuming that surrounding storage is empty. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

theorem Room.atLink [Fact (1<b)] (h : Room D E n (fun x => 16*D.size x) F) (t : Link Γ Δ f) :
    Room (D.scope t) (E.scope t) (fun y => n (f y)) (fun y => 16*D.size (f y))
      (fun y => F (f y)) := by
  let R : Book Γ (fun _ => Fin 16) := Book.fixed 16
  let W := R.prod D
  let r (x : A) : I x ↪ Fin 16 × I x := fibre 0
  have hr : D.Sends W (fun x => r x) := by
    intro B Δ f t i hi
    have z : (R.scope t).Known (fun _ => 0) := Calc.const 0
    exact z.pair hi
  exact Tape.borrow (U:=W.scope t) (r:=fun y => r (f y))
    ((h W (fun _ => le_rfl) (r:=r) hr).scope t) (hr.scope t)

section
variable {X T : Type} {k l a : ℕ}

def spanAt (X : Type) (a : ℕ) (le : a+k≤l) : Fin k × X ↪ Fin l × X where
  toFun v := (⟨a+v.1.val,by have := v.1.isLt; omega⟩,v.2)
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have e : a+i.val=a+j.val := congrArg (fun w : Fin l × X => w.1.val) h
    exact Prod.ext (Fin.ext (Nat.add_left_cancel e)) (congrArg (fun w : Fin l × X => w.2) h)

def firstRows (l d : ℕ) (v : Endo T X) : Endo T (Fin l × X) :=
  fun x i => if i.1.val<d then v (fun y => x (i.1,y)) i.2 else x i

theorem span_next (v : Endo T X) (le : a+k≤l) :
    firstRows l (a+k) v = onEmbed (spanAt X a le) (Sync.copies v) ∘ firstRows l a v := by
  funext x ⟨i,j⟩
  rw [Function.comp_apply]
  by_cases h : a ≤ i.val ∧ i.val<a+k
  · let w : Fin k := ⟨i.val-a,by omega⟩
    have e : i=⟨a+w.val,by have := w.isLt; omega⟩ := Fin.ext (Nat.add_sub_of_le h.1).symm
    rw [e]
    change _ = onEmbed (spanAt X a le) _ _ (spanAt X a le (w,j))
    rw [embed_at]
    let z : Fin l := ⟨a+w.val,by have := w.isLt; omega⟩
    change firstRows l (a+k) v x (z,j) = v (fun y => firstRows l a v x (z,y)) j
    simp [firstRows,z,w.isLt]
  rw [embed_off]
  · simp only [firstRows]
    split <;> split <;> first | rfl | omega
  intro u eu
  have he : a+u.1.val=i.val := congrArg (fun z : Fin l × X => z.1.val) eu
  have := u.1.isLt
  omega

end

end BSV2.RAM.Gen
