import BSV2.GenTickSpace
import BSV2.GenPad

/-! Relocate the active coordinates of a tape using a computable
extension of the requested injection. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

open Function

theorem Tape.borrow [Fact (1<b)] {r : ∀ x, I x ↪ J x}
    (h : Tape U E n (fun x => onEmbed (r x) (F x)))
    (hr : D.Sends U (fun x => r x)) :
    Room D E n U.size F := by
  intro K V hv s hs
  obtain ⟨a,ha,he⟩ := hr.pad (r:=r) (s:=s) hs hv
  apply (h.embedded (r:=a) ha).congr
  intro x y v
  have e : (r x).trans (a x)=s x := Embedding.ext (he x)
  rw [nested,e]

section
variable {X Y Z T : Type}

def rowSlot (X : Type) (r : Y ↪ Z) : X × Y ↪ X × Z where
  toFun i := (i.1,r i.2)
  inj' _ _ h := Prod.ext (congrArg (fun v : X × Z => v.1) h) (r.injective (congrArg (fun v : X × Z => v.2) h))

theorem copy_slot (X : Type) (r : Y ↪ Z) (v : Endo T Y) :
    Sync.copies (X:=X) (onEmbed r v) = onEmbed (rowSlot X r) (Sync.copies v) := by
  funext a ⟨i,k⟩
  by_cases h : ∃ j, r j=k
  · obtain ⟨j,rfl⟩ := h
    change onEmbed r v (fun z => a (i,z)) (r j) =
      onEmbed (rowSlot X r) _ a (rowSlot X r (i,j))
    rw [embed_at,embed_at]
    rfl
  change onEmbed r v (fun z => a (i,z)) k = _
  rw [embed_off _ _ _ (not_exists.mp h),embed_off]
  exact fun u e => h ⟨u.2,congrArg Prod.snd e⟩

end

theorem Room.copies [Fact (1<b)] (h : Room D E n (fun x => 16*D.size x) F)
    (U : Book Γ J) : Room (U.prod D) E n (fun x => U.size x*(16*D.size x))
      (fun x => Sync.copies (X:=J x) (F x)) := by
  let R : Book Γ (fun _ => Fin 16) := Book.fixed 16
  let W := R.prod D
  let r (x : A) : I x ↪ Fin 16 × I x := fibre 0
  have hr : D.Sends W (fun x => r x) := by
    intro B Δ f t i hi
    have z : (R.scope t).Known (fun _ => 0) := Calc.const 0
    exact z.pair hi
  have u := (h W (fun _ => le_rfl) (r:=r) hr).copies U
  have hs : (U.prod D).Sends (U.prod W) (fun x => rowSlot (J x) (r x)) := by
    intro B Δ f t i hi
    have v : ((U.scope t).prod (D.scope t)).Known i := hi
    exact v.fst.pair (hr t v.snd)
  refine Tape.borrow (U:=U.prod W) (r:=fun x => rowSlot (J x) (r x)) ?_ hs
  exact u.congr fun x _ _ => by rw [copy_slot]

end BSV2.RAM.Gen
