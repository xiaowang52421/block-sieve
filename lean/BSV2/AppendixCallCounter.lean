import BSV2.AppendixCursorExecution

/-!
One pass validates the entire tape and counts the calls. A successful
arithmetic pass returns one plus the true count, including zero calls.
-/
namespace BSV2.Appendix.Gen
open RAM
variable {K X : Type} [CommRing K] {s : X → Mem}
  {D O I : X → Type} [∀ x, Fintype (D x)] {l q : ℕ} {o n b : X → ℕ}
  {r : K ≃ Fin q} {a : ∀ x, D x ≃ Fin (Fintype.card (D x))}
  {e : ∀ x, I x ≃ Fin (n x)} {w : ∀ x, O x ≃ Fin (o x)}
  {M : ∀ x, Driver K (D x) l (O x)}

section Parse
variable [NeZero l] [DecidableEq K] [∀ x, DecidableEq (D x)]
  {k : ∀ x, Fin (tapeWidth q (Fintype.card (D x)) l (n x) (o x) (b x))}

theorem Streams.traverse (h : Streams s r a w M) (e : ∀ x, I x ≃ Fin (n x))
    (hn : Can s n) (hb : Can s b) (hk : Can s (fun x => (k x).val))
    (u : ∀ x, (M x).Data (I x)) (hu : Can s (fun x => (M x).encode (e x) (u x))) :
    Can s (fun x => tagged ((parseScript l r (a x) (w x) (b x) (e x) (k x)).map
      (fun P => (M x).run P (u x)))) := by
  let S := fun x => (⟨I x,n x,e x,b x,k x,some (u x)⟩ :
    Driver.Cursor (M x) q (o x))
  have hs : AtState s S := ⟨hb,hn,hk,hu.add (.const 1)⟩
  exact h.execute hs

theorem Streams.success (h : Streams s r a w M) (e : ∀ x, I x ≃ Fin (n x))
    (hn : Can s n) (hb : Can s b) (hk : Can s (fun x => (k x).val))
    {P : ∀ x, Script K (D x) l (I x) (O x)}
    (he : ∀ x, parseScript l r (a x) (w x) (b x) (e x) (k x) = some (P x))
    (u : ∀ x, (M x).Data (I x)) (hu : Can s (fun x => (M x).encode (e x) (u x))) :
    Can s (fun x => (M x).run (P x) (u x)) :=
  ((h.traverse e hn hb hk u hu).sub (.const 1)).congr (fun x => by rw [he];rfl)

end Parse

def counter (K D : Type) [CommRing K] [Fintype D] (l : ℕ) (O : Type) :
    Driver K D l O where
  Data _ := ℕ
  encode _ z := z
  step g z := z+cost g
  finish _ z := z

theorem counter_run {U J V : Type} [Fintype U] (P : Script K U l J V) (z : ℕ) :
    (counter K U l V).run P z = z+P.calls := by
  induction P generalizing z with
  | done => rfl
  | put g P ih =>
    change (counter K U l _).run P (z+cost g) = z+(cost g+P.calls)
    rw [ih]
    exact Nat.add_assoc .. 

def draftCost {D : Type} [Fintype D] : Draft K D l → ℕ
  | .inr (.inr _) => 1
  | _ => 0

theorem erase_cost {U J : Type} [Fintype U] (g : Instr K U l J) :
    draftCost (eraseOp g.1) = cost g := by
  rcases g with ⟨(_|(_|_)),_,_⟩ <;> rfl

variable [NeZero l]

theorem Ready.calls {g : ∀ x, Instr K (D x) l (I x)}
    (h : Ready s r a e g) (hm : Can s (fun x => Fintype.card (D x))) :
    Can s (fun x => cost (g x)) := by
  refine (Given.draft (v:=fun x => draftCost (eraseOp (g x).1)) h.op hm ?_ ?_ ?_).congr
    (fun _ => erase_cost _)
  · intro Y t f _ p _ he;exact (Can.const 0).congr (fun y => by rw [he];rfl)
  · intro Y t f _ p _ he;exact (Can.const 0).congr (fun y => by rw [he];rfl)
  · intro Y t f _ p _ he;exact (Can.const 1).congr (fun y => by rw [he];rfl)

theorem counter_streams (r : K ≃ Fin q) (a : ∀ x, D x ≃ Fin (Fintype.card (D x)))
    (w : ∀ x, O x ≃ Fin (o x)) (hm : Can s (fun x => Fintype.card (D x))) (ho : Can s o) :
    Streams s r a w (fun x => counter K (D x) l (O x)) where
  alphabet := hm
  outSize := ho
  update := by
    intro Y t f p I n e g u _ hg hv
    exact Can.add (a:=u) hv (hg.calls (hm.scope p))
  read := by
    intro Y t f p I n e g u _ hg hv
    exact hv

end BSV2.Appendix.Gen
