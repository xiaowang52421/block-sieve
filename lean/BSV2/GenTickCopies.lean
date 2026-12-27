import BSV2.GenTickTransport

/-! Many independent copies share one table generator. Addressing a
copy requires just a quotient and remainder in the two books. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

section
variable {X Y T : Type} [CommRing T]

def duplicate (X : Type) (p : Tick T Y) : Tick T (X × Y) :=
  (Tick.many (J:=X) (I:=fun _ => Y) (fun _ => p)).along (productOrder X Y)

omit [CommRing T] in
theorem duplicate_get (p : Tick T Y) (i : X × Y) :
    (duplicate X p).combine.get i = (p.combine.get i.2).map (Prod.mk i.1) := by
  change ((p.combine.get i.2).map (Sigma.mk (β:=fun _ : X => Y) i.1)).map
    (productOrder X Y) = _
  rw [Option.map_map]
  rfl

theorem duplicate_run (X : Type) (p : ℕ → Tick T Y) (d : ℕ) :
    Sync.run (fun i => duplicate X (p i)) d = copies (X:=X) (Sync.run p d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Sync.run,ih,Sync.run]
    funext a ⟨i,j⟩
    unfold duplicate
    rw [Function.comp_apply]
    change (Tick.along _ (productOrder X Y)).act _ (productOrder X Y ⟨i,j⟩) = _
    rw [Tick.act_along,Tick.act_many]
    rfl

end

theorem Tape.copies (h : Tape D E n F) (U : Book Γ J) :
    Tape (U.prod D) E n (fun x => Sync.copies (X:=J x) (F x)) := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨fun x a => duplicate (J x) (p x a),?_,fun x => ?_⟩
  · intro B Δ f t a ca ha i hi
    have h' : ((U.scope t).prod (D.scope t)).Known i := hi
    have v := hp t ca ha h'.snd
    refine ⟨h'.fst.pair v.source,v.scale,?_⟩
    have r : (D.scope t).Sends ((U.scope t).prod (D.scope t)) (fun y => Prod.mk (i y).1) :=
      fun _ _ _ u _ k => (h'.fst.scope u).pair k
    exact (v.link.map (r:=fun y => Prod.mk (i y).1) r).congr fun _ => (duplicate_get ..).symm
  rw [duplicate_run,ep]

end BSV2.RAM.Gen
