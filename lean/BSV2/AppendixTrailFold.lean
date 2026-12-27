import BSV2.AppendixTrailAdvance

/-!
For each query, process validated suffixes in reverse order. The proof
is generic over the single-word result of the suffix query. The clock
includes re-reading the suffix code at every reverse step.
-/
namespace BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Frame X}
  {K : Type} [CommRing K] [DecidableEq K] {l q : ℕ} [NeZero l] {r : K ≃ Fin q}
  {A B : X → Type} [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
  {n : X → ℕ} {a : ∀ x, A x ≃ Fin (Fintype.card (A x))} {w : ∀ x, B x ≃ Fin (n x)}
  {S : ∀ x, Trail l r (a x) (w x)}


theorem OnTrail.fold (h : OnTrail Γ S) (v : ∀ x, Trail l r (a x) (w x) → ℕ)
    {u : X → ℕ} (hu : Wide Γ u)
    (hv : ∀ x i, i ≤ (S x).len → v x ((S x).advance i) ≤ u x)
    (done : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {T : ∀ y, Trail l r (a (f y)) (w (f y))}, OnTrail Δ T →
      (∀ y, (T y).len=0) → Quick Δ (fun y => v (f y) (T y)))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {T : ∀ y, Trail l r (a (f y)) (w (f y))}, OnTrail Δ T →
      ∀ hp : ∀ y, 0 < (T y).len,
      Quick Δ (fun y => v (f y) ((T y).next (hp y))) →
        Quick Δ (fun y => v (f y) (T y))) :
    Quick Γ (fun x => v x (S x)) := by
  let b := fun x i => v x ((S x).advance ((S x).len-i))
  have h0 := done (View.refl Γ) (h.advance h.len (fun _ => le_rfl))
    (fun x => by rw [Trail.advance_len,Nat.sub_self])
  refine (h.len.num.fold h.len.short b
    ⟨_,hu,fun x _ _ => hv x _ (Nat.sub_le _ _)⟩ h0 ?_).congr ?_
  · intro Y Δ f p i hi he hb
    have hn := h.len.scope p
    have ht := (h.scope p).advance (hn.sub (hi.add (.const 1))) (fun _ => Nat.sub_le _ _)
    refine step p ht (fun y => ?_) (hb.congr (fun y => ?_))
    · rw [Trail.advance_len];have := he y;omega
    · exact congrArg (v (f y)) ((S (f y)).backward (he y)).symm
  · intro x
    simp only [b,Nat.sub_self,Trail.advance]

section Table
variable {D O : Type} [Fintype D] [DecidableEq D]
  {o k : ℕ} {c : D ≃ Fin (Fintype.card D)} {e : O ≃ Fin o}

namespace Trail

def index (S : Trail l r c e) (k : ℕ) :=
  prodCode S.order (wordCode c k)

def block (S : Trail l r c e) (P : DAG K (Plane l k) (Plane l k)) :=
  S.script.table c P

def instr (S : Trail l r c e) (P : DAG K (Plane l k) (Plane l k)) (h : 0 < S.len) :=
  useGate c P (S.head h)

theorem block_step (S : Trail l r c e) (P : DAG K (Plane l k) (Plane l k)) (h : 0 < S.len) :
    S.block P = (S.instr P h).seq ((S.next h).block P) := by
  change S.script.table c P = (useGate c P (S.head h)).seq ((S.tail h).table c P)
  rw [(S.pieces h).1]
  rfl

theorem block_done (S : Trail l r c e) (P : DAG K (Plane l k) (Plane l k)) (h : S.len=0) :
    S.block P = DAG.wire (fun i => getWire (S.output h i.1) i.2) := by
  unfold block
  rw [(S.end_code h).1]
  rfl

theorem calls_le (S : Trail l r c e) : S.script.calls ≤ S.len := by
  suffices ∀ {I : Type} (u : Script K D l I O), u.calls ≤ u.size from this _
  clear S
  intro I u
  induction u with
  | done => exact le_rfl
  | put g T ih =>
    rw [Script.calls,Script.size,add_comm]
    apply Nat.add_le_add (ih (e:=e))
    rcases g with ⟨(_|(_|_)),_⟩ <;> simp [cost]

theorem block_le (S : Trail l r c e) (P : DAG K (Plane l k) (Plane l k)) :
    (S.block P).count ≤ S.len*(Fintype.card D)^k*(P.count+1) := by
  rw [Nat.mul_succ]
  exact (table_count c P S.script).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul S.calls_le
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) _))) le_rfl)

theorem block_safe (S : Trail l r c e) (F : Phase K l)
    {P : DAG K (Plane l k) (Plane l k)} (h : P.Good (dft F)) :
    (S.block P).Safe := (table_good F c h S.script).1

end Trail
end Table
end BSV2.Appendix.Gen.Emit
