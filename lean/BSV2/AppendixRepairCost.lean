import BSV2.AppendixRecover

/-!
Gate-realizable syndrome repair. Two forward and two inverse transforms
are run for each check row. The predicted rows and the recovered checks are
each computed once and then reused through retaining wires.
-/
namespace BSV2.Appendix
open Matrix Finset
variable {K E X J D : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l v M m n c t : ℕ} [NeZero l] {F : Phase K l} {B : PowerVec K E c}
  {I O : ℕ → Type}

theorem Can.iterate {g : Family I I E} (h : Can F B v g m) (t : ℕ) :
    Can F B v (I:=I) (O:=I) (fun f => (g f)^[t]) (t*m) := by
  induction t with
  | zero =>
    rw [zero_mul]
    exact Can.copy F B v (I:=I) (J:=I) (fun _ => id)
  | succ t ih =>
    rw [Nat.succ_mul]
    exact (ih.seq h).congr fun f x y => congrFun (Function.iterate_succ_apply' (g f) t x).symm y

variable [Fintype X] [DecidableEq X] [Fintype J] [Fintype D]
  {P : Spectrum F X M} {A : Input l M → Matrix J J E}

abbrev lifted (P : Spectrum F X M) (E : Type) [CommRing E] [Algebra K E] (f : ℕ) :=
  P.lift (algebraMap K E) f

def action (P : Spectrum F X M) (A : Input l M → Matrix J J E) :
    Family (Batch J X) (Batch J X) E := fun f => drive (lifted P E f).op A

omit [Fintype J] [Fintype D] [DecidableEq X] in
theorem can_along (B : PowerVec K E c) (J : Type) [Fintype J] {Q : Matrix X X K}
    (hQ : Fast F (Fintype.card X) n Q) :
    Can F B (Fintype.card X) (I:=Batch J X) (O:=Batch J X)
      (fun f => along (Spectrum.extend (algebraMap K E) Q f)) (Fintype.card J*n) :=
  (hQ.can B).copies J

theorem can_checks (B : PowerVec K E c) (H : Matrix D J E)
    (hs : Fast F (Fintype.card X) n P.S) :
    Can F B (Fintype.card X) (I:=Batch J X) (O:=Batch D X)
      (fun f => forwardChecks (lifted P E f) H) (Fintype.card D*n) := by
  have h := (can_mix (X:=X) F B (fun _ _ => H)).seq (can_along B D hs)
  rw [zero_add] at h
  exact h

theorem can_return (B : PowerVec K E c) (H : Matrix D J E)
    (hu : Fast F (Fintype.card X) n P.U) :
    Can F B (Fintype.card X) (I:=Batch D X) (O:=Batch J X)
      (fun f => restoreRows (lifted P E f) H) (Fintype.card D*n) :=
  (can_along B D hu).seq (can_mix F B (fun _ _ => H.transpose))

theorem can_response (B : PowerVec K E c) (H : Matrix D J E)
    (R : Plane l M → Matrix D D E) (hs : Fast F (Fintype.card X) n P.S) :
    Can F B (Fintype.card X)
      (I:=fun f => Batch J X f ⊕ Batch J X f) (O:=Batch D X)
      (fun f x => spectralResponse (lifted P E f) H R (x ∘ Sum.inl) (x ∘ Sum.inr))
      (Fintype.card D*n+Fintype.card D*n) := by
  have hy := (can_checks B H hs).input (O:=fun f => Batch J X f ⊕ Batch J X f)
    (fun _ => Sum.inl)
  have hx := ((can_checks B H hs).input (O:=fun f => Batch J X f ⊕ Batch J X f)
    (fun _ => Sum.inr)).scale (batchSize D X)
      (fun f q => phaseProduct (mapPhase (algebraMap K E) F) ((lifted P E f).key q.2))
  exact (hy.sub hx (batchSize D X)).seq
    (can_mix F B (fun f => R ∘ (lifted P E f).key))

theorem can_combine (H : Matrix D J E)
    (hu : Fast F (Fintype.card X) n P.U)
    (hd : Can F B (Fintype.card X) (action P A) m) (t : ℕ) :
    Can F B (Fintype.card X) (I:=fun f => Batch J X f ⊕ Batch D X f) (O:=Batch J X)
      (fun f x => combineResult (lifted P E f) A H t (x ∘ Sum.inl) (x ∘ Sum.inr))
      (0 + (Fintype.card D*n+t*m) + Fintype.card D*n) := by
  let U := fun f => Batch J X f ⊕ Batch D X f
  have hy := Can.copy F B (Fintype.card X) (I:=U) (J:=Batch J X) (fun _ => Sum.inl)
  have hz := (can_return B H hu).input (O:=U) (fun _ => Sum.inr)
  have ht := ((Can.copy F B (Fintype.card X) (I:=U) (J:=Batch D X)
    (fun _ => Sum.inr)).scale (batchSize D X)
    (fun f q => phaseProduct (mapPhase (algebraMap K E) F) ((lifted P E f).key q.2))).seq
      (can_return B H hu)
  rw [zero_add] at ht
  exact (hy.sub (hz.seq (hd.iterate t)) (batchSize J X)).add ht (batchSize J X)

theorem repair_cost [DecidableEq J] {H : Matrix D J E} {R : Plane l M → Matrix D D E}
    (hlaw : RepairLaw (mapPhase (algebraMap K E) F) A H R t)
    (hs : Fast F (Fintype.card X) n P.S) (hu : Fast F (Fintype.card X) n P.U)
    (hd : Can F B (Fintype.card X) (action P A) m) :
    Can F B (Fintype.card X) (I:=Batch J X) (O:=Batch J X)
      (fun f => along (lifted P E f).goal) (2*t*m+4*Fintype.card D*n) := by
  have h1 := (hd.iterate t).fork
    (Can.copy F B (Fintype.card X) (I:=Batch J X) (J:=Batch J X) (fun _ => id))
  have h2 := (Can.copy F B (Fintype.card X) (I:=fun f => Batch J X f ⊕ Batch J X f)
    (J:=Batch J X) (fun _ => Sum.inl)).fork (can_response B H R hs)
  have h3 := can_combine H hu hd t
  exact (((h1.seq h2).seq h3).congr
    (fun f x y => congrFun (restore_identity (lifted P E f) hlaw x) y)).mono (by ring_nf; exact le_rfl)

end BSV2.Appendix
