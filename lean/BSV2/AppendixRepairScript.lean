import BSV2.AppendixSpectralScript

/-! Whole predictor, recovery and output as a single script. The copy
retaining the predicted rows is shared by the check and return stages. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K E X J D : Type} [CommRing K] [CommRing E] [Algebra K E]
  [Fintype X] [DecidableEq X] [Fintype J] [Fintype D]
  {l c M n m t : ℕ} [NeZero l] {F : Phase K l} {B : PowerVec K E c}
  {P : Spectrum F X M} {A : Input l M → Matrix J J E}

theorem check_script (B : PowerVec K E c) (H : Matrix D J E) (hs : Path F n P.S) :
    Built F B (I:=J) (O:=D) (X:=X)
      (fun f => forwardChecks (lifted P E f) H) (Fintype.card D*n) := by
  have h := (const_mix F B X H).seq (along_script (I:=D) B hs)
  rw [zero_add] at h
  exact h

theorem return_script (B : PowerVec K E c) (H : Matrix D J E) (hu : Path F n P.U) :
    Built F B (I:=D) (O:=J) (X:=X)
      (fun f => restoreRows (lifted P E f) H) (Fintype.card D*n) :=
  (along_script (I:=D) B hu).seq (const_mix F B X H.transpose)

theorem response_script (B : PowerVec K E c) (H : Matrix D J E)
    (R : Plane l M → Matrix D D E) (hs : Path F n P.S) :
    Built F B (I:=J ⊕ J) (O:=D) (X:=X)
      (fun f x => spectralResponse (lifted P E f) H R
        (fun y => x (Sum.inl y.1,y.2)) (fun y => x (Sum.inr y.1,y.2)))
      (Fintype.card D*n+Fintype.card D*n) := by
  have hy := (check_script B H hs).input (J:=J ⊕ J) Sum.inl
  have hx := ((check_script B H hs).input (J:=J ⊕ J) Sum.inr).seq
    (product_script F B D P.key)
  exact (hy.sub hx).seq (frequency_mixer F B P.key R)

theorem combine_script [DecidableEq J] (H : Matrix D J E)
    (hu : Path F n P.U) (hd : Built F B (action P A) m) (t : ℕ) :
    Built F B (I:=J ⊕ D) (O:=J) (X:=X)
      (fun f x => combineResult (lifted P E f) A H t
        (fun y => x (Sum.inl y.1,y.2)) (fun y => x (Sum.inr y.1,y.2)))
      (0+(Fintype.card D*n+t*m)+Fintype.card D*n) := by
  have hy := Built.copy F B X (I:=J ⊕ D) Sum.inl
  have hz := (return_script B H hu).input (J:=J ⊕ D) Sum.inr
  have ht := ((product_script F B D P.key).seq
    (return_script B H hu)).input (J:=J ⊕ D) Sum.inr
  rw [zero_add] at ht
  exact (hy.sub (hz.seq (hd.iterate t))).add ht

theorem repair_script [DecidableEq J] {H : Matrix D J E} {R : Plane l M → Matrix D D E}
    (hlaw : RepairLaw (mapPhase (algebraMap K E) F) A H R t)
    (hs : Path F n P.S) (hu : Path F n P.U) (hd : Built F B (action P A) m) :
    Built F B (I:=J) (O:=J) (X:=X)
      (fun f => along (lifted P E f).goal) (2*t*m+4*Fintype.card D*n) := by
  have h1 := (hd.iterate t).fork (Built.copy F B X (id : J → J))
  have h2 := (Built.copy F B X (I:=J ⊕ J) Sum.inl).fork (response_script B H R hs)
  have h3 := combine_script H hu hd t
  exact (((h1.seq h2).seq h3).congr
    (fun f x y => congrFun (restore_identity (lifted P E f) hlaw x) y)).mono
      (by ring_nf; exact le_rfl)

set_option synthInstance.maxSize 2048 in
theorem generate_kernel {b p ν a T : ℕ} [Fact l.Prime] [Fact p.Prime] [NeZero b] (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (P : Lift K (Rows l M b) b)
    (hM : 0 < M) (hm : (M:ZMod l)=1) (hb : span M+1 ≤ b)
    (ht : l*T % p^(ν+1+a) = 1) (t : ℕ) :
    Built F P.basis (X:=Universe l M a t) (I:=Streams l M a t b) (O:=Streams l M a t b)
      (fun f => along (Spectrum.extend (algebraMap K P.extension) (allKernel F M (Ambient l a t)) f))
      (calls l p ν M a t T b) := by
  obtain ⟨Q⟩ := plan_exists B hl hpl F P.phase (algebraMap K P.extension) hM hb P.sep
  let I := Ambient l a t
  let S := spectrum F M I hm
  have hmix := generate_pencil (t:=t) F B P.basis hm ht Q.mix
  have hc := repair_script (P:=S) (Q.law.copies (Names l a t))
    (path_full F M I) (path_back F M I) hmix
  refine hc.mono ?_
  rw [rows_card,Fintype.card_prod (Fin (checks l M b)) (Names l a t),Fintype.card_fin,
    label_card,aux_card]
  exact le_rfl

end BSV2.Appendix.Gen
