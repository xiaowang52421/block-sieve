import BSV2.AppendixEndpoint

/-!
Joining the predictor, the labelled rectangular routes, and the complete
operator. The following cost counts axis calls, without a recursive bound
on an individual axis yet.
-/
set_option synthInstance.maxSize 2048
namespace BSV2.Appendix
open Finset Matrix
variable {K E J : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l p ν M b c t a T : ℕ} [hlp : Fact l.Prime] [hpp : Fact p.Prime]

abbrev Ambient (l a t : ℕ) := Aux l (l*a) t
abbrev Names (l a t : ℕ) := Label (l*a) t
abbrev Universe (l M a t : ℕ) := Frame l M (Ambient l a t)
abbrev Streams (l M a t b : ℕ) := Rows l M b × Names l a t

def dimensions (l M a t : ℕ) := frameDim M (auxDim l (l*a) t)

noncomputable def streamCount (l M a t b : ℕ) :=
  rowCount l M b * (2^t)^(l*a)

noncomputable def calls (l p ν M a t T b : ℕ) :=
  2*(b*powerExp p l ν)*routeCount l M (l*a) t T a (rowCount l M b)
    (2*(auxDim l (l*a) t+1)) +
    4*(checks l M b*(2^t)^(l*a))*dimensions l M a t

theorem streams_card [NeZero b] :
    Fintype.card (Streams l M a t b) = streamCount l M a t b := by
  rw [Fintype.card_prod,rows_card,label_card,streamCount]

theorem universe_card : Fintype.card (Universe l M a t) = l^dimensions l M a t := by
  rw [frame_card,aux_card,dimensions]

theorem concrete_pencil [Fintype J] (F : Phase K l) (B : LocalData K p ν)
    (P : PowerVec K E c) (hm : (M:ZMod l)=1) (ht : l*T % p^(ν+1+a) = 1)
    (W : Input l M → Matrix J J E) :
    Can F P (Fintype.card (Universe l M a t))
      (action (spectrum F M (Ambient l a t) hm) (fun u => copies (Names l a t) (W u)))
      (routeCount l M (l*a) t T a (Fintype.card J) (2*(Fintype.card (Ambient l a t)+1))) := by
  let C := fun (u : Input l M) (v w : Names l a t) => cross F (probe l v) (probe l w) u
  have hp := probe_isotropic (a:=a) (t:=t) hlp.out.two_le
  exact pencil_cost (spectrum F M (Ambient l a t) hm) P hpp.out B.nilpotent ht (C:=C)
    (fun u w => cross_same F (hp w) u)
    (common_cross F _ (probe l))
    (fun r x => Classical.choice (shared_all F _ (probe l) hp (high_orthogonal K T a r) x)) W

theorem concrete_kernel [NeZero b] (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (P : Lift K (Rows l M b) b)
    (hM : 0 < M) (hm : (M:ZMod l)=1) (hb : span M+1 ≤ b)
    (ht : l*T % p^(ν+1+a) = 1) (t : ℕ) :
    Can F P.basis (Fintype.card (Universe l M a t))
      (I:=Batch (Streams l M a t b) (Universe l M a t))
      (O:=Batch (Streams l M a t b) (Universe l M a t))
      (fun f => along (Spectrum.extend (algebraMap K P.extension) (allKernel F M (Ambient l a t)) f))
      (calls l p ν M a t T b) := by
  obtain ⟨Q⟩ := plan_exists B hl hpl F P.phase (algebraMap K P.extension) hM hb P.sep
  let I := Ambient l a t
  let S := spectrum F M I hm
  have hmix := concrete_pencil (t:=t) F B P.basis hm ht Q.mix
  have hc := repair_cost (P:=S) (Q.law.copies (Names l a t))
    (fast_full F M I) (fast_back F M I) hmix
  refine hc.mono ?_
  rw [rows_card,Fintype.card_prod (Fin (checks l M b)) (Names l a t),Fintype.card_fin,
    label_card,aux_card]
  exact le_rfl

end BSV2.Appendix
