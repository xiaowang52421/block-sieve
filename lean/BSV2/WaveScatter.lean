import BSV2.WaveAddresses

/-! Identifying the deposited and masked coordinates with the exact extension
vectors. Address collisions sum in the base ring, and cost one deposit per input. -/
namespace BSV2.Wave
open Finset FourierData
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {n S B : ℕ} {P : Layout S} (D : FourierData R E P) (A : Tags n S)

def send (hB : 0 < B) (x : Small n → R) : Site n P B → R :=
  deposit (site hB ∘ A.address P) x

def viewAt (hB : 0 < B) (x : Site n P B → R) (w : Fin (P.len n)) (p : Fin P.N × Fin P.e) :=
  x (site hB (p.1,w,p.2))

theorem view_send (hB : 0 < B) (x : Small n → R) (w : Fin (P.len n))
    (c : Fin P.N) (a : Fin P.e) :
    viewAt hB (send A hB x) w (c,a) = deposit (A.address P) x (c,w,a) := by
  simp only [viewAt,send,deposit,Function.comp_apply,(site_inj hB).eq_iff]

theorem mask_send (hB : 0 < B) (x : Small n → R) (w : Fin (P.len n)) :
    Row.pick (A.entries P (high w).val ×ˢ univ) (viewAt hB (send A hB x) w) =
      viewAt hB (send A hB x) w := by
  funext ⟨c,a⟩
  simp only [Row.pick,view_send,mem_product,mem_univ,and_true]
  split
  · rfl
  next h =>
    symm
    apply sum_eq_zero
    intro i _
    refine ite_eq_right fun he => h ?_
    have hi := A.hit P i
    rw [he] at hi
    exact hi

theorem encode_raw (x : Small n → R) (w : Fin (P.len n)) (c : Fin P.N) (a : Fin P.e) :
    D.coord a.val (D.raw (initial n.sqrt) A.label (offSmall x) w.val c.val) =
      deposit (A.address P) x (c,w,a) := by
  unfold raw deposit
  rw [map_sum,← sum_attach (initial n.sqrt)]
  refine sum_congr rfl fun i _ => ?_
  have ha := (A.address P i).2.2.isLt
  change P.a (A.label i.val) < P.e at ha
  have hx : offSmall x i.val = x i := by rw [offSmall,dite_eq_left i.property]
  simp only [apply_ite (D.coord a.val),map_zero,D.coordinate a.isLt ha,hx,Tags.address,Tags.column,
    Prod.mk.injEq,Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem unpack_send (hB : 0 < B) (x : Small n → R) (w : Fin (P.len n)) :
    (PowerVec.ofData D).unpack (viewAt hB (send A hB x) w) =
      fun c => D.raw (initial n.sqrt) A.label (offSmall x) w.val c.val := by
  funext c
  unfold PowerVec.unpack
  simp only [view_send,← encode_raw D]
  exact (PowerVec.ofData D).decode_encode _

theorem run_layer (hB : 0 < B) (x : Small n → R) (w : Fin (P.len n)) (k : Fin P.N)
    (a : Fin P.e) :
    maskedTransform (PowerVec.ofData D) D.F.forwardMatrix (A.entries P (high w).val)
      (viewAt hB (send A hB x) w) (k,a) = D.allWaves n A.label x (k,w,a) := by
  rw [maskedTransform,mask_send,PowerVec.expanded_action,unpack_send]
  simp only [Matrix.mulVec,dotProduct,Phase.forwardMatrix,Matrix.of_apply,allWaves,scanWord,
    series,sample,wave,Phase.forward,PowerVec.pack]
  rw [← Fin.sum_univ_eq_sum_range]

end BSV2.Wave
