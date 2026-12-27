import BSV2.AppendixBaseScripts

/-!
The row operations in a labelled pencil. Common kernels are called only
after pooling the sources. For the other rectangles, the two endpoint
programs are shared by all contributions in the middle.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K E X I J O A V : Type} [CommRing K] [CommRing E] [Algebra K E]
  [Fintype X] {l c d M : ℕ} {F : Phase K l} {B : PowerVec K E c}

theorem Built.rows [Fintype J] {g : BatchMap E X I J} {m : J → ℕ}
    (h : ∀ j, Built F B (I:=I) (O:=Unit) (X:=X) (fun f x y => g f x (j,y.2)) (m j)) :
    Built F B g (∑ j, m j) :=
  (Built.stack (p:=fun j f x (y : Batch Unit X f) => g f x (j,y.2)) (a:=m) h).post
    (fun j => (j,()))

theorem Built.free [Fintype J] {g : BatchMap E X I J}
    (h : ∀ j, Built F B (I:=I) (O:=Unit) (X:=X) (fun f x y => g f x (j,y.2)) 0) :
    Built F B g 0 := by simpa using rows (g:=g) (m:=fun _ => 0) h

theorem single_eval (B : PowerVec K E c) {D : Matrix X X K}
    (h : Path F d D) (i : I) :
    Built F B (I:=I) (O:=Unit) (X:=X) (fun f x y => evaluate D f (row x i) y.2) d := by
  have he := along_script (I:=Unit) B h
  rw [Fintype.card_unit,one_mul] at he
  exact he.input (fun _ => i)

theorem single_scaled (B : PowerVec K E c) {D : Matrix X X K}
    (h : Path F 0 D) (i : I) (a : E) :
    Built F B (I:=I) (O:=Unit) (X:=X) (fun f x y => a*evaluate D f (row x i) y.2) 0 :=
  (single_eval B h i).scale (fun _ => a)

theorem const_mix [Fintype I] [Fintype O] (F : Phase K l) (B : PowerVec K E c) (X : Type)
    [Fintype X] (H : Matrix O I E) :
    Built F B (I:=I) (O:=O) (X:=X) (fun _ => mix (fun _ => H)) 0 := by
  refine Built.free ?_
  intro j
  exact Built.sum_free (I:=I) (O:=Unit) (X:=X) (fun i _ x y => H j i*x (i,y.2))
    (fun i => (Built.copy F B X (fun _ : Unit => i)).scale (fun _ => H j i))

section
variable [Fintype V] [DecidableEq V]

theorem low_channel [NeZero l] (B : PowerVec K E c) [Fintype J]
    {C : Route X V K} (s : LowPaths F C d) (r : Rect K V) (W : Matrix J J E) (i : J) :
    Built F B (channel C r W i) d := by
  have h1 : Built F B (I:=J × V) (O:=Unit) (X:=X)
      (fun f x y => pool s.core.src r i f x y.2) 0 := by
    have h := Built.sum_free (I:=J × V) (O:=Unit) (X:=X)
      (fun v f x y => algebraMap K E (left r v)*evaluate (s.core.src v) f (row x (i,v)) y.2)
      (fun v => single_scaled B (s.src v) (i,v) _)
    exact h.congr fun _ _ _ => by simp only [pool,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h2 := single_eval B s.work ()
  have h3 : Built F B (I:=Unit) (O:=J × V) (X:=X)
      (fun f x => distribute s.core.dst r W i f (row x ())) 0 :=
    Built.free fun j => single_scaled B (s.dst j.2) () (algebraMap K E (right r j.2)*W j.1 i)
  rw [← zero_add d]
  exact ((h1.seq h2).seq h3).congr (common_eq s.core r W i)

theorem low_transmit [NeZero l] (B : PowerVec K E c) [Fintype J] [Fintype A]
    {C : A → Route X V K} (s : ∀ a, LowPaths F (C a) d)
    (r : Rect K V) (W : A → Matrix J J E) :
    Built F B (transmit C r W) (Fintype.card A*(Fintype.card J*d)) := by
  refine Built.sum_const (X:=X) (O:=J × V)
    (fun a f x p => ∑ i, channel (C a) r (W a) i f x p) ?_
  exact fun a => Built.sum_const (channel (C a) r (W a)) (fun i => low_channel B (s a) r (W a) i)

theorem path_endpoint (B : PowerVec K E c) (J : Type) [Fintype J]
    (S : Finset V) (U : V → Matrix X X K)
    (h : ∀ w, Path F (endpointWork S d w) (U w)) :
    Built F B (endpoint (A:=J) U) (Fintype.card J*(S.card*d)) := by
  have t := Built.rows (g:=endpoint (A:=J) U) (m:=fun j => endpointWork S d j.2)
    (fun j => single_eval B (h j.2) j)
  rw [Fintype.sum_prod_type] at t
  simp only [endpointWork_sum,Finset.sum_const,card_univ,smul_eq_mul] at t
  exact t

theorem free_channel (B : PowerVec K E c) [Fintype J]
    {C : Route X V K} (h : ∀ v w, Path F 0 (C v w))
    (r : Rect K V) (W : Matrix J J E) (i : J) :
    Built F B (channel C r W i) 0 := by
  refine Built.free ?_
  intro j
  exact Built.sum_free (I:=J × V) (O:=Unit) (X:=X)
    (fun v f x y => (algebraMap K E (r.entry v j.2)*W j.1 i) *
      evaluate (C v j.2) f (row x (i,v)) y.2) (fun v => single_scaled B (h v j.2) (i,v) _)

theorem high_transmit [NeZero l] (B : PowerVec K E c) [Fintype A] [Fintype J]
    {C : A → Route X V K} {r : Rect K V}
    (s : HighPaths F C r d) (W : A → Matrix J J E) :
    Built F B (transmit C r W) (Fintype.card J*((r.src.card+r.dst.card)*d)) := by
  have h1 := path_endpoint B J r.src s.core.src s.src
  have h2 : Built F B (transmit s.core.middle r W) 0 := by
    refine Built.sum_free (X:=X) (O:=J × V)
      (fun a f x p => ∑ i, channel (s.core.middle a) r (W a) i f x p) ?_
    exact fun a => Built.sum_free (channel (s.core.middle a) r (W a))
      (fun i => free_channel B (s.link a) r (W a) i)
  have h3 := path_endpoint B J r.dst s.core.dst s.dst
  exact (((h1.seq h2).seq h3).congr (shared_eq s.core W)).mono (by ring_nf;exact le_rfl)

theorem high_powers [NeZero l] (B : PowerVec K E c) [Fintype J] {C : Input l M → Route X V K}
    {r : Rect K V}
    (s : ∀ a : ZMod l, HighPaths F (fun j => C (j,a)) r d) (W : Input l M → Matrix J J E) :
    Built F B (transmit C r W) (l*(Fintype.card J*((r.src.card+r.dst.card)*d))) := by
  let g := fun a : ZMod l => transmit (fun j => C (j,a)) r (fun j => W (j,a))
  have h := Built.sum_const g (fun a => high_transmit B (s a) (fun j => W (j,a)))
  rw [ZMod.card] at h
  exact h.congr fun _ _ _ => by
    simp only [g,transmit,Fintype.sum_prod_type]
    rw [sum_comm]

end
end BSV2.Appendix.Gen
