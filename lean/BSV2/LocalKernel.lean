import BSV2.Adjoint

namespace BSV2
open Finset
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {c s l n S : ℕ}

abbrev Plane (s c : ℕ) := Fin s × Fin c

/-- The scalar local pipeline has a forward product and a transposed product.
The only varying values in the second stage are the pointwise multipliers. -/
structure LocalKernel (B : PowerVec R E c) (s : ℕ) where
  first : BiNet R (Plane s c) (Plane s c) (Plane (2*s) c)
  second : BiNet R (Plane (2*s) c) (Plane (2*s) c) (Plane (2*(2*s)) c)
  first_eq : first.run = B.bilift (linearProduct s)
  second_eq : second.run = B.bilift (linearProduct (2*s))

namespace LocalKernel
variable {B : PowerVec R E c} (K : LocalKernel B s)

noncomputable def act (x y : Plane s c → R) (w : Plane (2*(2*s)) c → R) :=
  PowerVec.crop (K.second.back (K.first.run x y) w)

noncomputable def gates := K.first.size + K.second.backSize

theorem act_spec (x y z : Plane s c → R) (w : Plane (2*(2*s)) c → R) :
    pairing z (K.act x y w) =
      pairing w (B.bilift (linearProduct (2*s)) (B.bilift (linearProduct s) x y)
        (B.pack (pad (B.unpack z)))) := by
  unfold act
  rw [← PowerVec.extend_pair,← BiNet.back_pair,K.second_eq,K.first_eq,
    PowerVec.pack_pad,pairing_swap]

/-- Run both tapes at once on an arbitrary family of frequency positions. -/
noncomputable def many {J : Type} (x y : Plane s c → J → R)
    (w : Plane (2*(2*s)) c → J → R) :=
  PowerVec.crop ((K.second.backNet.batch J).run ((K.first.batch J).run x y) w)

theorem many_spec {J : Type} (x y : Plane s c → J → R) (w : Plane (2*(2*s)) c → J → R)
    (j : J) (i : Plane s c) :
    K.many x y w i j =
      K.act (fun a => x a j) (fun a => y a j) (fun a => w a j) i := by
  simp only [many,act,PowerVec.crop,BiNet.batch_single,BiNet.backNet_run]

theorem many_gates (J : Type) :
    (K.first.batch J).size + (K.second.backNet.batch J).size = K.gates := by
  rw [BiNet.batch_size,BiNet.batch_size]
  rfl

theorem gates_bound {c₁ c₂ : ℕ} (h1 : K.first.size ≤ c₁) (h2 : K.second.size ≤ c₂) :
    K.gates ≤ c₁ + 2*c₂ + 4*s*c := by
  have h := K.second.back_bound
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  unfold gates
  nlinarith

end LocalKernel

namespace FourierData
variable {P : Layout S} (D : FourierData R E P)

noncomputable def adjRow (L : Labels n S) (K : LocalKernel (PowerVec.ofData D) (P.len n))
    (f g : ℕ → R) (k : ℕ) :=
  K.act (D.scanWord n L.A f k) (D.scanWord n L.A g k) (D.weight n k)

theorem adjRow_spec (L : Labels n S) (K : LocalKernel (PowerVec.ofData D) (P.len n))
    (f g z : ℕ → R) (hn : P.N < 2^H n) (k : Fin P.N) :
    pairing (D.scanWord n L.C z k.val) (D.adjRow L K f g k.val) =
      D.frequency L f g z k.val := by
  rw [adjRow, K.act_spec]
  exact D.local_correct L f g z hn k.isLt

end FourierData

namespace Short
open ShortCost

def extCost (l : ℕ) (hl : l=2 ∨ l=3) (s c : ℕ) :=
  work l 16000 hl (2*c*s) + 2*(s*c) + 2*s*(2*work l 16000 hl (2*c)+2*c)

theorem ext [Nontrivial R] (B : PowerVec R E c) (hc : 0 < c) (hl : l=2 ∨ l=3)
    (hu : IsUnit (l:R)) (s : ℕ) :
    Bilinear (B.bilift (linearProduct s)) (extCost l hl s c) :=
  Kronecker.cost B hc (short_bilinear hl hu le_rfl _) (short_bilinear hl hu le_rfl _)

def localCost (l : ℕ) (hl : l=2 ∨ l=3) (s c : ℕ) :=
  extCost l hl s c + 2*extCost l hl (2*s) c + 4*s*c

theorem local_kernel [Nontrivial R] (B : PowerVec R E c) (hc : 0 < c) (hl : l=2 ∨ l=3)
    (hu : IsUnit (l:R)) (s : ℕ) :
    ∃ K : LocalKernel B s, K.gates ≤ localCost l hl s c := by
  obtain ⟨P,hP,hp⟩ := ext B hc hl hu s
  obtain ⟨Q,hQ,hq⟩ := ext B hc hl hu (2*s)
  exact ⟨⟨P,Q,hP,hQ⟩,LocalKernel.gates_bound _ hp hq⟩

end Short
end BSV2

