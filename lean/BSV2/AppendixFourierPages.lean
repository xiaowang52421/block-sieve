import BSV2.AppendixStock

/-!
Bottom-up generation by a fixed RAM command. Each loop writes one
Fourier table. Smaller widths are read from their actual memory pages.
All operations, including padding of every page, are in the clock.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {R : Type} [CommRing R] {A : Engine R}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {J : X → Job A}
  {i : X → ℕ}

def Complete (J : Job A) (m : Mem) := Stock J (widths J.k) m

theorem Parameters.fourier (h : Parameters Γ J) :
    Task Γ (fun x => (J x).scale) (fun x v =>
      Keeps (J x).t (space (J x).v (J x).k) (Γ.mem x) v ∧ Complete (J x) v) := by
  let I := fun x i v => Keeps (J x).t (space (J x).v (J x).k) (Γ.mem x) v ∧
    Stock (J x) i v
  refine Task.loop h.widths.num (fun x => (J x).scale_pos) (M:=fun x => (J x).scale)
    (fun x => (J x).scale_pos) ⟨_,h.widths.short,fun _ => (mul_comm ..).le⟩ I
    (fun _ => ⟨Keeps.refl _ _ _,fun _ he => (Nat.not_lt_zero _ he).elim⟩) ?_
  intro Y Δ f p i hi he hI
  refine ((h.scope p).write hi he (fun y => (hI y).2)).weaken ?_
  intro y w hw
  have hb := (J (f y)).within (he y)
  exact ⟨(hI y).1.trans (hw.1.subset hb.1 hb.2),((hI y).2.left hw.1).extend hw.2⟩

theorem Parameters.lookup (h : Parameters Γ J)
    (hs : ∀ x, Complete (J x) (Γ.mem x)) (hi : Brief Γ i)
    (he : ∀ x, i x ≤ ((J x).k+1)/2) :
    Indexed Γ A.coding (fun x => planeOrder A.radix (i x))
      (fun x => planeOrder A.radix (i x)) (fun x => (J x).table (i x)) :=
  h.read hi (fun x => Nat.lt_succ_of_le (he x))
    (fun x => hs x _ (Nat.lt_succ_of_le (he x)))

theorem fourier_command (A : Engine R) :
    ∃ (c : Cmd) (d : ℕ), ∀ (J : Job A) (m s : Mem), ∃ w,
      Cmd.Runs m (args s J.t J.v J.k J.code) (J.words^d)
        (J.scale*J.control^d) w c ∧
      Keeps J.t (space J.v J.k) m w ∧ Complete J w := by
  obtain ⟨c,d,h⟩ := (initial_ok A).fourier.uniform
  exact ⟨c,d,fun J m s => h (J,m,s)⟩

end BSV2.Appendix.Gen.Emit
