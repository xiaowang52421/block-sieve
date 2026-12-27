import BSV2.AppendixIndexedEngine

/-!
The uniform generator contract. The only variable certificate input is
the code returned by the bounded search. The same fixed command works
at every successful stage and every width, on arbitrary prior memory.
This theorem charges the construction itself, separately from replay.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM RAM.Tape Tensor
variable {R : Type} [CommRing R] {A : Engine R}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {J : X → Job A}
  {i : X → ℕ}


def FinalPage (J : Job A) {b : ℕ} (s : R ≃ Fin b) (w : Mem) :=
  Stored s (cubeCode J.k) (cubeCode J.k) (A.selected J.j J.k) w J.t J.size

theorem Parameters.finish {b : ℕ} (h : Parameters Γ J)
    (hs : ∀ x, Complete (J x) (Γ.mem x)) (s : R ≃ Fin b) :
    Task Γ (fun x => (J x).scale) (fun x w =>
      Keeps (J x).t ((J x).size+1) (Γ.mem x) w ∧ FinalPage (J x) s w) := by
  refine Task.emit h.t h.size (fun x => (J x).scale_pos) h.pageCost
    (fun x => (J x).final_fit) ?_
  intro Y Δ f p hk
  exact (h.scope p).selected (fun y => Stock.right (hs (f y)) (hk y)) s

theorem Parameters.generate {b : ℕ} (h : Parameters Γ J) (s : R ≃ Fin b) :
    Task Γ (fun x => (J x).scale) (fun x w =>
      Keeps (J x).t (space (J x).v (J x).k) (Γ.mem x) w ∧ FinalPage (J x) s w) := by
  apply h.fourier.chain
  intro Y Δ f p hs
  refine ((h.scope p).finish (fun y => (hs y).2) s).weaken ?_
  intro y w hw
  exact ⟨(hs y).1.trans (hw.1.subset le_rfl (Nat.add_le_add_left (page_le ..) _)),hw.2⟩

theorem generate_command {b : ℕ} (A : Engine R) (e : R ≃ Fin b) :
    ∃ (c : Cmd) (d : ℕ), ∀ (J : Job A) (m s : Mem), ∃ w,
      Cmd.Runs m (args s J.t J.v J.k J.code) (J.words^d)
        (J.scale*J.control^d) w c ∧
      Keeps J.t (space J.v J.k) m w ∧ FinalPage J e w := by
  obtain ⟨c,d,h⟩ := ((initial_ok A).generate e).uniform
  exact ⟨c,d,fun J m s => h (J,m,s)⟩

theorem generator {b : ℕ} [NeZero b] (A : Engine (ZMod b)) :
    ∃ (c : Cmd) (d : ℕ), ∀ (m s : Mem) (t v k j : ℕ), 3 ≤ j → fee (A.code j) ≤ v →
      let P := A.selected j k
      ∃ w, Cmd.Runs m (args s t v k (A.code j)) (((t+2)*(v+k+2)*2^k)^d)
          (2^k*(v+k+2)^d) w c ∧
        Keeps t (space v k) m w ∧ w (t+span v k)=P.count ∧ 4*P.count+2^k ≤ span v k ∧
        Recorded w t (lower (cubeCode k) P) ∧
        Refs (cubeCode k) (cubeCode k) P w (t+4*P.count) ∧ P.Good (shearPower k) := by
  obtain ⟨c,d,h⟩ := generate_command A (digitEquiv b).symm
  refine ⟨c,d,fun m s t v k j hj hv => ?_⟩
  obtain ⟨w,hw,hk,hp⟩ := h ⟨t,v,k,j,hj,hv⟩ m s
  unfold FinalPage at hp
  exact ⟨w,hw,hk,hp.count,hp.fit,hp.recorded,hp.refs,(A.selected_correct hj hv k).1⟩

end BSV2.Appendix.Gen.Emit
