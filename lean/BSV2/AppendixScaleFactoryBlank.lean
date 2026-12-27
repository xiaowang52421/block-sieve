import BSV2.AppendixScaleFactoryCommonBank

/-! Zeroing is a bit-plane broadcast, not a raw zero store. The count
multiplies the number of groups first, so even an empty batch fits. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g p₀ : ℕ}

def clearSize := op .mul (op .mul (reg 11) (reg 0)) (reg 14)
def blank := Cmd.save clearSize (stream 25 0 (broadcast 3 (lit 0)))
def blankTime (N U k : ℕ) := 9+k*(U*N)*17

omit [∀ i, DecidableEq (I i)] in
theorem blank_ok [NeZero b] (s : Mem) (rev : Bool)
    (hr : RouteRoom P d B L l G F (total I) S.card U n u z f R k p₀)
    (C : Radix.Letters I) (m : Mem) :
    ∃ v, Cmd.Runs m (bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U n)
        B (blankTime (total I) U k) v blank ∧
      Keeps p₀ (k*(U*total I)) m v ∧
      Transit.WholeData C v p₀ (0 : Fin k → Address I × Fin U → V b L) := by
  let g := bootRegs (push s p₀) d (replay P L u z f rev k) G F (total I) U n
  have h := hr.startup.full.map.ready
  have hf := h.batch.fit.space
  have hn := h.build.size
  have hw := hr.array
  obtain ⟨hi,hq,he,ha,hd,hz,hf'⟩ := hr.startup.bounds
  have hu : U≤B := by omega
  have hk : k*U*total I≤B := by rw [Nat.mul_assoc];omega
  have hc : Runs m g B 5 (k*(U*total I)) clearSize := by
    rw [← Nat.mul_assoc]
    exact mul_ok (mul_ok (slot_ok m 11 rfl h.batch.count) (slot_ok m 0 rfl hu)
      ((Nat.le_mul_of_pos_right _ hn).trans hk)) (slot_ok m 14 rfl h.build.full) hk
  let q := push g (k*(U*total I))
  have step (i : ℕ) (w : Mem) :
      Runs w (push q i) B 10 (uniform L (0:ZMod b)) (broadcast 3 (lit 0)) := by
    have cz : Runs w (push q i) B 1 (0:ZMod b).val (lit 0) := by
      rw [ZMod.val_zero];exact lit_ok w _ (Nat.zero_le _)
    exact broadcast_ok hf rfl cz
  obtain ⟨v,hv,hkeep,hval⟩ := stream_data (s:=q) (i:=25) (j:=0) hw rfl rfl
    (fun _ => uniform L (0:ZMod b)) (fun i _ w _ _ => step i w)
  refine ⟨v,(Cmd.save_ok hc hv).mono (by unfold blankTime;omega),hkeep,?_⟩
  apply Transit.whole_iff.mpr
  intro i x j
  have hlt := (Transit.dense_bounds C p₀ i x j).2
  unfold Transit.dense at hlt ⊢
  rw [hval _ (Nat.lt_of_add_lt_add_left hlt)]
  exact uniform_rep L 0

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

