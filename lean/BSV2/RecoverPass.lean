import BSV2.RecoverPlan

/-! The same collector computes either the product column or a
transpose with a different first scalar in each iteration. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Prefix (Input Table)
variable {n b S B i j k l : ℕ} {m : Mem} {F G X Y : ℕ → ZMod b}

theorem Space.pair_pass [NeZero b] (z : Space n b S B)
    (h : Stock m n S F G) (hx : Table m n (block n 9) X) (hy : Table m n (block n 10) Y)
    (hX : Bundle.SmallInput n X) (hY : Bundle.SmallInput n Y)
    (hi : i<64) (hj : j<64) (s : Mem) (upper : Bool) :
    ∃ u, Cmd.Runs m (env s n S i j) B (sweepTime n S) u (sweep false upper b 9 10) ∧
      Area n 11 m u ∧ (plan n S upper 9 10).Columns u (Sweep.column (fun _ => X) Y) ∧
      Result u n (block n 11) ((plan n S upper 9 10).returned (fun _ => X) Y) := by
  have H : (plan n S upper 9 10).Source false n (fun _ => X) Y m :=
    ⟨plan_pages h.ready upper 9 10,fun _ _ => ⟨gap_table n (by decide : 9<11),hx,hX⟩,
      hy,hY,h.trim⟩
  exact z.sweep_ok h.ready H (by decide) (by decide) hi hj s

theorem Space.pull_pass [NeZero b] (z : Space n b S B) (h : Stock m n S F G)
    (hx : Input m n (block n k) X) (hy : Table m n (block n l) (restrictSmall n Y))
    (hk : k<11) (hl : l<11) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S 0 0) B (sweepTime n S) u (sweep true false b k l) ∧
      Area n 11 m u ∧ Result u n (block n 11) (pull n.sqrt X Y) := by
  have H : (plan n S false k l).Source true n (fun v => atom (X v)) (restrictSmall n Y) m := by
    refine ⟨plan_pages h.ready _ _ _,?_,hy,restricted n Y,h.trim⟩
    intro v hv
    rw [low_interval] at hv
    exact ⟨X v,hx v hv,rfl⟩
  obtain ⟨u,U,hu,_,ht⟩ := z.sweep_ok h.ready H hk hl (by decide : 0<64) (by decide : 0<64) s
  refine ⟨u,U,hu,ht.clean,fun t h' => ?_⟩
  rw [ht.output t h',returned_pull X Y (low_interval ..) (mem_initial.mp h').1]

def preparePair (b : ℕ) := Cmd.seq masks (.seq (tables 7) (sweep false true b 9 10))
def prepareTime (n S : ℕ) := 20+2*fillTime n 13+tablesTime n+sweepTime n S

theorem Space.prepare_ok [NeZero b] (z : Space n b S B) (h : Stock m n S F G)
    (hi : i<64) (hj : j<64) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S i j) B (prepareTime n S) u (preparePair b) ∧
      Area n 7 m u ∧ Result u n (block n 11)
        (pairAt z.labels (mass n F) (mass n G) i j) := by
  obtain ⟨u,U,hu,hX,hY⟩ := z.masks_ok h hi hj s
  have h' := h.left z hu (by decide)
  obtain ⟨v,V,hv,hx,hy⟩ := z.tables_ok h'.ready hX hY (by decide) s i j
  have h'' := h'.left z hv (by decide)
  obtain ⟨q,Q,hq,_,ht⟩ := z.pair_pass h'' hx hy (mask_small z.labels _ i) (mask_small z.labels _ j) hi hj s true
  exact ⟨q,(Cmd.seq_ok U (Cmd.seq_ok V Q)).mono (by unfold prepareTime; omega),
    hu.next (hv.next hq (by decide) (by decide)) (by decide) (by decide),ht⟩

end BSV2.RAM.Recovery
