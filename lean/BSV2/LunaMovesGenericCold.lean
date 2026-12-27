import BSV2.LunaMovesGenericArgs
import BSV2.LunaSectionGenericProgram

/-! Cold execution with the supplied uniform generator. The width is
computed from the actual grid size, and the installed bank is reusable. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit Cost
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b G F V n k R L m₀ t c B l D j : ℕ} [NeZero b] {α : ℝ}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {C : Radix.Letters I} {T : ∀ i, Sync.Match (I i)}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E V}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}
variable {u s : Mem}

namespace Mode
variable (op : Mode) (U : Bank.UniformShear b α)

def genericCold : Cmd := .seq
  (.call [reg 14,reg 30,reg 4] U.genericPrep) (op.site b l U.driver)

theorem genericCold_ok [Fact (1<b)] [NeZero L] (s : Mem) (neg adj rev : Bool)
    (hN : 0 < total I) (hV : 0 < V) (hF : F ≤ total I)
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hbase : t+1+U.bankWords (Nat.log 2 (total I)) ≤ boardAt m₀ (2*c) t)
    (hcap : 3*Bank.size U.factor (Nat.log 2 (total I)) ≤ R)
    (hD : 0<D) (hj : j<G/D)
    (he : ell m₀ ≤ B) (hpre : 2*(total I+2) ≤ B)
    (hmem : t+1+U.bankWords (Nat.log 2 (total I)) ≤ B)
    (hceil : Bank.ceiling (t+1) U.factor (Nat.log 2 (total I)) U.degree ≤ B)
    (hroom : denseNeed (boardAt m₀ (2*c) t) b L G F (total I) V (2*n) k R (ell m₀) ≤ B)
    (hx : BareSeed W C T A (board (boardAt m₀ (2*c) t) G F (total I) V (2*n) k) F n u)
    (hm : ∀ i, Sync.run (A i) n=(M i).mulVec)
    (Y : Batch I b V k L) (hy : Groups (Radix.code C) u (dataAt m₀ (2*c) t) Y)
    (hgap : buf (boardAt m₀ (2*c) t) G F (total I) V n k R+k*(V*total I) ≤ dataAt m₀ (2*c) t)
    (hdata : dataAt m₀ (2*c) t+k*(V*total I) ≤ B) :
    let q : Call := ⟨m₀,R,t,L,G,F,total I,V,n,k,D,j,neg,adj,rev⟩
    let a := q.firstAt (2*c)
    let p₀ := q.arrayAt (2*c)
    let P := U.plan t (Nat.log 2 (total I))
    ∃ v, Cmd.Runs u (frame s (q.args (2*c))) B
        (6+U.prepTime (Nat.log 2 (total I))+
          (siteOverhead k (total I) V+tagTime n+
            op.measured P A (weights T neg) a F V n k D j (ell m₀)))
        v (op.genericCold (l:=l) U) ∧
      Untouched t (p₀+k*(V*total I)) u v ∧
      (∀ i, P.stop ≤ i → i < (q.layout (2*c)).ports.input → v i=u i) ∧
      Resident P W C T A (q.layout (2*c)) F n v ∧
      Groups (Radix.code C) v p₀ (op.apply W M (weights T neg) (chunk G D j) (ell m₀) adj rev Y) := by
  let q : Call := ⟨m₀,R,t,L,G,F,total I,V,n,k,D,j,neg,adj,rev⟩
  let a := boardAt m₀ (2*c) t
  let p₀ := dataAt m₀ (2*c) t
  let P := U.plan t (Nat.log 2 (total I))
  let w := board a G F (total I) V (2*n) k
  have hbase' : P.stop ≤ a := by
    change t+(1+U.bankWords _) ≤ _
    omega
  obtain ⟨z,hz,hzk,hr⟩ := U.genericPrep_ok (frame s (q.args (2*c))) u hN hpre hmem hceil
  have hc : Cmd.Runs u (frame s (q.args (2*c))) B
      (6+U.prepTime (Nat.log 2 (total I))) z
      (.call [reg 14,reg 30,reg 4] U.genericPrep) :=
    q.genericPrep_call (s:=s) (c:=2*c) (by change total I ≤ B; omega) he
      (by change t ≤ B; omega) hz
  have hzk' (i : ℕ) (hi : P.stop ≤ i) : z i=u i := by
    exact hzk i (Or.inr hi)
  have hx' := hx.above (v:=z) (fun i hi => hzk' i (hbase'.trans hi))
  have ha : a ≤ w.ports.input := (board_memory a G F (total I) V (2*n) k R).1
  have hwi : w.ports.input ≤ w.mirror := Nat.le_add_right ..
  have hwb : w.mirror ≤ buf a G F (total I) V n k R :=
    (board_memory a G F (total I) V (2*n) k R).2.2
  have hwp : w.mirror ≤ p₀ := hwb.trans ((Nat.le_add_right ..).trans hgap)
  have hy' : Groups (Radix.code C) z p₀ Y :=
    hy.retain (fun i hi _ => hzk' i (hbase'.trans (ha.trans (hwi.trans (hwp.trans hi)))))
  have hcap' : Grid.Clock.capacity P (total I) R := by
    intro k' hk
    obtain ⟨h₁,h₂⟩ := U.capacity hr (N:=total I) le_rfl k' hk
    exact ⟨h₁,h₂.trans hcap⟩
  have h : Bounds P B L l a G F (total I) V n k R D j (ell m₀) :=
    ⟨hN,hV,hF,hl,hunit,hbase',hcap',hD,hj,U.sound _ _,hroom⟩
  obtain ⟨v,hv,hvk,hvr,hout⟩ := op.site_ok (push s R) neg adj rev h hr hx' hm Y hy' hgap hdata
  have heq := Call.generic_args_eq U q s (2*c)
  refine ⟨v,?_,?_,?_,hvr,hout⟩
  · rw [heq]
    exact Cmd.seq_ok hc hv
  · intro i hi
    have hsmall : t ≤ w.ports.input := by
      have ht : t ≤ P.stop := by change t ≤ t+(1+U.bankWords _); omega
      exact ht.trans (hbase'.trans ha)
    have hlarge : P.stop ≤ p₀+k*(V*total I) :=
      (hbase'.trans (ha.trans (hwi.trans hwp))).trans (Nat.le_add_right ..)
    have hzv := hvk i (hi.imp_left (fun hj => hj.trans_le hsmall))
    exact hzv.trans (hzk i (hi.imp_right (fun hj => hlarge.trans hj)))
  · intro i hi hu
    exact (hvk i (Or.inl hu)).trans (hzk' i hi)

end Mode
end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice
