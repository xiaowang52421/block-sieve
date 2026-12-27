import BSV2.AppendixScaleTransitMain

/-! Preservation while staging the whole grid in the alternate packing. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}
open Grid.Clock (extent Rows)
open Grid.Clock.Mirror (weights)
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g : ℕ}
open Grid.Moves (inverseAt)
variable {p₀ : ℕ}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}

omit [∀ i, DecidableEq (I i)] in
theorem Query.retain {i : Fin G} {x : I i} (h : Query W C A d F t m i x)
    (hr : Grid.Clock.Radices I m d.radix F d.input) (ht : t<n)
    (hk : ∀ j < d.record G F U (2*n), v j=m j) : Query W C A d F t v i x := by
  have hi : (C i x).val<F := (C i x).isLt.trans_le (hr.bound i)
  have hslot := Grid.Moves.flat_lt i.isLt hi
  have he := Nat.mul_le_mul_right U (show i.val*F+(C i x).val+1≤G*F from hslot)
  rw [Nat.succ_mul] at he
  have h₁ := record_step d G F U (show 2*t<2*n by omega)
  have h₂ := record_step d G F U (show 2*t+1<2*n by omega)
  unfold width at h₁ h₂
  constructor
  · rw [hk _ (by unfold Ports.srcAt Ports.monoBase;omega)]
    exact h.source
  · intro j
    have hj := j.isLt
    rw [hk _ (by unfold Ports.scaleAt Ports.monoBase;omega)]
    exact h.scale j
  · rw [hk _ (by unfold Ports.linkAt Ports.shearBase;omega)]
    exact h.link

omit [∀ i, DecidableEq (I i)] in
theorem BareSeed.retain (hx : BareSeed W C T A (board a G F (total I) U (2*n) k) F n m)
    (hk : ∀ j < (board a G F (total I) U (2*n) k).mirror, v j=m j) :
    BareSeed W C T A (board a G F (total I) U (2*n) k) F n v := by
  let w := board a G F (total I) U (2*n) k
  have hlow : w.ports.input ≤ w.mirror := Nat.le_add_right ..
  have hf : w.ports.front+U≤w.ports.input := by simp only [w,board];omega
  refine ⟨hx.reference.transfer (fun j hj => hk j (hj.trans_le hlow)),fun j => ?_,
    fun t ht i x => (hx.query t ht i x).retain hx.reference.arities ht hk⟩
  have hj := j.isLt
  exact (hk (w.ports.front+j.val) (show w.ports.front+j.val<w.mirror by omega)).trans
    (hx.polynomial j)

def siteProgram (b l : ℕ) (driver : Bank.Driver) := Cmd.seq
  (.call [reg 14,reg 0,reg 33,reg 32,reg 11] Transit.exchange)
  (.seq (generated b l driver) (.call [reg 0,reg 14,reg 32,reg 33,reg 11] Transit.exchange))

def siteOverhead (k N U : ℕ) := 26+k*(60+38*(U*N))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
