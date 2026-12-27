import BSV2.AppendixGridBack

/-! Persistent rank and inverse-rank tables shared by all data packs.
v is the bitmask base and a is the first new word. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Moves

def inverseAt (a N : ℕ) := a+N+1
def mapSize (N : ℕ) := 2*N+1

structure Mapping (D : Layout I) (m : Mem) (v a : ℕ) : Prop where
  mask : Mask D m v a
  ranks : Ranks D m a
  back : Back D m (inverseAt a (total I))

theorem Mapping.transfer (hx : Mapping D m v a)
    (hk : ∀ i < a+mapSize (total I), w i=m i) : Mapping D w v a := by
  unfold mapSize at hk
  refine ⟨hx.mask.transfer (fun i hi => hk _ (by omega)),
    hx.ranks.transfer (fun i hi => hk _ (by omega)),hx.back.transfer ?_⟩
  intro i hi
  unfold inverseAt at hi
  exact hk _ (by omega)

def mapRegs (s : Mem) (v a N : ℕ) := frame s [v,a,N]
def mapCode := Cmd.seq
  (.call [reg 0,reg 1,op .add (reg 2) (lit 1)] rankCode)
  (.call [reg 0,reg 1,op .add (op .add (reg 1) (reg 2)) (lit 1),reg 2] backCode)
def mapTime (N : ℕ) := 50+40*N

theorem map_ok (s : Mem) (hm : Mask D m v c) (hc : c ≤ a)
    (ha : a+mapSize (total I) ≤ B) :
    ∃ w, Cmd.Runs m (mapRegs s v a (total I)) B (mapTime (total I)) w mapCode ∧
      Keeps a (mapSize (total I)) m w ∧ Mapping D w v a := by
  let u := mapRegs s v a (total I)
  have hv := hm.room
  unfold mapSize at ha
  obtain ⟨z,h₁,k₁,y₁⟩ := rankCode_ok (B:=B) u hm hc (by omega : a+total I+1 ≤ B)
  have h₀ := (hm.extend hc).transfer (w:=z) (fun i hi => k₁ _ (Or.inl hi))
  obtain ⟨w,h₂,k₂,y₂⟩ := backCode_ok (B:=B) u h₀ y₁ le_rfl le_rfl (by omega)
  have h₃ (w : Mem) := Expr.slot_ok w 0 (s:=u) (x:=v) rfl (show v ≤ B by omega)
  have h₄ (w : Mem) := Expr.slot_ok w 1 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have h₅ (w : Mem) := Expr.slot_ok w 2 (s:=u) (x:=total I) rfl (show total I ≤ B by omega)
  have h₆ (w : Mem) := lit_ok w u (show 1 ≤ B by omega)
  have he := add_ok (h₅ m) (h₆ m) (by omega)
  have hf := add_ok (add_ok (h₄ z) (h₅ z) (by omega)) (h₆ z) (by omega)
  have hr₁ := Cmd.call_ok (.cons (h₃ m) (.cons (h₄ m) (.cons he .nil))) h₁
  have hr₂ := Cmd.call_ok (.cons (h₃ z) (.cons (h₄ z) (.cons hf (.cons (h₅ z) .nil)))) h₂
  refine ⟨w,(Cmd.seq_ok hr₁ hr₂).mono (by unfold mapTime rankTime backTime;omega),
    fun i hi => ?_,⟨h₀.transfer (fun i hi => k₂ i (Or.inl (by omega))),
      y₁.transfer (fun i hi => k₂ i (Or.inl hi)),y₂⟩⟩
  unfold mapSize at hi
  rw [k₂ _ (by omega),k₁ _ (by omega)]

end Moves
end BSV2.Appendix.Gen.Emit.Grid
