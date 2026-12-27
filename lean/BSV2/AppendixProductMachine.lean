import BSV2.AppendixProductLoad

/-! Physical entry point. The result occupies the first Q*(2*U)
words of the arena. Outside it memory is exactly preserved. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

namespace Arena
variable [NeZero b] (env : Arena b L B Q U l h)
include env

omit [NeZero b] in
theorem load_ok (s : Mem) (src : Sources B Q U h a d)
    (hx : Stored m a Q U X) (hy : Stored m d Q U Y) :
    ∃ v, Cmd.Runs m (coreRegs (regs s L Q U a d h) L Q U h) B (loadTime Q U) v loadInputs ∧
      Keeps h (storage Q U) m v ∧ Inputs v h Q U Q U X Y := by
  let g := coreRegs (regs s L Q U a d h) L Q U h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := env.bounds
  obtain ⟨hq,hu,_,_,hl,hr⟩ := env.capacity env.start
  have h₆ := src.first
  have h₇ := src.second
  have f : Args m g B 8 [left h Q U,Q,U,a] [reg 4,reg 1,reg 2,reg 11] :=
    .cons (slot_ok m 4 (s:=g) (x:=left h Q U) rfl (by omega)) (.cons (slot_ok m 1 rfl hq)
      (.cons (slot_ok m 2 rfl hu) (.cons (slot_ok m 11 (x:=a) rfl (by omega)) .nil)))
  obtain ⟨v,hv,hkv,hxv⟩ := blit_ok g env.space hx h₆
    ((hl.trans h₃).trans (by omega)) src.copyLeft env.order hu
  have hy' := hy.transfer hkv src.keepRight
  have g' : Args v g B 8 [right h Q U,Q,U,d] [reg 5,reg 1,reg 2,reg 12] :=
    .cons (slot_ok v 5 (s:=g) (x:=right h Q U) rfl (by omega)) (.cons (slot_ok v 1 rfl hq)
      (.cons (slot_ok v 2 rfl hu) (.cons (slot_ok v 12 (x:=d) rfl (by omega)) .nil)))
  obtain ⟨z,hz,hkz,hyz⟩ := blit_ok g env.space hy' h₇
    (hr.trans (by omega)) src.copyRight env.order hu
  have hrun := Cmd.seq_ok (Cmd.call_ok f hv) (Cmd.call_ok g' hz)
  exact ⟨z,hrun.mono (by unfold loadTime;exact le_of_eq (by ring)),
    (hkv.subset h₁ (by omega)).trans (hkz.subset (by omega) (by omega)),
    hxv.transfer hkz (Or.inl hl),hyz⟩

theorem product_ok [Nontrivial (V b L)] (s : Mem) (ξ : ZMod b) (hz : ξ*(l:ZMod b)=1)
    (src : Sources B Q U h a d) (hx : Stored m a Q U X) (hy : Stored m d Q U Y) :
    ∃ v, Cmd.Runs m (regs s L Q U a d h) B (time b l Q U) v (product ξ l) ∧
      Keeps h (storage Q U) m v ∧ Stored v h Q (2*U) (convolve U X Y) := by
  obtain ⟨v,hv,hkv,hi⟩ := env.load_ok s src hx hy
  obtain ⟨z,hr,hkz,ho⟩ := env.core_ok (regs s L Q U a d h) ξ hz hi
  have ht := Cmd.call_ok (env.arguments_ok s m a d) (Cmd.seq_ok hv hr)
  exact ⟨z,ht.mono (by unfold time;omega),hkv.trans hkz,ho⟩

end Arena

end BSV2.Appendix.Product.Machine
