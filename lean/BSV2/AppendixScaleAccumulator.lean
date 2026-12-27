import BSV2.AppendixScaleDigits

/-! A one-lane accumulator for products of raw scalar factors. It is
initialized to 1, so inactive axes require no exceptional case. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}


def firstWord := branch (reg 0) (lit 1) (lit 2)
def identity := stream 1 0 firstWord

theorem unit_first (W : PowerVec (ZMod b) E U) (hu : 0<U) (i : Fin U) :
    W.encode 1 i=if i.val=0 then 1 else 0 := by
  simpa [PowerVec.encode,Fin.ext_iff] using W.unit i ⟨0,hu⟩

theorem identity_ok [Fact (1<b)] (W : PowerVec (ZMod b) E U) (hu : 0<U)
    (s m : Mem) (hh : h+U≤B) (hb : 2≤B) :
    ∃ v, Cmd.Runs m (frame s [U,h]) B (3+U*10) v identity ∧
      Keeps h U m v ∧ Vector v h (spread 1 (W.encode 1)) := by
  let g := frame s [U,h]
  refine vector_ok (s:=g) (d:=1) (n:=0) (t:=3) hh rfl rfl ?_
  intro i v _
  let z := push g i.val
  have hi := slot_ok v 0 (s:=z) (x:=i.val) rfl (show i.val≤B by omega)
  have he := uniform_rep 1 (W.encode 1 i)
  by_cases hz : i.val=0
  · have ht : uniform 1 (W.encode 1 i)=2 := by
      rw [unit_first W hu,ite_eq_left hz,uniform,place,ZMod.val_one]
      decide
    rw [ht] at he
    rw [hz] at hi
    exact ⟨_,no_ok hi _ (lit_ok v z hb),he⟩
  · have ht : uniform 1 (W.encode 1 i)=1 := by
      rw [unit_first W hu,ite_eq_right hz,uniform,place,ZMod.val_zero]
      decide
    rw [ht] at he
    exact ⟨_,yes_ok hi hz (lit_ok v z (show 1≤B by omega)) _,he⟩

def updateRegs (s : Mem) (U a d p u : ℕ) := frame s [U,a,d,p,u]
def after := op .add (reg 4) (reg 0)
def update (b l : ℕ) :=
  Cmd.seq (.call [lit 1,reg 0,reg 1,reg 2,reg 3,reg 4,after,lit 0] (constantCode b l))
    (.call [reg 0,op .add after (reg 0),reg 4] copyCode)
def updateTime (b U : ℕ) := 31+constTime b U+11*U

theorem update_ok [Fact (1<b)] {x y : E} (s : Mem) (hf : Fit b 1 B l (2*U))
    (ha : a+U≤u) (hd : d+U≤u) (hp : p+U≤u) (hh : u+U+constSize U≤B)
    (ht : Tables m a d U W.relation) (hx : Raw m p (W.encode x))
    (hy : Vector m u (spread 1 (W.encode y))) :
    ∃ v, Cmd.Runs m (updateRegs s U a d p u) B (updateTime b U) v (update b l) ∧
      Keeps u (U+constSize U) m v ∧ Vector v u (spread 1 (W.encode (x*y))) := by
  let g := updateRegs s U a d p u
  have hh' := hh
  unfold constSize extSize at hh'
  have env : Cell b 1 B l U a d p u (u+U) :=
    ⟨hf,by omega,by omega,by omega,le_rfl,by unfold extSize;omega⟩
  have hn := hf.arithmetic
  have c₀ := slot_ok m 0 (s:=g) (x:=U) rfl (show U≤B by omega)
  have c₁ := slot_ok m 1 (s:=g) (x:=a) rfl (show a≤B by omega)
  have c₂ := slot_ok m 2 (s:=g) (x:=d) rfl (show d≤B by omega)
  have c₃ := slot_ok m 3 (s:=g) (x:=p) rfl (show p≤B by omega)
  have c₄ := slot_ok m 4 (s:=g) (x:=u) rfl (show u≤B by omega)
  have hc := add_ok c₄ c₀ (by omega)
  obtain ⟨v,hv,hk,hxv⟩ := constant_ok env g false hh ht hx hy
  have r₁ := Cmd.call_ok (.cons (lit_ok m g (show 1≤B by omega))
    (.cons c₀ (.cons c₁ (.cons c₂ (.cons c₃ (.cons c₄ (.cons hc
      (.cons (lit_ok m g (Nat.zero_le B)) .nil)))))))) hv
  have v₀ := slot_ok v 0 (s:=g) (x:=U) rfl (show U≤B by omega)
  have v₄ := slot_ok v 4 (s:=g) (x:=u) rfl (show u≤B by omega)
  have f := add_ok (add_ok v₄ v₀ (by omega)) v₀ (by omega)
  obtain ⟨z,hz,kz,hy'⟩ := copy_ok (h:=u) g hf.space (by omega) (by omega)
    (Or.inr (by omega)) hxv
  have r₂ := Cmd.call_ok (.cons v₀ (.cons f (.cons v₄ .nil))) hz
  refine ⟨z,(Cmd.seq_ok r₁ r₂).mono (by unfold updateTime;omega),
    (hk.subset (by omega) (by omega)).trans (kz.subset le_rfl (by omega)),?_⟩
  have h : extensionResult W.relation false (spread 1 (W.encode x)) (spread 1 (W.encode y)) =
      spread 1 (W.encode (x*y)) := by
    funext j r
    have ht := lane_multiply W env.order (spread 1 (W.encode x)) (spread 1 (W.encode y)) r
    change _=W.encode (W.decode (W.encode x)*W.decode (W.encode y)) at ht
    rw [W.decode_encode,W.decode_encode] at ht
    exact congrFun ht j
  rwa [← h]

end BSV2.Appendix.Product.Machine.Scale
