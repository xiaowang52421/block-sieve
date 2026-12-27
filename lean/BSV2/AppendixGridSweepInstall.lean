import BSV2.AppendixGridSweepCost

/-! Extend a sparse ledger by the compact/full indexing maps, the
all-address mask and the first-phase ledger. All arrays are built by
the RAM program, and the rear ledger is preserved. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}
variable {J : Finset (Fin G)} {S : Finset (Address I)}
namespace Sweep
open Moves
variable {o₁ o₂ : ℕ} {f : ℕ}
variable {hs : eligible S Jᶜ}

def maskAt (a N : ℕ) := a+2*N+1
def start (a N : ℕ) := maskAt a N+N
def reserve (N : ℕ) := 12*N+7

theorem start_eq (a N : ℕ) : start a N+reserved N = a+reserve N := by
  unfold start maskAt reserved reserve
  omega

theorem entry_le (a N : ℕ) :
    start a N+storage N ≤ a+reserve N ∧ a+mapSize N ≤ a+reserve N := by
  rw [← start_eq]
  have := storage_le N
  unfold start maskAt mapSize
  omega

def ones := stream 0 1 (lit 1)
def onesTime (N : ℕ) := 3+8*N

theorem ones_ok (C : Radix.Letters I) (Q : Pairs I) (J : Finset (Fin G))
    (s m : Mem) (ha : a+total I ≤ B) (hb : 1 ≤ B) :
    ∃ w, Cmd.Runs m (frame s [a,total I]) B (onesTime (total I)) w ones ∧
      Keeps a (total I) m w ∧ Mask (front C Q J) w a (a+total I) := by
  let f := frame s [a,total I]
  obtain ⟨w,hw,hk,hv⟩ := stream_data (s:=f) (i:=0) (j:=1) ha rfl rfl
    (fun _ => 1) (fun _ _ w _ _ => lit_ok w _ hb)
  refine ⟨w,hw.mono (by unfold onesTime;omega),hk,le_rfl,fun x => ?_⟩
  rw [hv _ (show (front C Q J).siteKey x < total I from Fin.isLt _),ite_eq_left (show x ∈ (front C Q J).selected from mem_univ _)]

def installRegs (s : Mem) (h g v a N G : ℕ) := frame s [h,g,v,a,N,G]
def allIndex := op .add (op .add (reg 3) (op .mul (lit 2) (reg 4))) (lit 1)
def install := Cmd.seq (.call [reg 2,reg 3,reg 4] mapCode)
  (.seq (.call [allIndex,reg 4] ones)
    (.call [reg 0,reg 1,reg 5,allIndex,op .add allIndex (reg 4),reg 4] prepare))

def installTime (N G : ℕ) :=
  6+mapTime N+(10+onesTime N+(26+prepareTime N G))

theorem install_ok (s : Mem) (hx : Axes (front C Q J) m h g c)
    (hm : Mask (rear C Q hs) m v c) (hl : Ledger (rear C Q hs) m o₂)
    (hc : c ≤ a) (ho : o₂+storage (total I) ≤ a)
    (ha : a+reserve (total I) ≤ B) :
    ∃ w, Cmd.Runs m (installRegs s h g v a (total I) G) B
        (installTime (total I) G) w install ∧ Keeps a (reserve (total I)) m w ∧
      Stored C Q hs w (start a (total I)) o₂ v a := by
  let z := installRegs s h g v a (total I) G
  let y := maskAt a (total I)
  let o := start a (total I)
  have ht : o+reserved (total I) ≤ B := by rw [start_eq];exact ha
  have hy : a+mapSize (total I) = y := by unfold y maskAt mapSize;omega
  have he : o=y+total I := rfl
  have hh := hx.directory.frame
  have hg := hx.gates
  have hv := hm.room
  have hb : 2 ≤ B := by unfold reserve at ha;omega
  obtain ⟨m₁,r₁,k₁,y₁⟩ := map_ok (B:=B) z hm hc (by omega)
  obtain ⟨m₂,r₂,k₂,y₂⟩ := ones_ok C Q J z m₁ (a:=y) (B:=B) (by omega) (by omega)
  have hx₂ := hx.transfer (w:=m₂) (fun i hi => by
    rw [k₂ _ (Or.inl (by omega)),k₁ _ (Or.inl (hi.trans_le hc))])
  have hx₂' : Axes (front C Q J) m₂ h g o := by
    obtain ⟨⟨ha',hr,hs',ht'⟩,hg',he',hc'⟩ := hx₂
    have hx' : c ≤ o := by omega
    exact ⟨⟨ha'.trans hx',hr,hs',fun i => (ht' i).trans hx'⟩,hg'.trans hx',he',hc'⟩
  obtain ⟨w,r₃,k₃,y₃⟩ := prepare_ok z hx₂' y₂ le_rfl ht
  have s₀ := Expr.slot_ok m₂ 0 (s:=z) (x:=h) rfl (show h ≤ B by omega)
  have s₁ := Expr.slot_ok m₂ 1 (s:=z) (x:=g) rfl (show g ≤ B by omega)
  have s₂ := Expr.slot_ok m 2 (s:=z) (x:=v) rfl (show v ≤ B by omega)
  have s₃ (w : Mem) := Expr.slot_ok w 3 (s:=z) (x:=a) rfl (show a ≤ B by omega)
  have s₄ (w : Mem) := Expr.slot_ok w 4 (s:=z) (x:=total I) rfl (show total I ≤ B by omega)
  have s₅ := Expr.slot_ok m₂ 5 (s:=z) (x:=G) rfl (show G ≤ B by omega)
  have idx (w : Mem) : Runs w z B 7 y allIndex := by
    unfold y maskAt
    exact add_ok (add_ok (s₃ w) (mul_ok (lit_ok _ _ hb) (s₄ w) (by unfold reserve at ha;omega))
      (by unfold reserve at ha;omega)) (lit_ok _ _ (by omega)) (by unfold reserve at ha;omega)
  have idx' := add_ok (idx m₂) (s₄ m₂) (by omega)
  have a₁ := Cmd.call_ok (.cons s₂ (.cons (s₃ m) (.cons (s₄ m) .nil))) r₁
  have a₂ := Cmd.call_ok (.cons (idx m₁) (.cons (s₄ m₁) .nil)) r₂
  have a₃ := Cmd.call_ok (.cons s₀ (.cons s₁ (.cons s₅
    (.cons (idx m₂) (.cons idx' (.cons (s₄ m₂) .nil)))))) r₃
  have hk : Keeps a (reserve (total I)) m w := by
    intro i hi
    have hh' : o+reserved (total I) = a+reserve (total I) := start_eq ..
    rw [k₃ _ (by omega),k₂ _ (by omega),k₁ _ (by omega)]
  refine ⟨w,Cmd.seq_ok a₁ (Cmd.seq_ok a₂ a₃),hk,⟨y₃,hl.left hk ho,y₁.transfer ?_⟩⟩
  intro i hi
  rw [k₃ _ (Or.inl (by omega)),k₂ _ (Or.inl (by omega))]

end Sweep
end BSV2.Appendix.Gen.Emit.Grid
