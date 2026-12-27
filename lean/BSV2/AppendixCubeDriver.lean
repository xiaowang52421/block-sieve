import BSV2.AppendixCubeViews

/-!
A common register and memory convention for both shear algorithms.
Only two pieces of syntax execute. Width limits, cost and storage
functions occur only in the proof. Reading the result is charged.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}

structure Driver where
  code : Cmd
  result : Expr

structure Plan (b : ℕ) where
  driver : Driver
  ready : Mem → Prop
  base : ℕ
  stop : ℕ
  cap : ℕ
  area : ℕ → ℕ
  time : ℕ → ℕ

structure Plan.Sound (P : Plan b) : Prop where
  stable : ∀ {m w : Mem} {a N : ℕ}, P.ready m → Keeps a N m w → P.stop ≤ a → P.ready w
  header : P.base ≤ P.stop
  size : ∀ k, 2^k ≤ P.area k
  run : ∀ {m : Mem} (s : Mem) {B L k d : ℕ} {x : BoolGrid k → V b L},
    P.ready m → k ≤ P.cap → Planes.Space b L B → 2 ≤ B →
    P.stop ≤ d → d+P.area k ≤ B → Loaded (cubeCode k) m d x →
    ∃ w r, Cmd.Runs m (runRegs s P.base k L d) B (P.time k) w P.driver.code ∧
      Keeps d (P.area k) m w ∧
      Expr.Runs w (runRegs s P.base k L d) B 114 r P.driver.result ∧
      d ≤ r ∧ r+2^k ≤ d+P.area k ∧ Loaded (cubeCode k) w r (transformed x)

def simple (b : ℕ) : Driver :=
  ⟨.call [.reg 2,axisExpr,.reg 0,.reg 1] (Cube.transform b),.reg 0⟩

def standard (b t K : ℕ) : Plan b where
  driver := simple b
  ready _ := True
  base := t
  stop := t
  cap := K
  area k := 2^k
  time k := 10+Cube.time b k

theorem standard_sound [NeZero b] (t K : ℕ) : (standard b t K).Sound := by
  refine ⟨fun _ _ _ => trivial,le_rfl,fun _ => le_rfl,?_⟩
  intro m s B L k d x _ _ hs hb _ hd hx
  change d+2^k ≤ B at hd
  have hl : 1 ≤ 2^k := Nat.one_le_two_pow
  have hr : Cube.Room b L k d B := ⟨hs,hd,hb⟩
  let u := runRegs s t k L d
  have hL := Nat.lt_two_pow_self.le.trans hs.span
  have hk := Expr.slot_ok m 2 (s:=u) (x:=k) rfl hr.height
  have ha : Args m u B 10 [k,2^k,d,L] [.reg 2,axisExpr,.reg 0,.reg 1] :=
    .cons hk (.cons (pow2_ok hk hr.n)
      (.cons (Expr.slot_ok m 0 (x:=d) rfl (by omega)) (.cons (Expr.slot_ok m 1 rfl hL) .nil)))
  have hp : Cube.Stored m d ((x ∘ swapOrder k) ∘ Cube.coords) := by
    intro i
    obtain ⟨y,rfl⟩ := (cubeCode k).surjective i
    rw [Function.comp_apply,Function.comp_apply,coords_code,swap_invol]
    exact hx y
  obtain ⟨w,hw,hk',ho⟩ := Cube.classical_shear hr u _ hp
  refine ⟨w,d,Cmd.call_ok ha hw,hk',
    (Expr.slot_ok w 0 (s:=u) (x:=d) rfl (by omega)).mono (by decide),le_rfl,le_rfl,?_⟩
  intro i
  have he := ho (cubeCode k i)
  dsimp only at he
  rw [coords_code] at he
  have ep : (fun l => shearPower k (fun y => (x ∘ swapOrder k) y l) (swapOrder k i)) =
      transformed x i := funext fun l => swap_shear (fun y => x y l) i
  rwa [ep] at he

def rapid {c : ℕ} (q : Part c) : Driver := ⟨run q,loadOutput q⟩

def optimized {c : ℕ} {A : Machines c} (D : Suite A) (q : Part c) (n S t : ℕ) :
    Plan (Part.modulus q) where
  driver := rapid q
  ready := Cache D n S t
  base := t
  stop := t+length c n S
  cap := width n S
  area k := need k (table D q n k).count
  time k := fastTime D q n k

attribute [local instance] part_ne

theorem optimized_sound {c : ℕ} {A : Machines c} (D : Suite A) (q : Part c) (n S t : ℕ) :
    (optimized D q n S t).Sound := by
  refine ⟨Cache.left D,Nat.le_add_right ..,fun k => ?_,?_⟩
  · have hl : 1 ≤ 2^k := Nat.one_le_two_pow
    simp only [optimized,need]
    omega
  intro m s B L k d x hp hk hs _ ht hd hx
  change Cache D n S t m at hp
  change t+length c n S ≤ d at ht
  change d+need k (table D q n k).count ≤ B at hd
  obtain ⟨w,hw,hf,hc,_,ho⟩ := hp.run s hk hs ht hd hx
  have hl : 1 ≤ 2^k := Nat.one_le_two_pow
  unfold need at hd
  have ha := hc.result s q (d:=d) (L:=L) (ht.trans (by omega)) hk
    (Nat.lt_two_pow_self.le.trans hs.span) (by unfold output endAt;omega)
  simp only [optimized]
  refine ⟨w,_,hw,hf.subset (by omega) ?_,ha,?_,?_,ho⟩ <;>
    simp only [need,output,endAt] <;> omega

end BSV2.Appendix.Gen.Emit.Bank
