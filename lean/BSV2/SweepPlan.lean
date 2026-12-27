import BSV2.DirectTime

/-! A sweep over (lo, hi] uses one source of factor pages, immutable
operands, one reverse table, one column of outer coefficients and a
scratch interval shared by all products. -/
namespace BSV2.RAM.Packets

structure Sweep where
  lo : ℕ
  hi : ℕ
  d : ℕ
  x : ℕ
  y : ℕ
  a : ℕ
  r : ℕ
  o : ℕ
  w : ℕ

namespace Sweep
open Expr BSV2.Bundle Finset
open BSV2.Bundle renaming limit → packetLimit
open Prefix (capacity total Account)
variable {P : Sweep} {n b B v W k : ℕ} {m u : Mem} {mode : Bool}
  {F : ℕ → ℕ → ZMod b} {G : ℕ → ZMod b}

def interval (P : Sweep) := Ioc P.lo P.hi
def length (P : Sweep) := P.hi-P.lo
def item (P : Sweep) (i : ℕ) := P.lo+(i+1)
def space (P : Sweep) (n : ℕ) := P.w+scratchSize n-P.a
def value (P : Sweep) (mode : Bool) (m : Mem) (v : ℕ) :=
  if mode then m (P.x+v) else P.x

structure Valid (P : Sweep) (mode : Bool) (n b W B : ℕ) : Prop where
  scale : Scale n b B
  order : P.lo ≤ P.hi
  within : P.hi ≤ n
  region : P.interval ⊆ Boundary.V n n.sqrt W
  width : n.sqrt ≤ W
  pages : P.d+Factors.span n ≤ P.a
  source : mode=true → P.x+P.hi < P.a
  second : P.y+capacity n ≤ P.a
  reduce : P.r+packetLimit n ≤ P.a
  output : P.a+capacity n ≤ P.o
  work : P.o+P.hi < P.w
  room : P.w+scratchSize n ≤ B

structure Source (P : Sweep) (mode : Bool) (n : ℕ) (F : ℕ → ℕ → ZMod b)
    (G : ℕ → ZMod b) (m : Mem) : Prop where
  pages : Factors.Complete m P.d n P.lo P.hi
  first : ∀ v ∈ P.interval, Supplied mode n P.a (P.value mode m v) (F v) m
  second : Prefix.Table m n P.y G
  small : SmallInput n G
  trim : Prefix.reducer n b P.r m

theorem mem (hi : k<P.length) : P.item k ∈ P.interval := by
  rw [interval,mem_Ioc]
  unfold item length at *
  omega

theorem item_sum {A : Type} [AddCommMonoid A] (P : Sweep) (f : ℕ → A) :
    ∑ i ∈ range P.length, f (P.item i) = ∑ v ∈ P.interval, f v := by
  refine sum_bij' (fun i _ => P.item i) (fun v _ => v-P.lo-1)
    (fun _ hi => mem (mem_range.mp hi)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    rw [interval,mem_Ioc] at hv
    rw [mem_range,length]; omega
  · intro i _; unfold item; omega
  · intro v hv
    rw [interval,mem_Ioc] at hv
    unfold item; omega

theorem Valid.site (z : P.Valid mode n b W B) (hv : v∈P.interval) :
    Site n b (Factors.address P.d n v) P.a P.r P.w B := by
  have ht := (mem_Ioc.mp hv).2.trans z.within
  have hp := (Factors.page_end P.d ht).trans z.pages
  unfold Factors.stride at hp
  have h₁ := z.output
  have h₂ := z.work
  exact ⟨z.scale.large,z.scale.word,by omega,z.reduce,by omega,z.room⟩

theorem Source.left (S : P.Source mode n F G m) (z : P.Valid mode n b W B)
    (hk : Keeps P.a k m u) : P.Source mode n F G u := by
  refine ⟨Preparation.complete_left S.pages z.within hk z.pages,?_,S.second.left hk z.second,
    S.small,ArrayAt.left S.trim hk z.reduce⟩
  intro v hv
  have H := S.first v hv
  cases mode with
  | true =>
    have hu := z.source rfl
    have hl := (mem_Ioc.mp hv).2
    simp only [Supplied,value,↓reduceIte,hk _ (Or.inl (by omega : P.x+v<P.a))] at H ⊢
    exact H
  | false =>
    obtain ⟨hx,hf,hs⟩ : P.x+capacity n ≤ P.a ∧ Prefix.Table m n P.x (F v) ∧ SmallInput n (F v) := H
    exact ⟨hx,hf.left hk hx,hs⟩

theorem Source.data (S : P.Source mode n F G m) (z : P.Valid mode n b W B)
    (ha : Account b n P.a m) (hv : v∈P.interval) :
    Data mode n v (Factors.address P.d n v) (P.value mode m v) P.y P.a P.r (F v) G m :=
  ⟨S.pages v (mem_Ioc.mp hv).1 (mem_Ioc.mp hv).2,S.first _ hv,S.second,S.small,z.second,ha,S.trim⟩

end Sweep
end BSV2.RAM.Packets
