import BSV2.AppendixCubeSend

/-!
Variable-width jobs have independently chosen lane counts, directions,
sources and destinations. An earlier output may reuse an input after
its last read. The shared scratch region has no initialization cost.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {P : Plan b} {M r : ℕ}

structure Job (b : ℕ) where
  k : ℕ
  L : ℕ
  src : ℕ
  dst : ℕ
  reverse : Bool
  data : BoolGrid k → V b L

namespace Job
variable {J : Job b}

def input (J : Job b) (m : Mem) :=
  Loaded (cubeCode J.k) m J.src J.data

def output (J : Job b) (m : Mem) :=
  Loaded (cubeCode J.k) m J.dst (turn J.reverse J.data)

def args (P : Plan b) (d : ℕ) (J : Job b) :=
  [d,J.L,J.k,P.base,J.src,J.dst,J.reverse.toNat]

def valid (P : Plan b) (B d : ℕ) (J : Job b) :=
  Request P B d J.L J.k J.src J.dst

def avoids (J : Job b) (u len : ℕ) :=
  J.dst+2^J.k ≤ u ∨ u+len ≤ J.dst

def outside (P : Plan b) (d : ℕ) (J : Job b) (a : ℕ) :=
  (a < d ∨ d+P.area J.k ≤ a) ∧ (a < J.dst ∨ J.dst+2^J.k ≤ a)

theorem outside_of_avoids (P : Plan b) {u len : ℕ} (h : J.avoids u len)
    (ha : u+len ≤ d) (hi : i<len) : outside P d J (u+i) := by
  unfold avoids at h
  unfold outside
  omega

end Job

structure Schedule (P : Plan b) (B d : ℕ) (F : Fin M → Job b) : Prop where
  valid : ∀ i, (F i).valid P B d
  inputs : ∀ i j, i < j → (F i).avoids (F j).src (2^(F j).k)
  outputs : ∀ i j, i < j → (F i).avoids (F j).dst (2^(F j).k)

variable {F : Fin M → Job b}

def Frozen (P : Plan b) (d : ℕ) (F : Fin M → Job b) (r : ℕ) (m w : Mem) :=
  ∀ a, (∀ i : Fin M, i.val < r → (F i).outside P d a) → w a = m a

structure Progress (P : Plan b) (d : ℕ) (F : Fin M → Job b) (m : Mem)
    (r : ℕ) (w : Mem) : Prop where
  ready : P.ready w
  kept : Frozen P d F r m w
  outputs : ∀ i : Fin M, i.val < r → (F i).output w

theorem Schedule.read (h : Schedule P B d F) (i : Fin M)
    (hw : Progress P d F m i.val w) (hi : (F i).input m) : (F i).input w := by
  intro y
  rw [hw.kept _ (fun j hj => Job.outside_of_avoids P (h.inputs j i hj) (h.valid i).src (Fin.isLt _))]
  exact hi y

theorem Progress.start (h : P.ready m) : Progress P d F m 0 m :=
  ⟨h,fun _ _ => rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem Progress.next {v w' : Mem} (h : Schedule P B d F) (i : Fin M)
    (hw : Progress P d F m i.val w) (hr : P.ready w')
    (hk : Keeps d (P.area (F i).k) w v) (hg : Keeps (F i).dst (2^(F i).k) v w')
    (ho : (F i).output w') : Progress P d F m (i.val+1) w' := by
  have eq (a : ℕ) (ha : (F i).outside P d a) : w' a = w a :=
    (hg a ha.2).trans (hk a ha.1)
  refine ⟨hr,fun a ha => (eq a (ha i (by omega))).trans
    (hw.kept _ (fun j hj => ha j (by omega))),?_⟩
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e|e
  · obtain rfl := Fin.ext e
    exact ho
  intro y
  have hj' : (F i).avoids (F j).dst (2^(F j).k) :=
    Or.symm (h.outputs j i e)
  rw [eq _ (Job.outside_of_avoids P hj' (h.valid j).dst (Fin.isLt _))]
  exact hw.outputs _ e _

theorem Frozen.before (h : Frozen P d F r m w) (h₀ : ∀ i, a ≤ (F i).dst)
    (hd : a ≤ d) (hi : i<a) : w i = m i :=
  h _ (fun j _ => ⟨Or.inl (hi.trans_le hd),Or.inl (hi.trans_le (h₀ j))⟩)

theorem Frozen.keeps (h : Frozen P d F r m w) (lo len : ℕ)
    (h₀ : ∀ i, lo ≤ (F i).dst) (h₁ : ∀ i, (F i).dst+2^(F i).k ≤ lo+len)
    (h₂ : lo ≤ d) (h₃ : ∀ i, d+P.area (F i).k ≤ lo+len) :
    Keeps lo len m w := by
  intro a ha
  apply h a
  intro i _
  have := h₀ i
  have := h₁ i
  have := h₃ i
  unfold Job.outside
  omega

end BSV2.Appendix.Gen.Emit.Bank
