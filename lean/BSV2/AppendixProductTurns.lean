import BSV2.AppendixProductSource

/-! A twiddle or an unpacked child-product reduction requires only
a constant number of packed accesses and binary operations. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A r₀ α α' g₀ : ℕ}
variable {en ec ei ej eA el ea ep : Expr}
variable {tn tc ti tj tA tl ta tp : ℕ}

def highE (n c j : Expr) := op .add c (op .mod j (op .sub n c))
def backE (n p j : Expr) := op .mod (op .add j (op .sub n (op .mod p n))) n
def turnE (k : ℕ) (a n c i p j : Expr) := padded k a c i (backE n p j)
def twiddleE (b k : ℕ) (a n c i p j : Expr) :=
  subE b k (turnE k a n c i p j) (turnE k a n c i p (highE n c j))

theorem high_lt (hc : c<n) (j : ℕ) : c+j%(n-c)<n := by
  have := Nat.mod_lt j (Nat.sub_pos_of_lt hc)
  omega

theorem high_ok (hn : Runs m s B tn n en) (hc : Runs m s B tc c ec)
    (hj : Runs m s B tj j ej) (h₀ : c<n) :
    Runs m s B (tn+2*tc+tj+4) (c+j%(n-c)) (highE en ec ej) :=
  (add_ok hc (mod_ok hj (sub_ok hn hc) (Nat.sub_pos_of_lt h₀))
    ((high_lt h₀ j).le.trans (result_le hn))).mono (by omega)

theorem back_ok (hn : Runs m s B tn n en) (hp : Runs m s B tp p ep)
    (hj : Runs m s B tj j ej) (hj' : j<n) (hb : 2*n≤B) :
    Runs m s B (3*tn+tp+tj+5) (back n p j) (backE en ep ej) := by
  have h := Nat.zero_lt_of_lt hj'
  have h₁ := sub_ok hn (mod_ok hp hn h)
  exact (mod_ok (add_ok hj h₁ (by omega)) hn h).mono (by omega)

variable [NeZero b]
theorem turn_ok (hs : Space b L B) (hk : s k=L) (hx : Stored m a q c X)
    (ha : a+q*c≤B) (hb : 2*n≤B) (h₁ : Runs m s B ta a ea)
    (hn : Runs m s B tn n en) (hc : Runs m s B tc c ec)
    (hi : Runs m s B ti i ei) (hp : Runs m s B tp p ep)
    (hj : Runs m s B tj j ej) (hi' : i<q) (hj' : j<n) :
    Gets m s B (ta+2*tc+ti+6*tn+2*tp+2*tj+24)
      (rotate n c p (X i) j) (turnE k ea en ec ei ep ej) :=
  (padded_ok hs hk hx ha h₁ hc hi (back_ok hn hp hj hj' hb) hi').mono (by omega)

theorem twiddle_ok (hs : Space b L B) (hk : s k=L) (hx : Stored m a q c X)
    (ha : a+q*c≤B) (hb : 2*n≤B) (h₁ : Runs m s B 1 a ea)
    (hn : Runs m s B 1 n en) (hc : Runs m s B 1 c ec)
    (hi : Runs m s B 32 i ei) (hp : Runs m s B 9 p ep)
    (hj : Runs m s B 1 j ej) (hi' : i<q) (hj' : j<c) (h₀ : c<n) :
    Gets m s B (184+mixCost b)
      (twiddle n c p (X i) j) (twiddleE b k ea en ec ei ep ej) := by
  have h := high_ok hn hc hj h₀
  have h₂ := turn_ok hs hk hx ha hb h₁ hn hc hi hp hj hi' (hj'.trans h₀)
  have h₃ := turn_ok hs hk hx ha hb h₁ hn hc hi hp h hi' (high_lt h₀ _)
  exact (subE_ok hs hk h₂ h₃).mono (by omega)

def foldPairE (b k : ℕ) (a n c i j : Expr) :=
  addE b k (padded k a (op .mul (lit 2) c) i j)
    (padded k a (op .mul (lit 2) c) i (op .add n j))
def reduceE (b k : ℕ) (a n c i j : Expr) :=
  subE b k (foldPairE b k a n c i j) (foldPairE b k a n c i (highE n c j))

theorem foldPair_ok (hs : Space b L B) (hk : s k=L) (hx : Stored m a q (2*c) X)
    (ha : a+q*(2*c)≤B) (hb : 2*n≤B) (h₁ : Runs m s B 1 a ea)
    (hn : Runs m s B 1 n en) (hc : Runs m s B 1 c ec)
    (hi : Runs m s B 1 i ei) (hj : Runs m s B tj j ej) (hi' : i<q) (hj' : j<n)
    (h₀ : c<n) :
    Gets m s B (48+4*tj+mixCost b)
      (foldPair n c (X i) j) (foldPairE b k ea en ec ei ej) := by
  have ht := mul_ok (lit_ok m s (show 2≤B by omega)) hc (by omega)
  have h₂ := padded_ok hs hk hx ha h₁ ht hi hj hi'
  have h₃ := padded_ok hs hk hx ha h₁ ht hi (add_ok hn hj (by omega)) hi'
  exact (addE_ok hs hk h₂ h₃).mono (by omega)

theorem reduce_ok (hs : Space b L B) (hk : s k=L) (hx : Stored m a q (2*c) X)
    (ha : a+q*(2*c)≤B) (hb : 2*n≤B) (h₁ : Runs m s B 1 a ea)
    (hn : Runs m s B 1 n en) (hc : Runs m s B 1 c ec)
    (hi : Runs m s B 1 i ei) (hj : Runs m s B 1 j ej) (hi' : i<q) (hj' : j<c)
    (h₀ : c<n) :
    Gets m s B (132+3*mixCost b)
      (reduce n c (X i) j) (reduceE b k ea en ec ei ej) := by
  have h := high_ok hn hc hj h₀
  have h₂ := foldPair_ok hs hk hx ha hb h₁ hn hc hi hj hi' (hj'.trans h₀) h₀
  have h₃ := foldPair_ok hs hk hx ha hb h₁ hn hc hi h hi' (high_lt h₀ _) h₀
  exact (subE_ok hs hk h₂ h₃).mono (by omega)


end BSV2.Appendix.Product.Machine
