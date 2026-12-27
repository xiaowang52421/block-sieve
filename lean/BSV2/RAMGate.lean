import BSV2.RAMBroadcast

/-! Weighted sums and products can share one four-word instruction
format. The value b in the first coefficient slot selects product. -/
namespace BSV2.RAM
open Expr Planes
variable {b k L B t u : ℕ} {s m : Mem}

inductive Operation (b : ℕ) where
  | linear (a d : ZMod b)
  | product

namespace Operation

def first : Operation b → ℕ
  | .linear a _ => a.val
  | .product => b

def second : Operation b → ℕ
  | .linear _ d => d.val
  | .product => 0

def act : Operation b → ZMod b → ZMod b → ZMod b
  | .linear a d, x,y => a*x + d*y
  | .product, x,y => x*y

def multiply (b k : ℕ) := binary k (fun x y : ZMod b => x*y)
def add (b k : ℕ) := binary k (fun x y : ZMod b => x+y)

def code (b k : ℕ) (a d x y : Expr) :=
  branch (op .lt a (lit b))
    (add b k (multiply b k (broadcast k a) x) (multiply b k (broadcast k d) y))
    (multiply b k x y)

def cost (b t u : ℕ) :=
  t+3 + max (opCost b (opCost b (t+9) u) (opCost b (t+9) u)) (opCost b u u)

variable [NeZero b] {a d e g : Expr} {X Y : V b L} {x y : ℕ}

theorem first_le (o : Operation b) : o.first ≤ b := by
  cases o with
  | product => exact le_rfl
  | linear a _ => exact (ZMod.val_lt a).le

theorem second_le (o : Operation b) : o.second ≤ b := by
  cases o with
  | product => exact Nat.zero_le _
  | linear _ d => exact (ZMod.val_lt d).le

theorem code_ok (h : Space b L B) (hk : s k = L) (o : Operation b)
    (ha : Runs m s B t o.first a) (hd : Runs m s B t o.second d)
    (he : Runs m s B u x e) (hg : Runs m s B u y g) (hx : Rep X x) (hy : Rep Y y) :
    ∃ z, Runs m s B (cost b t u) z (code b k a d e g) ∧
      Rep (fun i => o.act (X i) (Y i)) z := by
  have test := lt_ok ha (lit_ok m s h.base) ((NeZero.pos b).trans_le h.base)
  cases o with
  | product =>
    rw [first,ite_eq_right (lt_irrefl _)] at test
    obtain ⟨z,hz,hrep⟩ := binary_ok h hk (· * ·) hx hy he hg
    have step := no_ok test
      (add b k (multiply b k (broadcast k a) e) (multiply b k (broadcast k d) g)) hz
    exact ⟨z,step.mono (by unfold cost; omega),hrep⟩
  | linear p q =>
    rw [first,ite_eq_left (ZMod.val_lt _)] at test
    have hl := broadcast_ok h hk (d:=p) ha
    have hr := broadcast_ok h hk (d:=q) hd
    obtain ⟨_,hl',hp⟩ := binary_ok h hk (· * ·) (uniform_rep L p) hx hl he
    obtain ⟨_,hr',hq⟩ := binary_ok h hk (· * ·) (uniform_rep L q) hy hr hg
    obtain ⟨z,hz,hrep⟩ := binary_ok h hk (· + ·) hp hq hl' hr'
    have step := yes_ok test (by decide) hz (multiply b k e g)
    exact ⟨z,step.mono (by unfold cost; omega),hrep⟩

end Operation
end BSV2.RAM
