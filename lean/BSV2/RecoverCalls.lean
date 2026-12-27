import BSV2.RecoverSpace

/-! Fixed permutations and duplications of caller registers. The
register numbers are compile-time constants, while executing each
saved argument still costs two ticks. -/
namespace BSV2.RAM.Recovery
open Expr
variable {s m u : Mem} {K B t : ℕ} {c : Cmd}

def Bound (s : Mem) (K B : ℕ) := ∀ i < K, s i ≤ B
def route (js : List ℕ) (c : Cmd) := Cmd.call (js.map reg) c
def selectRegs (s : Mem) (js : List ℕ) := frame s (js.map s)

theorem frame_bound (s : Mem) (xs : List ℕ) (h : ∀ x ∈ xs, x≤B) :
    Bound (frame s xs) xs.length B := by
  induction xs with
  | nil => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => exact h x (.head _)
    | succ i => exact ih (fun y hy => h y (.tail _ hy)) i (Nat.lt_of_succ_lt_succ hi)

theorem Bound.args (h : Bound s K B) (m : Mem) (js : List ℕ) (hj : ∀ j ∈ js, j<K) :
    Args m s B (2*js.length) (js.map s) (js.map reg) := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact .cons (reg_ok m j (h _ (hj j (.head _)))) (ih (fun y hy => hj y (.tail _ hy)))

theorem Bound.call (h : Bound s K B) (js : List ℕ) (hj : ∀ j ∈ js, j<K)
    (hc : Cmd.Runs m (selectRegs s js) B t u c) :
    Cmd.Runs m s B (2*js.length+t) u (route js c) :=
  Cmd.call_ok (h.args m js hj) hc

def fields (n S : ℕ) :=
  [n,n.sqrt,H n,ell n,S,cutoff n S,first n S,last n S,low n,high n,n-width n S,0] ++
    (List.range 14).map (block n)
def board (s : Mem) (n S : ℕ) := frame s (fields n S)
def env (s : Mem) (n S i j : ℕ) := push (push (board s n S) i) j

theorem Space.board_bound {n b S : ℕ} (z : Space n b S B) (s : Mem) :
    Bound (board s n S) 26 B := by
  have hm := Nat.sqrt_le_self n
  have hh := z.toScale.limits
  have hs := z.upper
  have hc := (label_bounds z.toScale z.labels).2
  have hg := z.tags
  have hp := before_high n
  have ht := before_blocks n
  have hu := z.addr (by decide : 0≤14)
  apply frame_bound
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact z.addr (List.mem_range.mp hk).le

theorem Space.env_bound {n b S i j : ℕ} (z : Space n b S B) (s : Mem)
    (hi : i<64) (hj : j<64) :
    Bound (env s n S i j) 28 B := by
  have hh := z.toScale.limits
  intro k hk
  match k with
  | 0 => exact hj.le.trans (by omega)
  | 1 => exact hi.le.trans (by omega)
  | k+2 => exact z.board_bound s k (by omega)

end BSV2.RAM.Recovery
