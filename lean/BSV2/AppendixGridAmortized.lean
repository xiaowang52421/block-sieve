import BSV2.AppendixGridProgram

/-!
The grid-setup matrix is paid out of the same length gap as the gate
banks. Every fixed extra height power can be charged, including the
number of grid stages. This estimate does not apply to a traversal
repeated once for every packed input word.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
open Cost Supply Filter
variable {S p : ℕ}

theorem prepare_size (h : Bank.Large n S) (hH : 1270 ≤ H n)
    (hG : G ≤ 2*H n) (hN : N ≤ Bank.limit (ell n) S) :
    prepareTime N G + reserved N ≤ Bank.limit (ell n) S*H n^2 := by
  let U := Bank.limit (ell n) S
  have h₁ : 1 ≤ U := h.limit_pos
  have h₂ : N ≤ U := hN
  have h₃ : U ≤ U*H n := Nat.le_mul_of_pos_right _ (by omega)
  have h₄ : N*G ≤ U*(2*H n) := Nat.mul_le_mul h₂ hG
  have h₅ := Nat.mul_le_mul_left (U*H n) hH
  change _ ≤ U*H n^2
  unfold prepareTime reserved
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

theorem cheap_setup (p : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Resolution n S → ∀ G ≤ 2*H n,
      ∀ N ≤ Bank.limit (ell n) S, (prepareTime N G + reserved N) * H n^p ≤ S := by
  filter_upwards [Bank.large_eventually,H_to_top.eventually (eventually_ge_atTop 1270),
    ell_to_top.eventually (eventually_ge_atTop (2+p))] with n hn hH he
  intro S hs G hG N hN
  exact Bank.absorb (prepare_size (hn S hs) hH hG hN) he

theorem polynomial_address (h : Bank.Large n S)
    (hu : reserved N ≤ S) (ho : o ≤ (n+2)^p) :
    o+reserved N ≤ 2^wordBits n (p+2)-1 := by
  have hd := Bank.add_room ho (hu.trans h.S_le)
  exact Nat.le_sub_one_of_lt ((Nat.le_add_right ..).trans_lt
    (hd.trans_lt (word_fits n (by omega : 0 < p+2))))

theorem setup_program (p r : ℕ) : ∀ᶠ n in atTop, ∀ S, Resolution n S →
    ∀ (G : ℕ) (I : Fin G → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)],
    G ≤ 2*H n → total I ≤ Bank.limit (ell n) S →
    (prepareTime (total I) G+reserved (total I))*H n^r ≤ S ∧
    ∀ (D : Layout I) (s m : Mem) h g v c o,
    Axes D m h g c → Mask D m v c → c ≤ o → o ≤ (n+2)^p →
    ∃ w, Cmd.Runs m (prepareRegs s h g G v o (total I))
        (2^wordBits n (p+2)-1) (prepareTime (total I) G) w prepare ∧
      Keeps o (reserved (total I)) m w ∧ Ledger D w o := by
  filter_upwards [Bank.large_eventually,cheap_setup r] with n hg he
  intro S hs G I _ _ hG hN
  have hu := he S hs G hG (total I) hN
  have hr : reserved (total I) ≤ S := (Nat.le_add_left ..).trans
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos n))).trans hu)
  exact ⟨hu,fun _ s _ _ _ _ _ _ hx hm hc ho =>
    prepare_ok s hx hm hc (polynomial_address (hg S hs) hr ho)⟩

end BSV2.Appendix.Gen.Emit.Grid
