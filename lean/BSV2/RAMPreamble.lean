import BSV2.RAMPreprocess
import BSV2.RAMDiscover

/-! A fixed program prefix for both rates. After this prefix the
continuation sees all arithmetical parameters, the four lookup tables
and the verified sieve bitmap. It can still read both inputs unchanged. -/
namespace BSV2.RAM
open Expr Cost Filter Lookup

def scratch (n : ℕ) := 6*n+3
def addrE (i : ℕ) := op .add (op .mul (lit 6) (reg i)) (lit 3)
def resolution (a : ℕ → ℕ) (n : ℕ) := balanced n 1 (a n)
def afterInit (s : Mem) (a : ℕ → ℕ) (n : ℕ) :=
  let u := push (push (push (push s n) (parameter n)) n) (a n)
  ready u (scratch n) n (a n)

def prefixCode (e : Expr) (c : Cmd) : Cmd :=
  .save discover (.save (reg 1) (.save e (.save (addrE 1)
    (.save (reg 1) (.save (reg 3) (setup (.seq both c)))))))

def costInit (n : ℕ) := 7600*(n.sqrt+1)*ell n

def Initializes (a : ℕ → ℕ) (e : Expr) :=
  ∀ᶠ n in atTop, Smooth n (parameter n) ∧ Resolution n (resolution a n) ∧
    ∀ (m s : Mem) (B : ℕ), (n+2)^50 ≤ B →
      ∃ v, Keeps (scratch n) (total n) m v ∧ Built v (scratch n) n (resolution a n) ∧
        ∀ (w : Mem) (c : Cmd) (t : ℕ),
          Cmd.Runs v (afterInit s a n) B t w c →
          Cmd.Runs m (push s n) B (costInit n+t) w (prefixCode e c)

theorem scratch_room {n B : ℕ} (hw : (n+2)^50 ≤ B) :
    6 ≤ B ∧ (n+2)^3 ≤ B ∧ scratch n+total n ≤ B := by
  have h : (n+2)^(9+1) ≤ B := (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide)).trans hw
  have h' := Nat.mul_le_mul_right (n+2) (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 9)
  rw [← pow_succ] at h'
  have := Nat.sqrt_le_self n
  unfold scratch total reserved
  exact ⟨by omega,(Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide)).trans hw,by omega⟩

theorem input_frame {n b N : ℕ} {m w : Mem} {F G : ℕ → ZMod b}
    (h : RAM.Inputs n F G m) (hk : Keeps (scratch n) N m w) : RAM.Inputs n F G w := by
  have ht (i : ℕ) (hi : i ≤ 2) (q : ℕ) (hq : q ∈ quotients n) :
      w (cell i (key n q)) = m (cell i (key n q)) := by
    have hq' := (mem_initial.mp (key_mem hq)).2.trans (slots_le n)
    have := Nat.sqrt_le_self n
    exact hk _ (Or.inl (by unfold cell scratch; omega))
  exact ⟨fun q hq => (ht _ (by decide) _ hq).trans (h.1 _ hq),
    fun q hq => (ht _ (by decide) _ hq).trans (h.2 _ hq)⟩

theorem initialize_ok {a : ℕ → ℕ} {e : Expr} (h : Denominator a e) : Initializes a e := by
  filter_upwards [h,H_absorb_nat 32 1,parameter_eventually,search_time,
    eventually_ge_atTop (1:ℕ)] with n ha hm hs ht hn
  rw [pow_one] at hm
  have hr := resolution_balanced (n:=n) (a:=1) ha.1 ha.1 hm
  refine ⟨hs,hr,fun m s B hw => ?_⟩
  obtain ⟨h6,h3,hd⟩ := scratch_room hw
  have hb : scratch n ≤ B := by omega
  have h0 := hr.1
  let u := push (push s n) (parameter n)
  let v := push u n
  let p := push v (a n)
  let r := push p (scratch n)
  let q := push r (a n)
  have he := ha.2 m u B h3
  have hu := (scale_small h3).2.2
  have hd' : 6*n+3 ≤ B := hb
  have x := discover_ok m s hn h3
  have y := slot_ok m 1 (s:=u) (x:=n) rfl (by omega : n ≤ B)
  have l := mul_ok (lit_ok m p h6) (slot_ok m 1 (s:=p) (x:=n) rfl (by omega)) (by omega)
  have z := add_ok l (lit_ok m p (by omega : 3 ≤ B)) hd'
  have k := slot_ok m 1 (s:=r) (x:=a n) rfl (result_le he)
  have j := slot_ok m 3 (s:=q) (x:=n) rfl (by omega : n ≤ B)
  let g := push (start p (scratch n) n (a n)) n.sqrt
  obtain ⟨w,hc,hk,hg⟩ := both_ok m g hn (by omega : 0 < balanced n 1 (a n)) hr.2.1 hw hd
  refine ⟨w,hk,hg,fun w' c t hpost => ?_⟩
  have hrun := setup_ok p hn ha.1 h3 hb (result_le he) (Cmd.seq_ok hc hpost)
  refine (Cmd.save_ok x (Cmd.save_ok y (Cmd.save_ok he (Cmd.save_ok z (Cmd.save_ok k
    (Cmd.save_ok j hrun)))))).mono ?_
  unfold costInit
  nlinarith [ell_pos n]

theorem classical_init : Initializes (fun _ => 4) (lit 4) := initialize_ok quarter_den

theorem adaptive_init {b : ℕ} {A : Appendix.Gen.Machines b} (D : Appendix.Gen.Suite A) :
    Initializes (den D.registry.spent) (adaptive D) := initialize_ok (adaptive_den D)

end BSV2.RAM
