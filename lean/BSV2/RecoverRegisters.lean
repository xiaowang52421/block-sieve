import BSV2.RecoverAll

/-! Compute every address and all remaining constants from the
registers left by preprocessing, with a fixed argument list. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Preparation (fullRegs limitAddr)
variable {n b S B k t : ℕ} {m u : Mem} {c : Cmd}

def gapE := save (op .add (reg 10) (lit 2)) (fixedPower (reg 0) 4)
def blockE (k : ℕ) := op .add (op .add (reg 2) (reg 3)) (op .mul (lit k) gapE)

theorem Space.block_ok (z : Space n b S B) (hk : k≤14) (m s : Mem) :
    Runs m (fullRegs s (scratch n) n S) B 19 (block n k) (blockE k) := by
  let f := fullRegs s (scratch n) n S
  have hb := z.toScale.limits
  have hn := z.addr (by decide : 0≤14)
  rw [origin] at hn
  have hl : high n+Factors.span n≤B := hn
  have hx : (n+2)^4 ≤ B := (Nat.pow_le_pow_right (by omega) (by decide : 4≤6)).trans z.word
  have hj := z.addr hk
  unfold block at hj
  have N := slot_ok m 10 (s:=f) (x:=n) rfl (by omega : n≤B)
  have A := add_ok N (lit_ok _ _ (by omega : 2≤B)) (by omega)
  have U := slot_ok m 0 (s:=push f (n+2)) (x:=n+2) rfl (by omega : n+2≤B)
  have G : Runs m f B 13 (gap n) gapE := save_ok A (fixedPower_ok U (by omega) hx)
  have P := RAM.pair_ok m (s:=f) (i:=2) (j:=3) (a:=high n) (b:=Factors.span n) rfl rfl hl
  have V := mul_ok (lit_ok _ _ (by omega : k≤B)) G (by omega)
  exact add_ok P V (z.addr hk)

theorem Space.blocks (z : Space n b S B) (m s : Mem) (ks : List ℕ)
    (h : ∀ k ∈ ks, k≤14) : Args m (fullRegs s (scratch n) n S) B (20*ks.length)
      (ks.map (block n)) (ks.map blockE) := by
  induction ks with
  | nil => exact .nil
  | cons i is ih =>
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact .cons (z.block_ok (h i (.head _)) m s) (ih fun k hk => h k (.tail _ hk))

def firstE :=
  op .add (op .add (reg 6) (nextE 7)) (op .add (op .mul (lit 256) (reg 8)) (lit 1))
def lastE := op .add firstE (reg 7)
def thresholdE := op .mul (op .mul (lit 2) (reg 9)) (reg 8)

theorem Space.parameters (z : Space n b S B) (m s : Mem) :
    Runs m (fullRegs s (scratch n) n S) B 11 (first n S) firstE ∧
    Runs m (fullRegs s (scratch n) n S) B 13 (last n S) lastE ∧
    Runs m (fullRegs s (scratch n) n S) B 5 (cutoff n S) thresholdE := by
  let f := fullRegs s (scratch n) n S
  have hh := z.toScale.limits
  have hs := z.upper
  have hp := z.labels.posS
  have ht := (label_bounds z.toScale z.labels).2
  have he := Nat.le_mul_of_pos_right (2*H n) hp
  unfold cutoff at ht
  have hb := z.addr (by decide : 0≤14)
  have h₁ := z.tag_left.1.trans hb
  have h₂ := before_scratch n
  have h₃ := Nat.sqrt_le_self n
  have D := slot_ok m 6 (s:=f) (x:=scratch n) rfl (by omega : scratch n≤B)
  have M := slot_ok m 7 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have Y := slot_ok m 8 (s:=f) (x:=S) rfl (by omega : S≤B)
  have L := slot_ok m 9 (s:=f) (x:=H n) rfl (by omega : H n≤B)
  have O := lit_ok m f (by omega : 1≤B)
  unfold first Lookup.tagsAt Lookup.sumsAt Lookup.size at h₁
  have P := add_ok D (add_ok M O (by omega)) (by omega)
  have Q := add_ok (mul_ok (lit_ok _ _ (by omega : 256≤B)) Y (by omega)) O (by omega)
  have T := add_ok P Q (by omega)
  exact ⟨T,add_ok T M h₁,mul_ok (mul_ok (lit_ok _ _ (by omega : 2≤B)) L (by omega)) Y ht⟩

end BSV2.RAM.Recovery
