import BSV2.RecoverVector

/-! All small masses and both complementary tails are constructed from
the given compact quotient tables. -/
namespace BSV2.RAM
open Expr Finset BSV2.Bundle Packets
variable {n b B x i c : ℕ} {s m : Mem} {F : ℕ → ZMod b}

theorem Packets.Scale.tables (h : Scale n b B) : FitsTables b n B := by
  have ht : b ≤ n := h.large.ring.trans h.limits.1
  have hs := (Nat.pow_le_pow_right (by omega : 0<n+2) (by decide : 3≤6)).trans h.word
  exact ⟨(show b*b+2*b ≤ (n+2)^2 by nlinarith).trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 2≤3)).trans hs),hs⟩

namespace Recovery
open Prefix (Input)

def standard (s : Mem) (n x : ℕ) := frame s [n,n.sqrt,x]

def tailValue (b c : ℕ) :=
  minus b (load (cellE c (keyE 3 4 (op .div (reg 3) (reg 0)))))
    (load (cellE c (keyE 3 4 (reg 4))))

def readSource (tails : Bool) (b c : ℕ) :=
  if tails then tailValue b c else massE b 3 4 0 c

def source (tails : Bool) (n : ℕ) (F : ℕ → ZMod b) :=
  if tails then tail n F else mass n F

theorem readSource_ok [NeZero b] (h : FitsTables b n B) (hc : c<3)
    (hf : Holds n c F m) (hi : i<n.sqrt) (s : Mem) (x : ℕ) (tails : Bool) :
    Runs m (atIndex (standard s n x) x i) B 54 (source tails n F (i+1)).val
      (readSource tails b c) := by
  let f := atIndex (standard s n x) x i
  have ht : Context f n 3 4 := ⟨rfl,rfl⟩
  have hp := small_mem (mem_initial.mpr ⟨Nat.succ_pos i,hi⟩)
  cases tails with
  | false => exact mass_ok h hc hf ht rfl hp
  | true =>
    have hs := Nat.sqrt_le_self n
    have hn := h.size
    have hm := small_mem (n:=n) (mem_initial.mpr ⟨(by omega : 0<n.sqrt),le_rfl⟩)
    have N := slot_ok m 3 ht.input hn
    have M := slot_ok m 4 ht.root (hs.trans hn)
    have I := slot_ok m 0 (s:=f) (x:=i+1) rfl (by omega : i+1≤B)
    have A := load_table h hc hf ht (div_ok N I (Nat.succ_pos _)) (dual_closed hp)
    have C := load_table h hc hf ht M hm
    exact (minus_ok h.modulus A C).mono (by omega)

def unpack (tails : Bool) (b c : ℕ) := fill 2 1 (readSource tails b c)

theorem unpack_ok [NeZero b] (h : FitsTables b n B) (hc : c<3)
    (hf : Holds n c F m) (hx : scratch n ≤ x) (hr : x+n.sqrt+1≤B)
    (s : Mem) (tails : Bool) :
    ∃ u, Cmd.Runs m (standard s n x) B (fillTime n 54) u (unpack tails b c) ∧
      Keeps (x+1) n.sqrt m u ∧ Input u n x (source tails n F) :=
  fill_ok (s:=standard s n x) (m:=m) (i:=2) (j:=1) (t:=54) (n:=n) (x:=x)
    (e:=readSource tails b c) rfl rfl hr (source tails n F)
    (fun _ hi _ hk _ => readSource_ok h hc (hf.left hc hk (by omega)) hi s x tails)

end Recovery
end BSV2.RAM
