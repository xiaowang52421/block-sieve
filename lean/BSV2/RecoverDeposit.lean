import BSV2.RecoverPass

/-! Add exactly one collected column to the accumulator. Only that
vector is touched by this last addition. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Prefix (Input)
variable {n b S B i j : ℕ} {m : Mem} {F G Q A : ℕ → ZMod b}

def deposit (weighted : Bool) (b : ℕ) := Cmd.call
  [reg 3,reg 20,reg 25,reg 9,reg 7,reg 1,reg 0,reg 2,bitsE (reg 5)] (addProgram weighted b)

def depositTime (n : ℕ) := 20+fillTime n 45

theorem Space.deposit_ok [NeZero b] (z : Space n b S B) (h : Stock m n S F G)
    (ha : Input m n (block n 6) A) (hq : Result m n (block n 11) Q)
    (hi : i<64) (hj : j<64) (s : Mem) (weighted : Bool) :
    ∃ u, Cmd.Runs m (env s n S i j) B (depositTime n) u (deposit weighted b) ∧
      Keeps (block n 6+1) n.sqrt m u ∧
      Input u n (block n 6) (fun t => A t + select weighted z.labels i j Q t) := by
  let f := env s n S i j
  have he := z.env_bound s hi hj
  have hR (k : ℕ) (hk : k<28) := reg_ok m k (he k hk)
  have E := slot_ok m 5 (s:=f) (x:=ell n) rfl (he 5 (by decide))
  have L := slot_ok m 4 (s:=f) (x:=H n) rfl (he 4 (by decide))
  have T := (z.toScale.scale_values L E).2.2.1
  have H : Args m f B 20
      [n.sqrt,block n 6,block n 11,last n S,cutoff n S,i,j,n,Bundle.bits n]
      [reg 3,reg 20,reg 25,reg 9,reg 7,reg 1,reg 0,reg 2,bitsE (reg 5)] :=
    .cons (hR 3 (by decide)) (.cons (hR 20 (by decide)) (.cons (hR 25 (by decide))
      (.cons (hR 9 (by decide)) (.cons (hR 7 (by decide)) (.cons (hR 1 (by decide))
      (.cons (hR 0 (by decide)) (.cons (hR 2 (by decide)) (.cons T .nil))))))))
  obtain ⟨u,U,hu,hx⟩ := addProgram_ok z.toScale (L:=z.labels) (h.last z) ha hq
    (z.tag_left.2.trans (block_mono n (by decide))) (gap_vec _ (by decide)) (z.table (by decide))
    hi hj f weighted
  exact ⟨u,Cmd.call_ok H U,hu,hx⟩

def pairCmd (b : ℕ) := Cmd.seq (preparePair b) (deposit true b)
def pairTime (n S : ℕ) := prepareTime n S+depositTime n

def piece (L : Labels n S) (F G : ℕ → ZMod b) (i j t : ℕ) :=
  classWeight L t i j * pairAt L (mass n F) (mass n G) i j t

theorem Space.pair_ok [NeZero b] (z : Space n b S B) (h : Stock m n S F G)
    (ha : Input m n (block n 6) A) (hi : i<64) (hj : j<64) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S i j) B (pairTime n S) u (pairCmd b) ∧
      Area n 6 m u ∧ Input u n (block n 6) (fun t => A t+piece z.labels F G i j t) := by
  obtain ⟨v,V,hv,hq⟩ := z.prepare_ok h hi hj s
  obtain ⟨u,U,hu,he⟩ := z.deposit_ok (h.left z hv (by decide))
    (hv.input ha (by decide)) hq hi hj s true
  exact ⟨u,Cmd.seq_ok V U,
    (hv.widen (by decide : 6≤7) (by decide)).trans (Area.vector le_rfl (by decide) hu),he⟩

end BSV2.RAM.Recovery
