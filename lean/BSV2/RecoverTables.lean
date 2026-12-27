import BSV2.RecoverStock

/-! The two forward tables use the same constructor for ordinary
vectors and for residue-class restrictions. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Prefix (Input Table)
variable {n b S B i j h k : ℕ} {m : Mem} {F G : ℕ → ZMod b}

theorem Space.tag_left (z : Space n b S B) :
    first n S+n.sqrt ≤ block n 0 ∧ last n S+n.sqrt ≤ block n 0 := by
  have hl := before_high n
  have hh := before_blocks n
  have ht := z.tags
  omega

def masks := Cmd.seq (route [3,21,15,8,1] mask) (route [3,22,16,8,0] mask)

theorem Space.masks_ok [NeZero b] (z : Space n b S B) (h : Stock m n S F G)
    (hi : i<64) (hj : j<64) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S i j) B (20+2*fillTime n 13) u masks ∧ Area n 7 m u ∧
      Input u n (block n 7) (masked n.sqrt z.labels.A (mass n F) i) ∧
      Input u n (block n 8) (masked n.sqrt z.labels.A (mass n G) j) := by
  let f := env s n S i j
  have he := z.env_bound s hi hj
  have hl := z.tag_left.1
  obtain ⟨u,U,hu,hf⟩ := mask_ok z.toScale h.massF (h.first z)
    (hl.trans (block_mono n (by decide : 0≤7))) (gap_vec n (by decide : 1<7)).le
    (z.vec (by decide)) hi f
  have X := he.call [3,21,15,8,1] (by decide) U
  have hk := Area.vector le_rfl (by decide : 7<14) hu
  have h' := h.left z hk (by decide)
  obtain ⟨v,V,hv,hg⟩ := mask_ok z.toScale h'.massG (h'.first z)
    (hl.trans (block_mono n (by decide : 0≤8))) (gap_vec n (by decide : 2<8)).le
    (z.vec (by decide)) hj f
  have Y := he.call [3,22,16,8,0] (by decide) V
  have hv' := Area.vector le_rfl (by decide : 8<14) hv
  exact ⟨v,(Cmd.seq_ok X Y).mono (le_of_eq (by simp; ring)),hk.next hv' (by decide) (by decide),
    hv'.input hf (by decide),hg⟩

def build (h k : ℕ) := Cmd.call
  (prefixArgs (reg 2) (reg 3) (reg 4) (reg 5) (reg 10) (reg (k+14)) (reg (h+14)))
  Prefix.create

theorem Space.build_ok [NeZero b] (z : Space n b S B)
    (hp : Preparation.Ready m (scratch n) n S) (hf : Input m n (block n h) F)
    (hl : h<k) (hk : k<14) (s : Mem) (i j : ℕ) :
    ∃ u, Cmd.Runs m (env s n S i j) B (82+Prefix.scanTime 125 n) u (build h k) ∧
      Area n k m u ∧ Table u n (block n k) F := by
  let f := env s n S i j
  have hn := z.toScale.limits
  have hm := Nat.sqrt_le_self n
  have hd := (before_blocks n).trans (block_mono n (Nat.zero_le k))
  have hu := before_high n
  have hx := z.addr hk.le
  have hs : Prefix.Space n b (low n) (block n k) (block n h) B :=
    ⟨z.large,z.word,hd,z.table hk,z.addr (by omega)⟩
  have N := slot_ok m 2 (s:=f) (x:=n) rfl (by omega : n≤B)
  have M := slot_ok m 3 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have L := slot_ok m 4 (s:=f) (x:=H n) rfl (by omega : H n≤B)
  have E := slot_ok m 5 (s:=f) (x:=ell n) rfl (by omega : ell n≤B)
  have D := slot_ok m 10 (s:=f) (x:=low n) rfl (by omega : low n≤B)
  have A := slot_ok m (k+14) (s:=f) (env_block s n S i j hk) hx
  have X := slot_ok m (h+14) (s:=f) (env_block s n S i j (hl.trans hk)) (z.addr (by omega))
  obtain ⟨u,U,hv,ht⟩ := Prefix.create_ok f hs hp.low (gap_vec n hl) hf
  exact ⟨u,z.toScale.prefix_call N M L E D A X U,Area.of_keeps hv le_rfl (gap_table n hk),ht⟩

def tables (k : ℕ) := Cmd.seq (build k 9) (build (k+1) 10)
def tablesTime (n : ℕ) := 2*(82+Prefix.scanTime 125 n)

theorem Space.tables_ok [NeZero b] (z : Space n b S B)
    (hp : Preparation.Ready m (scratch n) n S)
    (hf : Input m n (block n k) F) (hg : Input m n (block n (k+1)) G)
    (hk : k+1<9) (s : Mem) (i j : ℕ) :
    ∃ u, Cmd.Runs m (env s n S i j) B (tablesTime n) u (tables k) ∧
      Area n 9 m u ∧ Table u n (block n 9) F ∧ Table u n (block n 10) G := by
  obtain ⟨u,U,hu,hF⟩ := z.build_ok hp hf (by omega : k<9) (by decide) s i j
  obtain ⟨v,V,hv,hG⟩ := z.build_ok (hu.ready z.upper hp) (hu.input hg hk)
    (by omega : k+1<10) (by decide) s i j
  exact ⟨v,(Cmd.seq_ok U V).mono (by unfold tablesTime; omega),
    hu.next hv (by decide) (by decide),hv.table hF (by decide),hG⟩

end BSV2.RAM.Recovery
