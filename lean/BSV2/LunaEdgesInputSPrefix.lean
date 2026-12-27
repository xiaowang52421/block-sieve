import BSV2.LunaEdgesInputSLayout

/-! Initialize the tables from a resolution in the input register file. -/
namespace BSV2.RAM.AtResolution
open Expr Cost Filter
variable {n S d a B t : ℕ} {m w : Mem} {c : Cmd}

def setup (c : Cmd) : Cmd :=
  .save computeRoot (.save (reg 1) (.save (save (reg 1) computeHeight)
    (.save (reg 10) (.save (reg 3) (.save (reg 7) c)))))

theorem setup_ok (m p : Mem) (hn : 0 < n) (hw : (n+2)^3 ≤ B)
    (hd : d ≤ B) (hs : S ≤ B) (hp : p 4 = S)
    (hc : Cmd.Runs m (Lookup.params (push (Lookup.start p d n a) n.sqrt) d n S) B t w c) :
    Cmd.Runs m (Lookup.start p d n a) B (30*n.sqrt+80+t) w (setup c) := by
  let u := Lookup.start p d n a
  let v := push u n.sqrt
  let q := push (push v n) (H n)
  let r := push q S
  have h1 := (scale_small hw).2.2
  have h2 := Nat.sqrt_le_self n
  have h3 := height_le hn
  have x := root_ok m (push (push p d) a) (scale_small hw).1
  have z := slot_ok m 1 (s:=v) (x:=n) rfl (by omega : n ≤ B)
  have y := save_ok (slot_ok m 1 (s:=push v n) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B))
    (height_ok m (push v n) hn hw)
  have l := slot_ok m 10 (s:=q) (x:=S) (by exact hp) hs
  have k := slot_ok m 3 (s:=r) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B)
  have j := slot_ok m 7 (s:=push r n.sqrt) (x:=d) rfl hd
  exact (Cmd.save_ok x (Cmd.save_ok z (Cmd.save_ok y (Cmd.save_ok l
    (Cmd.save_ok k (Cmd.save_ok j hc)))))).mono (by omega)

def code (c : Cmd) : Cmd :=
  .save discover (.save (reg 1) (.save (lit 0) (.save (addrE 1)
    (.save (reg 1) (.save (reg 3) (setup (.seq Lookup.both c)))))))

def Initializes :=
  ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Resolution n S → Smooth n (parameter n) ∧
    ∀ (m s : Mem) (B : ℕ), (n+2)^50 ≤ B →
      ∃ v, Keeps (scratch n) (Lookup.total n) m v ∧ Lookup.Built v (scratch n) n S ∧
        ∀ (w : Mem) (c : Cmd) (t : ℕ),
          Cmd.Runs v (after (push s S) 0 n S) B t w c →
          Cmd.Runs m (frame s [n,S]) B (costInit n+t) w (code c)

theorem initialize_ok : Initializes := by
  filter_upwards [parameter_eventually, search_time, eventually_ge_atTop (1:ℕ)] with n hl ht hn
  intro S hr
  refine ⟨hl, fun m s B hw => ?_⟩
  obtain ⟨h6,h3,hd⟩ := scratch_room hw
  have hb : scratch n ≤ B := by omega
  have hd' : 6*n+3 ≤ B := hb
  have hN : n ≤ B := by omega
  have hsB : S ≤ B := (hr.2.1.trans (Nat.sqrt_le_self n)).trans hN
  have hS : 0 < S := by have := hr.1; omega
  let u := push (push (push s S) n) (parameter n)
  let v := push u n
  let p := push v 0
  let r := push p (scratch n)
  let q := push r 0
  have x := discover_ok m (push s S) hn h3
  have y := slot_ok m 1 (s:=u) (x:=n) rfl hN
  have e := lit_ok m v (Nat.zero_le B)
  have l := mul_ok (lit_ok m p h6) (slot_ok m 1 (s:=p) (x:=n) rfl (by omega)) (by omega)
  have z := add_ok l (lit_ok m p (by omega : 3 ≤ B)) hd'
  have k := slot_ok m 1 (s:=r) (x:=0) rfl (result_le e)
  have j := slot_ok m 3 (s:=q) (x:=n) rfl hN
  let g := push (Lookup.start p (scratch n) n 0) n.sqrt
  obtain ⟨w,hc,hk,hg⟩ := Lookup.both_ok m g hn hS hr.2.1 hw hd
  refine ⟨w,hk,hg,fun w' c t hpost => ?_⟩
  have hrun := setup_ok m p hn h3 hb hsB
    (by rfl : p 4 = S) (Cmd.seq_ok hc hpost)
  refine (Cmd.save_ok x (Cmd.save_ok y (Cmd.save_ok e (Cmd.save_ok z (Cmd.save_ok k
    (Cmd.save_ok j hrun)))))).mono ?_
  unfold costInit
  nlinarith [ell_pos n]

end BSV2.RAM.AtResolution
