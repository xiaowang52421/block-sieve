import BSV2.RAMBalance

/-! A continuation can use the computed resolution and all other size
parameters directly in registers. Every operand in the prelude is charged. -/
namespace BSV2.RAM.Lookup
open Expr Cost
variable {n d B a t : ℕ} {m w : Mem} {c : Cmd}

def start (s : Mem) (d n a : ℕ) := push (push (push s d) a) n
def ready (s : Mem) (d n a : ℕ) :=
  params (push (start s d n a) n.sqrt) d n (balanced n 1 a)

def setup (body : Cmd) : Cmd :=
  .save computeRoot
    (.save (reg 1)
      (.save (save (reg 1) computeHeight)
        (.save (balancedE 0 2 4) (.save (reg 3) (.save (reg 7) body)))))

theorem setup_ok (s : Mem) (hn : 0 < n) (ha : 0 < a) (hw : (n+2)^3 ≤ B)
    (hd : d ≤ B) (hb : a ≤ B)
    (hc : Cmd.Runs m (ready s d n a) B t w c) :
    Cmd.Runs m (start s d n a) B (30*n.sqrt+80+t) w (setup c) := by
  let u := start s d n a
  let v := push u n.sqrt
  let p := push v n
  let q := push p (H n)
  let r := push q (balanced n 1 a)
  have h1 := (scale_small hw).2.2
  have h2 := Nat.sqrt_le_self n
  have h3 := height_le hn
  have x := root_ok m (push (push s d) a) (scale_small hw).1
  have z := slot_ok m 1 (s:=v) (x:=n) rfl (by omega : n ≤ B)
  have y := save_ok (slot_ok m 1 (s:=p) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B))
    (height_ok m p hn hw)
  have l := balanced_ok m (s:=q) (i:=0) (j:=2) (k:=4) hn ha hw hb rfl rfl rfl
  have k := slot_ok m 3 (s:=r) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B)
  have j := slot_ok m 7 (s:=push r n.sqrt) (x:=d) rfl hd
  exact (Cmd.save_ok x (Cmd.save_ok z (Cmd.save_ok y (Cmd.save_ok l
    (Cmd.save_ok k (Cmd.save_ok j hc)))))).mono (by omega)

def tableProgram : Cmd := setup prepare

theorem table_program (m s : Mem) (hn : 0 < n) (ha : 0 < a) (hb : a ≤ B)
    (hm : 32*H n ≤ n.sqrt) (hw : (n+2)^50 ≤ B)
    (hd : d+259*n.sqrt+2 ≤ B) :
    ∃ w, Cmd.Runs m (start s d n a) B (7300*(n.sqrt+1)) w tableProgram ∧
      Keeps d (footprint n (balanced n 1 a)) m w ∧ Tables w d n (balanced n 1 a) ∧
      Tags w d n (balanced n 1 a) ∧ Cost.Resolution n (balanced n 1 a) := by
  have hs := resolution_balanced (a:=1) ha ha hm
  have h1 := hs.1
  have h2 := hs.2.1
  have h3 : (n+2)^3 ≤ B := (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide)).trans hw
  have h : Space d n (balanced n 1 a) B :=
    ⟨hn,by omega,(allowance_fits h2).trans hw,by unfold endTags tagsAt sumsAt size; omega⟩
  obtain ⟨w,hw',hk,ht,hg⟩ := prepare_ok h m (push (start s d n a) n.sqrt) h2
  exact ⟨w,(setup_ok s hn ha h3 (by omega) hb hw').mono (by omega),hk,ht,hg,hs⟩

end BSV2.RAM.Lookup
