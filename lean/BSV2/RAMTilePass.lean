import BSV2.RAMWeave
import BSV2.RAMStream

/-! A scratch tile isolates every pass from its input, then the rows
are copied back. The same scratch words are reused in every pass. -/
namespace BSV2.RAM.Tile
open Packed.Bits Expr Planes
variable {b k B j d : ℕ} {s m : Mem} {M : Ix k → V b (2^k)}

def fill := stream 6 4 butterfly
def copyBack := stream 5 4 (load (op .add (reg 7) (reg 0)))
def work : Cmd := .seq fill copyBack
def pass (b : ℕ) : Cmd := .save (make b 0 2 false) (.save (make b 1 3 true) work)
def transpose (b : ℕ) : Cmd := .repeatN (reg 0) (pass b)

def Data (M : Ix k → V b (2^k)) (i z : ℕ) := ∀ h : i < 2^k, Rep (M ⟨i,h⟩) z

theorem stored_of_fill (hf : Filled d (2^k) (Data M) m) : Cube.Stored m d M :=
  fun i => hf i i.isLt i.isLt

theorem stored_left {w : Mem} {a r : ℕ} (hp : Cube.Stored m d M)
    (h : d+2^k ≤ a) (hk : Keeps a r m w) : Cube.Stored w d M := by
  intro i
  rw [hk _ (Or.inl (by have := i.isLt; omega))]
  exact hp i

theorem stored_right {w : Mem} {a r : ℕ} (hp : Cube.Stored m d M)
    (h : a+r ≤ d) (hk : Keeps a r m w) : Cube.Stored w d M := by
  intro i
  rw [hk _ (Or.inr (by omega))]
  exact hp i

variable (h : Room b k B d)
include h

theorem fill_ok [NeZero b] (s : Mem) (hj : j < k) (hp : Cube.Stored m d M) :
    ∃ w, Cmd.Runs m (flags s b k d j) B (3+2^k*34) w fill ∧
      Keeps (d+2^k) (2^k) m w ∧ Cube.Stored w (d+2^k) (round j M) := by
  have hs (i : ℕ) (hi : i < 2^k) (v : Mem) (hv : Keeps (d+2^k) i m v)
      (_ : Filled (d+2^k) i (Data (round j M)) v) :
      ∃ z, Runs v (push (flags s b k d j) i) B 27 z butterfly ∧ Data (round j M) i z := by
    obtain ⟨z,hz,he⟩ := butterfly_ok h s hj ⟨i,hi⟩ (stored_left hp le_rfl hv)
    exact ⟨z,hz,fun _ => he⟩
  obtain ⟨w,hw,hk,hf⟩ := stream_ok (s:=flags s b k d j) (i:=6) (j:=4)
    h.storage rfl rfl _ hs
  exact ⟨w,hw,hk,stored_of_fill hf⟩

theorem copy_ok (s : Mem) (j : ℕ) (hp : Cube.Stored m (d+2^k) M) :
    ∃ w, Cmd.Runs m (flags s b k d j) B (3+2^k*11) w copyBack ∧
      Keeps d (2^k) m w ∧ Cube.Stored w d M := by
  have hs (i : ℕ) (hi : i < 2^k) (v : Mem) (hv : Keeps d i m v)
      (_ : Filled d i (Data M) v) :
      ∃ z, Runs v (push (flags s b k d j) i) B 4 z (load (op .add (reg 7) (reg 0))) ∧ Data M i z := by
    let u := push (flags s b k d j) i
    have ht := h.storage
    have x := slot_ok v 7 (s:=u) (x:=d+2^k) rfl h.cube.size
    have y := slot_ok v 0 (s:=u) (x:=i) rfl (hi.le.trans h.cube.n)
    have hrep := stored_right hp (by omega : d+i ≤ d+2^k) hv ⟨i,hi⟩
    exact ⟨_,load_ok (add_ok x y (by omega)) (hrep.1.le.trans h.space.fits),fun _ => hrep⟩
  obtain ⟨w,hw,hk,hf⟩ := stream_ok (s:=flags s b k d j) (i:=5) (j:=4)
    h.cube.size rfl rfl _ hs
  exact ⟨w,hw,hk,stored_of_fill hf⟩

def passCost (b k : ℕ) := 20+(32*b+45)*2^k
def time (b k : ℕ) := 3+k*(passCost b k+3)

theorem pass_ok [NeZero b] (s : Mem) (hj : j < k) (hp : Cube.Stored m d M) :
    ∃ w, Cmd.Runs m (push (indices s k d) j) B (passCost b k) w (pass b) ∧
      Keeps d (2^k+2^k) m w ∧ Cube.Stored w d (round j M) := by
  let u := push (indices s k d) j
  have hm := hj.le.trans h.cube.height
  have e := make_ok h.space h.cube.two (s:=u) (j:=j) (u:=0) rfl hm (i:=2) rfl m false
  have g := make_ok h.space h.cube.two (s:=push u (mask j false (b*2^k)))
    (j:=j) (u:=1) rfl hm (i:=3) rfl m true
  obtain ⟨v,hv,hk,hp'⟩ := fill_ok h s hj hp
  obtain ⟨w,hw,hk',hf⟩ := copy_ok h s j hp'
  refine ⟨w,(Cmd.save_ok e (Cmd.save_ok g (Cmd.seq_ok hv hw))).mono ?_,?_,hf⟩
  · unfold passCost
    exact le_of_eq (by ring)
  · intro i hi
    rw [hk' _ (by omega),hk _ (by omega)]

theorem transpose_ok [NeZero b] (s : Mem) (hp : Cube.Stored m d M) :
    ∃ w, Cmd.Runs m (indices s k d) B (time b k) w (transpose b) ∧
      Keeps d (2^k+2^k) m w ∧ Cube.Stored w d (fun i l => M l i) := by
  let I (j : ℕ) (w : Mem) := Keeps d (2^k+2^k) m w ∧ Cube.Stored w d (iterate M j)
  have hi : I 0 m := ⟨Keeps.refl _ _ _,hp⟩
  have hs (j : ℕ) (hj : j < k) (w : Mem) (hw : I j w) :
      ∃ v, Cmd.Runs w (push (indices s k d) j) B (passCost b k) v (pass b) ∧ I (j+1) v := by
    obtain ⟨v,hv,hk,hv'⟩ := pass_ok h s hj hw.2
    exact ⟨v,hv,fun a ha => (hk a ha).trans (hw.1 a ha),hv'⟩
  have hn := slot_ok m 0 (s:=indices s k d) (x:=k) rfl h.cube.height
  obtain ⟨w,hw,hk,hf⟩ := Cmd.repeat_const hn I hi hs
  have he : iterate M k = fun i l => M l i := funext (fun i => funext (transposed M i))
  rw [he] at hf
  exact ⟨w,hw.mono (by unfold time; omega),hk,hf⟩

end BSV2.RAM.Tile
