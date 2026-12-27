import BSV2.RecoverCalls

/-! Memory rules for the part of the arena from block i onwards.
The passed subprogram can reuse an arbitrary part of this interval. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Prefix (Input)
variable {n b i j k a r S B : ℕ} {m u v : Mem} {F G : ℕ → ZMod b}

def Area (n i : ℕ) (m u : Mem) := Keeps (block n i) (block n 14-block n i) m u

theorem Area.of_keeps (h : Keeps a r m u) (hi : block n i ≤ a) (he : a+r≤block n 14) :
    Area n i m u := h.subset hi (by omega)

theorem Area.vector (hi : i≤j) (hj : j<14) (h : Keeps (block n j+1) n.sqrt m u) :
    Area n i m u := by
  have := block_mono n hi
  have := gap_vec n hj
  exact of_keeps h (by omega) (by omega)

theorem Area.refl (n i : ℕ) (m : Mem) : Area n i m m := fun _ _ => rfl

theorem Area.widen (h : Area n j m u) (hi : i≤j) (hj : j≤14) : Area n i m u := by
  have hh := block_mono n hi
  have hl := block_mono n hj
  exact of_keeps h hh (by omega)

theorem Area.trans (h : Area n i m u) (hu : Area n i u v) : Area n i m v :=
  Keeps.trans h hu

theorem Area.next (h : Area n i m u) (hu : Area n j u v) (hi : i≤j) (hj : j≤14) :
    Area n i m v := h.trans (hu.widen hi hj)

theorem Area.input (h : Area n i m u) (hf : Input m n (block n j) F) (hj : j < i) :
    Input u n (block n j) F := hf.left h (gap_vec n hj)

theorem Area.table (h : Area n i m u) (hf : Prefix.Table m n (block n j) F) (hj : j < i) :
    Prefix.Table u n (block n j) F := hf.left h (gap_table n hj)

theorem Area.raw (h : Area n i m u) (hf : Inputs n F G m) : Inputs n F G u :=
  hf.left h ((before_scratch n).trans (block_mono n (Nat.zero_le _)))

theorem Area.ready (h : Area n i m u) (hs : S ≤ n.sqrt)
    (hf : Preparation.Ready m (scratch n) n S) :
    Preparation.Ready u (scratch n) n S :=
  Preparation.ready_left hf hs h ((origin n).symm.le.trans (block_mono n (Nat.zero_le _)))

structure Stock (m : Mem) (n S : ℕ) (F G : ℕ → ZMod b) : Prop where
  ready : Preparation.Ready m (scratch n) n S
  trim : Prefix.reducer n b (block n 0) m
  massF : Input m n (block n 1) (mass n F)
  massG : Input m n (block n 2) (mass n G)
  tailF : Input m n (block n 3) (tail n F)
  tailG : Input m n (block n 4) (tail n G)

theorem Stock.left (h : Stock m n S F G) (z : Space n b S B) (hk : Area n i m u) (hi : 5 ≤ i) :
    Stock u n S F G :=
  ⟨hk.ready z.upper h.ready,ArrayAt.left h.trim hk (z.reduce_room (by omega)),
    hk.input h.massF (by omega),hk.input h.massG (by omega),
    hk.input h.tailF (by omega),hk.input h.tailG (by omega)⟩

theorem Stock.first (h : Stock m n S F G) (z : Space n b S B) :
    Tags m n (Recovery.first n S) z.labels.A := h.ready.grid.tags.first

theorem Stock.last (h : Stock m n S F G) (z : Space n b S B) :
    Tags m n (Recovery.last n S) z.labels.C := h.ready.grid.tags.last

end BSV2.RAM.Recovery
