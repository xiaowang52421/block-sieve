import BSV2.RAMMainLimits

/-! Execute both local products, including the transposed product,
on one actual frequency group without any input circuit or oracle. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

structure Records (x : Job p d b) (A B : x.Band) (m : Mem) : Prop where
  coeffs : x.Coeffs m
  inverse : x.Prepared m
  first : Switch.Striped (n:=x.n) (P:=x.P) m (block x.n 11) A
  second : Switch.Striped (n:=x.n) (P:=x.P) m (block x.n 12) B

theorem Records.left {x : Job p d b} {A B : x.Band} {m w : Mem} {k n : ℕ}
    (h : x.Records A B m) (hk : Keeps k n m w) (he : block x.n 13≤k) : x.Records A B w :=
  ⟨h.coeffs.left hk ((Recovery.block_mono _ (by decide : 10≤13)).trans he),
   h.inverse.left hk ((Recovery.block_mono _ (by decide : 11≤13)).trans he),
   h.first.left hk ((x.packed_room (by decide : 11<13)).trans he),
   h.second.left hk ((x.packed_room (by decide : 12<13)).trans he)⟩

def kernelTime (x : Job p d b) :=
  Freq.charge (p^(d+1))*x.cells*(ShortCost.bits x.cells)^32

def kernelWords (x : Job p d b) := Freq.space x.Q x.U

def answer (x : Job p d b) (A B : x.Band) (r : x.Index) (w : Mem) :=
  Freq.Sheet w (x.offset 14 r) (x.operand (x.product A B) r)

variable {A B : ∀ x, (f x).Band} {r : ∀ x, (f x).Index}

theorem multiply (t : Live (frame p d b) Γ f) (hr : Frozen Γ (fun x => (r x).val))
    (hs : ∀ x, (f x).Records (A x) (B x) (Γ.mem x))
    (hw : ∀ x, Freq.Sheet (Γ.mem x) (block (f x).n 13) ((f x).panel (r x))) :
    Work Γ (fun x => (f x).kernelTime) (fun x w =>
      Keeps ((f x).offset 14 (r x)) (f x).kernelWords (Γ.mem x) w ∧
      (f x).answer (A x) (B x) (r x) w) := by
  let q := p^(d+1)
  have addr := fun j => (bucketAddr (r:=r) t j hr).num
  have args := Ports.cons (width t) (.cons (config.length t) (.cons (shape.rank t)
    (.cons (invAddr t) (.cons (polyAddr t) (.cons (addr 11) (.cons (addr 12)
      (.cons (gapAt 13 t) (.cons (addr 14) .nil))))))))
  apply Work.call (Freq.kernel q (Supply.base p)) args (t.wide ceiling_wide)
  intro x
  let z := f x
  let : Fact (1<p^(d+1)) := ⟨two p d⟩
  let : NeZero z.lanes := ⟨(lanes_pos ..).ne'⟩
  have ha := (z.striped _ _ _).mp (hs x).first (r x)
  have hb := (z.striped _ _ _).mp (hs x).second (r x)
  obtain ⟨w,hc,hk,hh⟩ := (z.kernel_fit (r x)).many z.kernel (Γ.regs x)
    (hs x).inverse ha hb (hw x)
  refine ⟨w,hc,hk,?_⟩
  unfold answer
  rw [← group_eq]
  exact hh

end

end BSV2.RAM.Main.Job
