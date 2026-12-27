import BSV2.GridRunSampleTypes
import BSV2.LunaSelectGridTail
import BSV2.LunaSpaceGridHeader
import BSV2.GridRunAccess
import BSV2.RAMPlateBuffer
import BSV2.RAMDotAccumulate
import BSV2.RAMWorkLoop

/-! Add one scaled source coordinate to a destination coordinate in each physical pack. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d : ℕ} {b : Family p d}

def scatter (z : WideJob p d b) (a b' : Site z) (c : ZMod (p^(d+1))) (D : Plate z) :
    Plate z := fun g o l => if b'=o then c * D g a l else 0

private def plateIx (z : WideJob p d b) (g : Fin z.val.packs) (x : Site z) : Fin (extent z) :=
  finProdFinEquiv (g,finProdFinEquiv (code z x.1,x.2))

private theorem plateIx_val (z : WideJob p d b) (g : Fin z.val.packs) (x : Site z) :
    (plateIx z g x).val =
      g.val*(points z*rankAt z)+(code z x.1).val*rankAt z+x.2.val := by
  change x.2.val + rankAt z * (code z x.1).val + (points z*rankAt z)*g.val = _
  ring

private theorem plateIx_inj (z : WideJob p d b) :
    Function.Injective (fun q : Fin z.val.packs × Site z => plateIx z q.1 q.2) := by
  rintro ⟨g,x⟩ ⟨h,y⟩ he
  change finProdFinEquiv (g,finProdFinEquiv (code z x.1,x.2)) =
    finProdFinEquiv (h,finProdFinEquiv (code z y.1,y.2)) at he
  obtain ⟨hg,hxy⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
  obtain ⟨hx,hj⟩ := Prod.mk.inj (finProdFinEquiv.injective hxy)
  exact Prod.ext hg (Prod.ext ((code z).injective hx) hj)

private theorem plate_read {z : WideJob p d b} {m : Mem} {dst : ℕ} {A : Plate z}
    (h : Groups (code z) m dst A) (g : Fin z.val.packs) (x : Site z) :
    Rep (A g x) (m (dst+(plateIx z g x).val)) := by
  have hh := h g x.1 x.2
  change Rep (A g x) (m (dst + g.val*(points z*rankAt z) +
    (code z x.1).val*rankAt z+x.2.val)) at hh
  rw [plateIx_val]
  simpa only [Nat.add_assoc] using hh

private theorem plate_groups {z : WideJob p d b} {m : Mem} {dst : ℕ} {A : Plate z}
    (h : ∀ g x, Rep (A g x) (m (dst+(plateIx z g x).val))) :
    Groups (code z) m dst A := by
  intro g x j
  have hh := h g (x,j)
  rw [plateIx_val] at hh
  change Rep (A g (x,j)) (m (dst + g.val*(points z*rankAt z) +
    (code z x).val*rankAt z+j.val))
  simpa only [Nat.add_assoc] using hh

private theorem plate_write {z : WideJob p d b} {m : Mem} {dst : ℕ} {A : Plate z}
    (h : Groups (code z) m dst A) (g : Fin z.val.packs) (x : Site z)
    {v : V (p^(d+1)) z.val.lanes} {w : ℕ} (hw : Rep v w) :
    Keeps dst (extent z) m (write m (dst+(plateIx z g x).val) w) ∧
      Groups (code z) (write m (dst+(plateIx z g x).val) w) dst
        (fun i y => if (i,y)=(g,x) then v else A i y) := by
  classical
  refine ⟨Keeps.write_at (Nat.le_add_right ..) (Nat.add_lt_add_left (plateIx z g x).isLt _) _,?_⟩
  apply plate_groups
  intro i y
  by_cases he : (i,y)=(g,x)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simpa only [↓reduceIte,write] using hw
  have hn : dst+(plateIx z i y).val ≠ dst+(plateIx z g x).val := fun e =>
    he (plateIx_inj z (Fin.ext (Nat.add_left_cancel e)))
  simpa only [he,↓reduceIte,write,hn] using plate_read h i y

private def scatterPrefix (z : WideJob p d b) (a b' : Site z) (c : ZMod (p^(d+1)))
    (D A : Plate z) (n : ℕ) : Plate z :=
  fun g => A g + if g.val < n then scatter z a b' c D g else 0

private theorem prefix_next (z : WideJob p d b) (a b' : Site z) (c : ZMod (p^(d+1)))
    (D A : Plate z) (g : Fin z.val.packs) :
    scatterPrefix z a b' c D A (g.val+1) =
      fun i y => if (i,y)=(g,b') then A g b' + (fun l => c * D g a l)
        else scatterPrefix z a b' c D A g.val i y := by
  classical
  funext i y l
  by_cases hi : i=g
  · subst i
    by_cases hy : y=b'
    · subst y
      simp [scatterPrefix,scatter]
    · simp [scatterPrefix,scatter,hy,Ne.symm hy]
  · have hn : i.val ≠ g.val := fun e => hi (Fin.ext e)
    have hl : i.val < g.val+1 ↔ i.val < g.val := by omega
    have he : (i,y) ≠ (g,b') := fun e => hi (congrArg Prod.fst e)
    simp [scatterPrefix,hl,he]

private theorem prefix_done (z : WideJob p d b) (a b' : Site z) (c : ZMod (p^(d+1)))
    (D A : Plate z) : scatterPrefix z a b' c D A z.val.packs = A + scatter z a b' c D := by
  classical
  funext g
  simp [scatterPrefix,g.isLt]

variable [hp : Fact p.Prime]
set_option maxHeartbeats 1000000 in
theorem scatter_plate {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {src dst : X → ℕ}
    (t : Live (frame p d b) Γ (fun s => (u s).val))
    (hs : Frozen Γ src) (hd : Frozen Γ dst)
    (x y : ∀ s, AddressAt (u s)) (j k : ∀ s, Fin (rankAt (u s)))
    (c : X → ZMod (p^(d+1)))
    (hx : Frozen Γ (fun s => (code (u s) (x s)).val))
    (hy : Frozen Γ (fun s => (code (u s) (y s)).val))
    (hj : Frozen Γ (fun s => (j s).val)) (hk : Frozen Γ (fun s => (k s).val))
    (hc : Frozen Γ (fun s => (c s).val))
    (D A : ∀ s, Plate (u s))
    (hD : ∀ s, Groups (code (u s)) (Γ.mem s) (src s) (D s))
    (hA : ∀ s, Groups (code (u s)) (Γ.mem s) (dst s) (A s))
    (sep : ∀ s, Separate (src s) (extent (u s)) (dst s) (extent (u s))) :
    Work Γ (fun s => (u s).val.packs) (fun s w =>
      Keeps (dst s) (extent (u s)) (Γ.mem s) w ∧
      Groups (code (u s)) w (dst s)
        (A s + scatter (u s) (x s,k s) (y s,j s) (c s) (D s))) := by
  classical
  have : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let P s := scatterPrefix (u s) (x s,k s) (y s,j s) (c s) (D s) (A s)
  let I s n m := Keeps (dst s) (extent (u s)) (Γ.mem s) m ∧
    Groups (code (u s)) m (dst s) (P s n)
  have init s : I s 0 (Γ.mem s) := by
    refine ⟨.refl _ _ _,?_⟩
    have he : P s 0 = A s := by funext g; simp [P,scatterPrefix]
    rw [he]
    exact hA s
  refine (Work.scan ((shape b).lines t) init ?_).post ?_
  · intro Y Δ f v n cn hn H
    let g (s : Y) : Fin (u (f s)).val.packs := ⟨n s,hn s⟩
    have tp := (point_count (u:=u) t).scope v
    have tr := (order_fast (u:=u) t).scope v
    have tw := v.wide (t.wide (bitSpace b (p^(d+1))))
    have cc := PackedQuery.broadcast ((width b) (t.trans v)) tw (r:=fun s => c (f s)) (hc v)
    have cd := PackedRows.read
      (D:=fun s => flattenRows (code (u (f s))) (D (f s))) (i:=g)
      (j:=fun s => code (u (f s)) (x (f s))) (l:=fun s => k (f s))
      (hs v) tp.num tr.num tw cn.num (hx v) (hk v)
      (fun s => (flatten_iff.mpr (hD _)).retain ((sep _).keep (H s).1))
    have cv : PackedQuery Δ (fun s => D (f s) (g s) (x (f s),k (f s))) :=
      cd.congr (fun s => by simp [flattenRows])
    have ca := PackedRows.read
      (D:=fun s => flattenRows (code (u (f s))) (P (f s) (n s))) (i:=g)
      (j:=fun s => code (u (f s)) (y (f s))) (l:=fun s => j (f s))
      (hd v) tp.num tr.num tw cn.num (hy v) (hj v)
      (fun s => flatten_iff.mpr (H s).2)
    have ca' : PackedQuery Δ (fun s => A (f s) (g s) (y (f s),j (f s))) :=
      ca.congr (fun s => by simp [flattenRows,P,scatterPrefix,g])
    have cw := PackedQuery.binary ((width b) (t.trans v)) tw (·+·) ca'
      (PackedQuery.binary ((width b) (t.trans v)) tw (·*·) cc cv)
    obtain ⟨w,cw,hw⟩ := cw.emit
    have ci : Quick Δ (fun s => (plateIx (u (f s)) (g s) (y (f s),j (f s))).val) := by
      refine ((((cn.num.mul (tp.num.mul tr.num)).add ((hy v).mul tr.num)).add (hj v))).congr ?_
      intro s
      exact (plateIx_val (u (f s)) (g s) (y (f s),j (f s))).symm
    apply Work.store ((hd v).add ci) cw
    intro s
    have q := plate_write (H s).2 (g s) (y (f s),j (f s)) (hw s)
    refine ⟨(H s).1.trans q.1,?_⟩
    rw [show n s = (g s).val from rfl,show P (f s) ((g s).val+1) = _ from
      prefix_next (u (f s)) (x (f s),k (f s)) (y (f s),j (f s)) (c (f s))
        (D (f s)) (A (f s)) (g s)]
    exact q.2
  intro s w hw
  exact ⟨hw.1,by simpa only [P,prefix_done] using hw.2⟩

end
end BSV2.RAM.GridRun.Job.WideJob









