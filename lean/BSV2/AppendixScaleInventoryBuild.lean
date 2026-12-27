import BSV2.AppendixScaleInstallMono
import BSV2.AppendixScaleInstallShear

/-! The descriptor directory can grow at its front, independently of the
higher-address stage storage. Both installers preserve that invariant. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b U G lo hi bound e : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {ts : List (Ticket I E)}

def Ticket.Above (lo : ℕ) : Ticket I E → Prop
  | .mono _ t p => lo ≤ t ∧ lo ≤ p
  | .shear _ o => lo ≤ o

theorem Ticket.booked_transfer (h : Whole J S) {x : Ticket I E}
    (hx : x.Booked W C h m hi) (hl : x.Above lo) (hb : hi ≤ bound)
    (hv : ∀ i, lo ≤ i → i < hi → v i=m i) : x.Booked W C h v bound := by
  cases x with
  | mono M t p =>
    obtain ⟨ht,hp,hd⟩ := hx
    obtain ⟨hlo,hpo⟩ := hl
    refine ⟨ht.trans hb,hp.trans hb,⟨?_,?_⟩⟩
    · intro i
      have hix := (encoding (home C h) i).isLt
      change (encoding (home C h) i).val < S.card at hix
      exact (hv _ (by omega) (by omega)).trans (hd.source i)
    · intro i j
      have hix : p+(encoding (home C h) i).val*U+U ≤ p+S.card*U := row_end _ _ _ _
      have hj := j.isLt
      exact (hv _ (by omega) (by omega)).trans (hd.coeff i j)
  | shear Q o =>
    obtain ⟨ho,hl'⟩ := hx
    exact ⟨ho.trans hb,hl'.transfer (fun i hi₁ hi₂ => hv i (hi₁.trans' hl) (hi₂.trans_le ho))⟩

structure BuildInventory (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (h : Whole J S)
    (ts : List (Ticket I E)) (m : Mem) (e lo hi : ℕ) : Prop where
  inventory : Inventory W C h ts m e hi
  dir : lo ≤ hi
  floor : ∀ i : Fin ts.length, (ts.get i).Above lo

theorem BuildInventory.empty (h : Whole J S) (he : e ≤ hi) (hd : lo ≤ hi) :
    BuildInventory W C h [] m e lo hi :=
  ⟨⟨by simpa using he,fun j => j.elim0,fun j => j.elim0⟩,hd,fun j => j.elim0⟩

theorem BuildInventory.publish (h : Whole J S) {x : Ticket I E}
    (old : BuildInventory W C h ts m e lo hi)
    (he : entryAt e ts.length+3 ≤ lo) (hb : hi ≤ bound)
    (hf : InstallFrame (entryAt e ts.length) hi bound m v)
    (hx : x.Words v (entryAt e ts.length)) (hd : x.Booked W C h v bound)
    (hl : x.Above lo) :
    BuildInventory W C h (ts++[x]) v e lo bound := by
  have hn : (ts++[x]).length=ts.length+1 := List.length_append
  have hdir := old.dir
  have hbook (i : ℕ) (hlow : lo ≤ i) (hhigh : i < hi) : v i=m i :=
    hf i (Or.inr (by omega)) (Or.inl hhigh)
  have hbnd : e+(ts++[x]).length*3 ≤ bound := by unfold entryAt at he; omega
  have extend (j : Fin (ts++[x]).length) :
      (List.get (ts++[x]) j).Words v (entryAt e j.val) ∧
      (List.get (ts++[x]) j).Booked W C h v bound ∧ (List.get (ts++[x]) j).Above lo := by
    by_cases hj : j.val < ts.length
    · let i : Fin ts.length := ⟨j.val,hj⟩
      have ht : (ts++[x]).get j=ts.get i := List.getElem_append_left hj
      have heal : entryAt e j.val+3 ≤ entryAt e ts.length := by unfold entryAt; omega
      rw [ht]
      refine ⟨(old.inventory.words i).retain heal ?_,
        Ticket.booked_transfer h (old.inventory.booked i) (old.floor i) hb hbook,old.floor i⟩
      intro k hk
      exact hf k (Or.inl hk) (Or.inl (by omega))
    · have hj' : j.val=ts.length := by have := j.isLt; omega
      have ht : (ts++[x]).get j=x := by
        change (ts++[x])[j.val]=x
        rw [List.getElem_append_right (by omega : ts.length ≤ j.val)]
        simp [hj']
      rw [ht,hj']
      exact ⟨hx,hd,hl⟩
  exact ⟨⟨hbnd,fun j => (extend j).1,fun j => (extend j).2.1⟩,
    hdir.trans hb,fun j => (extend j).2.2⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
