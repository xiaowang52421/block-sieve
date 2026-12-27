import BSV2.AppendixScaleInventoryBuild

/-! A stage installer extends the physical directory immediately, so its
result is ready for the same forward/reverse walker as earlier entries. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F r u q g a d c h rank mask src coef base lo hi : ℕ} {m : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {ts : List (Ticket I E)}

theorem publish_mono_ok [Fact (1 < b)] (s : Mem) (hw : Whole J S)
    {M : ∀ i, Mono (I i) E}
    (old : BuildInventory W C hw ts m base lo hi)
    (directory : entryAt base ts.length+3 ≤ lo)
    (setup : Axis.DeckRoom b B l U G F (total I) c hi (hi+total I) h)
    (hx : Axis.Input W C M J m r F u q g a d c)
    (hm : Mapping (home C hw) m mask rank)
    (hr : rank+mapSize (total I) ≤ hi) (hs : h+Axis.room U ≤ src)
    (hp : src+S.card ≤ coef) (hq : coef+S.card*U ≤ B) :
    ∃ v, Cmd.Runs m (installMonoRegs s U G F r u q g a d hi (hi+total I) h (total I)
        S.card rank src coef (entryAt base ts.length)) B
        (installMonoTime b G U (total I) S.card) v (installMono b l) ∧
      InstallFrame (entryAt base ts.length) hi (coef+S.card*U) m v ∧
      BuildInventory W C hw (ts++[.mono M src coef]) v base lo (coef+S.card*U) := by
  have hh := setup.coeffs
  have hlow := old.dir
  obtain ⟨v,hv,hf,he,hb⟩ := installMono_ok s hw setup hx hm hr hs hp hq (directory.trans hlow)
  exact ⟨v,hv,hf,old.publish hw directory (by omega) hf he hb ⟨by omega,by omega⟩⟩

theorem publish_shear_ok (s : Mem) (hw : Whole J S)
    {M : ∀ i, Sync.Match (I i)} {raw o : ℕ}
    (old : BuildInventory W C hw ts m base lo hi)
    (directory : entryAt base ts.length+3 ≤ lo)
    (hr : Grid.Clock.Rows C M m r raw F c)
    (hm : Grid.Mask (layout C (Grid.Clock.pairs M) hw) m mask c)
    (hg : g+G ≤ c) (gate : ∀ i : Fin G, m (g+i.val)=if i∈J then 1 else 0)
    (hc : c ≤ hi) (hb : hi+Grid.Clock.extent G F ≤ o) (hF : F ≤ B)
    (hN : 0 < total I) (ho : o+Grid.reserved (total I) ≤ B) :
    ∃ v, Cmd.Runs m (installShearRegs s G r raw F hi g mask o (total I)
        (entryAt base ts.length)) B (installShearTime G F (total I)) v installShear ∧
      InstallFrame (entryAt base ts.length) hi (o+Grid.reserved (total I)) m v ∧
      BuildInventory W C hw (ts++[.shear (Grid.Clock.pairs M) o]) v
        base lo (o+Grid.reserved (total I)) := by
  have hlow := old.dir
  obtain ⟨v,hv,hf,he,hbook⟩ :=
    installShear_ok s W hw hr hm hg gate hc hb hF hN ho (directory.trans hlow)
  exact ⟨v,hv,hf,old.publish hw directory (by omega) hf he hbook (by change lo ≤ o; omega)⟩

theorem installMono_bound (b G N V U : ℕ) (hu : 0 < U) (hv : V ≤ N) :
    installMonoTime b G U N V ≤
      73+N*((G+1)*(Axis.buildRate b*U*(ShortCost.bits U)^32)+37+11*U) := by
  have ha := Axis.build_bound b G N hu
  have hv' := Nat.mul_le_mul_right (37+11*U) hv
  unfold installMonoTime projectTime
  simp only [Nat.mul_add] at hv' ⊢
  omega

theorem installShear_bound (G F N : ℕ) (hf : F ≤ N) (hn : 0 < N) :
    installShearTime G F N ≤ 508+N*(282+423*G) := by
  have h₁ := Nat.mul_le_mul_right G (show 90+F*72 ≤ N*(90+72) by
    have hf' := Nat.mul_le_mul_right 72 hf
    omega)
  unfold installShearTime Grid.Clock.bookTime Grid.prepareTime
  calc
    43+(14+G*(90+F*72))+(451+282*N+261*N*G)
        ≤ 43+(14+N*(90+72)*G)+(451+282*N+261*N*G) := by
          rw [Nat.mul_comm G (90+F*72)]
          omega
    _ = 508+N*(282+423*G) := by ring

theorem BuildInventory.finish (hw : Whole J S)
    (old : BuildInventory W C hw ts m base lo hi)
    {data : ℕ} {v : Mem} (hd : hi ≤ data) (hk : ∀ i < hi, v i=m i) :
    Inventory W C hw ts v base data := by
  have hb := old.inventory.bound
  refine ⟨hb.trans hd,?_,fun i =>
    Ticket.booked_transfer hw (old.inventory.booked i) (old.floor i) hd (fun j _ hj => hk j hj)⟩
  intro i
  exact (old.inventory.words i).retain (by have := i.isLt; unfold entryAt; omega) hk

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
