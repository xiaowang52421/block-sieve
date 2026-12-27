import BSV2.AppendixScaleFactorySlot

/-! Uniform installation of one raw record, with a postcondition on
the published prefix and a frame for the next iteration. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N V t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {x : Layer I E} {xs : List (Layer I E)} {ts : List (Ticket I E)}

theorem one_ok [Fact (1<b)] (s : Mem) (h : Whole J S)
    (hr : Slot d b B l G F (total I) S.card U p t (entryAt d.directory ts.length))
    (hc : Common W C h d m) (hx : x.Raw W C d F p m)
    (old : BuildInventory W C h ts m d.directory d.tables t) :
    ∃ v, Cmd.Runs m (oneRegs s d G F (total I) S.card U p t (entryAt d.directory ts.length))
        B (x.time b G F (total I) S.card U) v (one b l) ∧
      InstallFrame (entryAt d.directory ts.length) t (t+pitch G F (total I) S.card U) m v ∧
      BuildInventory W C h
        (ts++[x.ticket (t+offset G F (total I) U) S.card]) v d.directory d.tables
        (t+pitch G F (total I) S.card U) := by
  let f := oneRegs s d G F (total I) S.card U p t (entryAt d.directory ts.length)
  obtain ⟨hp,hd,_,hv,hB⟩ := hr.bounds
  have cp := slot_ok m 0 (s:=f) (x:=p) rfl (show p≤B by omega)
  cases x with
  | mono M =>
    obtain ⟨hs,hp',hb⟩ := hr.mono_space
    have hwork : Axis.DeckRoom b B l U G F (total I) d.directory t (t+total I)
        (t+total I+total I*U) :=
      ⟨⟨hr.fit,by have := hc.gates;omega,hr.stride,hr.full,by omega,by omega⟩,
        hd,le_rfl,le_rfl⟩
    have hi : Axis.Input W C M J m d.radix F (p+1) (p+1+G*F) d.gate d.inv d.front d.directory :=
      ⟨hx.2,hc.axis h,hc.tables,hc.inverse,hc.front⟩
    obtain ⟨v,run,hk,book⟩ := publish_mono_ok (coef:=t+offset G F (total I) U+S.card) f h old
      hr.entry hwork hi hc.mapping (hc.ranks.trans hd) hs le_rfl (hp'.trans hb)
    have tag := read_ok cp hx.1 (Nat.zero_le _)
    have args := mono_args hr s h hc hi.rows.sizes.room
    refine ⟨v,(Cmd.no_ok tag _ (Cmd.call_ok args run)).mono ?_,?_,extend_inventory h book hp'⟩
    · simp only [Layer.time];omega
    · intro j hj ht
      exact hk j hj (by omega)
  | shear M =>
    obtain ⟨hs,hp',hb⟩ := hr.shear_space
    obtain ⟨v,run,hk,book⟩ := publish_shear_ok f h old hr.entry hx.2 (hc.sites h _)
      hc.gates hc.gate hd hs hr.stride hr.size (hp'.trans hb)
    have tag := read_ok cp hx.1 hB
    have args := shear_args hr s h hc hx.2.arities.room
    refine ⟨v,(Cmd.yes_ok tag one_ne_zero (Cmd.call_ok args run) _).mono ?_,?_,
      extend_inventory h book hp'⟩
    · simp only [Layer.time];omega
    · intro j hj ht
      exact hk j hj (by omega)

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
