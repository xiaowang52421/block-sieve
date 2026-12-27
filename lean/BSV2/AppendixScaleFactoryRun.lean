import BSV2.AppendixScaleFactoryInstall

/-! A single program installs an arbitrary list and applies the resulting
chain in place to all groups, in forward or transposed orientation. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}

noncomputable def Layer.piece : Layer I E → Piece I E
  | .mono M => .mono M
  | .shear M => .shear (Grid.Clock.pairs M)

omit [CommRing E] in
theorem ticket_pieces (d : Ports) (F N V U : ℕ) (xs : List (Layer I E)) :
    (tickets d F N V U xs).map Ticket.piece=xs.map Layer.piece := by
  apply List.ext_getElem
  · simp only [List.length_map,tickets_length]
  · intro i _ hi
    rw [List.length_map] at hi
    rw [List.getElem_map,List.getElem_map,ticket_at hi]
    cases xs[i] <;> rfl

def program (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.seq (install b l) (activeWalk b l driver)

noncomputable def time (P : Bank.Plan b) (d : Ports) (F U : ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (xs : List (Layer I E)) (k : ℕ) :=
  installTime b F (total I) S.card U xs+
    activeWalkTime P U J S (tickets d F (total I) S.card U xs) k

def replay (P : Bank.Plan b) (L u z f : ℕ) (rev : Bool) (k : ℕ) : Replay :=
  ⟨L,P.base,u,z,f,rev,k⟩

structure Ready (P : Bank.Plan b) (d : Ports) (B L l G F N V U n u z f R k : ℕ) : Prop where
  build : Room d b B l G F N V U n
  batch : BatchRoom P B L l U N V d.inv d.front u z f R k
  cache : P.stop≤d.directory
  start : d.block G F N V U n≤u

theorem program_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hr : Ready P d B L l G F (total I) S.card U xs.length u z f R k)
    (hp : P.Sound) (hb : P.ready m) (hc : Common W C h d m) (hx : Records W C d F m xs)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : Groups (encoding (home C h)) m u (fun i => gather (home C h) (Y i))) :
    ∃ w, Cmd.Runs m (regs s d (replay P L u z f rev k) G F (total I) S.card U xs.length)
        B (time P d F U J S xs k) w (program b l P.driver) ∧
      Untouched d.directory (z+footprint S.card U z f R) m w ∧
      Groups (encoding (home C h)) w u (fun i => gather (home C h)
        (evaluate (oriented rev (chainMatrix W J (xs.map Layer.piece))) (Y i))) := by
  obtain ⟨v,hv,hk,hbook⟩ := install_ok s (replay P L u z f rev k) h hr.build hc hx
  have hd := hr.start
  have hm := hr.batch.data
  have hh := hr.build.entries
  have hdir : d.directory≤u := by
    unfold entryAt at hh
    unfold Ports.block at hd
    omega
  have keep : Keeps d.directory u m v := fun j hj => hk j (by omega)
  have hc' := hc.retain h (fun j hj => hk j (Or.inl hj))
  have hready := hp.stable hb keep hr.cache
  have hi := hbook.finish (v:=v) h hd (fun _ _ => rfl)
  have hy' := hy.retain (v:=v) (fun j hj _ => hk j (Or.inr (hd.trans hj)))
  obtain ⟨w,hw,hwk,hout⟩ := hr.batch.active_walk_ok (extra s d G F (total I) S.card U)
    rev h hp hready hc'.tables hi Y hy'
  rw [tickets_length] at hw
  rw [ticket_pieces] at hout
  refine ⟨w,Cmd.seq_ok hv hw,?_,hout⟩
  intro j hj
  exact (hwk j (by omega) (by omega)).trans (hk j (by omega))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
