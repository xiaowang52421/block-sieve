import BSV2.RecoverPairs

/-! Reuse both complete forward tables for the two wing terms. Each
pass modifies the accumulator and the workspace above the tables. -/
namespace BSV2.RAM
open Expr Packets
open Prefix (Input Table capacity)
variable {n b S B i j k l : ℕ} {m u : Mem} {F G X Y A : ℕ → ZMod b}

theorem Prefix.Table.right (h : Table m n i F) (hk : Keeps j k m u)
    (hi : j+k ≤ i) : Table u n i F := by
  intro v r hv
  rw [hk _ (Or.inr (hi.trans (hv.location i).1)),h _ _ hv]

namespace Recovery

structure Whole (m : Mem) (n S : ℕ) (F G : ℕ → ZMod b) : Prop extends Stock m n S F G where
  firstTable : Table m n (block n 9) (restrictSmall n (mass n F))
  secondTable : Table m n (block n 10) (restrictSmall n (mass n G))

theorem Whole.keep (h : Whole m n S F G) (z : Space n b S B)
    {v : Mem} (hk : Area n 11 m u) (hv : Keeps (block n 6+1) n.sqrt u v) :
    Whole v n S F G := by
  have hh := Area.vector le_rfl (by decide : 6<14) hv
  have h₁ := gap_vec n (by decide : 6<9)
  have h₂ := gap_vec n (by decide : 6<10)
  exact ⟨(h.toStock.left z hk (by decide)).left z hh (by decide),
    (hk.table h.firstTable (by decide)).right hv (by omega),
    (hk.table h.secondTable (by decide)).right hv (by omega)⟩

def wingCmd (b k l : ℕ) := Cmd.seq (sweep true false b k l) (deposit false b)
def wingTime (n S : ℕ) := sweepTime n S+depositTime n

theorem Space.wing_ok [NeZero b] (z : Space n b S B) (h : Whole m n S F G)
    (ha : Input m n (block n 6) A)
    (hx : Input m n (block n k) X) (hy : Table m n (block n l) (restrictSmall n Y))
    (hk : k<11) (hl : l<11) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S 0 0) B (wingTime n S) u (wingCmd b k l) ∧
      Area n 6 m u ∧ Whole u n S F G ∧
      Input u n (block n 6) (fun t => A t+pull n.sqrt X Y t) := by
  obtain ⟨v,V,hv,ht⟩ := z.pull_pass h.toStock hx hy hk hl s
  obtain ⟨u,U,hu,he⟩ := z.deposit_ok (h.toStock.left z hv (by decide))
    (hv.input ha (by decide)) ht (by decide : 0<64) (by decide : 0<64) s false
  exact ⟨u,Cmd.seq_ok V U,
    (hv.widen (by decide : 6≤11) (by decide)).trans (Area.vector le_rfl (by decide) hu),
    h.keep z hv hu,he⟩

def wings (b : ℕ) := Cmd.seq (tables 1) (.seq (wingCmd b 3 10) (wingCmd b 4 9))
def wingsTime (n S : ℕ) := tablesTime n+2*wingTime n S
def withWings (n : ℕ) (F G A : ℕ → ZMod b) (t : ℕ) :=
  A t + pull n.sqrt (tail n F) (mass n G) t + pull n.sqrt (tail n G) (mass n F) t

theorem Space.wings_ok [NeZero b] (z : Space n b S B) (h : Stock m n S F G)
    (ha : Input m n (block n 6) A) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S 0 0) B (wingsTime n S) u (wings b) ∧
      Area n 6 m u ∧ Whole u n S F G ∧ Input u n (block n 6) (withWings n F G A) := by
  have tr (X : ℕ → ZMod b) (j : ℕ) (hj : j∈initial n.sqrt) :
      X j = restrictSmall n X j := (ite_eq_left (mem_initial.mp hj).2).symm
  obtain ⟨u,U,hu,hF,hG⟩ := z.tables_ok h.ready (h.massF.congr (tr _))
    (h.massG.congr (tr _)) (by decide) s 0 0
  have h' : Whole u n S F G := ⟨h.left z hu (by decide),hF,hG⟩
  obtain ⟨v,V,hv,hv',ha'⟩ := z.wing_ok h' (hu.input ha (by decide)) h'.tailF h'.secondTable
    (by decide) (by decide) s
  obtain ⟨q,Q,hq,hq',he⟩ := z.wing_ok hv' ha' hv'.tailG hv'.firstTable
    (by decide) (by decide) s
  exact ⟨q,(Cmd.seq_ok U (Cmd.seq_ok V Q)).mono (by unfold wingsTime; omega),
    (hu.widen (by decide : 6≤9) (by decide)).trans (hv.trans hq),hq',he⟩

end Recovery
end BSV2.RAM
