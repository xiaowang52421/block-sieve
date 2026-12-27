import BSV2.GenBits

/-! A table indexed by an entire word. Unlike a short table its
materialization incurs a separate linear factor in the clock. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Expr
variable {A : Type} {Γ : Scope A} {n : A → ℕ} {F : A → ℕ → ℕ}

structure LongVisit (Γ : Scope A) (n : A → ℕ) where
  x : A
  i : ℕ
  mem : Mem
  lt : i < n x
  old : ∀ j, j < Γ.free x → mem j = Γ.mem x j

theorem Table.longBody (h : Table Γ n F) (hn : Wide Γ.toFrame n) :
    ∃ (c : Cmd) (d : ℕ), ∀ y : LongVisit Γ n,
      ∃ w, Cmd.Runs y.mem (push (push (push (Γ.regs y.x) (Γ.free y.x)) y.i) (Γ.free y.x+y.i))
          (Γ.words y.x^d) (Γ.control y.x^d) w c ∧
        Keeps (Γ.free y.x+y.i) (Γ.control y.x^d) y.mem w ∧
        w (Γ.free y.x+y.i) = F y.x y.i := by
  let f := LongVisit.x (Γ:=Γ) (n:=n)
  let i := LongVisit.i (Γ:=Γ) (n:=n)
  let D := Γ.pull f
  have p : Link Γ D f := Γ.sub f
  have hi : Wide D.toFrame i := (p.wide hn).mono fun y => y.lt.le
  let Δ : Scope (LongVisit Γ n) :=
    {toFrame := {D.toFrame.push D.free with mem := LongVisit.mem}
     free := fun y => D.free y+i y
     room := D.room.add hi}
  have q : Link D Δ id := ⟨⟨fun _ => rfl,fun _ => rfl,(D.more D.free).slots⟩,
    fun _ => Nat.le_add_right ..,LongVisit.old⟩
  let Ξ := Δ.push i
  have t : Link Γ Ξ f := p.trans (q.trans (Δ.more i))
  have c : Read Ξ i := .reg 0 hi fun _ => rfl
  exact (h t c.calc LongVisit.lt).build.uniform

def longFill (c d : Cmd) :=
  Cmd.seq c (.repeatN (load (reg 0)) (.save (roots 1 0) d))

def duration (n k : ℕ) := k + (2+(2+n*(3+(1+k)+3)))

theorem length_duration (n k : ℕ) : n+k ≤ duration n k := by
  unfold duration
  have := Nat.le_mul_of_pos_right n (show 0<3+(1+k)+3 by omega)
  omega

theorem time_duration (n k : ℕ) : duration n k ≤ (n+1)*(k+7) := by
  unfold duration
  nlinarith

theorem Table.longRun (h : Table Γ n F) (cn : Calc Γ n) :
    ∃ (c : Cmd) (d : ℕ), ∀ x,
      Result Γ x (Γ.words x^d) ((n x+1)*(Γ.control x^d))
        c (fun w => ArrayAt w (Γ.free x) (n x) (F x)) := by
  obtain ⟨c,j,hc⟩ := cn.build.uniform
  obtain ⟨d,k,hd⟩ := h.longBody cn.wide
  let u := max j k
  obtain ⟨a,ha⟩ := (Γ.room.add cn.wide).max (Γ.words.bound u)
  obtain ⟨b,hb⟩ := (Γ.control.bound u).add (.const 7)
  refine ⟨longFill c d,max a b,fun x => ?_⟩
  let B := Γ.words x^max a b
  let K := Γ.control x^u
  let H := duration (n x) K
  have hA := (ha x).trans (Γ.words.mono x (le_max_left a b))
  have hB : Γ.free x+n x ≤ B := (le_max_left ..).trans hA
  have hC : Γ.words x^u ≤ B := (le_max_right ..).trans hA
  have ht := (time_duration (n x) K).trans
    (Nat.mul_le_mul_left _ ((hb x).trans (Γ.control.mono x (le_max_right a b))))
  have hx : n x + K ≤ H := length_duration ..
  apply Result.mono (B:=B) (T:=H) _ le_rfl ht
  obtain ⟨m,M,hm,hn⟩ := (hc x).mono
    ((Γ.words.mono x (le_max_left j k)).trans hC) (Γ.control.mono x (le_max_left j k))
  let s := push (Γ.regs x) (Γ.free x)
  have C := read_ok (slot_ok m 0 (s:=s) (x:=Γ.free x) rfl
    (by omega : Γ.free x ≤ B)) hn (by omega)
  let P i v := Keeps (Γ.free x) H (Γ.mem x) v ∧ ArrayAt v (Γ.free x) i (F x)
  have init : P 0 m := ⟨hm.subset le_rfl (Nat.add_le_add_left
    ((Nat.le_add_left K (n x)).trans hx) _),fun _ hi => by omega⟩
  have step i (hi : i<n x) v (hp : P i v) : ∃ w, Cmd.Runs v (push s i) B (3+(1+K)) w
      (.save (roots 1 0) d) ∧ P (i+1) w := by
    obtain ⟨w,W,hw,he⟩ := hd ⟨x,i,v,hi,fun _ hl => hp.1 _ (Or.inl hl)⟩
    have W' := (W.expand ((Γ.words.mono x (le_max_right j k)).trans hC)).mono
      (Γ.control.mono x (le_max_right j k))
    have hb' : Γ.free x+i ≤ B := by omega
    have hk : Keeps (Γ.free x+i) K v w :=
      hw.subset le_rfl (Nat.add_le_add_left (Γ.control.mono x (le_max_right j k)) _)
    refine ⟨w,Cmd.save_ok (pair_ok v rfl rfl hb') W',
      hp.1.trans (hk.subset (Nat.le_add_right ..) (by omega)),?_⟩
    intro l hl
    by_cases he' : l=i
    · subst l; exact he
    exact hp.2.left hk le_rfl l (by omega)
  obtain ⟨w,W,hk,hf⟩ := Cmd.repeat_const C P init step
  exact ⟨w,Cmd.seq_ok M W,hk,hf⟩

end BSV2.RAM.Gen
