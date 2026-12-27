import BSV2.LunaSpaceMachineModel

/-! Simulation of one source instruction by its checked finite-word operation. -/
namespace BSV2.RAM.Machine
open Lower

theorem act_ok {a : Instr} {s : Cfg} {M R i j : ℕ} {w : Data M R} {u : Trace Cfg}
    (ha : a.slots ≤ R) (hs : Models s w) (he : a.step i s = (j,u))
    (hp : u.peak < M) (hv : u.valid=true) :
    ∃ v, a.act i w = some (j,v) ∧ Models u.out v := by
  cases a with
  | lit d x =>
    simp only [Instr.step] at he
    cases he
    have hd : d<R := by simp only [Instr.slots] at ha; omega
    have hx : x<M := hp
    obtain ⟨v,hv,hm⟩ := hs.set hd hx
    exact ⟨v,by simp [Instr.act,hv],hm⟩
  | mov d a =>
    simp only [Instr.step] at he
    cases he
    have hd : d<R := by simp only [Instr.slots] at ha; omega
    have ha' : a<R := by simp only [Instr.slots] at ha; omega
    have hx : s.regs a<M := hp
    obtain ⟨v,hv,hm⟩ := hs.set hd hx
    have hr := hs.read ha'
    exact ⟨v,by simp [Instr.act,hr.1,hr.2,hv],hm⟩
  | load d a =>
    simp only [Instr.step] at he
    cases he
    have hd : d<R := by simp only [Instr.slots] at ha; omega
    have ha' : a<R := by simp only [Instr.slots] at ha; omega
    have haddr : s.regs a<M := (le_max_left _ _).trans_lt hp
    have hx : s.mem (s.regs a)<M := (le_max_right _ _).trans_lt hp
    let addr : Fin M := ⟨s.regs a,haddr⟩
    have hr := hs.read ha'
    have heq : w.regs ⟨a,ha'⟩ = addr := Fin.ext hr.2
    obtain ⟨v,hv,hm⟩ := hs.set hd hx
    exact ⟨v,by simp [Instr.act,hr.1,heq,← hs.1 addr,addr,hv],hm⟩
  | store a b =>
    simp only [Instr.step] at he
    cases he
    have ha' : a<R := by simp only [Instr.slots] at ha; omega
    have hb' : b<R := by simp only [Instr.slots] at ha; omega
    have haddr : s.regs a<M := (le_max_left _ _).trans_lt hp
    have hx : s.regs b<M := (le_max_right _ _).trans_lt hp
    let addr : Fin M := ⟨s.regs a,haddr⟩
    let val : Fin M := ⟨s.regs b,hx⟩
    have hr := hs.read ha'
    have ht := hs.read hb'
    have heq : w.regs ⟨a,ha'⟩ = addr := Fin.ext hr.2
    have heq' : w.regs ⟨b,hb'⟩ = val := Fin.ext ht.2
    exact ⟨w.put addr val,by simp [Instr.act,hr.1,ht.1,heq,heq'],hs.put addr val⟩
  | op d o a b =>
    simp only [Instr.step] at he
    cases he
    have hd : d<R := by simp only [Instr.slots] at ha; omega
    have ha' : a<R := by simp only [Instr.slots] at ha; omega
    have hb' : b<R := by simp only [Instr.slots] at ha; omega
    have hx : o.run (s.regs a) (s.regs b)<M :=
      (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hp)
    have hl : o.legal (s.regs b) = true := hv
    obtain ⟨v,hv,hm⟩ := hs.set hd hx
    have hr := hs.read ha'
    have ht := hs.read hb'
    exact ⟨v,by simp [Instr.act,hr.1,ht.1,hr.2,ht.2,hl,hv],hm⟩
  | bz t target =>
    simp only [Instr.step] at he
    cases he
    have ht : t<R := by simp only [Instr.slots] at ha; omega
    have hr := hs.read ht
    exact ⟨w,by simp [Instr.act,hr.1,hr.2],hs⟩
  | jump target =>
    simp only [Instr.step] at he
    cases he
    exact ⟨w,rfl,hs⟩

end BSV2.RAM.Machine
