import BSV2.SweepRun

/-! Derive all principal table parameters from n, sqrt n and its
two logarithms. The reduction table is constructed in the evaluator. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
open BSV2.Bundle renaming slots → packetSlots, limit → packetLimit
variable {n b B d a x t : ℕ} {m s u : Mem} {N M L E D A X : Expr} {c : Cmd}

def slotsE (L E : Expr) := op .mul (stepE E) (capE L E)
def limitE (L E : Expr) := op .shl (lit 1) (op .mul (bitsE E) (slotsE L E))
def baseWord (E : Expr) := op .shl (lit 1) (bitsE E)

theorem Scale.dimensions (z : Scale n b B)
    (hL : Runs m s B 1 (H n) L) (hE : Runs m s B 1 (ell n) E) :
    Runs m s B 25 (packetSlots n) (slotsE L E) ∧
    Runs m s B 31 (packetLimit n) (limitE L E) ∧ Runs m s B 5 (base n) (baseWord E) := by
  have hu := z.limits
  have hh := z.large.packed
  have hl := z.large.slots_le
  have hk := z.large.table_size.trans (Nat.sqrt_le_self n)
  have hx := z.large.base_le
  obtain ⟨C,S,I,_⟩ := z.scale_values hL hE
  have V : Runs m s B 25 (packetSlots n) (slotsE L E) :=
    mul_ok S C (by change packetSlots n≤B; omega)
  refine ⟨V,?_,exp_ok I (by change base n≤B; omega)⟩
  rw [Bundle.limit,base,← pow_mul]
  exact exp_ok (mul_ok I V (by omega)) (by rw [pow_mul]; exact hk.trans (by omega))

def prefixArgs (N M L E D A X : Expr) := [M,D,N,A,X,stepE E,bitsE E,slotsE L E,limitE L E]

theorem Scale.prefix_call (z : Scale n b B)
    (hN : Runs m s B 1 n N) (hM : Runs m s B 1 n.sqrt M)
    (hL : Runs m s B 1 (H n) L) (hE : Runs m s B 1 (ell n) E)
    (hD : Runs m s B 1 d D) (hA : Runs m s B 1 a A) (hX : Runs m s B 1 x X)
    (hc : Cmd.Runs m (Prefix.regs s n d a x) B t u c) :
    Cmd.Runs m s B (82+t) u (.call (prefixArgs N M L E D A X) c) := by
  obtain ⟨_,S,I,_⟩ := z.scale_values hL hE
  obtain ⟨V,T,_⟩ := z.dimensions hL hE
  exact Cmd.call_ok (.cons hM (.cons hD (.cons hN (.cons hA (.cons hX (.cons S
    (.cons I (.cons V (.cons T .nil))))))))) hc

def trimCode (b : ℕ) (L E A : Expr) := Cmd.call [A,limitE L E,baseWord E] (trimProgram b)

theorem Scale.trim_ok (z : Scale n b B) (ha : a+packetLimit n≤B)
    (hL : Runs m s B 1 (H n) L) (hE : Runs m s B 1 (ell n) E)
    (hA : Runs m s B 1 a A) :
    ∃ u, Cmd.Runs m s B (43+23*n.sqrt) u (trimCode b L E A) ∧
      Keeps a (packetLimit n) m u ∧ Prefix.reducer n b a u := by
  have hb := z.large.positive
  have hr := z.large.radix
  have hx := z.large.base_le
  have ht := z.large.table_size
  obtain ⟨_,T,R⟩ := z.dimensions hL hE
  obtain ⟨u,U,hu,hw⟩ := trim_program m s (by omega : 1<base n) (by omega)
    (by omega : 0<b) (by omega) (W:=packetSlots n) ha
  change base n^packetSlots n ≤ n.sqrt at ht
  exact ⟨u,(Cmd.call_ok (.cons hA (.cons T (.cons R .nil))) U).mono (by omega),hu,hw⟩

end BSV2.RAM.Packets
