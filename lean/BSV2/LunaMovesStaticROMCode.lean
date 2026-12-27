import BSV2.LunaMovesUnitArithmetic

/-! Fixed three-bit microinstruction tables. Only a fetched instruction is widened. -/
namespace BSV2.RAM.Machine.UnitStep.StaticROM
open BitCost

def widen (bits : ℕ) (hb : 8 ≤ 2^bits) : Primitive.Instr 3 → Primitive.Instr bits
  | .prim p => .prim p
  | .copyX => .copyX
  | .copyY => .copyY
  | .zero => .zero
  | .one => .one
  | .cmp t => .cmp t
  | .brFalse a => .brFalse (Fin.castLE hb a)
  | .jump a => .jump (Fin.castLE hb a)

private theorem widen_addr {bits n : ℕ} (hb : 8 ≤ 2^bits) (hn : n < 8) :
    Fin.castLE hb (Primitive.addr 3 n) = Primitive.addr bits n := by
  apply Fin.ext
  simp only [Fin.val_castLE, Primitive.addr]
  have ht : n < 2^bits := hn.trans_le hb
  change n % 8 = n % (2^bits)
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ht]

theorem widen_compile {bits base : ℕ} (hb : 8 ≤ 2^bits) (c : Code)
    (hc : base + Primitive.size c < 8) :
    (Primitive.compile 3 base c).map (widen bits hb) =
      Primitive.compile bits base c := by
  induction c generalizing base with
  | prim | copyX | copyY | zero | one => rfl
  | ifLtXY a b ia ib | ifLtYX a b ia ib | ifEq a b ia ib =>
    have ha : base + 2 + Primitive.size a < 8 := by
      simp only [Primitive.size] at hc
      omega
    have hbb : base + 3 + Primitive.size a + Primitive.size b < 8 := by
      simp only [Primitive.size] at hc
      omega
    have h1 : base + 3 + Primitive.size a < 8 := by omega
    have h2 : base + 3 + Primitive.size a + Primitive.size b < 8 := hbb
    have h3 : base + 2 + Primitive.size a < 8 := ha
    simp only [Primitive.compile, Primitive.branch, List.map_append, List.map_cons,
      List.map_nil, widen, widen_addr hb h1, widen_addr hb h2]
    rw [ia (by omega), ib hbb]

def micro (o : Op) : Array (Primitive.Instr 3) :=
  (Primitive.compile 3 0 (macroCode o)).toArray

theorem micro_widen {bits : ℕ} (hb : 8 ≤ 2^bits) (o : Op) :
    (micro o).toList.map (widen bits hb) = (code bits o).toList := by
  have hc : 0 + Primitive.size (macroCode o) < 8 := by
    have h := Primitive.macro_size_le o
    omega
  simpa only [micro, code, List.toList_toArray] using widen_compile hb (macroCode o) hc

theorem eight_le {bits : ℕ} (hb : 5 < 2^bits) : 8 ≤ 2^bits := by
  have h : 3 ≤ bits := by
    by_contra hn
    have hp : 2^bits ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h

end BSV2.RAM.Machine.UnitStep.StaticROM
