import BSV2.LunaSelectMidTagBounds
import BSV2.LunaEdgesLabelsSpec
import BSV2.RAMArithmetic

/-! Round the computed raw labels in the calling convention. -/
namespace BSV2.RAM.Lookup
open Expr Grid
variable {m s : Mem} {B n S x d l j tx tn : ℕ} {r : ℕ → ℕ} {ex en : Expr}

def inputTagE (e : Expr) : Expr :=
  op .div (op .add e (lit 24)) (lit 16)

def cutoffTagE (l j : ℕ) : Expr :=
  op .mul (lit 16) (op .mul (op .mul (lit 2) (load (reg l))) (reg j))

def outputTagE (l j : ℕ) (ex en : Expr) : Expr :=
  op .div (op .sub (op .add (op .add (cutoffTagE l j) ex) (lit 24)) en) (lit 16)

theorem inputTagE_ok (hx : Runs m s B tx (r x) ex) (hb : r x + 24 ≤ B) :
    Runs m s B (tx+4) (inputFrom r x) (inputTagE ex) := by
  have a := add_ok hx (lit_ok m s (show 24 ≤ B by omega)) hb
  have b := div_ok a (lit_ok m s (show 16 ≤ B by omega)) (by decide : 0 < 16)
  exact b.mono (by omega)

theorem outputTagE_ok (hx : Runs m s B tx (r x) ex) (hn : Runs m s B tn (r n) en)
    (hl : s l = d) (hj : s j = S) (hh : m d = H n) (hd : d ≤ B) (hS : 0 < S)
    (hb : 16*cutoff n S + r x + 24 ≤ B) :
    Runs m s B (tx+tn+15) (outputFrom n S r x) (outputTagE l j ex en) := by
  have hs : S ≤ B := by
    have hp := Cost.H_pos n
    unfold cutoff at hb
    nlinarith
  have hh' : H n ≤ B := by
    unfold cutoff at hb
    nlinarith
  have rd := slot_ok m l hl hd
  have rh := load_ok rd (hh.le.trans hh')
  rw [hh] at rh
  have rs := slot_ok m j hj hs
  have c₁ := mul_ok (lit_ok m s (show 2 ≤ B by omega)) rh
    (show 2*H n ≤ B by
      have hp := Cost.H_pos n
      unfold cutoff at hb
      nlinarith)
  have c₂ := mul_ok c₁ rs (show 2*H n*S ≤ B by unfold cutoff at hb; omega)
  have c₃ := mul_ok (lit_ok m s (show 16 ≤ B by omega)) c₂
    (show 16*(2*H n*S) ≤ B by unfold cutoff at hb; omega)
  have a := add_ok c₃ hx (show 16*(2*H n*S)+r x ≤ B by unfold cutoff at hb; omega)
  have b := add_ok a (lit_ok m s (show 24 ≤ B by omega))
    (show 16*(2*H n*S)+r x+24 ≤ B by simpa [cutoff, Nat.mul_assoc] using hb)
  have c := div_ok (sub_ok b hn) (lit_ok m s (show 16 ≤ B by omega)) (by decide : 0 < 16)
  exact c.mono (by omega)

end BSV2.RAM.Lookup
