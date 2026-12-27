import BSV2.LunaSpaceMidHeaderBase

namespace BSV2.RAM.Lookup
open Expr Grid

def heightE (i : ℕ) := save (floorE i) (op .add (op .div (reg 0) (lit 2)) (lit 1))
def bitsE := op .add (op .div (op .add (reg 0) (lit 1)) (lit 2)) (lit 8)
def midStore (j : ℕ) : Cmd :=
  .seq (.store (reg j) (reg 2))
    (.seq (.store (op .add (reg j) (lit 1)) (reg 1))
      (.seq (.store (op .add (reg j) (lit 2)) (reg 0))
        (.save (op .add (reg j) (lit 3)) (midTables 0 1))))
def midHeader (i j : ℕ) : Cmd :=
  .save (heightE i) (.save bitsE (.save (op .shl (lit 1) (reg 0)) (midStore (j+3))))

end BSV2.RAM.Lookup
