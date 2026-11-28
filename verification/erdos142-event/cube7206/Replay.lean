import Std.Tactic.BVDecide.LRAT
import Std.Sat.CNF.Dimacs

open Std.Sat Std.Tactic.BVDecide
def readCNF (path : System.FilePath) : IO (CNF Nat) := do
  let txt ← IO.FS.readFile path
  let mut clauses := #[]
  let mut numClauses : Nat := 0
  let mut numVars : Nat := 0
  for line in txt.splitOn "\n" do
    if line.isEmpty then continue
    let fs := (line.splitOn " ").filter (· != "")
    if fs.head? == some "p" then
      unless fs[1]? == some "cnf" && fs.length == 4 do throw (IO.userError "header")
      numVars := (fs[2]!).toNat!
      numClauses := (fs[3]!).toNat!
    else
      unless fs.getLast? == some "0" do throw (IO.userError "missing clause terminator")
      let mut c : CNF.Clause Nat := []
      for f in fs.dropLast do
        let i := f.toInt!
        unless 0 < i.natAbs && i.natAbs ≤ numVars do throw (IO.userError "invalid literal")
        c := (i.natAbs-1, i > 0) :: c
      clauses := clauses.push c.reverse
  unless clauses.size == numClauses do throw (IO.userError "wrong clause count")
  return ⟨clauses⟩

def main (args : List String) : IO UInt32 := do
  let [formula, proof] := args | return 2
  let cnf ← readCNF formula
  let p ← LRAT.loadLRATProof proof
  if LRAT.check p cnf then
    IO.println s!"verified UNSAT on {cnf.clauses.size} clauses and {p.size} LRAT actions"
    return 0
  else
    IO.eprintln "invalid certificate"; return 1
