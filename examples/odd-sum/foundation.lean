import Lean

def MathMinerDemo.oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => MathMinerDemo.oddSum n + (2 * n + 1)
