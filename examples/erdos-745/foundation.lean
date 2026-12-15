import ErdosProblems.Erdos745.CriticalUpper
import ErdosProblems.Erdos745.LogarithmicLower
import ErdosProblems.Erdos745.SubcriticalUpper
import ErdosProblems.Erdos745.MacroscopicUniqueness

open Erdos745

namespace Miner745

/-- The absolute constant in the mean bound for tree components. -/
noncomputable def treeGain : ℝ := Real.exp (-19) / (4 * Real.sqrt 2)

/-- Coefficients in the finite lower and upper tails. -/
noncomputable def lowK : ℝ := max 1 (4 / treeGain)
noncomputable def highK : ℝ := 1 / pathHeightDecay + 1

end Miner745
