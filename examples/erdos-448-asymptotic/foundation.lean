import PriorUpper
import DensityGrid
import DensityMixing
open Filter Set Erdos448 OMA.Distribution OMA.Erdos448Bound
open scoped Topology Classical

namespace Tail448

noncomputable def cdf (z : ℝ) : ℝ := lowerCDF ratio z
noncomputable def strictLower (z : ℝ) : ℝ := (smallRatio z).lowerDensity
noncomputable def strictUpper (z : ℝ) : ℝ := (smallRatio z).upperDensity
noncomputable def weakUpper (z : ℝ) : ℝ := {n | ratio n ≤ z}.upperDensity

end Tail448

noncomputable def Tail448.law : StieltjesFunction ℝ :=
  (OMA.Distribution.lowerCDF_mono ratio).stieltjesFunction
