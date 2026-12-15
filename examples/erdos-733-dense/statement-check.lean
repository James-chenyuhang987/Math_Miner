import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733 Grid733 Join733 Dense733
open scoped Topology Classical

example : DenseTarget.recovery := @Dense733.recover_all
example : DenseTarget.lightCount := @Dense733.light_upper
example : DenseTarget.combine := @Dense733.finite_sum
example : DenseTarget.cutoff := @Dense733.cutoff_rate
example : DenseTarget.room := @Dense733.room_left
example : DenseTarget.cost := @Dense733.cost_limit
example : DenseTarget.gap := @Dense733.gap
example : DenseTarget.half := @Dense733.half
example : DenseTarget.abundance := @Dense733.abundance
example : DenseTarget.difference := @Dense733.same_rate
example : DenseTarget.limit := @Dense733.limit_transfer
example : DenseTarget.logShare := @Dense733.share_log
example : DenseTarget.lower := @Dense733.share_lower
example : DenseTarget.uniform := @Dense733.uniform_abundance
example : DenseTarget.uniformShare := @Dense733.uniform_share

example : bundles {3,3,3,4,5,7,8} 3 2 = {3} := by decide
example : long {3,3,3,4,5,7,8} 3 = {2,4,5} := by decide
example : (residues {3,3,3,4,5,7,8} 3 2 3).val = 1 := by decide
example : (residues {3,3,3,4,5,7,8} 3 2 4).val = 1 := by decide
example : cutoff (fun _ => 49) 20 = 9 := by norm_num [cutoff]
example : budget 1000 10 = 1700 := by decide
example : 2*seed 1000 10 = 1800 := by decide
example : Tendsto (fun n => rate n - leftRate (fun _ => 7) n) atTop (𝓝 0) :=
  same_rate (e:=fun _ => 7) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
