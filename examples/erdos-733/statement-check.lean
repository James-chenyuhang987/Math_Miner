import Solution
import TargetSpec

open Miner733
example : Erdos733Target.rich := all_rich_lines

open Erdos733

example : Erdos733Target.exponential := erdos_733
example : Erdos733Target.binary := line_profile_upper

example (n : ℕ) (hn : n ≤ 1) : compatibleSequences n = {[]} := by
  ext X
  constructor
  · intro h
    change LineCompatible n X at h
    change X = []
    cases X with
    | nil => rfl
    | cons x xs =>
      obtain ⟨h₂, hx⟩ := h.mem_bounds (List.mem_cons_self (a := x) (l := xs))
      omega
  · rintro (rfl : X = [])
    have hp : ∃ P : Finset Point, P.card = n := by
      interval_cases n
      · exact ⟨∅, rfl⟩
      · exact ⟨{0}, Finset.card_singleton _⟩
    obtain ⟨P, hP⟩ := hp
    refine ⟨P, hP, ∅, by simp, ?_⟩
    simp [lineSizeSequence, lineSizeMultiset]

example (P : Finset Point) (k : ℕ) (hk : 2 ≤ k) (hs : k ^ 2 ≤ P.card) :
    let R := {l : Line | k ≤ lineCount P l}
    R.Finite ∧ k ^ 3 * R.ncard < 2305 * P.card ^ 2 := by
  have h := all_rich_lines P k hk
  refine ⟨h.1, lt_of_le_of_lt (h.2.1 hs) ?_⟩
  have hp : 0 < P.card := lt_of_lt_of_le (by positivity) hs
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
