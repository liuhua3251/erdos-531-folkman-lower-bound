/-
Copyright 2026 liuhua.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos531Folkman.SubsetSums
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The numerical estimates

With `m = ⌊log₂ k⌋`, `q = ⌊k / (8 (m + 1))⌋` and `lowerExp k = k q`, we show for `k ≥ 4096` and
`N ≤ 2 ^ lowerExp k` that every term of the grouped first-moment sum is small:

`C(N, j) C(4 ^ j, k) · 2 / 2 ^ minSums k j ≤ (1 / 4) (1 / 2) ^ j` for all `j`.

For `j ≤ 2m + 2` this uses `#(sums A) ≥ k (k + 1) / 2`; for larger `j` it uses
`#(sums A) ≥ 2 ^ j - 1 > 2 k ^ 2` (`Folkman.exponent_bound`). Summing the geometric series gives
`Folkman.sum_lt_one`. Finally `lowerExp k ≥ k ^ 2 / (100 log k)` (`Folkman.exponent_le`).
-/

namespace Folkman

/-- The exponent `k ⌊k / (8 (⌊log₂ k⌋ + 1))⌋` in the lower bound `2 ^ lowerExp k < F k`. -/
def lowerExp (k : ℕ) : ℕ := k * (k / (8 * (Nat.log 2 k + 1)))

theorem sixtyfour_mul_le_two_pow : ∀ m, 10 ≤ m → 64 * (m + 1) ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : 64 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
    rw [pow_succ]
    omega

theorem log_facts (k : ℕ) (hk : 4096 ≤ k) :
    12 ≤ Nat.log 2 k ∧ 2 ^ Nat.log 2 k ≤ k ∧ k < 2 ^ (Nat.log 2 k + 1) ∧
      64 * (Nat.log 2 k + 1) ≤ k := by
  have h12 : 12 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) hk)
  have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  exact ⟨h12, hpow, Nat.lt_pow_succ_log_self (by norm_num) k,
    (sixtyfour_mul_le_two_pow _ (by omega)).trans hpow⟩

/-- The exponent inequality behind the union bound, for `q` with `8 (m + 1) q ≤ k`. -/
theorem exponent_bound (k m q j : ℕ) (hk : 4096 ≤ k) (h64 : 64 * (m + 1) ≤ k)
    (hq : 8 * (m + 1) * q ≤ k) (hkm : k < 2 ^ (m + 1)) :
    j * (k * q + 2 * k + 1) + 3 ≤ minSums k j := by
  unfold minSums
  rcases Nat.lt_or_ge (2 * m + 2) j with hj' | hj'
  · apply le_max_of_le_right
    suffices H : ∀ i, 2 * m + 3 ≤ i → i * (k * q + 2 * k + 1) + 4 ≤ 2 ^ i by
      have := H j hj'
      omega
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      have hpow : 2 * ((k + 1) * (k + 1)) ≤ 2 ^ (2 * m + 3) := by
        have hk1 : k + 1 ≤ 2 ^ (m + 1) := hkm
        calc 2 * ((k + 1) * (k + 1)) ≤ 2 * (2 ^ (m + 1) * 2 ^ (m + 1)) := by gcongr
          _ = 2 ^ (2 * m + 3) := by ring
      have hq8 : 8 * q ≤ 8 * (m + 1) * q := Nat.mul_le_mul_right q (by omega)
      have h1 : 8 * ((2 * m + 3) * (k * q)) ≤ 3 * (k * k) := by
        have : 8 * (2 * m + 3) * q ≤ 3 * k := by nlinarith
        calc 8 * ((2 * m + 3) * (k * q)) = k * (8 * (2 * m + 3) * q) := by ring
          _ ≤ k * (3 * k) := Nat.mul_le_mul_left k this
          _ = 3 * (k * k) := by ring
      have h2 : 16 * ((2 * m + 3) * (2 * k + 1)) ≤ k * (2 * k + 1) := by
        have : 16 * (2 * m + 3) ≤ k := by omega
        calc 16 * ((2 * m + 3) * (2 * k + 1)) = 16 * (2 * m + 3) * (2 * k + 1) := by ring
          _ ≤ k * (2 * k + 1) := Nat.mul_le_mul_right _ this
      nlinarith [h1, h2, hpow]
    | succ i hi ih =>
      have hX : k * q + 2 * k + 1 ≤ i * (k * q + 2 * k + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [pow_succ]
      nlinarith [ih, hX]
  · apply le_max_of_le_left
    have h1 : 4 * (j * (k * q)) ≤ k * k := by
      calc 4 * (j * (k * q)) ≤ 4 * ((2 * m + 2) * (k * q)) := by gcongr
        _ = k * (8 * (m + 1) * q) := by ring
        _ ≤ k * k := Nat.mul_le_mul_left k hq
    have h2 : 32 * (j * (2 * k + 1)) ≤ k * (2 * k + 1) := by
      calc 32 * (j * (2 * k + 1)) ≤ 32 * ((2 * m + 2) * (2 * k + 1)) := by gcongr
        _ = 64 * (m + 1) * (2 * k + 1) := by ring
        _ ≤ k * (2 * k + 1) := Nat.mul_le_mul_right _ h64
    have h3 : 2 * (j * (k * q + 2 * k + 1) + 3) ≤ k * (k + 1) := by nlinarith [h1, h2]
    omega

/-- One term of the grouped first-moment sum, in integers. -/
theorem term_le (k j N : ℕ) (hk : 4096 ≤ k) (hN : N ≤ 2 ^ lowerExp k) :
    N.choose j * Nat.choose (4 ^ j) k * 2 ^ (j + 3) ≤ 2 ^ minSums k j := by
  obtain ⟨-, -, hlt, h64⟩ := log_facts k hk
  have hq : 8 * (Nat.log 2 k + 1) * (k / (8 * (Nat.log 2 k + 1))) ≤ k := Nat.mul_div_le k _
  have hexp := exponent_bound k (Nat.log 2 k) (k / (8 * (Nat.log 2 k + 1))) j hk h64 hq hlt
  have h4 : ((4 : ℕ) ^ j) ^ k = 2 ^ (2 * (j * k)) := by
    rw [← pow_mul, pow_mul 2 2 (j * k)]
    norm_num
  calc N.choose j * Nat.choose (4 ^ j) k * 2 ^ (j + 3)
      ≤ (2 ^ lowerExp k) ^ j * (4 ^ j) ^ k * 2 ^ (j + 3) := by
        gcongr
        · exact (Nat.choose_le_pow N j).trans (Nat.pow_le_pow_left hN j)
        · exact Nat.choose_le_pow _ _
    _ = 2 ^ (lowerExp k * j + 2 * (j * k) + (j + 3)) := by
        rw [h4, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ minSums k j := Nat.pow_le_pow_right (by norm_num) (by rw [lowerExp]; linarith)

/-- The grouped first-moment sum is less than one. -/
theorem sum_lt_one (k N : ℕ) (hk : 4096 ≤ k) (hN : N ≤ 2 ^ lowerExp k) :
    ∑ j ∈ Finset.range (k + 1),
      ((N.choose j * Nat.choose (4 ^ j) k : ℕ) : ℝ) * (2 / 2 ^ minSums k j) < 1 := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((N.choose j * Nat.choose (4 ^ j) k : ℕ) : ℝ) * (2 / 2 ^ minSums k j) ≤
        1 / 4 * (1 / 2) ^ j := by
    intro j _
    have h : ((N.choose j * Nat.choose (4 ^ j) k : ℕ) : ℝ) * 2 ^ (j + 3) ≤ 2 ^ minSums k j := by
      have := (Nat.cast_le (α := ℝ)).2 (term_le k j N hk hN)
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
    have hpos : (0 : ℝ) < 2 ^ minSums k j := by positivity
    have hpos' : (0 : ℝ) < 2 ^ (j + 3) := by positivity
    have key : (1 / 4 : ℝ) * (1 / 2) ^ j = 2 / 2 ^ (j + 3) := by
      rw [one_div_pow, pow_add]
      ring
    rw [key, mul_div_assoc', div_le_div_iff₀ hpos hpos']
    linarith
  calc ∑ j ∈ Finset.range (k + 1),
        ((N.choose j * Nat.choose (4 ^ j) k : ℕ) : ℝ) * (2 / 2 ^ minSums k j)
      ≤ ∑ j ∈ Finset.range (k + 1), (1 / 4 : ℝ) * (1 / 2) ^ j := Finset.sum_le_sum hterm
    _ = 1 / 4 * ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 1 / 4 * 2 := by
        gcongr
        exact sum_geometric_two_le _
    _ < 1 := by norm_num

/-- `lowerExp k ≥ k ^ 2 / (100 log k)` for `k ≥ 4096`. -/
theorem exponent_le (k : ℕ) (hk : 4096 ≤ k) :
    1 / 100 * (k : ℝ) ^ 2 / Real.log k ≤ (lowerExp k : ℝ) := by
  obtain ⟨h12, hpow, -, h64⟩ := log_facts k hk
  set m := Nat.log 2 k with hm
  set q := k / (8 * (m + 1)) with hq
  have hL : lowerExp k = k * q := by rw [lowerExp, ← hm, ← hq]
  have hq2 : k < 8 * (m + 1) * (q + 1) := Nat.lt_mul_div_succ k (by positivity)
  have hmq : 12 * q ≤ m * q := Nat.mul_le_mul_right q h12
  have hkq : k ≤ 50 * (m * q) := by nlinarith
  have hlog : (m : ℝ) * Real.log 2 ≤ Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hlog2 := Real.log_two_gt_d9
  have hm0 : (12 : ℝ) ≤ m := by exact_mod_cast h12
  have hlogk : (69 / 100 : ℝ) * m ≤ Real.log k := by nlinarith
  have hlogpos : 0 < Real.log k := by nlinarith
  have hkq' : (k : ℝ) ≤ 50 * ((m : ℝ) * q) := by exact_mod_cast hkq
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hq0 : (0 : ℝ) ≤ q := by positivity
  rw [div_le_iff₀ hlogpos, hL]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlogk (mul_nonneg hk0 hq0),
    mul_le_mul_of_nonneg_left hkq' hk0]

end Folkman
