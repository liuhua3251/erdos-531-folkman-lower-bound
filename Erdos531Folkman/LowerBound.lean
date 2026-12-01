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

public import Erdos531Folkman.Folkman
public import Erdos531Folkman.Counting
public import Erdos531Folkman.Arithmetic

@[expose] public section

/-!
# The Erdős–Spencer lower bound

For `k ≥ 4096` and `N ≤ 2 ^ lowerExp k` the first-moment sum is below one, so `Forces k N` fails
(`Folkman.not_forces_of_le`). Since `Forces k (F k)` holds by Folkman's theorem (without it
`F k = sInf ∅ = 0`), this gives `2 ^ lowerExp k < F k`, and with `lowerExp k ≥ k ^ 2 / (100 log k)`
the bound `F k ≥ 2 ^ (k ^ 2 / (100 log k))` of `Folkman.erdos_spencer`, i.e. Erdős and Spencer's
`F(k) ≥ 2 ^ (c k ^ 2 / log k)` with `c = 1 / 100`.
-/

open Filter

namespace Folkman

theorem not_forces_of_le (k N : ℕ) (hk : 4096 ≤ k) (hN : N ≤ 2 ^ lowerExp k) : ¬ Forces k N :=
  not_forces_of_sum_lt k N (by omega) ((sum_family_le k N).trans_lt (sum_lt_one k N hk hN))

theorem two_pow_lowerExp_lt_F (k : ℕ) (hk : 4096 ≤ k) : 2 ^ lowerExp k < F k := by
  have hmem : Forces k (F k) := Nat.sInf_mem (s := {N | Forces k N}) (folkman k)
  by_contra hlt
  exact not_forces_of_le k (F k) hk (not_lt.1 hlt) hmem

/-- **Erdős–Spencer**: `F k ≥ 2 ^ (c k ^ 2 / log k)` for all large `k`, with `c = 1 / 100`. -/
theorem erdos_spencer :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (c * k ^ 2 / Real.log k) ≤ F k := by
  refine ⟨1 / 100, by norm_num, eventually_atTop.2 ⟨4096, fun k hk => ?_⟩⟩
  calc (2 : ℝ) ^ (1 / 100 * (k : ℝ) ^ 2 / Real.log k) ≤ (2 : ℝ) ^ (lowerExp k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (exponent_le k hk)
    _ = ((2 ^ lowerExp k : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ F k := Nat.cast_le.2 (two_pow_lowerExp_lt_F k hk).le

end Folkman
