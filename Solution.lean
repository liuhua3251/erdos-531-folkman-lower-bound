/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 liuhua.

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

public import Erdos531Folkman

@[expose] public section

/-!
# Erdős Problem 531: Folkman's theorem and the Erdős–Spencer lower bound (solution)

This module restates the definitions of `Challenge.lean` verbatim and proves the two advertised
theorems from the library `Erdos531Folkman`, whose definitions in the namespace `Folkman` have the
same bodies; the bridge is by unfolding definitions.

* `Folkman.folkman` (`Erdos531Folkman/Folkman.lean`) proves Folkman's theorem from Mathlib's
  Hindman theorem (`Hindman.FS_partition_regular`) and compactness of `ℕ → Bool`.
* `Folkman.erdos_spencer` (`Erdos531Folkman/LowerBound.lean`) proves the lower bound with
  `c = 1 / 100` for `k ≥ 4096`, by a first-moment count over all colourings of `{1, …, N}` in
  which the `k`-sets are grouped by the size of a maximal dissociated subset.
-/

open Filter

namespace Erdos531

/-- All nonempty subset sums of `A` receive the same colour under `χ`. -/
def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

/-- Every two-colouring of $\{1, \ldots, N\}$ has a set $A$ of $k$ positive integers whose nonempty
subset sums all lie in $\{1, \ldots, N\}$ and have the same colour. A colouring of
$\{1, \ldots, N\}$ is given by any `χ : ℕ → Bool`, since only the colours of $1, \ldots, N$ are
used. -/
def Forces (k N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
    SubsetSumsMonochromatic χ A

/-- The two-colour Folkman number $F(k)$, the least $N$ such that `Forces k N` holds. It is well
defined by Folkman's theorem, `erdos_531.variants.folkman`. -/
noncomputable def F (k : ℕ) : ℕ :=
  sInf {N | Forces k N}

theorem erdos_531.variants.folkman (k : ℕ) : ∃ N, Forces k N :=
  Folkman.folkman k

theorem erdos_531.variants.erdos_spencer :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (c * k ^ 2 / Real.log k) ≤ F k :=
  Folkman.erdos_spencer

end Erdos531
