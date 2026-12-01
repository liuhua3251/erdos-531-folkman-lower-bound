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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# The two-colour Folkman number

These are the notions of [Erdős Problem 531](https://www.erdosproblems.com/531). They have the
same bodies as `Erdos531.SubsetSumsMonochromatic`, `Erdos531.Forces` and `Erdos531.F` in
`FormalConjectures/ErdosProblems/531.lean` of `google-deepmind/formal-conjectures`, so the
theorems of this library transfer to that file by unfolding definitions.
-/

namespace Folkman

/-- All nonempty subset sums of `A` receive the same colour under `χ`. -/
def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

/-- Every two-colouring of `{1, …, N}` has a set `A` of `k` positive integers whose nonempty
subset sums all lie in `{1, …, N}` and have the same colour. -/
def Forces (k N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
    SubsetSumsMonochromatic χ A

/-- The two-colour Folkman number `F k`, the least `N` such that `Forces k N` holds (and `0` if
there is none; `Folkman.folkman` shows that there always is one). -/
noncomputable def F (k : ℕ) : ℕ :=
  sInf {N | Forces k N}

end Folkman
