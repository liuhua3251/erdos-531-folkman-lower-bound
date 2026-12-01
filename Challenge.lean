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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Erdős Problem 531: Folkman's theorem and the Erdős–Spencer lower bound (statement)

Let $F(k)$ be the least $N$ such that every two-colouring of $\{1, \ldots, N\}$ has a set $A$ of
$k$ positive integers whose nonempty subset sums all lie in $\{1, \ldots, N\}$ and have the same
colour. [Erdős Problem 531](https://www.erdosproblems.com/531) asks for the order of growth of
$F(k)$. Two solved results are recorded in `google-deepmind/formal-conjectures` as
`research solved` variants of Problem 531, and both are stated here:

* `Erdos531.erdos_531.variants.folkman` (Folkman's theorem): for every $k$ some $N$ satisfies
  `Forces k N`, so $F(k)$ is well defined;
* `Erdos531.erdos_531.variants.erdos_spencer` (Erdős–Spencer): $F(k) \ge 2^{c k^2 / \log k}$ for
  some constant $c > 0$ and all large $k$.

`F k` is defined with `sInf`, so it would be `0` if no `N` satisfied `Forces k N`: the lower bound
is only meaningful together with Folkman's theorem, and its proof uses it.

The definitions and the two statements below are copied verbatim, in name and in type, from
`FormalConjectures/ErdosProblems/531.lean` of `google-deepmind/formal-conjectures` (pull request
#8743).

*References:*
- [erdosproblems.com/531](https://www.erdosproblems.com/531)
- [ErSp89] Erdős, P. and Spencer, J., _Monochromatic sumsets_. J. Combin. Theory Ser. A 50
  (1989), 162-163.
- [GRS90] Graham, R. L., Rothschild, B. L. and Spencer, J. H., _Ramsey theory_, 2nd ed., Wiley
  (1990).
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

/--
Folkman's theorem: for every $k$ some $N$ satisfies `Forces k N`, so $F(k)$ exists. It was proved
by Folkman and by Sanders, and it also follows from Rado's theorem; see [GRS90].
-/
theorem erdos_531.variants.folkman (k : ℕ) : ∃ N, Forces k N := by
  sorry

/--
Erdős and Spencer [ErSp89] proved $F(k) \ge 2^{c k^2 / \log k}$ for some constant $c > 0$.
-/
theorem erdos_531.variants.erdos_spencer :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (c * k ^ 2 / Real.log k) ≤ F k := by
  sorry

end Erdos531
