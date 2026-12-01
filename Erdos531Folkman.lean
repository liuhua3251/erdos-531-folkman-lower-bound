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

public import Erdos531Folkman.Defs
public import Erdos531Folkman.Folkman
public import Erdos531Folkman.SubsetSums
public import Erdos531Folkman.Counting
public import Erdos531Folkman.Arithmetic
public import Erdos531Folkman.LowerBound

/-!
# Erdős Problem 531: Folkman's theorem and the Erdős–Spencer lower bound

* `Erdos531Folkman.Defs`: monochromatic subset sums, `Forces k N` and the Folkman number `F k`.
* `Erdos531Folkman.Folkman`: Folkman's theorem `Folkman.folkman`, from Mathlib's Hindman theorem
  and compactness of `ℕ → Bool`.
* `Erdos531Folkman.SubsetSums`: counting nonempty subset sums; dissociated bases.
* `Erdos531Folkman.Counting`: the first-moment (union) bound over colourings of `{1, …, N}`.
* `Erdos531Folkman.Arithmetic`: the numerical estimates.
* `Erdos531Folkman.LowerBound`: the Erdős–Spencer bound `Folkman.erdos_spencer`.
-/
