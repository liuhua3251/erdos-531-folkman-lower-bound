# Erdős Problem 531 in Lean 4: Folkman's theorem and the Erdős–Spencer lower bound

A complete Lean 4 / Mathlib formalization, with no `sorry` and only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`, of two solved variants of
[Erdős Problem 531](https://www.erdosproblems.com/531). It is prepared for the
[Palomar Registry](https://palomar-registry.org/).

## Statements

For `k N : ℕ`, `Forces k N` says that every two-colouring `χ : ℕ → Bool` admits a set `A` of `k`
positive integers with `∑ a ∈ A, a ≤ N` all of whose nonempty subset sums have the same colour.
The two-colour Folkman number is `F k = sInf {N | Forces k N}`.

| Lean declaration (in `Challenge.lean`) | Statement |
| --- | --- |
| `Erdos531.erdos_531.variants.folkman` | `∀ k, ∃ N, Forces k N` (Folkman's theorem) |
| `Erdos531.erdos_531.variants.erdos_spencer` | `∃ c > 0, ∀ᶠ k in atTop, 2 ^ (c * k ^ 2 / Real.log k) ≤ F k` (Erdős–Spencer 1989) |

The definitions and both statements are copied verbatim, in name and type, from
`FormalConjectures/ErdosProblems/531.lean` of
[google-deepmind/formal-conjectures pull request #8743](https://github.com/google-deepmind/formal-conjectures/pull/8743),
where they are recorded as `research solved` with `sorry`.

Because `F k` is defined with `sInf`, it would equal `0` if no `N` satisfied `Forces k N`. The
lower bound therefore depends on Folkman's theorem, which is proved here and used in its proof.

## Proof outline

**Folkman's theorem** (`Erdos531Folkman/Folkman.lean`, `Folkman.folkman`).

1. Hindman's theorem from Mathlib (`Hindman.FS_partition_regular`) is applied to the finite sums of
   the constant stream `1`, covered by the two colour classes of positive integers. This gives a
   stream `b` of positive integers whose finite sums all have the same colour.
2. Greedy extraction (`Folkman.exists_finset_fs`): take a finite sum `x` above the previous
   bound, pass to a tail of `b` whose finite sums `m'` satisfy `x + m' ∈ FS b`
   (`Hindman.FS.add`), and recurse. This yields `k` distinct positive integers all of whose
   nonempty subset sums lie in `FS b`.
3. Compactness of `ℕ → Bool`: if Folkman's theorem failed, the colourings with no monochromatic
   `k`-set of total sum at most `N` would form a decreasing sequence of nonempty closed sets. Any
   colouring in their intersection contradicts step 2.

**Erdős–Spencer lower bound** (`SubsetSums`, `Counting`, `Arithmetic`, `LowerBound`;
`Folkman.erdos_spencer`).

1. First moment (`Folkman.not_forces_of_sum_lt`): colour `{1, …, N}` uniformly at random. A
   `k`-set `A` with `∑ A ≤ N` is monochromatic with probability `2 ^ (1 - #Σ(A))`, where `Σ(A)` is
   the set of distinct nonempty subset sums. If the expected number of monochromatic sets is
   below `1`, some colouring has none, so `Forces k N` fails.
2. Dissociated bases (`Folkman.exists_basis`): a maximal subset `D ⊆ A` with distinct subset sums
   has the property that every element of `A` is a difference of two subset sums of `D`. So if
   `#D = j`, then `A` is a `k`-subset of at most `4 ^ j` integers determined by `D`. There are at
   most `C(N, j) C(4 ^ j, k)` such sets.
3. Subset-sum counts: `#Σ(A) ≥ k (k + 1) / 2` (Mathlib's
   `Finset.card_succ_choose_two_lt_card_subsetSum_of_pos`) and `#Σ(A) ≥ 2 ^ j - 1` (because `D`
   is dissociated).
4. Numerics (`Folkman.sum_lt_one`): with `m = ⌊log₂ k⌋`, `q = ⌊k / (8 (m + 1))⌋` and
   `N ≤ 2 ^ (k q)`, every `j`-term is at most `(1/4) (1/2) ^ j` once `k ≥ 4096`. Hence
   `F k > 2 ^ (k q) ≥ 2 ^ (k ^ 2 / (100 log k))`, which is the Erdős–Spencer bound with `c = 1/100`.

## Layout

| File | Lines | Content |
| --- | ---: | --- |
| `Challenge.lean` | 89 | the statement of record (audit this file) |
| `Solution.lean` | 65 | the same declarations, proved from the library |
| `Erdos531Folkman/Defs.lean` | 49 | `SubsetSumsMonochromatic`, `Forces`, `F` (same bodies, namespace `Folkman`) |
| `Erdos531Folkman/Folkman.lean` | 218 | Folkman's theorem via Hindman's theorem and compactness |
| `Erdos531Folkman/SubsetSums.lean` | 162 | subset-sum counts and dissociated bases |
| `Erdos531Folkman/Counting.lean` | 205 | the first-moment bound over colourings |
| `Erdos531Folkman/Arithmetic.lean` | 176 | numerical estimates |
| `Erdos531Folkman/LowerBound.lean` | 55 | the Erdős–Spencer bound |
| `comparator.json` | | the declarations and axioms that Comparator checks |
| `formalization.yaml` | | Palomar metadata (sources, scope, automation, review) |

## Verification

All checks were run locally on Lean / Mathlib `v4.36.0`:

- `palomar-kit check --full --no-sandbox` passes 11/11. This covers the static checks, a serial
  `lake build --wfail` of all 9 modules, `pp.all` identity of the 3 definitions and 2 theorem types
  between `Challenge` and `Solution`, an axiom audit (only `propext`, `Classical.choice` and
  `Quot.sound`), and `lake comparator`, accepted by the Lean, NanoDa and con-ron kernels. CI runs
  the comparator in a bubblewrap sandbox.
- **`type_of%` transfer to formal-conjectures.** The library was recompiled inside
  formal-conjectures (Lean / Mathlib `v4.33.1`) against the exact statements of pull request
  #8743 (commit `f87a6256`). Both transfers hold, each with `[propext, Classical.choice, Quot.sound]`:

  ```lean
  theorem transfer_1 : type_of% @Erdos531.erdos_531.variants.folkman :=
    @Folkman.folkman

  theorem transfer_2 : type_of% @Erdos531.erdos_531.variants.erdos_spencer :=
    @Folkman.erdos_spencer
  ```

  The library uses Mathlib's Hindman API only in forms that elaborate the same way in both
  versions (in `v4.33.1`, `Hindman.FS a` is a `Set`; in `v4.36.0` it is a predicate).

## Check locally

```bash
palomar-kit check --full
```

Or, with Lake only (one Lean process at a time on small machines):

```bash
lake build --wfail
```

## Submit

Push, wait for the `CI` and `Palomar preflight` workflows to pass, then submit at
<https://submit.palomar-registry.org/>.

## Prior work

The [lean-genius](https://github.com/rjwalters/lean-genius) aggregator contains a separate
machine-generated proof of Folkman's theorem for a variant definition, in which the elements of
`A` rather than their sum are bounded by `N`. It assumes the
Balogh–Eberhard–Narayanan–Treglown–Wagner bound as an axiom and does not prove the
Erdős–Spencer bound. It was found after this development was written and was not used. See
`related_formalizations` in `formalization.yaml`.

## AI assistance

This formalization was written with Claude Code (model `claude-opus-5-5`) acting as a coding agent
under the direction of the maintainer. The workflow is described in `formalization.yaml`
(`automation`).

## Licence

Apache-2.0. `Challenge.lean` and `Solution.lean` contain definitions and statements from
google-deepmind/formal-conjectures (Apache-2.0).

## 中文简介

本仓库在 Lean 4 / Mathlib（v4.36.0）中完整证明了 Erdős 第 531 题的两个已解决变体，不含 `sorry`，只用三条标准公理：

- **Folkman 定理**（`erdos_531.variants.folkman`）：对每个 k，存在 N，使得 {1, …, N} 的任意二染色都含 k 个正整数，它们所有非空子集和都不超过 N 且同色。证明用 Mathlib 已有的 Hindman 定理，先贪心抽出 k 元集，再在染色空间 `ℕ → Bool` 上做紧性论证。
- **Erdős–Spencer 下界**（`erdos_531.variants.erdos_spencer`）：取 c = 1/100，k ≥ 4096 时 F(k) ≥ 2^(c k² / log k)。证明是对 {1, …, N} 全部染色做一阶矩（随机染色）计数：按 k 元集最大"无关子集"（各子集和互不相同）的大小 j 分组，这样的集合至多 C(N, j)·C(4^j, k) 个，而每个集合的不同非空子集和至少有 max(k(k+1)/2, 2^j − 1) 个。

两个命题逐字照搬 formal-conjectures PR #8743 中的 `531.lean`。本地 `palomar-kit check --full` 11/11 全部通过；在 formal-conjectures（v4.33.1）里做的 `type_of%` 跨版本验证也通过。
