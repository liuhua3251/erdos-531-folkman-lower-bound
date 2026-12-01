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
public import Erdos531Folkman.SubsetSums
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The first-moment bound

A colouring of `{1, …, N}` is a subset `T` (the integers coloured `true`). For a `k`-set `A` of
positive integers with total sum at most `N`, at most `2 · 2 ^ (N - #(sums A))` colourings make all
nonempty subset sums of `A` monochromatic. So if `∑_A 2 / 2 ^ #(sums A) < 1`, some colouring has no
monochromatic `A` and `Forces k N` fails (`Folkman.not_forces_of_sum_lt`).

To bound the sum we group the sets `A` by the size `j` of a maximal dissociated subset `D ⊆ A`
(`Folkman.exists_basis`): `D` is a `j`-subset of `{1, …, N}`, `A` is a `k`-subset of the at most
`4 ^ j` differences of subset sums of `D`, and `#(sums A) ≥ minSums k j`. This gives
`Folkman.sum_family_le`.
-/

namespace Folkman

theorem card_filter_superset_le (U W : Finset ℕ) (hW : W ⊆ U) :
    (U.powerset.filter fun T => W ⊆ T).card ≤ 2 ^ (U.card - W.card) := by
  calc (U.powerset.filter fun T => W ⊆ T).card
      ≤ ((U \ W).powerset.image fun R => R ∪ W).card := by
        apply Finset.card_le_card
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact Finset.mem_image.2 ⟨T \ W,
          Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl W)),
          Finset.sdiff_union_of_subset hT.2⟩
    _ ≤ (U \ W).powerset.card := Finset.card_image_le
    _ = 2 ^ (U.card - W.card) := by rw [Finset.card_powerset, Finset.card_sdiff_of_subset hW]

theorem card_filter_disjoint_le (U W : Finset ℕ) (hW : W ⊆ U) :
    (U.powerset.filter fun T => Disjoint W T).card ≤ 2 ^ (U.card - W.card) := by
  calc (U.powerset.filter fun T => Disjoint W T).card ≤ (U \ W).powerset.card := by
        apply Finset.card_le_card
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact Finset.mem_powerset.2 (Finset.subset_sdiff.2 ⟨hT.1, hT.2.symm⟩)
    _ = 2 ^ (U.card - W.card) := by rw [Finset.card_powerset, Finset.card_sdiff_of_subset hW]

/-- The `k`-subsets of `{1, …, N}` with total sum at most `N`. -/
def family (k N : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 N).powersetCard k).filter fun A => ∑ a ∈ A, a ≤ N

/-- The first-moment method: if the expected number of `k`-sets with monochromatic nonempty
subset sums under a uniformly random colouring of `{1, …, N}` is less than one, then
`Forces k N` fails. -/
theorem not_forces_of_sum_lt (k N : ℕ) (hk : 0 < k)
    (h : ∑ A ∈ family k N, (2 : ℝ) / 2 ^ (sums A).card < 1) : ¬ Forces k N := by
  have hUcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  have hsumsU : ∀ A ∈ family k N, sums A ⊆ Finset.Icc 1 N := by
    intro A hA y hy
    obtain ⟨hy0, B, hBA, rfl⟩ := mem_sums.1 hy
    exact Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hy0,
      (Finset.sum_le_sum_of_subset hBA).trans (Finset.mem_filter.1 hA).2⟩
  let Bad : Finset ℕ → Finset (Finset ℕ) := fun A =>
    ((Finset.Icc 1 N).powerset.filter fun T => sums A ⊆ T) ∪
      ((Finset.Icc 1 N).powerset.filter fun T => Disjoint (sums A) T)
  have hBad : ∀ A ∈ family k N, ((Bad A).card : ℝ) ≤ 2 ^ N * (2 / 2 ^ (sums A).card) := by
    intro A hA
    have hW := hsumsU A hA
    have hle : (sums A).card ≤ N := by
      have := Finset.card_le_card hW
      omega
    have h1 : (Bad A).card ≤ 2 * 2 ^ (N - (sums A).card) := by
      calc (Bad A).card ≤ _ := Finset.card_union_le _ _
        _ ≤ 2 ^ ((Finset.Icc 1 N).card - (sums A).card) +
            2 ^ ((Finset.Icc 1 N).card - (sums A).card) :=
          add_le_add (card_filter_superset_le _ _ hW) (card_filter_disjoint_le _ _ hW)
        _ = 2 * 2 ^ (N - (sums A).card) := by rw [hUcard]; ring
    have h2 : (2 : ℝ) ^ N = 2 ^ (N - (sums A).card) * 2 ^ (sums A).card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    calc ((Bad A).card : ℝ) ≤ ((2 * 2 ^ (N - (sums A).card) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 2 ^ N * (2 / 2 ^ (sums A).card) := by
        rw [h2]
        push_cast
        field_simp
  have hlt : (((family k N).biUnion Bad).card : ℝ) < ((Finset.Icc 1 N).powerset.card : ℝ) := by
    calc (((family k N).biUnion Bad).card : ℝ) ≤ ∑ A ∈ family k N, ((Bad A).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ A ∈ family k N, 2 ^ N * (2 / 2 ^ (sums A).card) := Finset.sum_le_sum hBad
      _ = 2 ^ N * ∑ A ∈ family k N, 2 / 2 ^ (sums A).card := by rw [Finset.mul_sum]
      _ < 2 ^ N * 1 := by gcongr
      _ = ((Finset.Icc 1 N).powerset.card : ℝ) := by
          rw [Finset.card_powerset, hUcard]
          push_cast
          ring
  obtain ⟨T, hT, hTbad⟩ := Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast hlt)
  intro hforces
  obtain ⟨A, hAcard, hApos, hAsum, hAmono⟩ := hforces fun n => decide (n ∈ T)
  have hAU : A ⊆ Finset.Icc 1 N := fun a ha => Finset.mem_Icc.2
    ⟨hApos a ha, (Finset.single_le_sum (fun i _ => Nat.zero_le i) ha).trans hAsum⟩
  have hAF : A ∈ family k N :=
    Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hAU, hAcard⟩, hAsum⟩
  have hAne : A.Nonempty := Finset.card_pos.1 (hAcard ▸ hk)
  have key : ∀ y ∈ sums A, decide (y ∈ T) = decide ((∑ a ∈ A, a) ∈ T) := by
    intro y hy
    obtain ⟨hy0, B, hBA, rfl⟩ := mem_sums.1 hy
    have hBne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hy0 Finset.sum_empty
    exact hAmono B hBA A (Finset.Subset.refl A) hBne hAne
  apply hTbad
  refine Finset.mem_biUnion.2 ⟨A, hAF, ?_⟩
  by_cases hs : (∑ a ∈ A, a) ∈ T
  · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hT, fun y hy => ?_⟩)
    have := key y hy
    simpa [hs] using this
  · refine Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨hT, Finset.disjoint_left.2 fun y hy hyT => ?_⟩)
    have := key y hy
    simp [hs, hyT] at this

/-- The `k`-sets whose chosen dissociated basis has `j` elements number at most
`C(N, j) C(4 ^ j, k)`: the basis is a `j`-subset of `{1, …, N}` and the set is a `k`-subset of the
at most `4 ^ j` differences of subset sums of the basis. -/
theorem card_fiber_le (k N j : ℕ) (D : Finset ℕ → Finset ℕ) (hDA : ∀ A, D A ⊆ A)
    (hDgen : ∀ A, A ⊆ gen (D A)) :
    ((family k N).filter fun A => (D A).card = j).card ≤ N.choose j * Nat.choose (4 ^ j) k := by
  calc ((family k N).filter fun A => (D A).card = j).card
      ≤ (((Finset.Icc 1 N).powersetCard j).biUnion fun E => (gen E).powersetCard k).card := by
        apply Finset.card_le_card
        intro A hA
        obtain ⟨hAF, hj⟩ := Finset.mem_filter.1 hA
        obtain ⟨hAU, hAk⟩ := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hAF).1
        exact Finset.mem_biUnion.2 ⟨D A, Finset.mem_powersetCard.2 ⟨(hDA A).trans hAU, hj⟩,
          Finset.mem_powersetCard.2 ⟨hDgen A, hAk⟩⟩
    _ ≤ ∑ E ∈ (Finset.Icc 1 N).powersetCard j, ((gen E).powersetCard k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ E ∈ (Finset.Icc 1 N).powersetCard j, Nat.choose (4 ^ j) k := by
        apply Finset.sum_le_sum
        intro E hE
        rw [Finset.card_powersetCard]
        apply Nat.choose_le_choose
        rw [← (Finset.mem_powersetCard.1 hE).2]
        exact card_gen_le E
    _ = N.choose j * Nat.choose (4 ^ j) k := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, Nat.card_Icc,
          Nat.add_sub_cancel]

/-- The expected number of monochromatic `k`-sets, grouped by the size of a dissociated basis. -/
theorem sum_family_le (k N : ℕ) :
    ∑ A ∈ family k N, (2 : ℝ) / 2 ^ (sums A).card ≤
      ∑ j ∈ Finset.range (k + 1),
        ((N.choose j * Nat.choose (4 ^ j) k : ℕ) : ℝ) * (2 / 2 ^ minSums k j) := by
  choose D hDA hDdis hDgen using exists_basis
  have hF : ∀ A ∈ family k N, A ⊆ Finset.Icc 1 N ∧ A.card = k := fun A hA =>
    Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1
  have hw : ∀ A ∈ family k N,
      (2 : ℝ) / 2 ^ (sums A).card ≤ 2 / 2 ^ minSums k (D A).card := by
    intro A hA
    obtain ⟨hAU, hAk⟩ := hF A hA
    have hpos : ∀ a ∈ A, 0 < a := fun a ha => (Finset.mem_Icc.1 (hAU ha)).1
    have hM := minSums_le_card_sums hpos (hDA A) (hDdis A)
    rw [hAk] at hM
    gcongr
    norm_num
  have hmaps : ∀ A ∈ family k N, (D A).card ∈ Finset.range (k + 1) := by
    intro A hA
    rw [Finset.mem_range, Nat.lt_succ_iff, ← (hF A hA).2]
    exact Finset.card_le_card (hDA A)
  calc ∑ A ∈ family k N, (2 : ℝ) / 2 ^ (sums A).card
      ≤ ∑ A ∈ family k N, (2 : ℝ) / 2 ^ minSums k (D A).card := Finset.sum_le_sum hw
    _ = ∑ j ∈ Finset.range (k + 1), ∑ A ∈ (family k N).filter (fun A => (D A).card = j),
          (2 : ℝ) / 2 ^ minSums k (D A).card :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ j ∈ Finset.range (k + 1),
          (((family k N).filter fun A => (D A).card = j).card : ℝ) * (2 / 2 ^ minSums k j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hc : ∀ A ∈ (family k N).filter (fun A => (D A).card = j),
            (2 : ℝ) / 2 ^ minSums k (D A).card = 2 / 2 ^ minSums k j :=
          fun A hA => by rw [(Finset.mem_filter.1 hA).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          ((N.choose j * Nat.choose (4 ^ j) k : ℕ) : ℝ) * (2 / 2 ^ minSums k j) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Nat.cast_le.2 (card_fiber_le k N j D hDA hDgen)

end Folkman
