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

public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Subset sums and dissociated bases

For a finset `A` of positive integers let `sums A` be the set of its nonempty subset sums. Two
lower bounds on `#(sums A)` drive the Erdős–Spencer argument:

* `#(sums A) ≥ k (k + 1) / 2` for `#A = k` (`Folkman.card_sums_ge`, from Mathlib's
  `Finset.card_succ_choose_two_lt_card_subsetSum_of_pos`);
* `#(sums A) ≥ 2 ^ #D - 1` whenever `D ⊆ A` is *dissociated*, i.e. has pairwise distinct subset
  sums (`Folkman.two_pow_le_card_sums`).

Conversely, a dissociated subset `D ⊆ A` of maximal size determines `A` up to few choices: every
element of `A` is a difference of two subset sums of `D` (`Folkman.exists_basis`), and there are
at most `4 ^ #D` such differences (`Folkman.card_gen_le`).
-/

namespace Folkman

/-- The nonempty subset sums of a finset of positive integers. -/
def sums (A : Finset ℕ) : Finset ℕ := A.subsetSum.erase 0

theorem mem_sums {A : Finset ℕ} {y : ℕ} : y ∈ sums A ↔ y ≠ 0 ∧ ∃ B ⊆ A, ∑ b ∈ B, b = y := by
  rw [sums, Finset.mem_erase, Finset.mem_subsetSum_iff]

/-- A `k`-set of positive integers has at least `k (k + 1) / 2` nonempty subset sums. -/
theorem card_sums_ge (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    A.card * (A.card + 1) ≤ 2 * (sums A).card := by
  have h1 := Finset.card_succ_choose_two_lt_card_subsetSum_of_pos hA
  have h2 : (sums A).card + 1 = A.subsetSum.card :=
    Finset.card_erase_add_one Finset.zero_mem_subsetSum
  have h3 : 2 * (A.card + 1).choose 2 = A.card * (A.card + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (A.card + 1)]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
  omega

/-- The differences of two subset sums of `D` (with truncated subtraction). -/
def gen (D : Finset ℕ) : Finset ℕ :=
  (D.powerset ×ˢ D.powerset).image fun p => ∑ x ∈ p.2, x - ∑ x ∈ p.1, x

theorem card_gen_le (D : Finset ℕ) : (gen D).card ≤ 4 ^ D.card := by
  calc (gen D).card ≤ (D.powerset ×ˢ D.powerset).card := Finset.card_image_le
    _ = 4 ^ D.card := by
      rw [Finset.card_product, Finset.card_powerset, ← mul_pow]
      norm_num

/-- `D` is dissociated: its subset sums are pairwise distinct. -/
def Dissociated (D : Finset ℕ) : Prop :=
  Set.InjOn (fun S : Finset ℕ => ∑ x ∈ S, x) (D.powerset : Set (Finset ℕ))

/-- Every finset `A` contains a dissociated `D` such that every element of `A` is a difference of
two subset sums of `D`: take a dissociated subset of maximal size. -/
theorem exists_basis (A : Finset ℕ) : ∃ D ⊆ A, Dissociated D ∧ A ⊆ gen D := by
  classical
  have hne : (A.powerset.filter Dissociated).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset A, ?_⟩⟩
    intro S hS T hT _
    rw [Finset.subset_empty.1 (Finset.mem_powerset.1 (Finset.mem_coe.1 hS)),
      Finset.subset_empty.1 (Finset.mem_powerset.1 (Finset.mem_coe.1 hT))]
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image (A.powerset.filter Dissociated) Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hD
  obtain ⟨hDA, hDdis⟩ := hD
  have mem_gen : ∀ U V : Finset ℕ, U ⊆ D → V ⊆ D → ∑ x ∈ V, x - ∑ x ∈ U, x ∈ gen D :=
    fun U V hU hV => Finset.mem_image.2
      ⟨(U, V), Finset.mem_product.2 ⟨Finset.mem_powerset.2 hU, Finset.mem_powerset.2 hV⟩, rfl⟩
  refine ⟨D, hDA, hDdis, fun a ha => ?_⟩
  by_cases haD : a ∈ D
  · have h := mem_gen ∅ {a} (Finset.empty_subset D) (Finset.singleton_subset_iff.2 haD)
    rwa [Finset.sum_singleton, Finset.sum_empty, Nat.sub_zero] at h
  have hnot : ¬ Dissociated (insert a D) := by
    intro h
    have := hmax (insert a D)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset ha hDA), h⟩)
    rw [Finset.card_insert_of_notMem haD] at this
    omega
  have key : ∃ S ⊆ insert a D, ∃ T ⊆ insert a D, ∑ x ∈ S, x = ∑ x ∈ T, x ∧ S ≠ T := by
    by_contra hcon
    apply hnot
    intro S hS T hT hST
    by_contra hne
    exact hcon ⟨S, Finset.mem_powerset.1 (Finset.mem_coe.1 hS), T,
      Finset.mem_powerset.1 (Finset.mem_coe.1 hT), hST, hne⟩
  obtain ⟨S, hS, T, hT, hST, hne⟩ := key
  have erase_sub : ∀ R ⊆ insert a D, R.erase a ⊆ D := by
    intro R hR y hy
    rcases Finset.mem_insert.1 (hR (Finset.mem_of_mem_erase hy)) with rfl | h
    · exact absurd rfl (Finset.ne_of_mem_erase hy)
    · exact h
  have sub_of_not : ∀ R ⊆ insert a D, a ∉ R → R ⊆ D := fun R hR haR =>
    (Finset.subset_insert_iff_of_notMem haR).1 hR
  have hsum : ∀ R : Finset ℕ, a ∈ R → a + ∑ x ∈ R.erase a, x = ∑ x ∈ R, x :=
    fun R h => Finset.add_sum_erase R (fun x => x) h
  have inj : ∀ U V : Finset ℕ, U ⊆ D → V ⊆ D → ∑ x ∈ U, x = ∑ x ∈ V, x → U = V :=
    fun U V hU hV h => hDdis (Finset.mem_coe.2 (Finset.mem_powerset.2 hU))
      (Finset.mem_coe.2 (Finset.mem_powerset.2 hV)) h
  by_cases haS : a ∈ S <;> by_cases haT : a ∈ T
  · exfalso
    have h1 := hsum S haS
    have h2 := hsum T haT
    have heq := inj _ _ (erase_sub S hS) (erase_sub T hT) (by omega)
    exact hne (by rw [← Finset.insert_erase haS, ← Finset.insert_erase haT, heq])
  · have h1 := hsum S haS
    have h := mem_gen _ _ (erase_sub S hS) (sub_of_not T hT haT)
    rwa [show ∑ x ∈ T, x - ∑ x ∈ S.erase a, x = a by omega] at h
  · have h2 := hsum T haT
    have h := mem_gen _ _ (erase_sub T hT) (sub_of_not S hS haS)
    rwa [show ∑ x ∈ S, x - ∑ x ∈ T.erase a, x = a by omega] at h
  · exact absurd (inj _ _ (sub_of_not S hS haS) (sub_of_not T hT haT) hST) hne

/-- A dissociated `D ⊆ A` gives `2 ^ #D - 1` distinct nonempty subset sums of `A`. -/
theorem two_pow_le_card_sums {A D : Finset ℕ} (hDA : D ⊆ A) (hD : Dissociated D) :
    2 ^ D.card ≤ (sums A).card + 1 := by
  have h1 : 2 ^ D.card ≤ D.subsetSum.card := by
    calc 2 ^ D.card = (D.powerset.image fun S : Finset ℕ => ∑ x ∈ S, x).card := by
          rw [Finset.card_image_of_injOn hD, Finset.card_powerset]
      _ ≤ D.subsetSum.card := by
          apply Finset.card_le_card
          intro y hy
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hy
          exact Finset.mem_subsetSum_iff.2 ⟨S, Finset.mem_powerset.1 hS, rfl⟩
  have h2 : (sums A).card + 1 = A.subsetSum.card :=
    Finset.card_erase_add_one Finset.zero_mem_subsetSum
  have h3 := Finset.card_le_card (Finset.subsetSum_mono hDA)
  omega

/-- `minSums k j`: a lower bound for the number of nonempty subset sums of a `k`-set of positive
integers containing a dissociated `j`-set. -/
def minSums (k j : ℕ) : ℕ := max (k * (k + 1) / 2) (2 ^ j - 1)

theorem minSums_le_card_sums {A D : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) (hDA : D ⊆ A)
    (hD : Dissociated D) : minSums A.card D.card ≤ (sums A).card := by
  have h1 := card_sums_ge A hA
  have h2 := two_pow_le_card_sums hDA hD
  exact max_le (by omega) (by omega)

end Folkman
