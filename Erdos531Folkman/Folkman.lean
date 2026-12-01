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
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order

@[expose] public section

/-!
# Folkman's theorem

We prove `Folkman.folkman : ∀ k, ∃ N, Forces k N` from Mathlib's Hindman theorem
(`Hindman.FS_partition_regular`) and a compactness argument.

1. Apply the strong form of Hindman's theorem to the finite-sum set of the constant stream `1`
   (the positive integers), covered by the two colour classes of positive integers. This gives a
   stream `b` of positive integers whose finite sums all have one colour.
2. Greedily extract `k` distinct elements of `FS b` all of whose nonempty subset sums lie in
   `FS b` (`Folkman.exists_finset_fs`): pick a finite sum `x` above the previous bound, pass to a
   tail of `b` whose finite sums `m'` satisfy `x + m' ∈ FS b` (`Hindman.FS.add`), and recurse.
3. Colourings are points of the compact space `ℕ → Bool`. The colourings with no monochromatic
   `k`-set of total sum at most `N` form a decreasing sequence of closed sets; if all were
   nonempty, a colouring in their intersection would contradict step 2.

The Hindman API changed between Mathlib versions (`FS a` is a `Set` in older versions and a
predicate in newer ones), so the proofs below only use it through `Hindman.FS a m`, its
constructors and tactic-level `intro`/`apply`, which elaborate the same way in both.
-/

namespace Folkman

/-- Finite sums of a stream of positive integers are positive. -/
theorem fs_pos : ∀ {a : Stream' ℕ} {m : ℕ}, Hindman.FS a m → (∀ i, 0 < a.get i) → 0 < m := by
  intro a m h
  induction h
  next a =>
    intro ha
    exact ha 0
  next a m _ ih =>
    intro ha
    exact ih fun i => ha (i + 1)
  next a m _ _ =>
    intro ha
    have h0 : 0 < a.head := ha 0
    omega

/-- A stream of positive integers has finite sums above any bound. -/
theorem exists_fs_gt : ∀ (B : ℕ) (a : Stream' ℕ), (∀ i, 0 < a.get i) →
    ∃ x, Hindman.FS a x ∧ B < x := by
  intro B
  induction B with
  | zero =>
    intro a ha
    exact ⟨a.head, Hindman.FS.head a, ha 0⟩
  | succ B ih =>
    intro a ha
    obtain ⟨x, hx, hBx⟩ := ih a.tail fun i => ha (i + 1)
    have h0 : 0 < a.head := ha 0
    exact ⟨a.head + x, Hindman.FS.cons a x hx, by omega⟩

/-- From a stream of positive integers one can extract `k` integers above `B` all of whose
nonempty subset sums are finite sums of the stream. -/
theorem exists_finset_fs : ∀ (k : ℕ) (a : Stream' ℕ), (∀ i, 0 < a.get i) → ∀ B : ℕ,
    ∃ A : Finset ℕ, A.card = k ∧ (∀ x ∈ A, B < x) ∧
      ∀ S ⊆ A, S.Nonempty → Hindman.FS a (∑ x ∈ S, x) := by
  intro k
  induction k with
  | zero =>
    intro a _ B
    refine ⟨∅, rfl, fun x hx => absurd hx (Finset.notMem_empty x), ?_⟩
    intro S hS hne
    rw [Finset.subset_empty] at hS
    subst hS
    exact absurd hne Finset.not_nonempty_empty
  | succ k ih =>
    intro a ha B
    obtain ⟨x, hx, hBx⟩ := exists_fs_gt B a ha
    obtain ⟨n, hn⟩ := Hindman.FS.add (a := a) (m := x) hx
    obtain ⟨A, hcard, hgt, hsum⟩ := ih (a.drop n) (fun i => ha (i + n)) x
    have hxA : x ∉ A := fun h => lt_irrefl x (hgt x h)
    refine ⟨insert x A, by rw [Finset.card_insert_of_notMem hxA, hcard], ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hBx
      · exact hBx.trans (hgt y hy)
    · intro S hS hne
      by_cases hxS : x ∈ S
      · have hsub : S.erase x ⊆ A := by
          intro y hy
          rcases Finset.mem_insert.1 (hS (Finset.mem_of_mem_erase hy)) with rfl | h
          · exact absurd rfl (Finset.ne_of_mem_erase hy)
          · exact h
        rw [← Finset.add_sum_erase S _ hxS]
        rcases (S.erase x).eq_empty_or_nonempty with he | he
        · rw [he, Finset.sum_empty, add_zero]
          exact hx
        · exact hn _ (hsum _ hsub he)
      · exact Hindman.FS_iter_tail_sub_FS a n
          (hsum S ((Finset.subset_insert_iff_of_notMem hxS).1 hS) hne)

/-- Hindman's theorem for a two-colouring of the positive integers, in the form used here: a
stream of positive integers whose finite sums all have the same colour. -/
theorem exists_mono_stream (χ : ℕ → Bool) :
    ∃ b : Stream' ℕ, (∀ i, 0 < b.get i) ∧ ∃ c : Bool, ∀ m, Hindman.FS b m → χ m = c := by
  obtain ⟨s, hs, b, hb⟩ := Hindman.FS_partition_regular (Stream'.const 1)
    {{n | 0 < n ∧ χ n = true}, {n | 0 < n ∧ χ n = false}} (Set.toFinite _) (by
      intro m hm
      have h0 : 0 < m := fs_pos (a := Stream'.const 1) (m := m) hm fun _ => Nat.one_pos
      rw [Set.mem_sUnion]
      cases hχ : χ m
      · exact ⟨_, Or.inr rfl, h0, hχ⟩
      · exact ⟨_, Or.inl rfl, h0, hχ⟩)
  have hb' : ∀ m, Hindman.FS b m → m ∈ s := by
    intro m hm
    apply hb
    exact hm
  rcases Set.mem_insert_iff.1 hs with rfl | hs
  · exact ⟨b, fun i => (hb' _ (Hindman.FS.singleton b i)).1, true, fun m hm => (hb' m hm).2⟩
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨b, fun i => (hb' _ (Hindman.FS.singleton b i)).1, false, fun m hm => (hb' m hm).2⟩

/-- Folkman's theorem in infinitary form: for every two-colouring of `ℕ` and every `k` there is a
set of `k` positive integers whose nonempty subset sums all have the same colour. -/
theorem exists_mono_finset (χ : ℕ → Bool) (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ SubsetSumsMonochromatic χ A := by
  obtain ⟨b, hb, c, hc⟩ := exists_mono_stream χ
  obtain ⟨A, hcard, hpos, hsum⟩ := exists_finset_fs k b hb 0
  exact ⟨A, hcard, hpos, fun S hS T hT hSne hTne =>
    (hc _ (hsum S hS hSne)).trans (hc _ (hsum T hT hTne)).symm⟩

/-- Having monochromatic nonempty subset sums on a fixed finite set is an open condition on
colourings. -/
theorem isOpen_setOf_subsetSumsMonochromatic (A : Finset ℕ) :
    IsOpen {χ : ℕ → Bool | SubsetSumsMonochromatic χ A} := by
  have h : {χ : ℕ → Bool | SubsetSumsMonochromatic χ A} =
      ⋂ S ∈ A.powerset, ⋂ T ∈ A.powerset,
        {χ : ℕ → Bool | S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)} := by
    ext χ
    simp only [Set.mem_iInter, Finset.mem_powerset]
    exact Iff.rfl
  rw [h]
  refine isOpen_biInter_finset fun S _ => isOpen_biInter_finset fun T _ => ?_
  by_cases hST : S.Nonempty ∧ T.Nonempty
  · have h' : {χ : ℕ → Bool | S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)} =
        (fun χ : ℕ → Bool => (χ (∑ a ∈ S, a), χ (∑ a ∈ T, a))) ⁻¹' {p | p.1 = p.2} := by
      ext χ
      exact ⟨fun h => h hST.1 hST.2, fun h _ _ => h⟩
    rw [h']
    exact ((continuous_apply _).prodMk (continuous_apply _)).isOpen_preimage _ (isOpen_discrete _)
  · have h' : {χ : ℕ → Bool | S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)} =
        Set.univ := by
      ext χ
      exact ⟨fun _ => trivial, fun _ hS hT => absurd ⟨hS, hT⟩ hST⟩
    rw [h']
    exact isOpen_univ

/-- The colourings of `ℕ` with no monochromatic `k`-set of positive integers of total sum at most
`N`. -/
def Avoiding (k N : ℕ) : Set (ℕ → Bool) :=
  {χ | ∀ A : Finset ℕ, (A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N) →
    ¬ SubsetSumsMonochromatic χ A}

theorem isClosed_avoiding (k N : ℕ) : IsClosed (Avoiding k N) := by
  have h : Avoiding k N = ⋂ A : Finset ℕ, {χ : ℕ → Bool |
      (A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N) → ¬ SubsetSumsMonochromatic χ A} := by
    ext χ
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  refine isClosed_iInter fun A => ?_
  by_cases hA : A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N
  · have h' : {χ : ℕ → Bool | (A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N) →
        ¬ SubsetSumsMonochromatic χ A} = {χ | SubsetSumsMonochromatic χ A}ᶜ := by
      ext χ
      exact ⟨fun h => h hA, fun h _ => h⟩
    rw [h']
    exact (isOpen_setOf_subsetSumsMonochromatic A).isClosed_compl
  · have h' : {χ : ℕ → Bool | (A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N) →
        ¬ SubsetSumsMonochromatic χ A} = Set.univ := by
      ext χ
      exact ⟨fun _ => trivial, fun _ h => absurd h hA⟩
    rw [h']
    exact isClosed_univ

/-- **Folkman's theorem**: for every `k` some `N` satisfies `Forces k N`. -/
theorem folkman (k : ℕ) : ∃ N, Forces k N := by
  by_contra hcon
  have hanti : ∀ N, Avoiding k (N + 1) ⊆ Avoiding k N := by
    intro N χ hχ A hA
    exact hχ A ⟨hA.1, hA.2.1, hA.2.2.trans (Nat.le_succ N)⟩
  have hne : ∀ N, (Avoiding k N).Nonempty := by
    intro N
    have hN : ¬ Forces k N := fun h => hcon ⟨N, h⟩
    obtain ⟨χ, hχ⟩ := not_forall.1 hN
    exact ⟨χ, fun A hA hmono => hχ ⟨A, hA.1, hA.2.1, hA.2.2, hmono⟩⟩
  obtain ⟨χ, hχ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (Avoiding k) hanti hne (isClosed_avoiding k 0).isCompact (isClosed_avoiding k)
  obtain ⟨A, hcard, hpos, hmono⟩ := exists_mono_finset χ k
  exact Set.mem_iInter.1 hχ (∑ a ∈ A, a) A ⟨hcard, hpos, le_rfl⟩ hmono

end Folkman
