/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import SpernerBrouwer.Sperner
public import SpernerBrouwer.StandardSimplex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences

/-!
# Brouwer's theorem for the standard simplex

Sperner's lemma and the estimate for the mesh of iterated barycentric subdivisions give the lemma of
Knaster, Kuratowski and Mazurkiewicz on closed coverings of a simplex. It is first proved in
coordinates (`exists_forall_mem_of_standardSimplex`), where it implies Brouwer's theorem for
continuous self-maps of the standard simplex (`exists_fixedPoint_stdSimplex_fin`), and then for
arbitrary finite families of points (`exists_forall_mem_of_convexHull_subset_iUnion`).
-/

@[expose] public section
noncomputable section
namespace SpernerBrouwer

open Filter Finset Function Set Topology

/-- **The Knaster–Kuratowski–Mazurkiewicz lemma in coordinates.** Let `F 0, …, F n` be closed sets
such that each point `x` of the standard simplex lies in some `F i` with `x i ≠ 0`. Then some point
of the simplex lies in all of them. -/
theorem exists_forall_mem_of_standardSimplex {n : ℕ} {F : Fin (n + 1) → Set (Fin (n + 1) → ℝ)}
    (hF : ∀ i, IsClosed (F i))
    (hcover : ∀ x ∈ standardSimplex (Fin (n + 1)), ∃ i, x i ≠ 0 ∧ x ∈ F i) :
    ∃ x ∈ standardSimplex (Fin (n + 1)), ∀ i, x ∈ F i := by
  classical
  let S := standardSimplex (Fin (n + 1))
  let e : Fin (n + 1) → Fin (n + 1) → ℝ := fun j ↦ Pi.single j 1
  have he (i) : e i ∈ S := single_mem_standardSimplex i
  -- Label a point `x` by an index `i` with `x i ≠ 0` and `x ∈ F i`.
  have hlam (x) : ∃ i, x ∈ S → x i ≠ 0 ∧ x ∈ F i := by
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := hcover x hx
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose lam hlam using hlam
  -- Every subdivision has a fully labelled cell. The first vertices of these cells accumulate.
  choose w hw using exists_fullyLabelled e lam fun i x hx h ↦
    (hlam x (mem_standardSimplex_of_mem_facet hx).1).1 (h ▸ (mem_standardSimplex_of_mem_facet hx).2)
  have hS (k) (j) : iterCell e k (w k) j ∈ S := iterCell_mem (convex_standardSimplex _) he k (w k) j
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    (isCompact_standardSimplex _).tendsto_subseq fun k ↦ hS k 0
  refine ⟨x, hx, fun i ↦ ?_⟩
  -- The vertices with label `i` have the same limit.
  choose j hj using fun k ↦ (hw k).2 i
  have hmesh : Tendsto (fun k ↦ ((n : ℝ) / (n + 1)) ^ φ k * 1) atTop (𝓝 0) := by
    have h1 : (n : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    simpa [Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).comp hφ.tendsto_atTop
  have hD (a b) : dist (e a) (e b) ≤ 1 := dist_le_one_of_mem_standardSimplex (he a) (he b)
  have hlim' : Tendsto (fun k ↦ iterCell e (φ k) (w (φ k)) (j (φ k))) atTop (𝓝 x) :=
    tendsto_of_tendsto_of_dist hlim <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ dist_iterCell_le hD (φ k) (w (φ k)) 0 (j (φ k))) hmesh
  refine (hF i).mem_of_tendsto hlim' (Eventually.of_forall fun k ↦ ?_)
  have h := (hlam _ (hS (φ k) (j (φ k)))).2
  rwa [show lam (iterCell e (φ k) (w (φ k)) (j (φ k))) = i from hj (φ k)] at h

/-- **Brouwer's fixed point theorem for the standard simplex**, in the form for maps which are
defined on the ambient space and continuous on the simplex. -/
theorem exists_fixedPoint_stdSimplex_fin {n : ℕ} {f : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hf : ContinuousOn f (standardSimplex (Fin (n + 1))))
    (hmaps : MapsTo f (standardSimplex (Fin (n + 1))) (standardSimplex (Fin (n + 1)))) :
    ∃ x ∈ standardSimplex (Fin (n + 1)), f x = x := by
  -- Apply the covering lemma to the sets where the `i`-th coordinate does not increase.
  obtain ⟨x, hx, h⟩ := exists_forall_mem_of_standardSimplex
    (F := fun i ↦ {x ∈ standardSimplex (Fin (n + 1)) | f x i ≤ x i})
    (fun i ↦ (isCompact_standardSimplex _).isClosed.isClosed_le (continuousOn_pi.1 hf i)
      (continuous_apply i).continuousOn)
    fun x hx ↦ by
      by_contra! H
      have hle (i) : x i ≤ f x i := by
        by_cases h0 : x i = 0
        · exact h0.trans_le ((hmaps hx).1 i)
        · exact (not_le.1 fun h ↦ H i h0 ⟨hx, h⟩).le
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.trans_ne one_ne_zero)
      have hlt : ∑ i, x i < ∑ i, f x i := Finset.sum_lt_sum (fun i _ ↦ hle i)
        ⟨i, Finset.mem_univ i, not_le.1 fun h ↦ H i hi ⟨hx, h⟩⟩
      exact hlt.ne (hx.2.trans (hmaps hx).2.symm)
  refine ⟨x, hx, funext fun i ↦ ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le fun i _ ↦ (h i).2).1 ((hmaps hx).2.trans hx.2.symm) i
    (Finset.mem_univ i)

/-- **The Knaster–Kuratowski–Mazurkiewicz lemma.** Let `v 0, …, v n` be points of a real topological
vector space and let `F 0, …, F n` be closed sets. Suppose that for each set `s` of indices the
convex hull of the points `v i` with `i ∈ s` is covered by the sets `F i` with `i ∈ s`. Then the
convex hull of all the points contains a point which lies in every `F i`. The points need not be
affinely independent. -/
theorem exists_forall_mem_of_convexHull_subset_iUnion {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {n : ℕ} (v : Fin (n + 1) → E)
    {F : Fin (n + 1) → Set E} (hF : ∀ i, IsClosed (F i))
    (hcover : ∀ s : Set (Fin (n + 1)), convexHull ℝ (v '' s) ⊆ ⋃ i ∈ s, F i) :
    ∃ x ∈ convexHull ℝ (Set.range v), ∀ i, x ∈ F i := by
  -- Pull the sets back to the standard simplex.
  let g : (Fin (n + 1) → ℝ) → E := fun t ↦ ∑ i, t i • v i
  have hg : Continuous g := by fun_prop
  have hmem (t) (ht : t ∈ standardSimplex (Fin (n + 1))) :
      g t ∈ convexHull ℝ (v '' {i | t i ≠ 0}) := by
    classical
    have h : ∑ i with t i ≠ 0, t i • v i = g t :=
      Finset.sum_filter_of_ne fun i _ hi h0 ↦ hi (by rw [h0, zero_smul])
    rw [← h]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ht.1 i) ?_ fun i hi ↦
      subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
    rw [Finset.sum_filter_ne_zero]
    exact ht.2
  obtain ⟨t, ht, h⟩ := exists_forall_mem_of_standardSimplex (F := fun i ↦ g ⁻¹' F i)
    (fun i ↦ (hF i).preimage hg) fun t ht ↦ by simpa using hcover _ (hmem t ht)
  exact ⟨g t, convexHull_mono (Set.image_subset_range _ _) (hmem t ht), h⟩

end SpernerBrouwer
