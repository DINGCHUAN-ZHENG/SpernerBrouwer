/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import SpernerBrouwer.Cells
public import SpernerBrouwer.Chains
public import SpernerBrouwer.Convex
public import SpernerBrouwer.Simplex
public import SpernerBrouwer.Sperner
public import SpernerBrouwer.StandardSimplex
public import SpernerBrouwer.Subdivision
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis

/-!
# From Sperner's lemma to Brouwer's fixed point theorem

This file collects the main results.

* `odd_ncard_fullyLabelled_standardSimplex`: for each Sperner labelling of the standard simplex,
  every iterated barycentric subdivision has an odd number of cells whose vertices carry all labels.
* `exists_fixedPoint_stdSimplex`: Brouwer's theorem for Mathlib's standard simplex
  `Convexity.StdSimplex ℝ ι`.
* `exists_fixedPoint_of_isCompact_convex`: Brouwer's theorem for nonempty compact convex sets. The
  surrounding normed space may have infinite dimension.
* `exists_fixedPoint_closedBall`: Brouwer's theorem for closed balls in finite-dimensional spaces.
* `exists_retraction_sphere_iff`: a closed ball of radius `r` in a finite-dimensional space retracts
  onto its sphere if and only if `r ≤ 0`.
* `exists_nonneg_eigenvector`: a real square matrix with nonnegative entries has an eigenvector with
  nonnegative coordinates and a nonnegative eigenvalue.

The proofs use neither homology nor degree theory. Chains occur only in the proof of Sperner's
lemma, as formal integer combinations of tuples of points.
-/

@[expose] public section
noncomputable section
namespace SpernerBrouwer

open Convexity Finset Function Metric Set
open scoped Matrix

/-! ### Sperner's lemma for the standard simplex -/

/-- **Sperner's lemma for the standard simplex with signs.** Let `lam` assign to each point `x` of
the standard simplex with `n` vertices an index `lam x` such that the coordinate of `x` with this
index is not `0`. In the `k`-fold barycentric subdivision, count each cell whose vertices carry all
labels with the sign of the cell times the sign of the permutation of the labels. The total is `1`.
-/
theorem sum_cellSign_mul_labelSign_standardSimplex {n : ℕ} (lam : (Fin n → ℝ) → Fin n)
    (h : ∀ x ∈ standardSimplex (Fin n), x (lam x) ≠ 0) (k : ℕ) :
    ∑ w : Fin k → Equiv.Perm (Fin n),
      cellSign w * labelSign (lam ∘ iterCell (fun i ↦ Pi.single i 1) k w) = 1 := by
  refine sum_cellSign_mul_labelSign _ lam (fun i x hx hi ↦ ?_) k
  obtain ⟨hx, h0⟩ := mem_standardSimplex_of_mem_facet hx
  exact h x hx (hi ▸ h0)

/-- **Sperner's lemma for the standard simplex.** Let `lam` assign to each point `x` of the standard
simplex with `n` vertices an index `lam x` such that the coordinate of `x` with this index is not
`0`. Then the number of cells of the `k`-fold barycentric subdivision whose vertices carry all
labels is odd. -/
theorem odd_card_fullyLabelled_standardSimplex {n : ℕ} (lam : (Fin n → ℝ) → Fin n)
    (h : ∀ x ∈ standardSimplex (Fin n), x (lam x) ≠ 0) (k : ℕ) :
    Odd #{w : Fin k → Equiv.Perm (Fin n) |
      Bijective (lam ∘ iterCell (fun i ↦ Pi.single i 1) k w)} := by
  refine odd_card_fullyLabelled _ lam (fun i x hx hi ↦ ?_) k
  obtain ⟨hx, h0⟩ := mem_standardSimplex_of_mem_facet hx
  exact h x hx (hi ▸ h0)

/-- **Sperner's lemma for the standard simplex and sets of vertices.** This is the same statement as
`odd_card_fullyLabelled_standardSimplex`, but the cells are identified with their sets of vertices
and not with sequences of permutations. -/
theorem odd_ncard_fullyLabelled_standardSimplex {n : ℕ} (lam : (Fin n → ℝ) → Fin n)
    (h : ∀ x ∈ standardSimplex (Fin n), x (lam x) ≠ 0) (k : ℕ) :
    Odd {s ∈ cells (fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℝ)) k |
      lam '' s = Set.univ}.ncard := by
  refine odd_ncard_fullyLabelled (Pi.linearIndependent_single_one (Fin n) ℝ).affineIndependent lam
    (fun i x hx hi ↦ ?_) k
  obtain ⟨hx, h0⟩ := mem_standardSimplex_of_mem_facet hx
  exact h x hx (hi ▸ h0)

/-! ### Brouwer's fixed point theorem -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Brouwer's fixed point theorem for compact convex sets**, in the form for maps which are
defined on the whole space and continuous on the set. -/
theorem exists_fixedPoint_of_continuousOn {C : Set E} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {f : E → E} (hf : ContinuousOn f C) (hmaps : MapsTo f C C) :
    ∃ x ∈ C, f x = x :=
  exists_fixedPoint_of_mapsTo_isCompact hconv hne hC Subset.rfl hf hmaps

/-- **Brouwer's fixed point theorem for compact convex sets.** Every continuous map from a nonempty
compact convex subset of a real normed space to itself has a fixed point. The dimension of the space
may be infinite. -/
theorem exists_fixedPoint_of_isCompact_convex {C : Set E} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (f : C(C, C)) : ∃ x, f x = x := by
  let F : E → E := extend Subtype.val (fun x ↦ (f x : E)) id
  have hF (x : C) : F x = f x := Subtype.val_injective.extend_apply _ _ x
  obtain ⟨x, hx, h⟩ := exists_fixedPoint_of_continuousOn hC hconv hne (f := F)
    (continuousOn_iff_continuous_domRestrict.2 <| by
      rw [show C.domRestrict F = fun x ↦ (f x : E) from funext hF]
      fun_prop)
    fun x hx ↦ (hF ⟨x, hx⟩) ▸ (f ⟨x, hx⟩).2
  exact ⟨⟨x, hx⟩, Subtype.ext ((hF ⟨x, hx⟩).symm.trans h)⟩

/-- **Brouwer's fixed point theorem for the standard simplex.** Every continuous map from a standard
simplex with at least one vertex to itself has a fixed point. Here `StdSimplex ℝ ι` is Mathlib's
standard simplex with its standard topology. -/
theorem exists_fixedPoint_stdSimplex {ι : Type*} [Finite ι] [Nonempty ι]
    (f : C(StdSimplex ℝ ι, StdSimplex ℝ ι)) : ∃ x, f x = x := by
  classical
  have := Fintype.ofFinite ι
  let e := stdSimplexHomeomorph ι
  obtain ⟨x, hx⟩ := exists_fixedPoint_of_isCompact_convex (isCompact_standardSimplex ι)
    (convex_standardSimplex ι) ⟨_, single_mem_standardSimplex (Classical.arbitrary ι)⟩
    ⟨fun x ↦ e (f (e.symm x)), by fun_prop⟩
  exact ⟨e.symm x, e.eq_symm_apply.2 hx⟩

variable [FiniteDimensional ℝ E]

/-- **Brouwer's fixed point theorem for closed balls.** Every continuous map from a closed ball in a
finite-dimensional real normed space to itself has a fixed point. Radius `0` is allowed. -/
theorem exists_fixedPoint_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r)
    (f : C(closedBall c r, closedBall c r)) : ∃ x, f x = x := by
  have := FiniteDimensional.proper ℝ E
  exact exists_fixedPoint_of_isCompact_convex (isCompact_closedBall c r) (convex_closedBall c r)
    ⟨c, mem_closedBall_self hr⟩ f

/-! ### Retractions onto the boundary -/

/-- **There is no retraction of a closed ball onto its sphere**, in the form for maps which are
defined on the whole space: in a finite-dimensional real normed space, no map which is continuous on
a closed ball of positive radius sends the ball to its sphere and fixes the points of the sphere. -/
theorem not_exists_continuousOn_retraction_sphere (c : E) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ f : E → E, ContinuousOn f (closedBall c r) ∧ MapsTo f (closedBall c r) (sphere c r) ∧
      ∀ x ∈ sphere c r, f x = x := by
  rintro ⟨f, hf, hmaps, hfix⟩
  have := FiniteDimensional.proper ℝ E
  -- Compose the retraction with the reflection in the centre.
  have hmaps' : MapsTo (fun x ↦ c + (c - f x)) (closedBall c r) (sphere c r) := fun x hx ↦ by
    have h := hmaps hx
    rw [mem_sphere, dist_eq_norm] at h ⊢
    rwa [add_sub_cancel_left, norm_sub_rev]
  obtain ⟨x, hx, h⟩ := exists_fixedPoint_of_continuousOn (isCompact_closedBall c r)
    (convex_closedBall c r) ⟨c, mem_closedBall_self hr.le⟩ (f := fun x ↦ c + (c - f x))
    (by fun_prop) (hmaps'.mono_right sphere_subset_closedBall)
  have hx' : x ∈ sphere c r := h ▸ hmaps' hx
  -- A fixed point of the composition lies on the sphere and is equal to the centre.
  rw [hfix x hx'] at h
  have h2 : (2 : ℝ) • (x - c) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    abel
  rw [mem_sphere, dist_eq_norm, (smul_eq_zero.1 h2).resolve_left two_ne_zero, norm_zero] at hx'
  exact hr.ne hx'

/-- **There is no retraction of a closed ball onto its sphere.** In a finite-dimensional real normed
space, no continuous map from a closed ball of positive radius to its sphere fixes the points of the
sphere. In dimension `0` the sphere is empty and there is no map at all. -/
theorem not_exists_retraction_sphere (c : E) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ f : C(closedBall c r, sphere c r),
      ∀ x : sphere c r, f ⟨x, sphere_subset_closedBall x.2⟩ = x := by
  rintro ⟨f, hf⟩
  let F : E → E := extend Subtype.val (fun x ↦ (f x : E)) id
  have hF (x : closedBall c r) : F x = f x := Subtype.val_injective.extend_apply _ _ x
  refine not_exists_continuousOn_retraction_sphere c hr ⟨F, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show (closedBall c r).domRestrict F = fun x ↦ (f x : E) from funext hF]
    fun_prop
  · exact hF ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).2
  · rw [hF ⟨x, sphere_subset_closedBall hx⟩, hf ⟨x, hx⟩]

/-- A closed ball of radius `r` in a finite-dimensional real normed space has a retraction onto its
sphere if and only if `r ≤ 0`. For `r = 0` both sets are a point and for `r < 0` both are empty. -/
theorem exists_retraction_sphere_iff (c : E) (r : ℝ) :
    (∃ f : C(closedBall c r, sphere c r),
      ∀ x : sphere c r, f ⟨x, sphere_subset_closedBall x.2⟩ = x) ↔ r ≤ 0 := by
  refine ⟨fun h ↦ not_lt.1 fun hr ↦ not_exists_retraction_sphere c hr h, fun hr ↦ ?_⟩
  have h (x : closedBall c r) : (x : E) ∈ sphere c r := by
    have hx := mem_closedBall.1 x.2
    exact le_antisymm hx (hr.trans dist_nonneg)
  exact ⟨⟨fun x ↦ ⟨x, h x⟩, by fun_prop⟩, fun x ↦ rfl⟩

/-- **There is no retraction of a convex body onto its boundary.** Let `C` be a compact convex set
with nonempty interior in a finite-dimensional real normed space. No map which is continuous on `C`
sends `C` to its frontier and fixes the points of the frontier. -/
theorem not_exists_retraction_frontier {C : Set E} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) :
    ¬ ∃ f : E → E, ContinuousOn f C ∧ MapsTo f C (frontier C) ∧ ∀ x ∈ frontier C, f x = x := by
  rintro ⟨f, hf, hmaps, hfix⟩
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hconv hint hC.isBounded
  rw [hC.isClosed.closure_eq] at hcl
  -- Transport the retraction to the unit ball.
  have hmem (x) (hx : x ∈ closedBall (0 : E) 1) : h.symm x ∈ C := by
    rw [← hcl] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [h.symm_apply_apply]
  refine not_exists_continuousOn_retraction_sphere (0 : E) one_pos
    ⟨fun x ↦ h (f (h.symm x)), ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact h.continuous.comp_continuousOn (hf.comp h.symm.continuous.continuousOn hmem)
  · exact hfr ▸ Set.mem_image_of_mem h (hmaps (hmem x hx))
  · rw [← hfr] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [h.symm_apply_apply, hfix y hy]

/-! ### Nonnegative matrices -/

/-- **A matrix with nonnegative entries has a nonnegative eigenvector.** Let `A` be a nonempty real
square matrix with nonnegative entries. There is a vector `x` with nonnegative coordinates and
coordinate sum `1` such that `A x = μ x` for some `μ ≥ 0`. This is the existence part of the theorem
of Perron and Frobenius. -/
theorem exists_nonneg_eigenvector {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ (x : ι → ℝ) (μ : ℝ), (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ 0 ≤ μ ∧ A *ᵥ x = μ • x := by
  classical
  have hnonneg (x) (hx : x ∈ standardSimplex ι) (i : ι) : 0 ≤ (A *ᵥ x) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx.1 j)
  by_cases h : ∃ x ∈ standardSimplex ι, A *ᵥ x = 0
  · obtain ⟨x, hx, h⟩ := h
    exact ⟨x, 0, hx.1, hx.2, le_rfl, by rw [h, zero_smul]⟩
  push Not at h
  -- Otherwise normalize `A x` to coordinate sum `1` and apply Brouwer's theorem.
  let s : (ι → ℝ) → ℝ := fun x ↦ ∑ i, (A *ᵥ x) i
  have hs (x) (hx : x ∈ standardSimplex ι) : 0 < s x :=
    (Finset.sum_nonneg fun i _ ↦ hnonneg x hx i).lt_of_ne' fun h0 ↦ h x hx <| funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg x hx i).1 h0 i (Finset.mem_univ i)
  have hmul : Continuous fun x : ι → ℝ ↦ A *ᵥ x := by fun_prop
  have hcont : Continuous s := by fun_prop
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_of_continuousOn (isCompact_standardSimplex ι)
    (convex_standardSimplex ι) ⟨_, single_mem_standardSimplex (Classical.arbitrary ι)⟩
    (f := fun x ↦ (s x)⁻¹ • A *ᵥ x)
    ((hcont.continuousOn.inv₀ fun x hx ↦ (hs x hx).ne').smul hmul.continuousOn)
    fun x hx ↦ ⟨fun i ↦ mul_nonneg (inv_nonneg.2 (hs x hx).le) (hnonneg x hx i), by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (hs x hx).ne'⟩
  refine ⟨x, s x, hx.1, hx.2, (hs x hx).le, ?_⟩
  nth_rewrite 3 [← hfix]
  rw [smul_inv_smul₀ (hs x hx).ne']

/-- **A matrix with positive entries has a positive eigenvector.** If all entries of the nonempty
real square matrix `A` are positive, then there is a vector `x` with positive coordinates and
coordinate sum `1` such that `A x = μ x` for some `μ > 0`. -/
theorem exists_pos_eigenvector {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ (x : ι → ℝ) (μ : ℝ), (∀ i, 0 < x i) ∧ ∑ i, x i = 1 ∧ 0 < μ ∧ A *ᵥ x = μ • x := by
  obtain ⟨x, μ, hx, hsum, hμ, h⟩ := exists_nonneg_eigenvector A fun i j ↦ (hA i j).le
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hpos (i) : 0 < μ * x i := by
    have hi : 0 < (A *ᵥ x) i := Finset.sum_pos' (fun l _ ↦ mul_nonneg (hA i l).le (hx l))
      ⟨j, Finset.mem_univ j, mul_pos (hA i j) ((hx j).lt_of_ne' hj)⟩
    rwa [h] at hi
  have hμ' : 0 < μ := pos_of_mul_pos_left (hpos j) (hx j)
  exact ⟨x, μ, fun i ↦ pos_of_mul_pos_right (hpos i) hμ, hsum, hμ', h⟩

end SpernerBrouwer
