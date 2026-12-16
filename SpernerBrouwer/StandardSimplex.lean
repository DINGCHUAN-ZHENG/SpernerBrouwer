/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# The standard simplex in coordinates

The proofs in this library take place in the space `ι → ℝ`, in the set `standardSimplex ι` of all
vectors with nonnegative coordinates and coordinate sum `1`. Mathlib describes the same object by
the type `Convexity.StdSimplex ℝ ι`. The homeomorphism `stdSimplexHomeomorph` compares the two.
-/

@[expose] public section
noncomputable section
namespace SpernerBrouwer

open Convexity Set

variable (ι : Type*) [Fintype ι]

/-- The standard simplex in `ι → ℝ`: the vectors with nonnegative coordinates and coordinate sum
`1`. -/
def standardSimplex : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The standard simplex is convex. -/
theorem convex_standardSimplex : Convex ℝ (standardSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hab]

/-- The standard simplex consists of the weight functions of the elements of Mathlib's type
`Convexity.StdSimplex ℝ ι`. -/
theorem range_weights : Set.range (fun t : StdSimplex ℝ ι ↦ ⇑t.weights) = standardSimplex ι := by
  ext x
  rw [StdSimplex.range_toFun_comp_weights]
  simp [standardSimplex]

/-- Mathlib's type `Convexity.StdSimplex ℝ ι` is homeomorphic to the standard simplex in `ι → ℝ`.
The homeomorphism sends an element to its coordinates. -/
def stdSimplexHomeomorph : StdSimplex ℝ ι ≃ₜ standardSimplex ι :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph.trans
    (Homeomorph.setCongr (range_weights ι))

/-- The coordinates of the image under `stdSimplexHomeomorph`. -/
@[simp]
theorem stdSimplexHomeomorph_apply (t : StdSimplex ℝ ι) (i : ι) :
    (stdSimplexHomeomorph ι t : ι → ℝ) i = t.weights i := rfl

/-- The standard simplex is compact. -/
theorem isCompact_standardSimplex : IsCompact (standardSimplex ι) :=
  isCompact_iff_compactSpace.2 (stdSimplexHomeomorph ι).compactSpace

variable {ι}

/-- The unit vectors belong to the standard simplex. They are its vertices. -/
theorem single_mem_standardSimplex [DecidableEq ι] (i : ι) : Pi.single i 1 ∈ standardSimplex ι := by
  refine ⟨fun j ↦ ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> simp

/-- Two points of the standard simplex have distance at most `1` in the maximum norm. -/
theorem dist_le_one_of_mem_standardSimplex {x y : ι → ℝ} (hx : x ∈ standardSimplex ι)
    (hy : y ∈ standardSimplex ι) : dist x y ≤ 1 := by
  have h {z : ι → ℝ} (hz : z ∈ standardSimplex ι) (i : ι) : z i ≤ 1 :=
    hz.2 ▸ Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)
  refine (dist_pi_le_iff zero_le_one).2 fun i ↦ ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1 i, hy.1 i, h hx i, h hy i]

/-- A point of the facet of the standard simplex opposite to the `i`-th vertex has `i`-th coordinate
`0`. -/
theorem mem_standardSimplex_of_mem_facet [DecidableEq ι] {i : ι} {x : ι → ℝ}
    (hx : x ∈ convexHull ℝ ((fun j ↦ Pi.single j (1 : ℝ)) '' {i}ᶜ)) :
    x ∈ standardSimplex ι ∧ x i = 0 := by
  refine convexHull_min (s := (fun j ↦ Pi.single j (1 : ℝ)) '' {i}ᶜ)
    (t := {x | x ∈ standardSimplex ι ∧ x i = 0}) ?_ ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨single_mem_standardSimplex j, Pi.single_eq_of_ne (Ne.symm hj) _⟩
  · exact (convex_standardSimplex ι).inter
      (convex_hyperplane (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).isLinear 0)

end SpernerBrouwer
