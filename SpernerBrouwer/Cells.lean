/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import SpernerBrouwer.Chains
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The cells of iterated barycentric subdivisions

A simplex with ordered vertices is written as a tuple `v : Fin n → E`. Its barycentric subdivision
has one cell for each permutation `σ` of the vertices. The vertices of this cell are the barycentres
of the faces spanned by `v (σ j), …, v (σ (n - 1))`, for `j = 0, …, n - 1`. This is `baryCell v σ`.
Cells of the `k`-fold subdivision are indexed by sequences of `k` permutations (`iterCell`).

The main results are:

* `iterate_subdivide_single`: the `k`-fold subdivision of `v` as a chain is the signed sum of the
  cells `iterCell v k w`, where the sign is the product of the signs of the permutations;
* `iterCell_mem_convexHull`: all vertices of the cells lie in the convex hull of `v`;
* `dist_iterCell_le`: two vertices of a cell of the `k`-fold subdivision of an `n`-dimensional
  simplex have distance at most `(n / (n + 1)) ^ k * D` if the vertices of `v` have distance at most
  `D`.
-/

@[expose] public section
noncomputable section
namespace SpernerBrouwer

open Equiv Finset Finsupp Set

variable {E : Type*}

section Module

variable [AddCommGroup E] [Module ℝ E]

/-- The barycentre of a nonempty tuple of points. -/
def barycenter (n : ℕ) (v : Fin (n + 1) → E) : E := ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, v i

/-- The cell of the barycentric subdivision of the simplex `v` which belongs to the permutation `σ`.
Its `j`-th vertex is the average of the points `v (σ i)` with `i ≥ j`. So vertex `0` is the
barycentre of the whole simplex, and the last vertex is a vertex of `v`. -/
def baryCell {n : ℕ} (v : Fin n → E) (σ : Perm (Fin n)) (j : Fin n) : E :=
  (#(Finset.Ici j) : ℝ)⁻¹ • ∑ i ∈ Finset.Ici j, v (σ i)

/-- The cells of the `k`-fold barycentric subdivision of the simplex `v`, indexed by sequences of
`k` permutations. The first permutation selects a cell of the barycentric subdivision of `v`, the
second one selects a cell of the barycentric subdivision of that cell, and so on. -/
noncomputable def iterCell {n : ℕ} (v : Fin n → E) : (k : ℕ) → (Fin k → Perm (Fin n)) → Fin n → E
  | 0, _ => v
  | k + 1, w => iterCell (baryCell v (w 0)) k (Fin.tail w)

/-- The only cell of the `0`-fold subdivision is the simplex itself. -/
@[simp]
theorem iterCell_zero {n : ℕ} (v : Fin n → E) (w : Fin 0 → Perm (Fin n)) : iterCell v 0 w = v := rfl

/-- The recursive description of the cells of an iterated subdivision. -/
theorem iterCell_succ {n : ℕ} (v : Fin n → E) (k : ℕ) (w : Fin (k + 1) → Perm (Fin n)) :
    iterCell v (k + 1) w = iterCell (baryCell v (w 0)) k (Fin.tail w) := rfl

/-! ### Comparison with the subdivision of chains -/

/-- The permutation of `Fin (n + 1)` which sends `0` to `j` and which is given on the other entries
by the permutation `τ` of `Fin n` and the increasing enumeration `j.succAbove` of `{j}ᶜ`. -/
def consPerm {n : ℕ} (j : Fin (n + 1)) (τ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  j.cycleRange.symm * Perm.decomposeFin.symm (0, τ)

@[simp]
private theorem consPerm_zero {n : ℕ} (j : Fin (n + 1)) (τ : Perm (Fin n)) :
    consPerm j τ 0 = j := by
  simp [consPerm]

@[simp]
private theorem consPerm_succ {n : ℕ} (j : Fin (n + 1)) (τ : Perm (Fin n)) (i : Fin n) :
    consPerm j τ i.succ = j.succAbove (τ i) := by
  simp [consPerm]

private theorem sign_consPerm {n : ℕ} (j : Fin (n + 1)) (τ : Perm (Fin n)) :
    (Perm.sign (consPerm j τ) : ℤ) = (-1) ^ (j : ℕ) * Perm.sign τ := by
  simp [consPerm, Fin.sign_cycleRange]

private theorem bijective_consPerm (n : ℕ) :
    Function.Bijective fun p : Fin (n + 1) × Perm (Fin n) ↦ consPerm p.1 p.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨j, τ⟩ ⟨j', τ'⟩ h
    obtain rfl : j = j' := by simpa using congrArg (fun σ ↦ σ 0) h
    refine Prod.ext rfl (Equiv.ext fun i ↦ ?_)
    simpa using congrArg (fun σ ↦ σ i.succ) h
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- The cells of the subdivision of `v` are the cones from the barycentre of `v` over the cells of
the subdivisions of the facets of `v`. -/
theorem baryCell_consPerm {n : ℕ} (v : Fin (n + 1) → E) (j : Fin (n + 1)) (τ : Perm (Fin n)) :
    baryCell v (consPerm j τ) = Fin.cons (barycenter n v) (baryCell (v ∘ j.succAbove) τ) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · have h : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := Finset.Ici_bot
    rw [Fin.cons_zero, baryCell, h, Equiv.sum_comp (consPerm j τ) v, Finset.card_univ,
      Fintype.card_fin, barycenter]
  · simp [baryCell, ← Fin.map_succEmb_Ici]

/-- The barycentric subdivision of a simplex, as a chain, is the signed sum of its cells. -/
theorem subdivide_barycenter_single {n : ℕ} (v : Fin n → E) :
    subdivide barycenter n (single v 1) =
      ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • single (baryCell v σ) 1 := by
  induction n with
  | zero => simp [subdivide, Subsingleton.elim _ v]
  | succ n ih =>
    rw [subdivide_single, boundary_single, map_sum, map_sum,
      ← (Equiv.ofBijective _ (bijective_consPerm n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, map_zsmul, ih, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_zsmul, cone_single, smul_smul, Equiv.ofBijective_apply, sign_consPerm,
      baryCell_consPerm]

/-- The sign with which a cell occurs in an iterated subdivision: the product of the signs of the
permutations which describe it. -/
def cellSign {n k : ℕ} (w : Fin k → Perm (Fin n)) : ℤ := ∏ i, (Perm.sign (w i) : ℤ)

/-- **The cells of the iterated barycentric subdivision.** As a chain, the `k`-fold barycentric
subdivision of the simplex `v` is the signed sum of the cells `iterCell v k w`. -/
theorem iterate_subdivide_single {n : ℕ} (v : Fin n → E) (k : ℕ) :
    (subdivide barycenter n)^[k] (single v 1) =
      ∑ w : Fin k → Perm (Fin n), cellSign w • single (iterCell v k w) 1 := by
  induction k generalizing v with
  | zero => simp [cellSign]
  | succ k ih =>
    rw [Function.iterate_succ_apply, subdivide_barycenter_single, ← pow_apply_eq_iterate, map_sum,
      ← (Fin.consEquiv fun _ ↦ Perm (Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_zsmul, pow_apply_eq_iterate, ih, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [iterCell_succ, cellSign, Fin.prod_univ_succ, Fin.consEquiv]

/-! ### Location and size of the cells -/

/-- The vertices of a cell are averages of the vertices with larger or equal index. -/
private theorem baryCell_mem {n : ℕ} {v : Fin n → E} {σ : Perm (Fin n)} {C : Set E}
    (hC : Convex ℝ C) {j : Fin n} (h : ∀ i, j ≤ i → v (σ i) ∈ C) : baryCell v σ j ∈ C := by
  have hj : (#(Finset.Ici j) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 Finset.nonempty_Ici).ne'
  have h1 := hC.sum_mem (t := Finset.Ici j) (w := fun _ ↦ (#(Finset.Ici j) : ℝ)⁻¹)
    (z := fun i ↦ v (σ i)) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hj])
    fun i hi ↦ h i (by simpa using hi)
  rwa [← Finset.smul_sum] at h1

/-- A convex set which contains the vertices of `v` contains the vertices of every cell of every
iterated barycentric subdivision of `v`. -/
theorem iterCell_mem {n : ℕ} {v : Fin n → E} {C : Set E} (hC : Convex ℝ C) (h : ∀ i, v i ∈ C)
    (k : ℕ) (w : Fin k → Perm (Fin n)) (j : Fin n) : iterCell v k w j ∈ C := by
  induction k generalizing v with
  | zero => exact h j
  | succ k ih => exact ih (fun i ↦ baryCell_mem hC fun _ _ ↦ h _) _

/-- The vertices of the cells of an iterated barycentric subdivision of `v` lie in the convex hull
of the vertices of `v`. -/
theorem iterCell_mem_convexHull {n : ℕ} (v : Fin n → E) (k : ℕ) (w : Fin k → Perm (Fin n))
    (j : Fin n) : iterCell v k w j ∈ convexHull ℝ (Set.range v) :=
  iterCell_mem (convex_convexHull ℝ _) (fun i ↦ subset_convexHull ℝ _ (Set.mem_range_self i)) k w j

end Module

section Normed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the vertices of an `n`-dimensional simplex have distance at most `D` from each other, then
the vertices of a cell of its barycentric subdivision have distance at most `n / (n + 1) * D`. -/
theorem dist_baryCell_le {n : ℕ} {v : Fin (n + 1) → E} {D : ℝ} (h : ∀ i j, dist (v i) (v j) ≤ D)
    (σ : Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    dist (baryCell v σ i) (baryCell v σ j) ≤ n / (n + 1) * D := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm]
    exact this j i (le_of_not_ge hij)
  have hD : 0 ≤ D := dist_nonneg.trans (h 0 0)
  rw [dist_comm]
  -- It suffices that the points `v (σ l)` with `i ≤ l` lie in a ball around vertex `i`.
  refine baryCell_mem (convex_closedBall (baryCell v σ i) _) (j := j) fun l hl ↦ ?_
  have hl' : l ∈ Finset.Ici i := by simpa using hij.trans hl
  set s := Finset.Ici i
  have hs : 0 < (#s : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨l, hl'⟩
  have hcard : (#s : ℝ) ≤ n + 1 := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  have key : v (σ l) - baryCell v σ i = (#s : ℝ)⁻¹ • ∑ m ∈ s.erase l, (v (σ l) - v (σ m)) := by
    rw [Finset.sum_erase _ (sub_self _), Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, baryCell]
  have hsum : ‖∑ m ∈ s.erase l, (v (σ l) - v (σ m))‖ ≤ (#s - 1) * D := by
    refine (norm_sum_le_of_le _ fun m _ ↦ (dist_eq_norm _ _).symm.trans_le (h _ (σ m))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hl', nsmul_eq_mul,
      Nat.cast_pred (Finset.card_pos.2 ⟨l, hl'⟩)]
  rw [Metric.mem_closedBall, dist_eq_norm, key, norm_smul, norm_inv, Real.norm_natCast,
    inv_mul_le_iff₀ hs]
  refine hsum.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hD
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith

/-- **The mesh of iterated barycentric subdivisions.** If the vertices of an `n`-dimensional simplex
have distance at most `D` from each other, then the vertices of a cell of its `k`-fold barycentric
subdivision have distance at most `(n / (n + 1)) ^ k * D`. -/
theorem dist_iterCell_le {n : ℕ} {v : Fin (n + 1) → E} {D : ℝ} (h : ∀ i j, dist (v i) (v j) ≤ D)
    (k : ℕ) (w : Fin k → Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    dist (iterCell v k w i) (iterCell v k w j) ≤ (n / (n + 1)) ^ k * D := by
  induction k generalizing v D with
  | zero => simpa using h i j
  | succ k ih =>
    rw [iterCell_succ, pow_succ, mul_assoc]
    exact ih (dist_baryCell_le h _) _

end Normed

end SpernerBrouwer
