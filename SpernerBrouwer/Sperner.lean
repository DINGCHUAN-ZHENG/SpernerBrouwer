/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import SpernerBrouwer.Cells
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Sperner's lemma for iterated barycentric subdivisions

Let `v` be a simplex with `n` vertices, and let `lam` be a labelling of points with labels in
`Fin n`. The labelling is a *Sperner labelling* if no point of the facet opposite to the vertex
`v i` has the label `i`. This condition forces affine independence of the vertices
(`affineIndependent_of_sperner`). The number of cells of the `k`-fold barycentric subdivision
whose vertices carry all `n` labels is odd (`odd_card_fullyLabelled`). Counting these cells with the
sign of the cell times the sign of the labelling gives a total of `1`
(`sum_cellSign_mul_labelSign`).

The proof is an induction on the number of vertices. For a Sperner labelling, the signed count of
the fully labelled cells of a chain is a count on its boundary: this is the Laplace expansion of a
determinant along a row of ones. Subdivision commutes with the boundary, and all facets except one
contribute nothing.
-/

@[expose] public section
noncomputable section
namespace SpernerBrouwer

open Equiv Finset Finsupp Function Matrix Set

/-- The sign of a labelling `c` of the `n` vertices of an ordered cell by `n` labels. It is the sign
of the permutation `c` if every label occurs, and `0` otherwise. -/
def labelSign {n : ℕ} (c : Fin n → Fin n) : ℤ :=
  if h : Bijective c then (Perm.sign (Equiv.ofBijective c h) : ℤ) else 0

/-- If a label is missing, then the sign of the labelling is `0`. -/
theorem labelSign_of_not_bijective {n : ℕ} {c : Fin n → Fin n} (h : ¬ Bijective c) :
    labelSign c = 0 := dite_eq_right h

/-- If each label occurs, then the sign of the labelling is the sign of the permutation. -/
@[simp]
theorem labelSign_perm {n : ℕ} (σ : Perm (Fin n)) : labelSign σ = Perm.sign σ := by
  rw [labelSign, dite_eq_left σ.bijective]
  congr 2
  ext
  rfl

/-- The sign of a labelling is nonzero if and only if each label occurs. -/
theorem labelSign_ne_zero_iff {n : ℕ} {c : Fin n → Fin n} : labelSign c ≠ 0 ↔ Bijective c := by
  refine ⟨fun h ↦ by_contra fun hc ↦ h (labelSign_of_not_bijective hc), fun h ↦ ?_⟩
  rw [labelSign, dite_eq_left h]
  exact Units.ne_zero _

/-! ### The count as a determinant -/

variable {E L : Type*}

/-- The matrix which compares the labels of the entries of the tuple `u` with the labels `t`. -/
private def labelMatrix [DecidableEq L] (lam : E → L) {m n : ℕ} (t : Fin m → L) (u : Fin n → E) :
    Matrix (Fin m) (Fin n) ℤ :=
  .of fun i j ↦ if lam (u j) = t i then 1 else 0

private theorem det_labelMatrix {n : ℕ} (lam : E → Fin n) (u : Fin n → E) :
    (labelMatrix lam id u).det = labelSign (lam ∘ u) := by
  by_cases h : Bijective (lam ∘ u)
  · have e : labelMatrix lam id u = Perm.permMatrix ℤ (Equiv.ofBijective (lam ∘ u) h)⁻¹ := by
      ext i j
      simp [labelMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq, @eq_comm _ i]
    rw [e, det_permutation, Perm.sign_inv, labelSign, dite_eq_left h, Int.cast_id]
  · rw [labelSign_of_not_bijective h]
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, lam (u j) ≠ i := by
      by_contra! H
      exact h (Finite.surjective_iff_bijective.1 H)
    exact det_eq_zero_of_row_eq_zero i fun j ↦ ite_eq_right (hi j)

/-- The signed count of the tuples of a chain whose entries have the labels `t`. -/
private def count [DecidableEq L] (lam : E → L) {n : ℕ} (t : Fin n → L) : Chain E n →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun u ↦ (labelMatrix lam t u).det

private theorem count_single [DecidableEq L] (lam : E → L) {n : ℕ} (t : Fin n → L)
    (u : Fin n → E) : count lam t (single u 1) = (labelMatrix lam t u).det := by
  simp [count]

/-- Counting on the boundary: if all labels of `u` occur in `t`, then the count of `u` with respect
to `t` is the count of its boundary with respect to the labels `t 1, …, t n`. -/
private theorem count_boundary_single [DecidableEq L] (lam : E → L) {n : ℕ} {t : Fin (n + 1) → L}
    (ht : Injective t) {u : Fin (n + 1) → E} (hu : ∀ j, lam (u j) ∈ Set.range t) :
    count lam (t ∘ Fin.succ) (boundary n (single u 1)) = count lam t (single u 1) := by
  -- Adding the other rows to the first row of the label matrix gives a row of ones.
  let M := labelMatrix lam t u
  have row : ∑ i, (1 : ℤ) • M i = 1 := by
    funext j
    obtain ⟨i, hi⟩ := hu j
    rw [Finset.sum_apply]
    simp [M, labelMatrix, ← hi, ht.eq_iff]
  have h : (M.updateRow 0 1).det = M.det := by
    rw [← row, det_updateRow_sum M 0 fun _ ↦ 1, one_smul]
  rw [count_single, ← h, det_succ_row_zero, boundary_single, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, count_single, smul_eq_mul, updateRow_self, Pi.one_apply, mul_one]
  congr 2

variable [AddCommGroup E] [Module ℝ E]

/-- The inductive form of the signed Sperner lemma, for an arbitrary set of labels. -/
private theorem count_iterate_subdivide [DecidableEq L] (lam : E → L) (k : ℕ) {n : ℕ}
    (v : Fin n → E) {t : Fin n → L} (ht : Injective t)
    (hmem : ∀ x ∈ convexHull ℝ (Set.range v), lam x ∈ Set.range t)
    (hne : ∀ i, ∀ x ∈ convexHull ℝ (v '' {i}ᶜ), lam x ≠ t i) :
    count lam t ((subdivide barycenter n)^[k] (single v 1)) = 1 := by
  induction n with
  | zero =>
    have : (subdivide (X := E) barycenter 0)^[k] = id := iterate_id k
    rw [this, id, count_single, det_isEmpty]
  | succ n ih =>
    have facet (j : Fin (n + 1)) : Set.range (v ∘ j.succAbove) = v '' {j}ᶜ := by
      rw [Set.range_comp, Fin.range_succAbove]
    -- Pass to the boundary.
    have h1 : count lam t ((subdivide barycenter (n + 1))^[k] (single v 1)) =
        count lam (t ∘ Fin.succ)
          (boundary n ((subdivide barycenter (n + 1))^[k] (single v 1))) := by
      simp only [iterate_subdivide_single, map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [count_boundary_single lam ht fun j ↦ hmem _ (iterCell_mem_convexHull v k w j)]
    rw [h1, boundary_iterate_subdivide, boundary_single, ← pow_apply_eq_iterate, map_sum, map_sum,
      Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · -- The facet opposite to the first vertex contributes `1` by induction.
      rw [Fin.val_zero, pow_zero, one_smul, pow_apply_eq_iterate]
      refine ih _ (ht.comp (Fin.succ_injective n)) (fun x hx ↦ ?_) fun i x hx ↦ ?_
      · rw [facet] at hx
        obtain ⟨i, hi⟩ := hmem x (convexHull_mono (Set.image_subset_range _ _) hx)
        have h0 : i ≠ 0 := by
          rintro rfl
          exact hne 0 x hx hi.symm
        exact ⟨i.pred h0, by simp [hi]⟩
      · refine hne i.succ x (convexHull_mono ?_ hx)
        rw [Set.image_comp]
        refine Set.image_mono ?_
        rintro _ ⟨j, hj, rfl⟩
        simpa using hj
    · -- On any other facet a label is missing.
      intro j _
      rw [map_zsmul, map_zsmul, pow_apply_eq_iterate, iterate_subdivide_single, map_sum,
        Finset.sum_eq_zero, smul_zero]
      intro w _
      rw [map_zsmul, count_single, det_eq_zero_of_row_eq_zero j, smul_zero]
      refine fun i ↦ ite_eq_right (hne j.succ _ ?_)
      rw [← facet]
      exact iterCell_mem_convexHull _ k w i

/-! ### Sperner's lemma -/

/-- A Sperner labelling defined at every point forces the vertices to be affinely independent.
Otherwise Radon's theorem gives a point in the convex hulls of two disjoint sets of vertices.
The label of that point would have to belong to both index sets. -/
theorem affineIndependent_of_sperner {ι : Type*} {v : ι → E} {lam : E → ι}
    (h : ∀ i, ∀ x ∈ convexHull ℝ (v '' {i}ᶜ), lam x ≠ i) : AffineIndependent ℝ v := by
  by_contra hdep
  obtain ⟨s, x, hx, hx'⟩ := Convex.radon_partition hdep
  have mem (t : Set ι) (ht : x ∈ convexHull ℝ (v '' t)) : lam x ∈ t := by
    by_contra hnot
    refine h (lam x) x (convexHull_mono (Set.image_mono ?_) ht) rfl
    rintro i hi (rfl : i = lam x)
    exact hnot hi
  exact mem sᶜ hx' (mem s hx)

/-- **Sperner's lemma with signs.** Let `v` be a tuple of `n` vertices in a real vector space.
Let `lam` assign to each point one of `n` labels such that no point of the facet opposite to `v i`
has the label `i`. In the `k`-fold barycentric subdivision of `v`, count each cell whose vertices
carry all labels with the sign of the cell times the sign of the permutation of the labels.
The total is `1`. -/
theorem sum_cellSign_mul_labelSign {n : ℕ} (v : Fin n → E) (lam : E → Fin n)
    (h : ∀ i, ∀ x ∈ convexHull ℝ (v '' {i}ᶜ), lam x ≠ i) (k : ℕ) :
    ∑ w : Fin k → Perm (Fin n), cellSign w * labelSign (lam ∘ iterCell v k w) = 1 := by
  have key := count_iterate_subdivide lam k v injective_id (by simp) h
  rw [iterate_subdivide_single, map_sum] at key
  simpa only [map_zsmul, count_single, det_labelMatrix, smul_eq_mul] using key

/-- **Sperner's lemma.** Let `v` be a tuple of `n` vertices in a real vector space. Let `lam`
assign to each point one of `n` labels such that no point of the facet
opposite to `v i` has the label `i`. This condition forces affine independence of the vertices
(`affineIndependent_of_sperner`). Then the number of cells of the `k`-fold barycentric
subdivision of `v` whose vertices carry all labels is odd. -/
theorem odd_card_fullyLabelled {n : ℕ} (v : Fin n → E) (lam : E → Fin n)
    (h : ∀ i, ∀ x ∈ convexHull ℝ (v '' {i}ᶜ), lam x ≠ i) (k : ℕ) :
    Odd #{w : Fin k → Perm (Fin n) | Bijective (lam ∘ iterCell v k w)} := by
  have unit (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
    obtain rfl | rfl := Int.units_eq_one_or u <;> decide
  have sign (w : Fin k → Perm (Fin n)) :
      ((cellSign w * labelSign (lam ∘ iterCell v k w) : ℤ) : ZMod 2) =
        if Bijective (lam ∘ iterCell v k w) then 1 else 0 := by
    split_ifs with hw
    · rw [labelSign, dite_eq_left hw, cellSign]
      simp [unit]
    · simp [labelSign_of_not_bijective hw]
  have key := congrArg (Int.cast : ℤ → ZMod 2) (sum_cellSign_mul_labelSign v lam h k)
  rw [Int.cast_sum, Finset.sum_congr rfl fun w _ ↦ sign w, Finset.sum_boole, Int.cast_one] at key
  exact ZMod.natCast_eq_one_iff_odd.1 key

/-- Each iterated barycentric subdivision of a simplex with a Sperner labelling has a cell whose
vertices carry all labels. -/
theorem exists_fullyLabelled {n : ℕ} (v : Fin n → E) (lam : E → Fin n)
    (h : ∀ i, ∀ x ∈ convexHull ℝ (v '' {i}ᶜ), lam x ≠ i) (k : ℕ) :
    ∃ w : Fin k → Perm (Fin n), Bijective (lam ∘ iterCell v k w) := by
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (odd_card_fullyLabelled v lam h k).pos
  exact ⟨w, (Finset.mem_filter.1 hw).2⟩

end SpernerBrouwer
