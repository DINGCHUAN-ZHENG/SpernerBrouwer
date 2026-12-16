/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import SpernerBrouwer.Sperner
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# The cells form a subdivision

The cells of iterated barycentric subdivisions were introduced in `SpernerBrouwer.Cells` by an
explicit formula. This file checks that they have the geometric properties which the name suggests:

* the cells cover the simplex (`iUnion_convexHull_iterCell`);
* if the simplex is nondegenerate, then the open cells are pairwise disjoint
  (`eq_of_sum_smul_iterCell_eq`), and different sequences of permutations give cells with different
  sets of vertices (`injective_range_iterCell`).

Therefore the number of sequences of permutations in Sperner's lemma is a number of cells. This is
made explicit in `odd_ncard_fullyLabelled`.
-/

@[expose] public section
noncomputable section
namespace SpernerBrouwer

open Equiv Finset Function Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-! ### Change of coordinates -/

/-- If `a` are coefficients with respect to the vertices of the cell `baryCell v σ`, then the
coefficient with respect to `v (σ i)` is `∑ j ≤ i, a j / (n - j)`. -/
private def coeff (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic i, a j * (#(Finset.Ici j) : ℝ)⁻¹

private theorem sum_smul_baryCell (v : Fin n → E) (σ : Perm (Fin n)) (a : Fin n → ℝ) :
    ∑ j, a j • baryCell v σ j = ∑ i, coeff a i • v (σ i) := by
  simp only [baryCell, coeff, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm' (by simp)

private theorem sum_coeff (a : Fin n → ℝ) : ∑ i, coeff a i = ∑ j, a j := by
  have h := sum_smul_baryCell (fun _ ↦ (1 : ℝ)) 1 a
  have one (j : Fin n) : baryCell (fun _ ↦ (1 : ℝ)) 1 j = 1 := by
    have hj : (#(Finset.Ici j) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 Finset.nonempty_Ici).ne'
    rw [baryCell, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ hj]
  simpa [one] using h.symm

/-- The same point in the coordinates given by `v`. -/
private theorem sum_smul_baryCell' (v : Fin n → E) (σ : Perm (Fin n)) (a : Fin n → ℝ) :
    ∑ j, a j • baryCell v σ j = ∑ l, coeff a (σ.symm l) • v l := by
  rw [sum_smul_baryCell, ← Equiv.sum_comp σ fun l ↦ coeff a (σ.symm l) • v l]
  simp

private theorem inv_card_Ici_pos (j : Fin n) : 0 < (#(Finset.Ici j) : ℝ)⁻¹ :=
  inv_pos.2 (by exact_mod_cast Finset.card_pos.2 Finset.nonempty_Ici)

private theorem coeff_pos {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) (i : Fin n) : 0 < coeff a i :=
  Finset.sum_pos (fun j _ ↦ mul_pos (ha j) (inv_card_Ici_pos j)) Finset.nonempty_Iic

private theorem strictMono_coeff {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) : StrictMono (coeff a) :=
  fun i i' h ↦ Finset.sum_lt_sum_of_subset (Finset.Iic_subset_Iic.2 h.le) (Finset.mem_Iic.2 le_rfl)
    (by simpa using h) (mul_pos (ha i') (inv_card_Ici_pos i'))
    fun j _ _ ↦ (mul_pos (ha j) (inv_card_Ici_pos j)).le

private theorem eq_zero_of_coeff_eq_zero {a : Fin n → ℝ} (h : coeff a = 0) : a = 0 := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hi : coeff a i = a i * (#(Finset.Ici i) : ℝ)⁻¹ :=
      Finset.sum_eq_single i
        (fun j hj hne ↦ by rw [ih j ((Finset.mem_Iic.1 hj).lt_of_ne hne), Pi.zero_apply, zero_mul])
        fun hi ↦ absurd (Finset.mem_Iic.2 le_rfl) hi
    rw [h, Pi.zero_apply] at hi
    exact (mul_eq_zero.1 hi.symm).resolve_right (inv_card_Ici_pos i).ne'

/-- Coefficients with respect to affinely independent points are determined by their sum and the
linear combination. -/
private theorem coeff_unique {v : Fin n → E} (hv : AffineIndependent ℝ v) {a a' : Fin n → ℝ}
    (hsum : ∑ i, a i = ∑ i, a' i) (h : ∑ i, a i • v i = ∑ i, a' i • v i) : a = a' := by
  funext i
  have := (affineIndependent_iff.1 hv) Finset.univ (a - a')
    (by simp [Finset.sum_sub_distrib, hsum]) (by simp [sub_smul, Finset.sum_sub_distrib, h]) i
    (Finset.mem_univ i)
  exact sub_eq_zero.1 this

/-- The cells of the barycentric subdivision of a nondegenerate simplex are nondegenerate. -/
theorem affineIndependent_baryCell {v : Fin n → E} (hv : AffineIndependent ℝ v)
    (σ : Perm (Fin n)) : AffineIndependent ℝ (baryCell v σ) := by
  refine (affineIndependent_iff_of_fintype ℝ _).2 fun a hsum h ↦ congrFun ?_
  rw [Finset.weightedVSub_eq_linear_combination _ hsum, sum_smul_baryCell'] at h
  have key := coeff_unique hv (a := fun l ↦ coeff a (σ.symm l)) (a' := 0)
    (by rw [Equiv.sum_comp σ.symm (coeff a), sum_coeff, hsum]; simp) (by rw [h]; simp)
  refine eq_zero_of_coeff_eq_zero (funext fun i ↦ ?_)
  simpa using congrFun key (σ i)

/-- The cells of the iterated barycentric subdivisions of a nondegenerate simplex are
nondegenerate. -/
theorem affineIndependent_iterCell {v : Fin n → E} (hv : AffineIndependent ℝ v) (k : ℕ)
    (w : Fin k → Perm (Fin n)) : AffineIndependent ℝ (iterCell v k w) := by
  induction k generalizing v with
  | zero => exact hv
  | succ k ih => exact ih (affineIndependent_baryCell hv _) _

/-! ### The open cells are disjoint -/

/-- A combination of the vertices of a cell with positive coefficients is a combination of the
vertices of the original simplex with positive coefficients and the same sum. -/
private theorem exists_pos_coeff (v : Fin n → E) (k : ℕ) (w : Fin k → Perm (Fin n)) {a : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) : ∃ b : Fin n → ℝ, (∀ i, 0 < b i) ∧ ∑ i, b i = ∑ j, a j ∧
      ∑ i, b i • v i = ∑ j, a j • iterCell v k w j := by
  induction k generalizing v with
  | zero => exact ⟨a, ha, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨b, hb, hsum, h⟩ := ih (baryCell v (w 0)) (Fin.tail w)
    refine ⟨fun l ↦ coeff b ((w 0).symm l), fun l ↦ coeff_pos hb _, ?_, ?_⟩
    · rw [Equiv.sum_comp (w 0).symm (coeff b), sum_coeff, hsum]
    · rw [← sum_smul_baryCell', h, iterCell_succ]

/-- **The open cells of an iterated barycentric subdivision are pairwise disjoint.** Let `v` be a
nondegenerate simplex. If a point is a convex combination with positive coefficients of the vertices
of two cells of the `k`-fold barycentric subdivision of `v`, then the two cells belong to the same
sequence of permutations. -/
theorem eq_of_sum_smul_iterCell_eq {v : Fin n → E} (hv : AffineIndependent ℝ v) {k : ℕ}
    {w w' : Fin k → Perm (Fin n)} {a a' : Fin n → ℝ} (ha : ∀ j, 0 < a j) (ha' : ∀ j, 0 < a' j)
    (hsum : ∑ j, a j = 1) (hsum' : ∑ j, a' j = 1)
    (h : ∑ j, a j • iterCell v k w j = ∑ j, a' j • iterCell v k w' j) : w = w' := by
  induction k generalizing v with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    -- The first permutation sorts the coefficients of the point with respect to `v`.
    have first : w 0 = w' 0 := by
      obtain ⟨b, hb, hbsum, hbv⟩ := exists_pos_coeff (baryCell v (w 0)) k (Fin.tail w) ha
      obtain ⟨b', hb', hbsum', hbv'⟩ := exists_pos_coeff (baryCell v (w' 0)) k (Fin.tail w') ha'
      let d := fun l ↦ coeff b ((w 0).symm l)
      have hd : d = fun l ↦ coeff b' ((w' 0).symm l) := by
        refine coeff_unique hv ?_ ?_
        · rw [Equiv.sum_comp (w 0).symm (coeff b), Equiv.sum_comp (w' 0).symm (coeff b'), sum_coeff,
            sum_coeff, hbsum, hbsum', hsum, hsum']
        · rw [← sum_smul_baryCell', ← sum_smul_baryCell', hbv, hbv']
          exact h
      have h1 : d ∘ w 0 = coeff b := funext fun i ↦ by simp [d]
      have h2 : d ∘ w' 0 = coeff b' := funext fun i ↦ by simp [hd]
      have hinj : Injective d := by
        have := (strictMono_coeff hb).injective.comp (w 0).symm.injective
        exact this
      have h3 : d ∘ w 0 = d ∘ w' 0 := Tuple.unique_monotone
        (h1 ▸ (strictMono_coeff hb).monotone) (h2 ▸ (strictMono_coeff hb').monotone)
      exact Equiv.ext fun i ↦ hinj (congrFun h3 i)
    have rest : Fin.tail w = Fin.tail w' := by
      refine ih (affineIndependent_baryCell hv (w 0)) ?_
      rw [← iterCell_succ, h, iterCell_succ, first]
    rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', first, rest]

/-- **Different sequences of permutations give different cells.** If the simplex `v` is
nondegenerate, then the set of vertices of a cell of the `k`-fold barycentric subdivision determines
the sequence of permutations which describes the cell. -/
theorem injective_range_iterCell {v : Fin n → E} (hv : AffineIndependent ℝ v) (k : ℕ) :
    Injective fun w : Fin k → Perm (Fin n) ↦ Set.range (iterCell v k w) := by
  classical
  intro w w' h
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact Subsingleton.elim _ _
  -- Compare the barycentres of the two cells.
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcentre (u : Fin k → Perm (Fin n)) : ∑ j, (n : ℝ)⁻¹ • iterCell v k u j =
      (n : ℝ)⁻¹ • ∑ x ∈ (Set.range (iterCell v k u)).toFinset, x := by
    rw [← Finset.smul_sum, Set.toFinset_range,
      Finset.sum_image fun _ _ _ _ e ↦ (affineIndependent_iterCell hv k u).injective e]
  have hsum : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn'.ne']
  refine eq_of_sum_smul_iterCell_eq hv (fun _ ↦ inv_pos.2 hn') (fun _ ↦ inv_pos.2 hn') hsum hsum ?_
  rw [hcentre, hcentre]
  congr 2
  ext x
  simpa using Set.ext_iff.1 h x

/-! ### The cells cover the simplex -/

/-- A point of a simplex is a combination of its vertices with nonnegative coefficients. -/
private theorem exists_coeff_of_mem_convexHull {v : Fin n → E} {x : E}
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ b : Fin n → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 ∧ ∑ i, b i • v i = x := by
  refine convexHull_min (t := {x | ∃ b : Fin n → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 ∧
    ∑ i, b i • v i = x}) ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, fun j ↦ ?_, by simp, by simp [Pi.single_apply]⟩
    rw [Pi.single_apply]
    split_ifs <;> simp
  · rintro _ ⟨b, hb, hb1, rfl⟩ _ ⟨b', hb', hb1', rfl⟩ s t hs ht hst
    refine ⟨fun i ↦ s * b i + t * b' i, fun i ↦ add_nonneg (mul_nonneg hs (hb i))
      (mul_nonneg ht (hb' i)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb1, hb1', mul_one, mul_one,
        hst]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- Every nonnegative monotone sequence `c` is of the form `coeff a` with nonnegative `a`. -/
private theorem exists_coeff_eq {c : Fin n → ℝ} (hc : Monotone c) (h0 : ∀ i, 0 ≤ c i) :
    ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ coeff a = c := by
  -- Extend `c` by `0` on the left and take differences.
  let C : ℕ → ℝ := fun m ↦ Nat.casesOn m 0 fun m ↦ if h : m < n then c ⟨m, h⟩ else 0
  have hC (i : Fin n) : C (i + 1) = c i := by simp [C]
  have hstep (j : Fin n) : C j ≤ C (j + 1) := by
    rw [hC]
    obtain ⟨_ | m, hm⟩ := j
    · exact h0 _
    · have h : C (m + 1) = c ⟨m, by omega⟩ := hC ⟨m, by omega⟩
      rw [h]
      exact hc (Fin.mk_le_mk.2 (Nat.le_succ m))
  refine ⟨fun j ↦ #(Finset.Ici j) * (C (j + 1) - C j), fun j ↦
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hstep j)), funext fun i ↦ ?_⟩
  have h (j : Fin n) : #(Finset.Ici j) * (C (j + 1) - C j) * (#(Finset.Ici j) : ℝ)⁻¹ =
      C (j + 1) - C j := by
    rw [mul_right_comm, mul_inv_cancel₀ (inv_pos.1 (inv_card_Ici_pos j)).ne', one_mul]
  calc coeff _ i = ∑ j ∈ Finset.Iic i, (C (j + 1) - C j) := Finset.sum_congr rfl fun j _ ↦ h j
    _ = ∑ m ∈ (Finset.Iic i).map Fin.valEmbedding, (C (m + 1) - C m) := by
      rw [Finset.sum_map]
      rfl
    _ = C (i + 1) - C 0 := by
      rw [Fin.map_valEmbedding_Iic, ← Nat.range_succ_eq_Iic, Finset.sum_range_sub]
    _ = c i := by
      rw [hC]
      exact sub_zero _

/-- The cells of the barycentric subdivision cover the simplex. The permutation sorts the
coefficients of the point. -/
private theorem exists_mem_convexHull_baryCell {v : Fin n → E} {x : E}
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ σ : Perm (Fin n), x ∈ convexHull ℝ (Set.range (baryCell v σ)) := by
  obtain ⟨b, hb, hsum, rfl⟩ := exists_coeff_of_mem_convexHull hx
  obtain ⟨a, ha, hab⟩ := exists_coeff_eq (Tuple.monotone_sort b) fun i ↦ hb _
  refine ⟨Tuple.sort b, ?_⟩
  have h : ∑ i, b i • v i = ∑ j, a j • baryCell v (Tuple.sort b) j := by
    rw [sum_smul_baryCell, hab, ← Equiv.sum_comp (Tuple.sort b)]
    rfl
  rw [h]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ ha j) ?_ fun j _ ↦
    subset_convexHull ℝ _ (Set.mem_range_self j)
  rw [← sum_coeff, hab, ← hsum, ← Equiv.sum_comp (Tuple.sort b) b]
  rfl

/-- **The cells of an iterated barycentric subdivision cover the simplex.** The simplex may be
degenerate. -/
theorem iUnion_convexHull_iterCell (v : Fin n → E) (k : ℕ) :
    ⋃ w : Fin k → Perm (Fin n), convexHull ℝ (Set.range (iterCell v k w)) =
      convexHull ℝ (Set.range v) := by
  refine Subset.antisymm (Set.iUnion_subset fun w ↦ convexHull_min ?_ (convex_convexHull ℝ _)) ?_
  · rintro _ ⟨j, rfl⟩
    exact iterCell_mem_convexHull v k w j
  · induction k generalizing v with
    | zero => exact fun x hx ↦ Set.mem_iUnion.2 ⟨Fin.elim0, hx⟩
    | succ k ih =>
      intro x hx
      obtain ⟨σ, hσ⟩ := exists_mem_convexHull_baryCell hx
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 (ih _ hσ)
      exact Set.mem_iUnion.2 ⟨Fin.cons σ w, by simpa [iterCell_succ] using hw⟩

/-! ### Sperner's lemma as a statement about sets of vertices -/

/-- The cells of the `k`-fold barycentric subdivision of the simplex `v`, described by their sets of
vertices. -/
def cells (v : Fin n → E) (k : ℕ) : Set (Set E) :=
  Set.range fun w : Fin k → Perm (Fin n) ↦ Set.range (iterCell v k w)

/-- The `k`-fold barycentric subdivision of a nondegenerate simplex with `n` vertices has
`(n!) ^ k` cells. -/
theorem ncard_cells {v : Fin n → E} (hv : AffineIndependent ℝ v) (k : ℕ) :
    (cells v k).ncard = n.factorial ^ k := by
  rw [cells, ← Set.image_univ, Set.ncard_image_of_injective _ (injective_range_iterCell hv k),
    Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [Fintype.card_perm]

/-- **Sperner's lemma for sets of vertices.** Let `v` be a nondegenerate simplex with `n` vertices.
Let `lam` assign to each point one of `n` labels such that no point of the facet opposite to `v i`
has the label `i`. Then the number of cells of the `k`-fold barycentric subdivision whose vertices
carry all labels is odd. Here cells are identified with their sets of vertices. The hypothesis
`hv` can be supplied by `affineIndependent_of_sperner h`. -/
theorem odd_ncard_fullyLabelled {v : Fin n → E} (hv : AffineIndependent ℝ v) (lam : E → Fin n)
    (h : ∀ i, ∀ x ∈ convexHull ℝ (v '' {i}ᶜ), lam x ≠ i) (k : ℕ) :
    Odd {s ∈ cells v k | lam '' s = Set.univ}.ncard := by
  have e : {s ∈ cells v k | lam '' s = Set.univ} =
      (fun w : Fin k → Perm (Fin n) ↦ Set.range (iterCell v k w)) ''
        {w | Bijective (lam ∘ iterCell v k w)} := by
    ext s
    simp only [cells, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨⟨w, rfl⟩, hw⟩
      rw [← Set.range_comp, Set.range_eq_univ] at hw
      exact ⟨w, Finite.surjective_iff_bijective.1 hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, rfl⟩, by rw [← Set.range_comp, hw.2.range_eq]⟩
  rw [e, Set.ncard_image_of_injective _ (injective_range_iterCell hv k)]
  convert odd_card_fullyLabelled v lam h k
  rw [← Set.ncard_coe_finset]
  simp

end SpernerBrouwer
