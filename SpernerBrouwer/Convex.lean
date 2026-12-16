/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import SpernerBrouwer.Simplex

/-!
# Fixed points in convex sets

Let `C` be a nonempty convex set in a real normed space, and let `f` be continuous on `C` with
values in a compact subset `K` of `C`. Then `f` has a fixed point
(`exists_fixedPoint_of_mapsTo_isCompact`). This is Schauder's theorem. It contains Brouwer's theorem
for compact convex sets in finite-dimensional spaces, and the proof does not use the dimension.

The proof approximates `f` by maps into the convex hull of finitely many points of `K`. Such a map
factors through a standard simplex, where Brouwer's theorem for the simplex applies.
-/

@[expose] public section
noncomputable section
namespace SpernerBrouwer

open Filter Finset Function Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C K : Set E} {f : E → E}

/-- Approximate fixed points: if `f` is continuous on the nonempty convex set `C` and has values in
a compact subset `K` of `C`, then `f` moves some point of `C` by at most `ε`. -/
theorem exists_dist_le_of_mapsTo_isCompact (hC : Convex ℝ C) (hne : C.Nonempty) (hK : IsCompact K)
    (hKC : K ⊆ C) (hf : ContinuousOn f C) (hmaps : MapsTo f C K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, dist (f x) x ≤ ε := by
  -- Choose finitely many points `y i` of `K` such that each point of `K` is `ε`-close to one.
  obtain ⟨t, htK, htfin, ht⟩ := hK.finite_cover_balls hε
  obtain ⟨n, y, rfl⟩ := htfin.fin_embedding
  have hy (i) : y i ∈ C := hKC (htK (Set.mem_range_self i))
  have hnet (z) (hz : z ∈ K) : ∃ i, dist z (y i) < ε := by simpa using ht hz
  obtain ⟨x₀, hx₀⟩ := hne
  obtain _ | n := n
  · exact (hnet _ (hmaps hx₀)).elim fun i ↦ i.elim0
  -- The weights `φ z i` vanish unless `z` is `ε`-close to `y i`.
  let φ : E → Fin (n + 1) → ℝ := fun z i ↦ max 0 (ε - dist z (y i))
  have hφ (z) (i) : 0 ≤ φ z i := le_max_left _ _
  have hpos (z) (hz : z ∈ K) : 0 < ∑ i, φ z i := by
    obtain ⟨i, hi⟩ := hnet z hz
    exact Finset.sum_pos' (fun i _ ↦ hφ z i)
      ⟨i, Finset.mem_univ i, lt_max_of_lt_right (sub_pos.2 hi)⟩
  -- The affine map `g` from the simplex to `C` with vertices `y i`.
  let g : (Fin (n + 1) → ℝ) → E := fun t ↦ ∑ i, t i • y i
  have hg : Continuous g := by fun_prop
  have hgC : MapsTo g (standardSimplex (Fin (n + 1))) C := fun t ht ↦
    hC.sum_mem (fun i _ ↦ ht.1 i) ht.2 fun i _ ↦ hy i
  have hfg : ContinuousOn (f ∘ g) (standardSimplex (Fin (n + 1))) := hf.comp hg.continuousOn hgC
  have hfgK (t) (ht : t ∈ standardSimplex (Fin (n + 1))) : f (g t) ∈ K := hmaps (hgC ht)
  obtain ⟨t, ht, hfix⟩ := exists_fixedPoint_stdSimplex_fin
    (f := fun t i ↦ φ (f (g t)) i / ∑ j, φ (f (g t)) j)
    (continuousOn_pi.2 fun i ↦ by
      have h (i) : ContinuousOn (fun t ↦ φ (f (g t)) i) (standardSimplex (Fin (n + 1))) :=
        (show Continuous fun z ↦ φ z i by fun_prop).comp_continuousOn hfg
      exact (h i).div (continuousOn_finsetSum _ fun i _ ↦ h i) fun t ht ↦ (hpos _ (hfgK t ht)).ne')
    fun t ht ↦ ⟨fun i ↦ div_nonneg (hφ _ i) (hpos _ (hfgK t ht)).le, by
      rw [← Finset.sum_div, div_self (hpos _ (hfgK t ht)).ne']⟩
  refine ⟨g t, hgC ht, ?_⟩
  -- Only the points `y i` which are `ε`-close to `f (g t)` contribute to `g t`.
  have hsum : f (g t) - g t = ∑ i, t i • (f (g t) - y i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht.2, one_smul, g]
  rw [dist_eq_norm, hsum]
  calc ‖∑ i, t i • (f (g t) - y i)‖ ≤ ∑ i, t i * ε := by
        refine norm_sum_le_of_le _ fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (ht.1 i), ← dist_eq_norm]
        by_cases h : dist (f (g t)) (y i) ≤ ε
        · exact mul_le_mul_of_nonneg_left h (ht.1 i)
        · have h0 : t i = 0 := by
            rw [← congrFun hfix i, show φ (f (g t)) i = 0 from max_eq_left (by linarith), zero_div]
          rw [h0, zero_mul, zero_mul]
    _ = ε := by rw [← Finset.sum_mul, ht.2, one_mul]

/-- **Schauder's fixed point theorem.** Let `C` be a nonempty convex set in a real normed space, and
let `f` be continuous on `C` with values in a compact subset `K` of `C`. Then `f` has a fixed point
in `K`. The space may have infinite dimension, and `C` need not be closed. -/
theorem exists_fixedPoint_of_mapsTo_isCompact (hC : Convex ℝ C) (hne : C.Nonempty)
    (hK : IsCompact K) (hKC : K ⊆ C) (hf : ContinuousOn f C) (hmaps : MapsTo f C K) :
    ∃ x ∈ K, f x = x := by
  choose x hxC hx using fun k : ℕ ↦ exists_dist_le_of_mapsTo_isCompact hC hne hK hKC hf hmaps
    (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hK.tendsto_subseq fun k ↦ hmaps (hxC k)
  have hlim' : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 y) :=
    tendsto_of_tendsto_of_dist hlim <| squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ hx (φ k))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  refine ⟨y, hy, tendsto_nhds_unique ?_ hlim⟩
  exact (hf y (hKC hy)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim', Eventually.of_forall fun k ↦ hxC (φ k)⟩)

end SpernerBrouwer
