/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Abel

/-!
# Chains of ordered tuples and their subdivision

A chain is a formal integer combination of `n`-tuples of points. Chains are indexed by the number of
vertices, not by the dimension, so the empty tuple is included and no case distinction is needed for
points. This file defines the alternating boundary, the cone over a chain, and the subdivision
operator obtained by coning the subdivided boundary of a tuple from a centre, which may depend on
the tuple in an arbitrary way. The only result needed later is `boundary_subdivide`: subdivision
commutes with the boundary.
-/

@[expose] public section
noncomputable section
namespace SpernerBrouwer

open Finsupp

/-- Formal integer combinations of ordered `n`-tuples of points. -/
abbrev Chain (X : Type*) (n : ℕ) : Type _ := (Fin n → X) →₀ ℤ

variable {X : Type*}

/-- Two linear maps out of a group of chains agree if they agree on all tuples. -/
theorem chain_hom_ext {n : ℕ} {A : Type*} [AddCommGroup A] {f g : Chain X n →ₗ[ℤ] A}
    (h : ∀ v, f (single v 1) = g (single v 1)) : f = g :=
  Finsupp.lhom_ext' fun v ↦ LinearMap.ext_ring (h v)

/-- The boundary of a tuple is the alternating sum of the tuples which omit one entry. -/
def boundary (n : ℕ) : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  linearCombination ℤ fun v ↦ ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • single (v ∘ j.succAbove) 1

/-- The cone with apex `x`, which adds `x` as a new first entry. -/
def cone (x : X) (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n + 1) :=
  lmapDomain ℤ ℤ fun v ↦ Fin.cons (α := fun _ ↦ X) x v

/-- The boundary of a single tuple. -/
theorem boundary_single {n : ℕ} (v : Fin (n + 1) → X) :
    boundary n (single v 1) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • single (v ∘ j.succAbove) 1 := by
  simp [boundary]

/-- The cone over a single tuple. -/
@[simp]
theorem cone_single (x : X) {n : ℕ} (v : Fin n → X) (k : ℤ) :
    cone x n (single v k) = single (Fin.cons x v) k := by
  simp [cone]

/-- The boundary of a cone, except for cones over the empty tuple. -/
theorem boundary_cone (x : X) {n : ℕ} (c : Chain X (n + 1)) :
    boundary (n + 1) (cone x (n + 1) c) = c - cone x n (boundary n c) := by
  have succ (v : Fin (n + 1) → X) (j : Fin (n + 1)) :
      (Fin.cons x v : Fin (n + 2) → X) ∘ j.succ.succAbove = Fin.cons x (v ∘ j.succAbove) := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  have h : (boundary (n + 1)).comp (cone x (n + 1)) =
      LinearMap.id - (cone x n).comp (boundary n) :=
    chain_hom_ext fun v ↦ by
      simp [boundary_single, Fin.sum_univ_succ, succ, pow_succ, sub_eq_add_neg]
  exact LinearMap.congr_fun h c

/-- The boundary of the cone over a multiple of the empty tuple. -/
theorem boundary_cone_zero (x : X) (c : Chain X 0) : boundary 0 (cone x 0 c) = c := by
  have h : (boundary 0).comp (cone x 0) = LinearMap.id :=
    chain_hom_ext fun v ↦ by simp [boundary_single, Subsingleton.elim _ v]
  exact LinearMap.congr_fun h c

/-- The boundary of a boundary is zero. -/
theorem boundary_boundary {n : ℕ} (c : Chain X (n + 2)) : boundary n (boundary (n + 1) c) = 0 := by
  have h : (boundary n).comp (boundary (n + 1)) = (0 : Chain X (n + 2) →ₗ[ℤ] Chain X n) := by
    induction n with
    | zero =>
      refine chain_hom_ext fun v ↦ ?_
      rw [LinearMap.comp_apply, ← Fin.cons_self_tail v, ← cone_single, boundary_cone, map_sub,
        boundary_cone_zero, sub_self, LinearMap.zero_apply]
    | succ n ih =>
      refine chain_hom_ext fun v ↦ ?_
      have e := LinearMap.congr_fun (ih 0) (single (Fin.tail v) 1)
      rw [LinearMap.comp_apply, LinearMap.zero_apply] at e
      rw [LinearMap.comp_apply, ← Fin.cons_self_tail v, ← cone_single, boundary_cone, map_sub,
        boundary_cone, e, map_zero, sub_zero, sub_self, LinearMap.zero_apply]
  exact LinearMap.congr_fun h c

variable (b : ∀ n, (Fin (n + 1) → X) → X)

/-- Subdivision with centres `b`: subdivide the boundary of a tuple `v` and take the cone with apex
`b v`. The empty tuple is not changed. -/
noncomputable def subdivide : (n : ℕ) → Chain X n →ₗ[ℤ] Chain X n
  | 0 => LinearMap.id
  | n + 1 => linearCombination ℤ fun v ↦
      cone (b n v) n (subdivide n (boundary n (single v 1)))

/-- The recursive formula for the subdivision of a single tuple. -/
theorem subdivide_single {n : ℕ} (v : Fin (n + 1) → X) :
    subdivide b (n + 1) (single v 1) =
      cone (b n v) n (subdivide b n (boundary n (single v 1))) := by
  simp [subdivide]

/-- **Subdivision commutes with the boundary.** -/
theorem boundary_subdivide {n : ℕ} (c : Chain X (n + 1)) :
    boundary n (subdivide b (n + 1) c) = subdivide b n (boundary n c) := by
  have h : (boundary n).comp (subdivide b (n + 1)) = (subdivide b n).comp (boundary n) := by
    induction n with
    | zero =>
      refine chain_hom_ext fun v ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, subdivide_single, boundary_cone_zero]
    | succ n ih =>
      refine chain_hom_ext fun v ↦ ?_
      have e := LinearMap.congr_fun (ih 0) (boundary (n + 1) (single v 1))
      rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_boundary, map_zero] at e
      rw [LinearMap.comp_apply, LinearMap.comp_apply, subdivide_single, boundary_cone, e, map_zero,
        sub_zero]
  exact LinearMap.congr_fun h c

/-- Iterated subdivision commutes with the boundary. -/
theorem boundary_iterate_subdivide {n : ℕ} (k : ℕ) (c : Chain X (n + 1)) :
    boundary n ((subdivide b (n + 1))^[k] c) = (subdivide b n)^[k] (boundary n c) :=
  Function.Semiconj.iterate_right (f := boundary n) (fun c ↦ boundary_subdivide b c) k c

end SpernerBrouwer
