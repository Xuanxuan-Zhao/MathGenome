import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_DoubleEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompactDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import Mathlib.LinearAlgebra.Dual.Lemmas
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace JointGeometry.BoundaryEuler

open Smooth
open Homology.Specs (H HC chains homologyFunctor kronecker ordinaryEuler eulerNumber)
open Homology (eulerNumber_eq_sum)
open RetractFinite.Specs (FieldFinite)
open _root_.Specs.JointGeometry.GEO13_D02_05
open _root_.SmoothManifolds (intrinsicBoundary_euclidean)

universe u

private abbrev K := ZMod 2

private def cohomologyDual (X : TopCat.{u}) (p : ℤ) :
    HC K X p ≃ₗ[K] Module.Dual K (H K X p) :=
  LinearEquiv.ofBijective (kronecker K X p)
    (P202.UniversalCoefficients.evaluation_bijective K ((chains K).obj X) p)

private theorem alternating_sum_of_odd_symmetry {n : ℕ} (hn : Odd n) (b : ℕ → ℤ)
    (hb : ∀ i ≤ n, b (n - i) = b i) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * b i = 0 := by
  let f (i : ℕ) := (-1 : ℤ) ^ i * b i
  have hsign (i : ℕ) (hi : i ≤ n) : (-1 : ℤ) ^ (n - i) = -((-1 : ℤ) ^ i) := by
    rcases Nat.even_or_odd i with he | ho
    · have h : Odd (n - i) := by
        rw [Nat.odd_iff] at hn ⊢
        rw [Nat.even_iff] at he
        omega
      rw [h.neg_one_pow, he.neg_one_pow]
    · have h : Even (n - i) := by
        rw [Nat.even_iff]
        rw [Nat.odd_iff] at hn ho
        omega
      rw [h.neg_one_pow, ho.neg_one_pow, neg_neg]
  have hf : ∑ i ∈ Finset.range (n + 1), f i =
      ∑ i ∈ Finset.range (n + 1), -f i := by
    calc
      _ = ∑ i ∈ Finset.range (n + 1), f (n - i) := by
        simpa using (Finset.sum_range_reflect f (n + 1)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        simp only [f, hb i hle, hsign i hle, neg_mul]
  rw [Finset.sum_neg_distrib] at hf
  change ∑ i ∈ Finset.range (n + 1), f i = 0
  omega

private theorem closedOddEulerZero {n : ℕ} {a : _root_.SmoothManifolds.ModelKind}
    {M : Type u} [TopologicalSpace M] (S : Manifold n a M)
    (hS : IsClosedManifold S) (hn : Odd n) (h : FieldFinite K (TopCat.of M)) :
    ordinaryEuler K (TopCat.of M) h = 0 := by
  obtain ⟨d, _⟩ := CompactDuality.capDuality S hS
  let X := TopCat.of M
  have hz (i : ℕ) (hi : n + 1 ≤ i) : IsZero (H K X (i : ℤ)) := by
    let p : ℤ := (n : ℤ) - (i : ℤ)
    have hp : p < 0 := by dsimp [p]; omega
    have hH : Subsingleton (H K X p) := ModuleCat.subsingleton_of_isZero
      (P202.SingularChains.ordinary_negative_homology K K X p hp)
    have : Subsingleton (Module.Dual K (H K X p)) := ⟨fun f g => by
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    have : Subsingleton (HC K X p) := (cohomologyDual X p).injective.subsingleton
    have : Subsingleton (H K X ((n : ℤ) - p)) := (d p).surjective.subsingleton
    have he : (n : ℤ) - p = (i : ℤ) := by dsimp [p]; omega
    have hzero := ModuleCat.isZero_of_subsingleton (H K X ((n : ℤ) - p))
    rwa [he] at hzero
  change eulerNumber K (fun i : ℕ => H K X (i : ℤ)) h = 0
  rw [show eulerNumber K (fun i : ℕ => H K X (i : ℤ)) h = _ from
    eulerNumber_eq_sum K _ h (n + 1) hz]
  apply alternating_sum_of_odd_symmetry hn
  intro i hi
  let b := cohomologyDual X (i : ℤ)
  have he : ((n - i : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) := Int.ofNat_sub hi
  exact_mod_cast
    (show Module.finrank K (H K X ((n - i : ℕ) : ℤ)) =
        Module.finrank K (H K X (i : ℤ)) from by
      rw [he, ← (d (i : ℤ)).finrank_eq, b.finrank_eq, Subspace.dual_finrank_eq])

private theorem emptyEulerZero (X : TopCat.{u}) [IsEmpty X] :
    ∃ h : FieldFinite K X, ordinaryEuler K X h = 0 := by
  have hz (n : ℕ) : IsZero (H K X (n : ℤ)) :=
    P202.SingularDegreeZero.emptyOrdinary K K X (n : ℤ)
  let h : FieldFinite K X :=
    ⟨fun n => by
      have : Subsingleton (H K X (n : ℤ)) := ModuleCat.subsingleton_of_isZero (hz n)
      change Module.Finite K (H K X (n : ℤ))
      infer_instance, 0, fun n _ => hz n⟩
  exact ⟨h, by simpa using eulerNumber_eq_sum K _ h 0 (fun n _ => hz n)⟩

/-- GEO13-D02-05 for a smooth manifold of fixed dimension. -/
theorem boundaryEulerEven : boundaryEulerEvenType.{u} := by
  intro n a M _ _ S
  rcases Nat.even_or_odd n with hn | hn
  · cases n with
    | zero =>
      have : IsEmpty (boundary S) := ⟨fun ⟨x, hx⟩ => by
        rw [boundaryZero S] at hx
        exact hx⟩
      obtain ⟨h, hz⟩ := emptyEulerZero (TopCat.of (boundary S))
      exact ⟨h, by
        rw [hz]
        exact ⟨0, rfl⟩⟩
    | succ n =>
      obtain ⟨B, _, _⟩ := inducedBoundaryExists S
      have hB : IsClosedManifold B := ⟨boundaryCompact S, intrinsicBoundary_euclidean B⟩
      let : CompactSpace (boundary S) := hB.1
      have h := FiniteHomology.manifoldFiniteHomology K B
      have ho : Odd (n + 1 - 1) := by
        rw [Nat.odd_iff]
        rw [Nat.even_iff] at hn
        omega
      have hz := closedOddEulerZero B hB ho h
      exact ⟨h, by
        rw [hz]
        exact ⟨0, rfl⟩⟩
  · obtain ⟨_, _, D, hD, _, _, _, _, _⟩ := Collars.smoothDoubleExists S
    obtain ⟨hW, hDouble, hB, hEq⟩ := DoubleEuler.doubleEuler S
    rw [closedOddEulerZero D hD hn hDouble] at hEq
    refine ⟨hB, ordinaryEuler (ZMod 2) (TopCat.of M) hW, ?_⟩
    omega

open private finiteManifoldEulerSum from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FiniteHomology
open private transportFinite transportEuler from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_DoubleEuler

/-- GEO13-D02-05 for a finite disjoint union of dimensions. -/
theorem finiteBoundaryEulerEven : finiteBoundaryEulerEvenType.{u} := by
  classical
  intro A hA
  let (i : Fin A.count) : CompactSpace (A.Piece i) := (finiteManifoldCompact A).mp hA i
  have h (i : ULift.{u} (Fin A.count)) := boundaryEulerEven (A.atlas i.down)
  choose hPiece hEven using h
  obtain ⟨hB, hSum⟩ := finiteManifoldEulerSum K A.boundaryManifold hPiece
  let e (n : ℤ) : H K (TopCat.of A.boundaryManifold.Carrier) n ≅
      H K (TopCat.of A.boundary) n :=
    (homologyFunctor K n).mapIso (TopCat.isoOfHomeo A.boundaryHomeomorph)
  let hBoundary := transportFinite hB e
  refine ⟨hBoundary, ?_⟩
  change Even (Homology.ordinaryEuler K (TopCat.of A.boundary) hBoundary)
  rw [← transportEuler hB hBoundary e, hSum]
  choose half hHalf using hEven
  refine ⟨∑ i, half i, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hHalf i

end JointGeometry.BoundaryEuler
