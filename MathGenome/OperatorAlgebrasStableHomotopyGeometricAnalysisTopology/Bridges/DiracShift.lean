import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.C05_02
open Spin Geometry Support.CompatibleDirac TensorCalculus SymbolRules
open Set Filter MeasureTheory Realization C01_04 Operators
open scoped ComplexConjugate _root_.Manifold ContDiff Topology InnerProductSpace
open private ip symmIP addIP from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
  (C : CliffordModule g E)
set_option maxHeartbeats 900000
/-- Change the zeroth coefficient and no higher symbol. -/
def shift (P : DifferentialOperator E E 1) (c : ℂ) : DifferentialOperator E E 1 where
  act := P.act + c • LinearMap.id
  coeff a x k w i j := P.coeff a x k w i j + if k = 0 ∧ i = j then c else 0
  smooth a k hk w i j := (P.smooth a k hk w i j).add contMDiffOn_const
  formula a x hx s i := by
    change E.coord a x ((P.act s).val x + c • (s.val x)) i = _
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, P.formula a x hx s i]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, Fintype.sum_unique]
    simp [ite_mul,jetZero hx.1.1]

theorem shift_symbol (P : DifferentialOperator E E 1) (c : ℂ) (x : M) (ξ : Cotangent M x) :
    (shift P c).symbol x ξ = P.symbol x ξ := by
  have eq : (shift P c).symbolMatrix x ξ = P.symbolMatrix x ξ := by
    funext i j
    simp [DifferentialOperator.symbolMatrix,shift]
  unfold DifferentialOperator.symbol
  rw [eq]

variable {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)

private lemma pair_shift (P : DifferentialOperator E E 1) (c : ℂ) (u v : E.sections) :
    ip ν C.h ((shift P c).act u) v = ip ν C.h (P.act u) v + c * ip ν C.h u v := by
  change ip ν C.h (P.act u + c • u) v = _
  rw [addIP C.closed]
  congr 1
  unfold ip Sobolev.l2Pair
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => C.h.linear x c (u.val x) (v.val x))

private lemma shift_right (P : DifferentialOperator E E 1) (c : ℂ) (u v : E.sections) :
    ip ν C.h u ((shift P c).act v) = ip ν C.h u (P.act v) + conj c * ip ν C.h u v := by
  rw [symmIP, pair_shift, map_add, map_mul, ← symmIP, ← symmIP]

def pairedAdjoints (P Q : DifferentialOperator E E 1) : Prop :=
  ∀ s t : E.sections, Sobolev.l2Pair ν C.h univ (P.act s).val t.val =
    Sobolev.l2Pair ν C.h univ s.val (Q.act t).val

theorem shiftedAdjoint (h : Volume g ν) :
    pairedAdjoints C ν (shift (op C) Complex.I) (shift (op C) (-Complex.I)) := by
  intro s t
  change ip ν C.h _ _ = ip ν C.h _ _
  have a : ip ν C.h ((op C).act s) t = ip ν C.h s ((op C).act t) := symmetric C ν h s t
  rw [pair_shift,shift_right,a,map_neg,Complex.conj_I,neg_neg]

theorem notSymmetric (h : Volume g ν) (f : E.sections) (hf : f ≠ 0) :
    ¬ pairedAdjoints C ν (shift (op C) Complex.I) (shift (op C) Complex.I) := by
  intro hh
  have h1 : ip ν C.h ((shift (op C) Complex.I).act f) f =
      ip ν C.h f ((shift (op C) Complex.I).act f) := hh f f
  have h2 : ip ν C.h ((op C).act f) f = ip ν C.h f ((op C).act f) := symmetric C ν h f f
  rw [pair_shift,shift_right,h2,Complex.conj_I,add_right_inj] at h1
  have z : (2 * Complex.I) * ip ν C.h f f = 0 := by
    rw [two_mul,add_mul]
    exact add_eq_zero_iff_eq_neg.mpr (by simpa using h1)
  obtain ⟨A⟩ := Sobolev.Scale.partition_exists C.closed E
  exact hf ((positivePair C.closed ν C.h A f).2 ((mul_eq_zero.mp z).resolve_left (by simp)))

variable (G : Grading C)
theorem anticommutator (f : E.sections) :
    (shift (op C) Complex.I).act (gamma G f) + gamma G ((shift (op C) Complex.I).act f) =
      (2 * Complex.I) • gamma G f := by
  change (op C).act (gamma G f) + Complex.I • gamma G f +
    gamma G ((op C).act f + Complex.I • f) = _
  rw [anti, map_add, map_smul, two_mul, add_smul]
  abel

theorem notOdd (f : E.sections) (hf : f ≠ 0) :
    ¬ ∀ u, (shift (op C) Complex.I).act (gamma G u) =
      -gamma G ((shift (op C) Complex.I).act u) := by
  intro h
  have a := anticommutator C G f
  rw [h,neg_add_cancel] at a
  have e := (smul_eq_zero.mp a.symm).resolve_left (by simp)
  apply hf
  rw [← gamma_sq G f,e,map_zero]

/-- A lower-order shift preserving the principal symbol, with its formal
adjoint, its exact graded anticommutator, and the necessary nonzero test. -/
def shiftStatement : Prop :=
  ∀ {N : Manifold} {r : RiemannianMetric N} {F : SmoothBundle N ℂ}
    (B : CliffordModule r F),
    ∃ T U : DifferentialOperator F F 1,
      (∀ u, T.act u = (op B).act u + Complex.I • u) ∧
      (∀ u, U.act u = (op B).act u + (-Complex.I) • u) ∧
      (∀ x ξ, T.symbol x ξ = (op B).symbol x ξ) ∧
      (∀ {δ : PositiveDensity N} (μ : Sobolev.DensityMeasure δ), Volume r μ →
        pairedAdjoints B μ T U ∧
        ∀ f : F.sections, f ≠ 0 → ¬ pairedAdjoints B μ T T) ∧
      ∀ H : Grading B,
        (∀ f, T.act (gamma H f) + gamma H (T.act f) =
          (2 * Complex.I) • gamma H f) ∧
        ∀ f : F.sections, f ≠ 0 → ¬ ∀ u, T.act (gamma H u) = -gamma H (T.act u)

theorem shiftExample : shiftStatement := by
  intro N r F B
  refine ⟨shift (op B) Complex.I, shift (op B) (-Complex.I), fun _ => rfl,
    fun _ => rfl, shift_symbol _ _ , ?_, ?_⟩
  · intro δ μ h
    exact ⟨shiftedAdjoint B μ h, notSymmetric B μ h⟩
  · intro H
    exact ⟨anticommutator B H, notOdd B H⟩

end IndexGeometry.GEO12.C05_02
