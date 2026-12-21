import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.PositiveAutomorphismLog
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricMatrixExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SemisimpleAlgebra

/-! The positive automorphism step in the Cartan decomposition. -/

namespace GeoEleven.D01.PositiveAutomorphismLog

open Specs.GeoEleven.D01.PositiveAutomorphismLog
open Specs.GeoEleven.D01.CartanData (normedAddCommGroup innerProductSpace)
open GeoEleven.SymmetricMatrixExponential
open scoped InnerProductSpace

universe u

private theorem log_leibniz {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L]
    (d : CartanData.Data L) (P : L ≃ₗ⁅ℝ⁆ L) :
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    let A := Module.End.toContinuousLinearMap L P.toLinearEquiv.toLinearMap
    ∀ hP : PositiveDefinite A,
      let D := (positiveLog A hP).toLinearMap
      ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := by
  let := normedAddCommGroup d
  let := innerProductSpace d
  let A := Module.End.toContinuousLinearMap L P.toLinearEquiv.toLinearMap
  change ∀ hP : PositiveDefinite A, _
  intro hP
  let D := (positiveLog A hP).toLinearMap
  let b := (hP.1.eigenvectorBasis rfl).toBasis
  let eigenvalue := hP.1.eigenvalues (rfl : Module.finrank ℝ L = Module.finrank ℝ L)
  have heig (i : Fin (Module.finrank ℝ L)) : A (b i) = eigenvalue i • b i :=
    hP.1.apply_eigenvectorBasis rfl i
  have hpos (i : Fin (Module.finrank ℝ L)) : 0 < eigenvalue i := by
    have h := hP.2 (b i) (b.ne_zero i)
    change 0 < ⟪A (b i), b i⟫_ℝ at h
    rw [heig i, real_inner_smul_left] at h
    exact pos_of_mul_pos_left h real_inner_self_nonneg
  have honBasis (i j : Fin (Module.finrank ℝ L)) :
      D ⁅b i, b j⁆ = ⁅D (b i), b j⁆ + ⁅b i, D (b j)⁆ := by
    have hbracket : A ⁅b i, b j⁆ = (eigenvalue i * eigenvalue j) • ⁅b i, b j⁆ := by
      change P ⁅b i, b j⁆ = _
      rw [P.map_lie]
      change ⁅A (b i), A (b j)⁆ = _
      rw [heig i, heig j, smul_lie, lie_smul, smul_smul]
    have hlog (r : ℝ) (v : L) (hv : A v = r • v) :
        D v = Real.log r • v :=
      positiveLogEigenvector A hP r v hv
    rw [hlog _ _ hbracket, hlog _ _ (heig i), hlog _ _ (heig j),
      Real.log_mul (hpos i).ne' (hpos j).ne', add_smul, smul_lie, lie_smul]
  -- The two sides of the derivation identity are bilinear in the inputs.
  let : LieRing (Module.End ℝ L) := LieRing.ofAssociativeRing
  let B := (LieAlgebra.ad ℝ L).toLinearMap
  have hbilin : B.compr₂ₛₗ D = B.comp D + B.compl₂ D := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    exact honBasis i j
  change ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y

theorem positiveLog_eq_ad : PositiveLogEqAd.{u} := by
  intro L _ _ _ d P
  let := normedAddCommGroup d
  let := innerProductSpace d
  let A := Module.End.toContinuousLinearMap L P.toLinearEquiv.toLinearMap
  change ∀ hP : PositiveDefinite A, _
  intro hP
  let T := (positiveLog A hP).toLinearMap
  change ∃! X : L, X ∈ CartanData.p L d ∧ T = LieAlgebra.ad ℝ L X
  let D : LieDerivation ℝ L L :=
    { toLinearMap := T
      leibniz' := fun x y => by
        change T ⁅x, y⁆ = ⁅x, T y⁆ - ⁅y, T x⁆
        rw [log_leibniz d P hP x y, sub_eq_add_neg, ← lie_skew (T x) y, add_comm] }
  obtain ⟨X, hX, huniq⟩ :=
    D02.SemisimpleAlgebra.derivation_inner_unique ℝ L d.radical_eq_bot D
  have ad_eq_iff (Y : L) : LieDerivation.ad ℝ L Y = D ↔ LieAlgebra.ad ℝ L Y = T := by
    constructor
    · intro h
      simpa only [LieDerivation.coe_ad_apply_eq_ad_apply] using
        congrArg LieDerivation.toLinearMap h
    · intro h
      apply LieDerivation.ext
      intro y
      have hmap : (LieDerivation.ad ℝ L Y).toLinearMap = D.toLinearMap := by
        rw [LieDerivation.coe_ad_apply_eq_ad_apply]
        exact h
      exact LinearMap.congr_fun hmap y
  have hXT := (ad_eq_iff X).mp hX
  have hsymm : T.IsSymmetric := (positiveLogInverse.1 A hP).1
  have hadj : Specs.GeoEleven.D01.CartanData.adjointValue L d T = T := hsymm.adjoint_eq
  -- Self-adjointness makes both X and −θX generators of the same derivation.
  have htheta : LieAlgebra.ad ℝ L (-d.theta X) = T := by
    rw [map_neg, ← CartanAlgebra.ad_adjoint d X, hXT, hadj]
  have hneg := huniq (-d.theta X) ((ad_eq_iff _).mpr htheta)
  refine ⟨X, ⟨(CartanAlgebra.mem_p_iff d).mpr ?_, hXT.symm⟩, ?_⟩
  · simpa using congrArg Neg.neg hneg
  · intro Y hY
    exact huniq Y ((ad_eq_iff Y).mpr hY.2.symm)

end GeoEleven.D01.PositiveAutomorphismLog
