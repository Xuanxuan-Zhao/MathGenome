import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.NegativeKillingRicci
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantConnection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CurvatureDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AffineCurvature
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

open scoped ContDiff Manifold BigOperators

namespace GeoEleven.D02.NegativeKillingRicci

open Specs.GeoEleven.AffineDefs
open Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.C06.BiInvariantMetric
open Specs.GeoEleven.C06.BiInvariantConnection
open Specs.GeoEleven.D02.NegativeKillingRicci

open private inner_leftInvariant from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantConnection
open private leftDeriv leftDeriv_one leftDeriv_mul from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantMetric

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G

set_option warn.classDefReducibility false in
attribute [local instance] Specs.GeoEleven.TangentLie.tangentLieRingValue
  Specs.GeoEleven.TangentLie.tangentLieAlgebraValue

private def adjointEquiv (p : G) : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤 :=
  { (ContinuousLinearEquiv.ofUnit (adjoint (E := E) p)).toLinearEquiv with
    map_lie' := fun {X Y} => adjoint_preservesBracket (E := E) (G := G) p X Y }

set_option backward.isDefEq.respectTransparency false in
private theorem metric_exists (h : ∀ X : 𝔤, X ≠ 0 → killingForm ℝ 𝔤 X X < 0) :
    ∃ g : RiemannianMetricData (M := G) I,
      LeftInvariant g ∧ RightInvariant g ∧ ∀ X Y : 𝔤, g.inner 1 X Y = -killingForm ℝ 𝔤 X Y := by
  let b : E →L[ℝ] E →L[ℝ] ℝ := (-killingForm ℝ 𝔤).toContinuousBilinearMap
  have hb (X Y : E) : b X Y = -killingForm ℝ 𝔤 X Y := rfl
  have hsym (X Y : E) : b X Y = b Y X := by
    rw [hb, hb, LieModule.traceForm_comm ℝ 𝔤 𝔤 X Y]
  have hpos (X : E) (hX : X ≠ 0) : 0 < b X X := by
    rw [hb]
    exact neg_pos.mpr (h X hX)
  obtain ⟨g, ⟨hL, hg⟩, _⟩ := C06.BiInvariantMetric.existsUnique_leftInvariantMetric
    (G := G) b hsym hpos
  refine ⟨g, hL, (C06.BiInvariantMetric.rightInvariant_iff_adInvariant g hL).mpr ?_, ?_⟩
  · intro p X Y
    let A := adjointEquiv (E := E) p
    change g.inner 1 (A X) (A Y) = g.inner 1 X Y
    rw [hg (A X) (A Y), hg X Y, hb (A X) (A Y), hb X Y]
    exact congrArg Neg.neg (LieAlgebra.killingForm_of_equiv_apply A X Y)
  · intro X Y
    exact (hg X Y).trans (hb X Y)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_curvature (C : AffineConnectionValue (M := G) I) :
    ∃ R : CurvatureTensor (M := G) I, RepresentsAffineCurvature C R := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := G) a
  obtain ⟨L, F, _, D, _, hF, _, _, _, _, _, _, hcurv⟩ :=
    GenomeAffine.connectionComparison a S hS
  obtain ⟨T, hT, _⟩ := AffineCurvature.curvatureTensor (D C)
  let val (p : G) : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ]
      TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
    LinearMap.mk₂ ℝ
      (fun U V => (L p).symm.toLinearMap.comp
        ((T.val p (L p U) (L p V)).comp (L p).toLinearMap))
      (fun U W V => LinearMap.ext fun Z => by simp)
      (fun r U V => LinearMap.ext fun Z => by simp)
      (fun U V W => LinearMap.ext fun Z => by simp)
      (fun r U V => LinearMap.ext fun Z => by simp)
  have hval (X Y Z : SmoothVectorFieldValue (M := G) I) (p : G) :
      val p (X p) (Y p) (Z p) = affineCurvatureValue C X Y Z p := by
    apply (L p).injective
    change L p ((L p).symm (T.val p (L p (X p)) (L p (Y p)) (L p (Z p)))) = _
    rw [LinearEquiv.apply_symm_apply, ← hF, ← hF, ← hF, hT, ← hcurv, hF]
  refine ⟨⟨val, ?_⟩, hval⟩
  intro X Y Z
  exact (affineCurvatureValue C X Y Z).contMDiff.congr fun p =>
    congrArg (fun v : TangentSpace I p => (⟨p, v⟩ : TangentBundle I G)) (hval X Y Z p)

private def leftFrame (p : G) : 𝔤 ≃ₗ[ℝ] TangentSpace I p where
  __ := (leftDeriv (E := E) p 1).toLinearMap
  invFun := leftDeriv (E := E) p⁻¹ p
  left_inv X := by
    change leftDeriv (E := E) p⁻¹ p (leftDeriv (E := E) p 1 X) = (ContinuousLinearMap.id ℝ E) X
    simpa only [inv_mul_cancel, leftDeriv_one, mul_one]
      using (leftDeriv_mul (E := E) p⁻¹ p (1 : G) X).symm
  right_inv U := by
    change leftDeriv (E := E) p 1 (leftDeriv (E := E) p⁻¹ p U) = (ContinuousLinearMap.id ℝ E) U
    simpa only [mul_inv_cancel, leftDeriv_one, inv_mul_cancel]
      using (leftDeriv_mul (E := E) p p⁻¹ p U).symm

set_option backward.isDefEq.respectTransparency false in
private theorem ricci_leftFrame (g : RiemannianMetricData (M := G) I)
    (hL : LeftInvariant g) (hR : RightInvariant g)
    (C : AffineConnectionValue (M := G) I) (hC : IsLeviCivitaValue g C)
    (R : CurvatureTensor (M := G) I) (hrep : RepresentsAffineCurvature C R)
    (p : G) (X Y : 𝔤) :
    ricci R p (leftFrame p X) (leftFrame p Y) = -killingForm ℝ 𝔤 X Y / 4 := by
  let ad := LieAlgebra.ad ℝ 𝔤
  let A := leftFrame (E := E) p
  have hconj : ((R.val p).flip (A X)).flip (A Y) =
      A.conj ((-1 / 4 : ℝ) • ((ad Y).comp (ad X))) := by
    apply LinearMap.ext
    intro v
    obtain ⟨W, rfl⟩ := A.surjective v
    have h := hrep (leftInvariantField W) (leftInvariantField X) (leftInvariantField Y) p
    rw [C06.BiInvariantConnection.curvature_leftInvariant g hL hR C hC W X Y] at h
    change R.val p (A W) (A X) (A Y) = (-1 / 4 : ℝ) • A ⁅⁅W, X⁆, Y⁆ at h
    change R.val p (A W) (A X) (A Y) = _
    rw [h, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    change (-1 / 4 : ℝ) • A ⁅⁅W, X⁆, Y⁆ =
      A (((-1 / 4 : ℝ) • ((ad Y).comp (ad X))) (A.symm (A W)))
    rw [A.symm_apply_apply, LinearMap.smul_apply, map_smul]
    change (-1 / 4 : ℝ) • A ⁅⁅W, X⁆, Y⁆ = (-1 / 4 : ℝ) • A ⁅Y, ⁅X, W⁆⁆
    rw [← lie_skew ⁅W, X⁆ Y, ← lie_neg, lie_skew X W]
  rw [ricci_apply, hconj, LinearMap.trace_conj', map_smul, smul_eq_mul, killingForm_apply_apply]
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm ℝ (ad Y) (ad X)]
  ring

private theorem trace_ad_sq (g : RiemannianMetricData (M := G) I)
    (hL : LeftInvariant g) (hR : RightInvariant g)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ 𝔤)
    (he : ∀ i j, g.inner 1 (e i) (e j) = if i = j then 1 else 0) (X : 𝔤) :
    (∑ i, g.inner 1 ⁅X, e i⁆ ⁅X, e i⁆) = -killingForm ℝ 𝔤 X X := by
  let b := g.inner 1
  have hcoord (i : ι) (v : 𝔤) : b v (e i) = e.repr v i := by
    calc
      b v (e i) = b (∑ j, e.repr v j • e j) (e i) :=
        congrArg (fun z : 𝔤 => b z (e i)) (e.sum_repr v).symm
      _ = e.repr v i := by
        simp only [map_sum, sum_apply, map_smul,
          smul_apply, smul_eq_mul, b, he, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hskew (U V : 𝔤) : b ⁅X, U⁆ V + b U ⁅X, V⁆ = 0 :=
    C06.BiInvariantMetric.ad_skew (E := E) (G := G) b
      ((C06.BiInvariantMetric.rightInvariant_iff_adInvariant g hL).mp hR) X U V
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b ⁅X, e i⁆ ⁅X, e i⁆ = -e.repr ⁅X, ⁅X, e i⁆⁆ i
  rw [← hcoord]
  linarith [hskew ⁅X, e i⁆ (e i)]

set_option backward.isDefEq.respectTransparency false in
theorem negativeKillingRicci : negativeKillingRicciType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨g, hL, hR, hg⟩ := metric_exists (E := E) (G := G) h
  obtain ⟨C, hC, _⟩ := LeviCivitaBasic.existsUnique g
  obtain ⟨R, hrep⟩ := exists_curvature C
  have hRic (p : G) (U V : TangentSpace 𝓘(ℝ, E) p) :
      ricci R p U V = g.inner p U V / 4 := by
    obtain ⟨X, rfl⟩ := (leftFrame (E := E) p).surjective U
    obtain ⟨Y, rfl⟩ := (leftFrame (E := E) p).surjective V
    rw [ricci_leftFrame g hL hR C hC R hrep, ← hg]
    rw [show g.inner p (leftFrame p X) (leftFrame p Y) = g.inner 1 X Y from
      inner_leftInvariant g hL X Y p]
  refine ⟨g, hL, hR, hg, C, R, hC, hrep, hRic, ?_⟩
  intro ι _ _ e he X
  have hs := trace_ad_sq g hL hR e he X
  change ricci R 1 X X = _ ∧ _
  rw [hRic, hg, hs]
  exact ⟨rfl, rfl⟩

end

end GeoEleven.D02.NegativeKillingRicci
