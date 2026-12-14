import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0403
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ShiftedSupport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0401
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UpperShape

set_option autoImplicit false

open scoped BigOperators ENNReal
open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
  P202.ExponentialData
open P202.CutTimeData (UnitDirection)
open P202.SecondVariationData P202.MinimizingIndexData
open P202.Geometry
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar Specs.Geo0701.LocalScalarCalculus Specs.Geo0701.ModelFunctions

namespace Geo0701.C0403

universe u

private theorem precut_hessian_le
    {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : UnitDirection g p) (k l : ℝ)
    (hl : l ∈ comparisonIntervalValue k)
    (hcut : ENNReal.ofReal l < cutTime g F p v)
    (hsec : ∀ (y : M) (X Y : TangentSpace S y) (h : LinearIndependent ℝ ![X, Y]),
      k ≤ sectionalCurvature g R y X Y h) :
    let x := (F.curve ⟨p, v.val⟩ l).1
    let r := lengthDistance g p
    ∀ X : TangentSpace S x,
      hessianValue g C r x X X ≤ comparisonCotangentValue k l *
        (pairing g x X X - (differentialValue S r x X) ^ 2) := by
  dsimp only
  have hlpos : 0 < l := hl.1
  have hlI := (Geo0701.PrecutSegment.precut_minimizing g C hC F hF p v hlpos hcut).2.1
  have hI : Icc 0 l ⊆ timeDomain F p v :=
    (F.interval ⟨p, v.val⟩).ordConnected.out (hF ⟨p, v.val⟩).1 hlI
  obtain ⟨D, hD⟩ := Geo0701.C0401.normalSystem g C hC R hR F hF p v
  obtain ⟨_, _, hrad, hnormal, _⟩ := Geo0701.C0401.shape g C hC R hR F hF p v D hD l hlpos hcut
  obtain ⟨_, U, _, _, _, hxU, _, hsm, _, hgrad⟩ :=
    Geo0701.PrecutGradient.precut_gradient g C hC F hF p v hlpos hcut
  let x := (F.curve ⟨p, v.val⟩ l).1
  let T := (F.curve ⟨p, v.val⟩ l).2
  let r := lengthDistance g p
  let N := D.frame l
  let B := pairing g x
  let H := hessianValue g C r x
  let d := differentialValue S r x
  have hunit : B T T = 1 := by
    change pairing g x T T = 1
    rw [show pairing g x T T = pairing g p v.val v.val from
      GaussLemma.geodesic_squared_speed g C hC F hF p v.val l hlI,
      ← SmoothMetrics.tangentNorm_sq, v.property, one_pow]
  have horth (z : Euclidean (n - 1)) : B (N z) T = 0 :=
    (hD.2 l hlI _).mp ⟨z, rfl⟩
  have horth' (z : Euclidean (n - 1)) : B T (N z) = 0 :=
    (g.symmetric x _ _).trans (horth z)
  have hdiag (z : Euclidean (n - 1)) : B (N z) (N z) = ∑ i, z i ^ 2 := by
    simpa only [pow_two] using hD.1 l hlI z z
  have hid := Geo0701.LocalScalarCalculus.scalar_identities g C r x (hsm x hxU)
  have hd (Y : TangentSpace S x) : d Y = B T Y := by
    change differentialValue S r x Y = pairing g x T Y
    rw [← hid.1 Y, hgrad]
  have hzero_left (Y : TangentSpace S x) : H T Y = 0 := (hrad Y).1
  have hzero_right (Y : TangentSpace S x) : H Y T = 0 := (hrad Y).2
  have hnorm (z : Euclidean (n - 1)) :
      H (N z) (N z) ≤ comparisonCotangentValue k l * (∑ i, z i ^ 2) := by
    by_cases hn : 2 ≤ n
    · have hbij (a : ℝ) (ha : a ∈ Ioc 0 l) : Function.Bijective (D.A a) :=
        (Geo0701.C0401.shape g C hC R hR F hF p v D hD a ha.1
          ((ENNReal.ofReal_le_ofReal ha.2).trans_lt hcut)).1
      have hupper := Geo0701.UpperShape.shapeOperator_le g hn C hC R hR F hF
        p v D hD k l hl hI hbij (fun a _ X h => hsec _ X _ h) z
      have heq : H (N z) (N z) = ∑ i, (shapeOperator D l z) i * z i := by
        change hessianValue g C r x (N z) (N z) = _
        rw [hid.2.1, hnormal z]
        exact hD.1 l hlI (shapeOperator D l z) z
      rwa [heq]
    · have hdim : n - 1 = 0 := by omega
      have : IsEmpty (Fin (n - 1)) := by rw [hdim]; infer_instance
      have hz : z = 0 := Subsingleton.elim _ _
      simp [hz]
  intro X
  obtain ⟨⟨a, z⟩, hX⟩ :=
    (PolarVolumeDensity.radialFrame_bijective B T N (g.symmetric x) hunit
      (D.frame_injective l hlI) (hD.2 l hlI)).2 X
  change a • T + N z = X at hX
  change H X X ≤ comparisonCotangentValue k l * (B X X - d X ^ 2)
  have hXh : H (a • T + N z) (a • T + N z) = H (N z) (N z) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hzero_left, hzero_right, smul_zero, zero_add, add_zero]
  have hXd : d (a • T + N z) = a := by
    rw [hd]
    simp only [map_add, map_smul, hunit, horth', smul_eq_mul, mul_one, add_zero]
  have hXg : B (a • T + N z) (a • T + N z) = a ^ 2 + ∑ i, z i ^ 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hunit, horth, horth', hdiag, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero, pow_two]
  rw [← hX, hXh, hXg, hXd, add_sub_cancel_left]
  exact hnorm z

theorem shifted_support_comparison : Specs.Geo0701.C0403.shifted_support_comparisonType.{u} := by
  intro n M _ _ S g hc C hC R hR F hF ε t hε hεt γ hne hγ hmin hunit
  dsimp only
  obtain ⟨hsmooth, hsupport, heq, hlength, hdiff⟩ :=
    Geo0701.ShiftedSupport.shifted_support S g hc C hC R hR F hF hε hεt γ hne hγ hmin hunit
  refine ⟨hsmooth, hsupport, heq, hlength, hdiff, ?_⟩
  intro k ht hsec
  let l := t - ε
  have hl : l ∈ comparisonIntervalValue k :=
    ⟨sub_pos.mpr hεt, fun hk => (sub_lt_self t hε).trans (ht.2 hk)⟩
  obtain ⟨v, _, hexp, _, hcut⟩ :=
    Geo0701.ShortenedRegular.shortened_regular S g hc C hC R hR F hF hε hεt γ hγ hmin hunit
  have hcut' : ENNReal.ofReal l < cutTime g F (γ ε) v := by
    rw [Geo0701.C0401.completeCutTime g hc C hC F hF (γ ε) v]
    exact hcut
  have hlI :=
    (Geo0701.PrecutSegment.precut_minimizing g C hC F hF (γ ε) v hl.1 hcut').2.1
  have hx : (F.curve ⟨γ ε, v.val⟩ l).1 = γ t :=
    (ExponentialNormalCoordinates.radial_identity_at C F hF (γ ε) v.val l hlI).2.symm.trans hexp
  let r := lengthDistance g (γ ε)
  have hbase (y : M) (hy : y = (F.curve ⟨γ ε, v.val⟩ l).1) :
      SmoothAt (S := S) r y ∧
      ∀ X : TangentSpace S y,
        hessianValue g C r y X X ≤ comparisonCotangentValue k l *
          (pairing g y X X - (differentialValue S r y X) ^ 2) := by
    subst y
    obtain ⟨_, _, _, _, _, hxU, _, hsm, _, _⟩ :=
      Geo0701.PrecutGradient.precut_gradient g C hC F hF (γ ε) v hl.1 hcut'
    exact ⟨hsm _ hxU, precut_hessian_le g C hC R hR F hF (γ ε) v k l hl hcut' hsec⟩
  obtain ⟨hsm, hle⟩ := hbase (γ t) hx.symm
  have hadd := Geo0701.LocalScalarCalculus.add_constant g C r (γ t) ε hsm
  intro X
  rw [show (fun y => ε + lengthDistance g (γ ε) y) = (fun y => r y + ε)
    from funext fun _ => add_comm _ _, hadd.1, hadd.2]
  exact hle X

end Geo0701.C0403
