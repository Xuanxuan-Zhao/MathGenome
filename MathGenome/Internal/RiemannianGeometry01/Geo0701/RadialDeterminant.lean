import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialDeterminant
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RadialData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeDensity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.ExponentialData P202.ExponentialJacobiData P202.CutTimeData
open P202.Geometry
open P202.Geometry.PolarVolumeDensity

namespace Geo0701.RadialDeterminant

open Geo0701.RadialData
open Geo0701Specs.RadialDeterminant
open P202.PolarVolumeData (IsOrthonormalNormalFrame exponentialJacobian)
open MeasureTheory

universe u

theorem angular : angularType.{u} := by
  intro n M _ S g C hC R hR F hF p v D hD t ht h z
  have hmem : initialFrame hF D z ∈ angularSpace g p v := by
    change initialFrame hF D z ∈ Geo0701Specs.RadialData.angularSpace g p v
    rw [← (initialFrame_orthonormal hF D hD).2]
    exact ⟨z, rfl⟩
  refine ⟨⟨initialFrame hF D z, hmem⟩, rfl, ?_⟩
  change castTangent S h (fiberDifferential S F p (t • v.val)
    (t • initialFrame hF D z)) = D.frame t (D.A t z)
  exact eq_of_heq ((ExponentialJacobi.castTangent_heq h _).trans
    (normal_differential g C hC R hR F hF p v.val D z t ht).symm)

theorem radial : radialType.{u} := by
  intro n M _ S g C F hF p v t ht h
  exact eq_of_heq ((ExponentialJacobi.castTangent_heq h _).trans
    (radial_differential C F hF p v.val t ht))

private theorem unitDirection_dimension {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {p : M} (v : UnitDirection g p) : 0 < n := by
  cases n with
  | zero =>
    have hv : v.val = 0 := by
      apply (selectedCoordinates S p).injective
      exact Subsingleton.elim _ _
    have h := v.property
    rw [hv, SmoothMetrics.tangentNorm_zero] at h
    exact (zero_ne_one h).elim
  | succ n => exact Nat.succ_pos n

theorem density : densityType.{u} := by
  intro n M _ S g C hC R hR F hF p v D hD t ht htI
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (unitDirection_dimension v).ne'
  let I := F.interval ⟨p, v.val⟩
  let q := F.curve ⟨p, v.val⟩
  have h0 : 0 ∈ I.carrier := (hF ⟨p, v.val⟩).1
  have hq : IsGeodesicOn S C I.carrier q := (hF ⟨p, v.val⟩).2.2.1
  have h := (radialIdentity hF p v t htI).2
  let transport := castTangent S h
  have hv : pairing g p v.val v.val = 1 := by
    rw [← SmoothMetrics.tangentNorm_sq, v.property, one_pow]
  have hT : pairing g (q t).1 (q t).2 (q t).2 = 1 := by
    have hspeed := GeodesicIVP.speed_is_constant g C hC I q hq htI h0
    have hq0 : q 0 = ⟨p, v.val⟩ := (hF ⟨p, v.val⟩).2.1
    rw [hq0] at hspeed
    rw [← SmoothMetrics.tangentNorm_sq, hspeed]
    change tangentNorm g p v.val ^ 2 = 1
    rw [v.property, one_pow]
  let N := initialFrame hF D
  obtain ⟨hNpair, hNrange⟩ := initialFrame_orthonormal hF D hD
  have hNinj : Function.Injective N :=
    (initialIdentification S C F hF p v.val).symm.injective.comp (D.frame_injective 0 h0)
  have hNr (w : TangentSpace S p) : (∃ z, N z = w) ↔ pairing g p w v.val = 0 := by
    change w ∈ N.range ↔ w ∈ angularSpace g p v
    rw [hNrange]
  let E := radialEquiv (pairing g p) v.val N (g.symmetric _) hv hNinj hNr
  let H := radialEquiv (pairing g (q t).1) (q t).2 (D.frame t)
    (g.symmetric _) hT (D.frame_injective t htI) (hD.2 t htI)
  let L := transport.toLinearMap.comp (fiberDifferential S F p (t • v.val))
  have hLrad : L v.val = (q t).2 := radial C F hF p v t htI h
  have hLnormal (z : Euclidean r) : L (N z) = t⁻¹ • D.frame t (D.A t z) := by
    obtain ⟨X, hX, hDX⟩ := angular g C hC R hR F hF p v D hD t htI h z
    change L (t • X.val) = D.frame t (D.A t z) at hDX
    rw [hX, map_smul] at hDX
    rw [← hDX, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hE := radialEquiv_gram (pairing g p) v.val N (g.symmetric _) hv hNinj hNr hNpair
  have hH : Matrix.of (fun i j => pairing g (fiberExponential F p (t • v.val))
      ((H.trans transport.symm) ((Pi.basisFun ℝ (Fin (r+1))) i))
      ((H.trans transport.symm) ((Pi.basisFun ℝ (Fin (r+1))) j))) = 1 := by
    have hgram := radialEquiv_gram (pairing g (q t).1) (q t).2 (D.frame t)
      (g.symmetric _) hT (D.frame_injective t htI) (hD.2 t htI) (hD.1 t htI)
    ext i j
    change pairing g (fiberExponential F p (t • v.val))
      ((castTangent S h).symm (H ((Pi.basisFun ℝ (Fin (r+1))) i)))
      ((castTangent S h).symm (H ((Pi.basisFun ℝ (Fin (r+1))) j))) = _
    rw [pairing_cast_symm]
    exact congrFun (congrFun hgram i) j
  let K := normalExtension (t⁻¹ • (D.A t).toLinearMap)
  have hK (x : Euclidean (r+1)) :
      fiberDifferential S F p (t • v.val) (E x) = (H.trans transport.symm) (K x) := by
    apply transport.injective
    change L (E x) = transport (transport.symm (H (K x)))
    rw [transport.apply_symm_apply]
    change L (x 0 • v.val + N (Fin.tail x)) =
      x 0 • (q t).2 + D.frame t (t⁻¹ • D.A t (Fin.tail x))
    simp only [map_add, map_smul, hLrad, hLnormal]
  have hJ := exponentialJacobian_in_orthonormal_frames g F p (t • v.val)
    E (H.trans transport.symm) K hE hH hK
  have hdet : |K.det| = (t ^ r)⁻¹ * |LinearMap.det (D.A t).toLinearMap| := by
    dsimp only [K]
    rw [normalExtension_det, LinearMap.det_smul]
    simp only [Module.finrank_pi, Fintype.card_fin]
    rw [abs_mul, abs_pow, abs_inv, abs_of_pos ht, inv_pow]
    rfl
  change t ^ r * exponentialJacobian g F p (t • v.val) (selectedCoordinates S p) = _
  rw [exponentialJacobian_independent g F p (t • v.val) (selectedCoordinates S p) E.symm, hJ]
  change t ^ r * |K.det| = _
  rw [hdet, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]

theorem normalization : normalizationType.{u} := by
  intro n M _ S hn g p E hE
  have hm := polar_coordinate_map g hn p E
  rw [fiberVolume_orthonormal g p E hE, ENNReal.ofReal_one, one_smul] at hm
  exact hm

end Geo0701.RadialDeterminant
