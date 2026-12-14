import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0402
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0401
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UpperShape
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LowerShape
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TraceComparison

set_option autoImplicit false

open scoped ENNReal BigOperators
open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.RicciData P202.CompleteExponentialData
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar
open Specs.Geo0701.C0402

namespace Geo0701.C0402

universe u

theorem radialComparison : radialComparisonType.{u} := by
  intro n M _ _ S hn g C hC R hR F hF p v k t ht hcut
  dsimp only
  let q := F.curve ⟨p, v.val⟩
  let I := F.interval ⟨p, v.val⟩
  let x := (q t).1
  let T := (q t).2
  let r := lengthDistance g p
  let Hess := hessianValue g C r x
  let G := pairing g x
  let L := G T
  have htpos : 0 < t := ht.1
  have htI : t ∈ I.carrier :=
    (PrecutSegment.precut_minimizing g C hC F hF p v htpos hcut).2.1
  have h0 : 0 ∈ I.carrier := (hF ⟨p, v.val⟩).1
  have hseg : Icc 0 t ⊆ I.carrier := I.ordConnected.out h0 htI
  have hq : IsGeodesicOn S C I.carrier q := (hF ⟨p, v.val⟩).2.2.1
  obtain ⟨D, hD⟩ := C0401.normalSystem g C hC R hR F hF p v
  have hbij (a : ℝ) (ha : a ∈ Ioc 0 t) : Function.Bijective (D.A a) :=
    (C0401.shape g C hC R hR F hF p v D hD a ha.1
      ((ENNReal.ofReal_le_ofReal ha.2).trans_lt hcut)).1
  obtain ⟨_, _, hrad, hnormal, htrace⟩ :=
    C0401.shape g C hC R hR F hF p v D hD t htpos hcut
  have hradial (w : TangentSpace S x) : Hess T w = 0 ∧ Hess w T = 0 := hrad w
  have hunit (a : ℝ) (ha : a ∈ Icc 0 t) :
      pairing g (q a).1 (q a).2 (q a).2 = 1 := by
    have hi : tangentNorm g (q 0).1 (q 0).2 = 1 :=
      (congrArg (fun w : Phase S => tangentNorm g w.1 w.2)
        (hF ⟨p, v.val⟩).2.1).trans v.property
    rw [← P202.Geometry.SmoothMetrics.tangentNorm_sq,
      P202.Geometry.GeodesicIVP.speed_is_constant g C hC I q hq (hseg ha) h0, hi, one_pow]
  have hLT : L T = 1 := hunit t ⟨htpos.le, le_rfl⟩
  obtain ⟨_, U, _, _, _, hxU, _, hsmooth, _, hgrad⟩ :=
    PrecutGradient.precut_gradient g C hC F hF p v htpos hcut
  obtain ⟨hdr, hhess, _, _⟩ := LocalScalarCalculus.scalar_identities g C r x (hsmooth x hxU)
  have hd (w : TangentSpace S x) : differentialValue S r x w = L w := by
    rw [← hdr w, hgrad]
  -- Remove the unit radial component. Both forms in the comparison
  -- depend only on the remaining normal vector.
  have hdecomp (w : TangentSpace S x) :
      ∃ z : Euclidean (n - 1),
        Hess w w = (∑ i, shapeOperator D t z i * z i) ∧
        G w w - (differentialValue S r x w)^2 = ∑ i, z i * z i := by
    let W := w + (-L w) • T
    have hTW : L W = 0 := by
      simp only [W, map_add, map_smul, smul_eq_mul, hLT, mul_one, add_neg_cancel]
    have hWT : G W T = 0 := (g.symmetric x W T).trans hTW
    obtain ⟨z, hz⟩ := (hD.2 t htI W).mpr hWT
    have hw : W + L w • T = w := by
      dsimp only [W]
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    refine ⟨z, ?_, ?_⟩
    · calc
        Hess w w = Hess (W + L w • T) (W + L w • T) := by rw [hw]
        _ = Hess W W := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, (hradial W).1, (hradial W).2, (hradial T).1, mul_zero, add_zero]
        _ = ∑ i, shapeOperator D t z i * z i := by
          rw [← hz, hhess, hnormal, hD.1 t htI]
    · have hgram : G w w = G W W + (L w)^2 := by
        calc
          G w w = G (W + L w • T) (W + L w • T) := by rw [hw]
          _ = G W W + (L w)^2 := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hWT, show G T W = 0 from hTW, show G T T = 1 from hLT]
            ring
      rw [hd, hgram, add_sub_cancel_right, ← hz, hD.1 t htI]
  refine ⟨?_, ?_, ?_⟩
  · intro hsec w
    obtain ⟨z, hzw, hgw⟩ := hdecomp w
    change Hess w w ≤ _ * (G w w - (differentialValue S r x w)^2)
    rw [hzw, hgw]
    simpa only [pow_two] using
      UpperShape.shapeOperator_le g hn C hC R hR F hF p v D hD k t ht hseg hbij hsec z
  · intro hsec w
    obtain ⟨z, hzw, hgw⟩ := hdecomp w
    change _ * (G w w - (differentialValue S r x w)^2) ≤ Hess w w
    rw [hzw, hgw]
    exact LowerShape.shape_lower_bound hC hR hF hn D hD ht hseg hbij
      (fun a ha X _ hX => hsec a ha X hX) z
  · intro hRic
    rw [htrace]
    exact (TraceComparison.traceComparison hn g C hC R hR I q hq D k t ht hseg hunit
      (fun a ha => ⟨hD.1 a (hseg ha), hD.2 a (hseg ha)⟩) hbij hRic).2

end Geo0701.C0402
