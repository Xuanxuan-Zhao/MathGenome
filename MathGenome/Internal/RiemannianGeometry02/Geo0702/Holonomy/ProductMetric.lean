import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductMetric
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OpenMetric
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Holonomy.ProductMetric

open SmoothManifolds (ModelKind differential differential_spec)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.FrameData SmoothManifolds.BundleOperationsData
open P202.MetricData P202.Geometry.SmoothMetrics
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Holonomy.ProductMetric

universe u

private theorem projectionPairing_smoothAt
    {d n : ℕ} {c a : ModelKind} {X M : Type u}
    [TopologicalSpace X] [TopologicalSpace M]
    {R : SmoothManifold d c X} {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (f : X → M) (hf : IsSmoothMap R S f)
    (i : TangentIndex R) (j k : Fin d) (p : X)
    (hp : p ∈ (tangentRealization R).space.bundle.baseSet i) :
    VectorSmoothAt R.smoothStructure.val
      (fun q => pullbackForm g f (differential R S f hf) q
        (((tangentRealization R).space.bundle.trivialization i).symm q (Pi.single j 1))
        (((tangentRealization R).space.bundle.trivialization i).symm q (Pi.single k 1))) p := by
  let B := (tangentRealization R).space.bundle
  let v (q : X) := (B.trivialization i).symm q (Pi.single j 1)
  let w (q : X) := (B.trivialization i).symm q (Pi.single k 1)
  let L := differential R S f hf
  have hL := differential_totalMap_smooth f hf L (differential_spec R S f hf)
  exact metric_pairing_smoothAt R (tangentRealization S).space.bundle g f
    (fun q => L q (v q)) (fun q => L q (w q)) p (hf p)
    (SmoothManifolds.manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
      (localFrame_smoothAt i j p hp) (hL ⟨p, v p⟩))
    (SmoothManifolds.manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
      (localFrame_smoothAt i k p hp) (hL ⟨p, w p⟩))

theorem exists_productMetric : MetricExists.{u} := by
  intro n m a b k M N _ _ S T P hP g h
  let L := differential P S Prod.fst hP.1.1
  let K := differential P T Prod.snd hP.1.2.1
  let G : RiemannianMetric P :=
    { form := fun p => pullbackForm g Prod.fst L p + pullbackForm h Prod.snd K p
      symmetric := by
        intro p v w
        change pairing g p.1 (L p v) (L p w) + pairing h p.2 (K p v) (K p w) = _
        exact congrArg₂ (· + ·) (g.symmetric p.1 (L p v) (L p w))
          (h.symmetric p.2 (K p v) (K p w))
      positive := by
        intro p v hv
        change 0 < pairing g p.1 (L p v) (L p v) + pairing h p.2 (K p v) (K p v)
        obtain ⟨E, hE⟩ := Geo06.ProductTangentSpaces.differential_product S T P hP p
        by_cases hL : L p v = 0
        · have hK : K p v ≠ 0 := by
            intro hK
            apply hv
            apply E.injective
            change E.toLinearMap v = E.toLinearMap 0
            rw [hE, map_zero]
            exact Prod.ext hL hK
          exact add_pos_of_nonneg_of_pos (pairing_self_nonneg g p.1 (L p v))
            (h.positive p.2 _ hK)
        · exact add_pos_of_pos_of_nonneg (g.positive p.1 _ hL)
            (pairing_self_nonneg h p.2 (K p v))
      smooth := by
        intro i j l p hp
        have h₁ := projectionPairing_smoothAt g Prod.fst hP.1.1 i j l p hp
        have h₂ := projectionPairing_smoothAt h Prod.snd hP.1.2.1 i j l p hp
        exact (h₁.prod h₂).postcomp (contDiff_fst.add contDiff_snd) }
  exact ⟨G, fun _ _ _ => rfl⟩

theorem exists_product : ProductExists.{u} := by
  intro n m a b M N _ _ S T g h hS hT
  obtain ⟨E, F, hSE, hES, hTF, hFT, C, P, hA, hMax, hBoundary, hMaps⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_boundaryless.{u,u,u} S T hS hT
  have hP : IsOrdinaryProduct S T P :=
    ⟨hMaps, Or.inr ⟨hS, hT, rfl, E, F, hSE, hES, hTF, hFT, C, hA, hMax⟩⟩
  exact ⟨P, hP, hBoundary, exists_productMetric hP g h⟩

theorem exists_openProduct : OpenProductExists.{u} := by
  intro n m M N _ _ S T g h U V hU hV
  obtain ⟨R⟩ := Geo0701.OpenMetric.restrictedMetric_exists g U hU
  obtain ⟨Q⟩ := Geo0701.OpenMetric.restrictedMetric_exists h V hV
  obtain ⟨P, hP, hBoundary, G, hG⟩ := exists_product R.metric Q.metric
    (SmoothManifolds.intrinsicBoundary_euclidean R.manifold)
    (SmoothManifolds.intrinsicBoundary_euclidean Q.manifold)
  exact ⟨R, Q, P, hP, hBoundary, G, hG⟩

open private smoothConstant differentialConstant from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces

theorem factorInjections : FactorInjections.{u} := by
  intro n m a b k M N _ _ S T P hP x y
  obtain ⟨hS, hIdS⟩ := Geo06.TangentDifferential.differential_id_eq S x
  obtain ⟨hT, hIdT⟩ := Geo06.TangentDifferential.differential_id_eq T y
  have hY := smoothConstant S T y
  have hX := smoothConstant T S x
  have hConstY := differentialConstant Geo06.TangentDifferential.differential_germ_formula
    S T y x hY
  have hConstX := differentialConstant Geo06.TangentDifferential.differential_germ_formula
    T S x y hX
  obtain ⟨hi, hDi⟩ :=
    Geo06.ProductTangentSpaces.differential_pair S T S P hP id (fun _ => y) hS hY
  obtain ⟨hj, hDj⟩ :=
    Geo06.ProductTangentSpaces.differential_pair S T T P hP (fun _ => x) id hX hT
  obtain ⟨E, hE⟩ := Geo06.ProductTangentSpaces.differential_product S T P hP (x, y)
  refine ⟨hi, hj, E, hE, ?_, ?_⟩
  · intro v
    change E.toLinearMap _ = _
    rw [hE]
    have he := LinearMap.congr_fun (hDi x) v
    rw [hIdS, hConstY] at he
    exact he
  · intro w
    change E.toLinearMap _ = _
    rw [hE]
    have he := LinearMap.congr_fun (hDj y) w
    rw [hIdT, hConstX] at he
    exact he

end Geo0702.Holonomy.ProductMetric
