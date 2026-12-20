import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ModelSymmetries
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.QuadricReflections
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductMetric
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains

set_option autoImplicit false
noncomputable section

namespace Geo0702.Holonomy.ModelSymmetries

open SmoothManifolds (differential differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open P202.ExponentialJacobiData (castTangent)
open P202.SpaceFormData P202.MetricData
open P202.Geometry.ModelPolarDomains (euclidean_contDiff_smooth euclidean_differential_coordinates)
open Specs.Geo0702.Holonomy.Reflection
open Specs.Geo0702.Holonomy.ModelSymmetries
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)

universe u

private theorem apply_castTangent
    {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (f : M → N) (L : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
    {x y : M} (h : x = y) (v : TangentSpace S y) :
    L x ((castTangent S h).symm v) = (castTangent T (congrArg f h)).symm (L y v) := by
  subst y
  rfl

theorem euclideanReflections : EuclideanReflections := by
  intro n A p
  let f : E n → E n := fun q => (2 : ℕ) • p - q
  have hinv : Function.Involutive f := by
    intro x
    change (2 : ℕ) • p - (2 • p - x) = x
    abel
  have hs : IsSmoothMap A.manifold A.manifold f :=
    euclidean_contDiff_smooth A A f (contDiff_const.sub contDiff_id)
  let s : Diffeomorph A.manifold.smoothStructure.val A.manifold.smoothStructure.val :=
    ⟨⟨f, f, hinv, hinv⟩, hs, hs⟩
  have hD (x : E n) (v : TangentSpace A.manifold x) :
      A.coordinates (f x) (differential A.manifold A.manifold f hs x v) =
        -A.coordinates x v := by
    have hd : HasFDerivAt f (-(ContinuousLinearMap.id ℝ (E n))) x := by
      simpa only [f, id_eq] using (hasFDerivAt_id x).const_sub ((2 : ℕ) • p)
    exact euclidean_differential_coordinates A A f hs x _ (differential_spec _ _ f hs x) _ hd v
  have hiso : Specs.Geo0702.Core.Metric.isometryValue A.metric A.metric s := by
    intro x v w
    change pairing A.metric (f x) (differential _ _ f hs x v) (differential _ _ f hs x w) =
      pairing A.metric x v w
    rw [A.metric_standard, A.metric_standard, hD, hD, inner_neg_neg]
  have hfix : f p = p := by
    change (2 : ℕ) • p - p = p
    abel
  have hcenter : HasReflectionCenterValue (S := A.manifold) f p := by
    refine ⟨hfix, ?_⟩
    have heq : differential A.manifold A.manifold f hs p =
        (castTangent A.manifold hfix).symm.toLinearMap.comp
          (LinearMap.lsmul ℝ (TangentSpace A.manifold p) (-1)) := by
      ext v : 1
      apply (A.coordinates (f p)).injective
      change A.coordinates (f p) (differential _ _ f hs p v) =
        A.coordinates (f p) ((castTangent A.manifold hfix).symm ((-1 : ℝ) • v))
      have hcast (x y : E n) (e : x = y) (w : TangentSpace A.manifold y) :
          A.coordinates x ((castTangent A.manifold e).symm w) = A.coordinates y w := by
        subst y
        rfl
      rw [hD, hcast, map_smul, neg_one_smul]
    rw [← heq]
    exact differential_spec _ _ f hs p
  have hr : IsGlobalInvolutiveReflectionValue A.metric p s :=
    ⟨(globalIsometricReflection_iff_center A.metric p s).2 ⟨hiso, hcenter⟩, hinv⟩
  exact ⟨s, fun _ => rfl, hr, fun k hk => (globalReflection_scaleMetric A.metric k hk p s).2.mpr hr⟩

theorem roundSphereReflections : RoundSphereReflections := by
  intro n a ha
  obtain ⟨A, B, hB⟩ := QuadricReflections.sphericalReflections n a ha
  refine ⟨A, B, fun p => ?_⟩
  obtain ⟨s, hs, hformula, _⟩ := hB p
  exact ⟨s, hformula, hs, fun k hk => (globalReflection_scaleMetric B.metric k hk p s).2.mpr hs⟩

theorem hyperboloidReflections : HyperboloidReflections := by
  intro n a ha B p
  obtain ⟨s, hs, hformula, _⟩ := QuadricReflections.hyperbolicReflections ha B p
  exact ⟨s, hformula, hs, fun k hk => (globalReflection_scaleMetric B.metric k hk p s).2.mpr hs⟩

theorem hyperboloidModelsWithReflections : HyperboloidModelsWithReflections := by
  intro n a ha
  obtain ⟨B⟩ := Geo0702.Models.hyperboloid_exists n a ha
  exact ⟨B, hyperboloidReflections ha B⟩

private theorem differential_at_center
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {f : M → M} (hf : IsSmoothMap S S f) {p : M} (e : f p = p)
    (hc : HasReflectionCenterValue (S := S) f p) (v : TangentSpace S p) :
    differential S S f hf p v = (castTangent S e).symm (-v) := by
  obtain ⟨h, hL⟩ := hc
  obtain ⟨_, _, unique⟩ := SmoothManifolds.differential_exists S S f hf p
  have heq := (unique _ (differential_spec S S f hf p)).trans (unique _ hL).symm
  have hv := LinearMap.congr_fun heq v
  change differential S S f hf p v = (castTangent S h).symm ((-1 : ℝ) • v) at hv
  rw [neg_one_smul ℝ v] at hv
  exact hv

set_option maxHeartbeats 700000 in
theorem productReflections : ProductReflections.{u} := by
  intro n m M N _ _ S T P hP g h G hG p q s t hs ht
  let f : M × N → M × N := fun z => (s.toEquiv z.1, t.toEquiv z.2)
  let e : (M × N) ≃ (M × N) := s.toEquiv.prodCongr t.toEquiv
  have hf₁ : IsSmoothMap P S (s.toEquiv ∘ Prod.fst) :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hP.1.1 s.contDiff_toFun
  have hf₂ : IsSmoothMap P T (t.toEquiv ∘ Prod.snd) :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 _ _ hP.1.2.1 t.contDiff_toFun
  obtain ⟨hf, hpair⟩ :=
    Geo06.ProductTangentSpaces.differential_pair S T P P hP _ _ hf₁ hf₂
  have hrInv : IsSmoothMap P P e.symm := (hP.1.2.2 P e.symm).mpr
    ⟨SmoothManifolds.manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hP.1.1 s.contDiff_invFun,
      SmoothManifolds.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 _ _ hP.1.2.1 t.contDiff_invFun⟩
  let r : Diffeomorph P.smoothStructure.val P.smoothStructure.val := ⟨e, hf, hrInv⟩
  let D₁ := differential P S Prod.fst hP.1.1
  let D₂ := differential P T Prod.snd hP.1.2.1
  let Dr := differential P P f hf
  let Ds := differential S S s.toEquiv s.contDiff_toFun
  let Dt := differential T T t.toEquiv t.contDiff_toFun
  have hD (z : M × N) (v : TangentSpace P z) :
      (D₁ (f z) (Dr z v), D₂ (f z) (Dr z v)) =
        (Ds z.1 (D₁ z v), Dt z.2 (D₂ z v)) := by
    obtain ⟨_, h₁⟩ := Geo06.TangentDifferential.differential_comp_eq
      P S S Prod.fst s.toEquiv hP.1.1 s.contDiff_toFun z
    obtain ⟨_, h₂⟩ := Geo06.TangentDifferential.differential_comp_eq
      P T T Prod.snd t.toEquiv hP.1.2.1 t.contDiff_toFun z
    exact (LinearMap.congr_fun (hpair z) v).trans
      (Prod.ext (LinearMap.congr_fun h₁ v) (LinearMap.congr_fun h₂ v))
  have hD₁ (z : M × N) (v : TangentSpace P z) :
      D₁ (f z) (Dr z v) = Ds z.1 (D₁ z v) := congrArg Prod.fst (hD z v)
  have hD₂ (z : M × N) (v : TangentSpace P z) :
      D₂ (f z) (Dr z v) = Dt z.2 (D₂ z v) := congrArg Prod.snd (hD z v)
  have hiso : Specs.Geo0702.Core.Metric.isometryValue G G r := by
    intro z v w
    change pairing G (f z) (Dr z v) (Dr z w) = pairing G z v w
    rw [hG (f z), hG z]
    change pairing g (s.toEquiv z.1) (D₁ (f z) (Dr z v)) (D₁ (f z) (Dr z w)) +
      pairing h (t.toEquiv z.2) (D₂ (f z) (Dr z v)) (D₂ (f z) (Dr z w)) =
      pairing g z.1 (D₁ z v) (D₁ z w) + pairing h z.2 (D₂ z v) (D₂ z w)
    rw [hD₁, hD₁, hD₂, hD₂]
    exact congrArg₂ (· + ·) (hs.1 z.1 (D₁ z v) (D₁ z w)) (ht.1 z.2 (D₂ z v) (D₂ z w))
  obtain ⟨hp, _⟩ := hs.2.1
  obtain ⟨hq, _⟩ := ht.2.1
  have hfix : f (p, q) = (p, q) := Prod.ext hp hq
  have hcenter : HasReflectionCenterValue (S := P) f (p, q) := by
    refine ⟨hfix, ?_⟩
    have hneg (v : TangentSpace P (p, q)) :
        Dr (p, q) v = (castTangent P hfix).symm (-v) := by
      obtain ⟨L, hL⟩ := Geo06.ProductTangentSpaces.differential_product S T P hP (f (p, q))
      apply L.injective
      change L.toLinearMap _ = L.toLinearMap _
      rw [hL]
      change (D₁ _ (Dr _ v), D₂ _ (Dr _ v)) =
        (D₁ _ ((castTangent P hfix).symm (-v)), D₂ _ ((castTangent P hfix).symm (-v)))
      rw [hD, apply_castTangent Prod.fst D₁ hfix, apply_castTangent Prod.snd D₂ hfix]
      rw [map_neg (D₁ (p, q)) v, map_neg (D₂ (p, q)) v]
      exact Prod.ext
        (differential_at_center s.contDiff_toFun hp hs.2.1 (D₁ (p, q) v))
        (differential_at_center t.contDiff_toFun hq ht.2.1 (D₂ (p, q) v))
    have hlinear : Dr (p, q) =
        (castTangent P hfix).symm.toLinearMap.comp (LinearMap.lsmul ℝ (TangentSpace P (p, q)) (-1)) := by
      apply LinearMap.ext
      intro v
      change Dr (p, q) v = (castTangent P hfix).symm ((-1 : ℝ) • v)
      rw [neg_one_smul ℝ v]
      exact hneg v
    rw [← hlinear]
    exact differential_spec P P f hf (p, q)
  refine ⟨r, fun _ => rfl, (globalIsometricReflection_iff_center G (p, q) r).mpr ⟨hiso, hcenter⟩, ?_⟩
  intro hss htt z
  exact Prod.ext (hss z.1) (htt z.2)

end Geo0702.Holonomy.ModelSymmetries
