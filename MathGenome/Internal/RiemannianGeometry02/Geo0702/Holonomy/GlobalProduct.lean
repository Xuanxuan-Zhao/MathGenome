import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.JointMap
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductComplete
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OneSheet
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.GlobalProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Holonomy.GlobalProduct

open SmoothManifolds (differential differential_exists differential_spec differential_comp
  manifoldContDiffAt_comp tangent_dimension)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.LeafData
open Geo0701.Specs.UniversalDeck (Total projection)
open P202.MetricData P202.CompletenessData
open P202.Geometry.KillingHopf (riemannianIsometry_of_homeomorph_over localIsometry_id
  localIsometry_of_homeomorph_over localIsometry_comp)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open Specs.Geo0702.Holonomy.LeafContinuation (MarkedLeaf)
open Specs.Geo0702.Holonomy.GlobalProduct

open private cover_complete mk_coverPathClass from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.JointMap

universe u

attribute [local instance] leafTopology

section Isometries

variable {n m d : ℕ} {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {S : SmoothManifold n .euclidean X}
  {T : SmoothManifold m .euclidean Y} {U : SmoothManifold d .euclidean Z}

/-- Work in the original atlases when composing smooth maps. -/
private theorem smoothComp {f : X → Y} {s : Y → Z}
    (hf : IsSmoothMap S T f) (hs : IsSmoothMap T U s) :
    IsSmoothMap S U (s ∘ f) :=
  fun x => manifoldContDiffAt_comp T.smoothStructure.property.1.1 (hf x) (hs (f x))

private theorem differentialComp {f : X → Y} {s : Y → Z}
    (hf : IsSmoothMap S T f) (hs : IsSmoothMap T U s)
    (hh : IsSmoothMap S U (s ∘ f)) (x : X) :
    differential S U (s ∘ f) hh x =
      (differential T U s hs (f x)).comp (differential S T f hf x) :=
  (differential_exists S U (s ∘ f) hh x).unique (differential_spec S U _ hh x)
    (differential_comp S T U f s hf hs x _ _
      (differential_spec S T f hf x) (differential_spec T U s hs (f x)))

private theorem differential_range_comp {f : X → Y} {s : Y → Z}
    (hf : SmoothManifolds.TensorData.IsLocalDiffeomorphism S T f)
    (hs : IsSmoothMap T U s) (hh : IsSmoothMap S U (s ∘ f)) (x : X) :
    LinearMap.range (differential S U (s ∘ f) hh x) =
      LinearMap.range (differential T U s hs (f x)) := by
  obtain ⟨J, hJ⟩ := SmoothManifolds.Tensors.local_diffeomorphism_differential S T f hf
  have he : differential S T f hf.1 x = (J x).toLinearMap :=
    (differential_exists S T f hf.1 x).unique (differential_spec S T f hf.1 x) (hJ x)
  rw [differentialComp hf.1 hs hh x, he, LinearMap.range_comp_of_range_eq_top _ (J x).range]

private theorem dimension_eq {f : X → Y}
    (hf : SmoothManifolds.TensorData.IsLocalDiffeomorphism S T f) (x : X) : n = m := by
  obtain ⟨J, _⟩ := SmoothManifolds.Tensors.local_diffeomorphism_differential S T f hf
  exact (tangent_dimension S x).2.symm.trans
    ((J x).finrank_eq.trans (tangent_dimension T (f x)).2)

private theorem globalIsometry_of_local [ConnectedSpace X] [ConnectedSpace Y]
    {g : RiemannianMetric S} {h : RiemannianMetric T} (e : X ≃ₜ Y)
    (he : IsLocalIsometry g h e) : GlobalIsometry g h e := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hd := dimension_eq he.1 x
  subst m
  exact riemannianIsometry_of_homeomorph_over g h h he (localIsometry_id h) e (fun _ => rfl)

private theorem localIsometry_comp_homeomorph [Nonempty X]
    {g : RiemannianMetric S} {h : RiemannianMetric T} {j : RiemannianMetric U}
    (e : X ≃ₜ Y) (e' : Y ≃ₜ Z) (he : IsLocalIsometry g h e)
    (he' : IsLocalIsometry h j e') : IsLocalIsometry g j (e.trans e') := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h₁ := dimension_eq he.1 x
  have h₂ := dimension_eq he'.1 (e x)
  subst m
  subst d
  exact localIsometry_comp g h j he he'

private theorem localIsometry_inverse {g : RiemannianMetric S} {h : RiemannianMetric T}
    (e : X ≃ₜ Y) (he : IsLocalIsometry g h e) (x : X) :
    IsLocalIsometry h g e.symm := by
  have hd := dimension_eq he.1 x
  subst m
  exact (localIsometry_of_homeomorph_over h g h (localIsometry_id h) he e.symm
    e.apply_symm_apply).1

private theorem covering_isometry [ConnectedSpace X] [ConnectedSpace Y]
    {g : RiemannianMetric S} {h : RiemannianMetric T} (f : X → Y)
    (hf : IsLocalIsometry g h f) (hc : IsCoveringMap f) (hb : Function.Bijective f) :
    ∃ e : X ≃ₜ Y, (∀ x, e x = f x) ∧ GlobalIsometry g h e := by
  let e := (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hc.continuous hc.isOpenMap
  exact ⟨e, fun _ => rfl, globalIsometry_of_local e hf⟩

end Isometries

private theorem product_isometry {k l : ℕ} {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {U : SmoothManifold k .euclidean X} {V : SmoothManifold l .euclidean Y}
    {U' : SmoothManifold k .euclidean X'} {V' : SmoothManifold l .euclidean Y'}
    {T : SmoothManifold (k + l) .euclidean (X × Y)}
    {P : SmoothManifold (k + l) .euclidean (X' × Y')}
    (hT : IsOrdinaryProduct U V T) (hP : IsOrdinaryProduct U' V' P)
    {g : RiemannianMetric U} {h : RiemannianMetric V}
    {g' : RiemannianMetric U'} {h' : RiemannianMetric V'}
    {G : RiemannianMetric T} {H : RiemannianMetric P}
    (hG : HasProductPairing hT g h G) (hH : HasProductPairing hP g' h' H)
    (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y')
    (he₁ : P202.KillingHopfData.IsRiemannianIsometry g g' e₁)
    (he₂ : P202.KillingHopfData.IsRiemannianIsometry h h' e₂) :
    IsLocalIsometry G H (e₁.prodCongr e₂) := by
  let e := e₁.prodCongr e₂
  have he : IsSmoothMap T P e := (hP.1.2.2 T e).mpr
    ⟨smoothComp (f := Prod.fst) (s := e₁) hT.1.1 he₁.1.1.1,
      smoothComp (f := Prod.snd) (s := e₂) hT.1.2.1 he₂.1.1.1⟩
  have hei : IsSmoothMap P T e.symm := (hT.1.2.2 P e.symm).mpr
    ⟨smoothComp (f := Prod.fst) (s := e₁.symm) hP.1.1 he₁.2.1,
      smoothComp (f := Prod.snd) (s := e₂.symm) hP.1.2.1 he₂.2.1⟩
  have hlocal : SmoothManifolds.TensorData.IsLocalDiffeomorphism T P e :=
    ⟨he, fun x => ⟨e.symm, hei (e x), e.symm_apply_apply x,
      Filter.Eventually.of_forall e.symm_apply_apply,
      Filter.Eventually.of_forall e.apply_symm_apply⟩⟩
  let D := differential T P e he
  refine ⟨hlocal, D, differential_spec T P e he, ?_⟩
  intro p v w
  have hfst (z : TangentSpace T p) :
      differential P U' Prod.fst hP.1.1 (e p) (D p z) =
        differential U U' e₁ he₁.1.1.1 p.1 (differential T U Prod.fst hT.1.1 p z) := by
    let hc := smoothComp he hP.1.1
    calc
      _ = differential T U' (Prod.fst ∘ e) hc p z :=
        (congrArg (fun L => L z) (differentialComp he hP.1.1 hc p)).symm
      _ = _ := congrArg (fun L => L z) (differentialComp hT.1.1 he₁.1.1.1 hc p)
  have hsnd (z : TangentSpace T p) :
      differential P V' Prod.snd hP.1.2.1 (e p) (D p z) =
        differential V V' e₂ he₂.1.1.1 p.2 (differential T V Prod.snd hT.1.2.1 p z) := by
    let hc := smoothComp he hP.1.2.1
    calc
      _ = differential T V' (Prod.snd ∘ e) hc p z :=
        (congrArg (fun L => L z) (differentialComp he hP.1.2.1 hc p)).symm
      _ = _ := congrArg (fun L => L z) (differentialComp hT.1.2.1 he₂.1.1.1 hc p)
  obtain ⟨D₁, hD₁, hm₁⟩ := he₁.1.2
  obtain ⟨D₂, hD₂, hm₂⟩ := he₂.1.2
  have h₁ : differential U U' e₁ he₁.1.1.1 p.1 = D₁ p.1 :=
    (differential_exists U U' e₁ he₁.1.1.1 p.1).unique
      (differential_spec U U' _ _ _) (hD₁ _)
  have h₂ : differential V V' e₂ he₂.1.1.1 p.2 = D₂ p.2 :=
    (differential_exists V V' e₂ he₂.1.1.1 p.2).unique
      (differential_spec V V' _ _ _) (hD₂ _)
  change pairing H (e p) (D p v) (D p w) = pairing G p v w
  rw [hH, hG, hfst, hfst, hsnd, hsnd, h₁, h₂]
  exact congrArg₂ (· + ·) (hm₁ p.1 _ _) (hm₂ p.2 _ _)

private theorem descend_distributions {n k l : ℕ} {X Y X' Y' M : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {U : SmoothManifold k .euclidean X} {V : SmoothManifold l .euclidean Y}
    {U' : SmoothManifold k .euclidean X'} {V' : SmoothManifold l .euclidean Y'}
    {P : SmoothManifold (k + l) .euclidean (X' × Y')}
    (hP : IsOrdinaryProduct U' V' P)
    {E : BundleData.SmoothSubbundle (P202.ConnectionData.tangentBundle S) k}
    {F : BundleData.SmoothSubbundle (P202.ConnectionData.tangentBundle S) l}
    {ψ : X × Y → M} {φ : X' × Y' → M}
    (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y')
    (he₁ : SmoothManifolds.TensorData.IsLocalDiffeomorphism U U' e₁)
    (he₂ : SmoothManifolds.TensorData.IsLocalDiffeomorphism V V' e₂)
    (hφ : IsSmoothMap P S φ)
    (hcomm : ∀ a b, φ (e₁ a, e₂ b) = ψ (a, b))
    (hψ : PreservesDistributions E F U V ψ) : PreservesDistributions E F U' V' φ := by
  intro x y
  obtain ⟨a, rfl⟩ := e₁.surjective x
  obtain ⟨b, rfl⟩ := e₂.surjective y
  obtain ⟨hi, hj, _, _, _, _⟩ := ProductMetric.factorInjections hP (e₁ a) (e₂ b)
  let φ₁ := fun z => φ (z, e₂ b)
  let φ₂ := fun z => φ (e₁ a, z)
  have hφ₁ : IsSmoothMap U' S φ₁ := smoothComp hi hφ
  have hφ₂ : IsSmoothMap V' S φ₂ := smoothComp hj hφ
  obtain ⟨hψ₁, hψ₂, hr₁, hr₂⟩ := hψ a b
  refine ⟨hφ₁, hφ₂, ?_, ?_⟩
  · have descend : ∀ f (hf : IsSmoothMap U S f), f = φ₁ ∘ e₁ →
        LinearMap.range (differential U S f hf a) = E.fiber (f a) →
        LinearMap.range (differential U' S φ₁ hφ₁ (e₁ a)) = E.fiber (φ₁ (e₁ a)) := by
      intro f hf h hr
      subst f
      exact (differential_range_comp he₁ hφ₁ hf a).symm.trans hr
    exact descend _ hψ₁ (funext fun z => (hcomm z b).symm) hr₁
  · have descend : ∀ f (hf : IsSmoothMap V S f), f = φ₂ ∘ e₂ →
        LinearMap.range (differential V S f hf b) = F.fiber (f b) →
        LinearMap.range (differential V' S φ₂ hφ₂ (e₂ b)) = F.fiber (φ₂ (e₂ b)) := by
      intro f hf h hr
      subst f
      exact (differential_range_comp he₂ hφ₂ hf b).symm.trans hr
    exact descend _ hψ₂ (funext fun z => (hcomm a z).symm) hr₂

set_option maxHeartbeats 1800000 in
theorem globalProduct : GlobalProductStatement.{u} := by
  intro n k l M _ _ _ S g hg E F hsplit hE hF A D hA hD p R first
  let L := first R.point
  let _ : ConnectedSpace (leafSet A k R.point.val) := L.connected
  let _ : ConnectedSpace (leafSet D l p) := R.connected
  have hLcover := UniversalCover.smoothCover L.leaf L.point
  have hRcover := UniversalCover.smoothCover R.leaf R.point
  let _ : SimplyConnectedSpace L.Space := hLcover.1
  let _ : SimplyConnectedSpace R.Space := hRcover.1
  obtain ⟨B, hB⟩ := JointMap.continuation_exists hg hsplit hE hF hA hD R first
  obtain ⟨T, hT, _, G, hG⟩ := ProductMetric.exists_product L.coverMetric R.coverMetric
    (SmoothManifolds.intrinsicBoundary_euclidean L.cover)
    (SmoothManifolds.intrinsicBoundary_euclidean R.cover)
  have hTc := (Geo0702.product_complete hT hG (cover_complete hg hE hA L)
    (cover_complete hg hF hD R)).2
  obtain ⟨f, hfJoint, hf, hf₁, hf₂, hslices⟩ :=
    JointMap.jointMap g hg E F hsplit hE hF A D hA hD p R first B hB T hT G hG
  obtain ⟨hcov, hsurj, _⟩ := Geo0702.completeLocalIsometry hf hTc
  let _ := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  obtain ⟨ψ, hψf, _⟩ := Geo0702.Holonomy.oneSheet f hcov hsurj
  have hfeq : f = (ψ : L.Space × R.Space → M) := (funext hψf).symm
  subst f
  have hψ := globalIsometry_of_local ψ hf
  have hp₁ : Function.Injective (projection L.point) := by
    intro a a' ha
    have h : ψ (a, R.mark) = ψ (a', R.mark) := by
      rw [hf₁, hf₁]
      exact congrArg Subtype.val ha
    exact congrArg Prod.fst (ψ.injective h)
  have hp₂ : Function.Injective (projection R.point) := by
    intro b b' hb
    have h : ψ (L.mark, b) = ψ (L.mark, b') := by
      rw [hf₂, hf₂]
      exact congrArg Subtype.val hb
    exact congrArg Prod.snd (ψ.injective h)
  obtain ⟨e₁, he₁p, he₁⟩ :=
    covering_isometry _ L.coverIsometry L.covering.1 ⟨hp₁, hLcover.2.1⟩
  obtain ⟨e₂, he₂p, he₂⟩ :=
    covering_isometry _ R.coverIsometry R.covering.1 ⟨hp₂, hRcover.2.1⟩
  obtain ⟨P, hP, _, H, hH⟩ := ProductMetric.exists_product L.metric R.metric
    (SmoothManifolds.intrinsicBoundary_euclidean L.leaf)
    (SmoothManifolds.intrinsicBoundary_euclidean R.leaf)
  let e := e₁.prodCongr e₂
  have he := product_isometry hT hP hG hH e₁ e₂ he₁ he₂
  let φ := e.symm.trans ψ
  have hφ := globalIsometry_of_local φ
    (localIsometry_comp_homeomorph e.symm ψ (localIsometry_inverse e he (L.mark, R.mark)) hf)
  have hcomm (a : L.Space) (b : R.Space) : φ (e₁ a, e₂ b) = ψ (a, b) :=
    congrArg ψ (e.symm_apply_apply (a, b))
  have hdesc (a : L.Space) (b : R.Space) :
      φ (projection L.point a, projection R.point b) = ψ (a, b) := by
    rw [← he₁p a, ← he₂p b]
    exact hcomm a b
  refine ⟨B, hB, T, hT, G, hG, ψ, hfJoint, hcov, hsurj, hψ, hf₁, hf₂,
    e₁, e₂, he₁p, he₂p, he₁, he₂, P, hP, H, hH, φ, hφ, hdesc, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := hLcover.2.1 x
    exact (hdesc a R.mark).trans (hf₁ a)
  · intro y
    obtain ⟨b, rfl⟩ := hRcover.2.1 y
    exact (hdesc L.mark b).trans (hf₂ b)
  apply descend_distributions hP e₁ e₂ he₁.1.1 he₂.1.1 hφ.1.1.1 hcomm
  intro a b
  rw [← mk_coverPathClass b]
  obtain ⟨_, _, _, _, _, hall⟩ := hslices (TransverseTransport.coverPathClass b)
  obtain ⟨hi, hj, _, hr₁, hr₂, _⟩ := hall a
  have hi' := smoothComp hi hf.1.1
  have hj' := smoothComp hj hf.1.1
  exact ⟨hi', hj',
    (congrArg LinearMap.range (differentialComp hi hf.1.1 hi' a)).trans hr₁,
    (congrArg LinearMap.range (differentialComp hj hf.1.1 hj' _)).trans hr₂⟩

end Geo0702.Holonomy.GlobalProduct
