import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafShift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Rigidity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PathReplacements
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafContinuation
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Holonomy.LeafContinuation

open Set Filter unitInterval
open scoped Topology
open SmoothManifolds (differential differential_exists differential_spec differential_comp)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.LeafData SmoothManifolds.CoveringData
  SmoothManifolds.MaximalFlowData SmoothManifolds.PathIntegrationData
open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open P202.MetricData P202.ConnectionData P202.CompletenessData P202.GeodesicData
  P202.ExponentialJacobiData P202.KillingHopfData P202.LocalDevelopmentData
open P202.Geometry.KillingHopf (localIsometry_id localIsometry_comp localIsometryOn_univ_iff)
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open Specs.Geo0702.Holonomy.LeafContinuation
open Specs.Geo0702.Holonomy.LeafShift
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.PathReplacements (AffinePath BrokenPath)
open Specs.Geo0702.Holonomy.TransverseTransport (IsImagePath)
open TransverseTransport (imagePath imagePath_spec)

open private leaf_differential_range from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafCompleteness
open private unitParameter_unit from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
open private terminal_rectangle castTangent_trans isometric_linearMap_injective from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafShift
open private exists_smoothRepresentative imagePath_toPath smoothPath_affine
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.TransverseTransport
open private castTangent_eq_fiberCast castTangent_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle

universe u

attribute [local instance] leafTopology

section Differential

variable {k : ℕ} {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {T : SmoothManifold k .euclidean X} {U : SmoothManifold k .euclidean Y}
  {V : SmoothManifold k .euclidean Z}

/-- The differential between the two marked tangent fibers of a pointed map. -/
def markedDifferential {f : X → Y} (hf : IsSmoothMap T U f)
    {a : X} {b : Y} (e : f a = b) : TangentSpace T a →ₗ[ℝ] TangentSpace U b :=
  (castTangent U e).toLinearMap.comp (differential T U f hf a)

private theorem cast_differential {m : ℕ} {W : SmoothManifold m .euclidean Y}
    {f : X → Y} (hf : IsSmoothMap T W f)
    {a b : X} (e : a = b) (v : TangentSpace T a) :
    castTangent W (congrArg f e) (differential T W f hf a v) =
      differential T W f hf b (castTangent T e v) := by
  subst b
  rfl

private theorem markedDifferential_comp {f : X → Y} {j : Y → Z}
    (hf : IsSmoothMap T U f) (hj : IsSmoothMap U V j)
    (hc : IsSmoothMap T V (j ∘ f)) {a : X} {b : Y} {c : Z}
    (ef : f a = b) (ej : j b = c) (w : TangentSpace T a) :
    markedDifferential hc (show (j ∘ f) a = c from (congrArg j ef).trans ej) w =
      markedDifferential hj ej (markedDifferential hf ef w) := by
  subst b
  subst c
  obtain ⟨L, _, hL⟩ := differential_exists T V (j ∘ f) hc a
  have hd := differential_comp T U V f j hf hj a _ _
    (differential_spec T U f hf a) (differential_spec U V j hj (f a))
  rw [markedDifferential, LinearMap.comp_apply,
    hL _ (differential_spec T V _ hc a), ← hL _ hd]
  rfl

private theorem centerData_of_marked {f : X → Y} (hf : IsSmoothMap T U f)
    {a : X} {b : Y} (e : f a = b)
    (J : TangentSpace T a ≃ₗ[ℝ] TangentSpace U b)
    (hJ : markedDifferential hf e = J.toLinearMap) :
    HasCenterData (S := T) (T := U) f a b J := by
  subst b
  refine ⟨rfl, ?_⟩
  have hd : differential T U f hf a = J.toLinearMap := by
    simpa [markedDifferential, castTangent] using hJ
  simpa [castTangent, ← hd] using differential_spec T U f hf a

end Differential

section MarkedLeaf

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {E : BundleData.SmoothSubbundle (tangentBundle S) k}
  {F : BundleData.SmoothSubbundle (tangentBundle S) l}
  {A D : Set (ModelChart n .euclidean M)}

private theorem differential_postcompose_eq {k' m : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {U : SmoothManifold k' .euclidean X} {V : SmoothManifold m .euclidean Y}
    {i : X → Y} {j : Y → M}
    (hi : IsSmoothMap U V i) (hj : IsSmoothMap V S j) (hc : IsSmoothMap U S (j ∘ i))
    (x : X) (w : TangentSpace U x) :
    differential U S (j ∘ i) hc x w =
      differential V S j hj (i x) (differential U V i hi x w) := by
  obtain ⟨L, _, hL⟩ := differential_exists U S (j ∘ i) hc x
  have hd := differential_comp U V S i j hi hj x _ _
    (differential_spec U V i hi x) (differential_spec V S j hj (i x))
  rw [hL _ (differential_spec U S _ hc x), ← hL _ hd]
  rfl

private theorem MarkedLeaf.tangentAtMark_formula {x : M} (L : MarkedLeaf g E A x)
    (w : TangentSpace L.cover L.mark) :
    L.tangentAtMark w = castTangent S L.point_val
      (differential L.leaf S Subtype.val L.integral.1 L.point
        (differential L.cover L.leaf (projection L.point) L.covering.2.1 L.mark w)) := by
  unfold MarkedLeaf.tangentAtMark
  rw [LinearMap.comp_apply]
  exact congrArg (castTangent S L.point_val)
    (differential_postcompose_eq L.covering.2.1 L.integral.1 L.ambient_smooth L.mark w)

private theorem MarkedLeaf.tangentAtMark_mem {x : M} (L : MarkedLeaf g E A x)
    (w : TangentSpace L.cover L.mark) : L.tangentAtMark w ∈ E.fiber x := by
  rw [MarkedLeaf.tangentAtMark_formula, castTangent_mem]
  rw [← leaf_differential_range L.integral L.integral.1]
  exact LinearMap.mem_range_self _ _

private theorem MarkedLeaf.tangentAtMark_injective {x : M} (L : MarkedLeaf g E A x) :
    Function.Injective L.tangentAtMark := by
  intro v w heq
  rw [MarkedLeaf.tangentAtMark_formula, MarkedLeaf.tangentAtMark_formula] at heq
  have h₁ := (castTangent S L.point_val).injective heq
  have h₂ := SmoothManifolds.GlobalLeaves.differential_injective L.leaf S Subtype.val
    L.integral.1 L.integral.2.1 L.point _ (differential_spec L.leaf S _ L.integral.1 L.point) h₁
  obtain ⟨K, hK, hmet⟩ := L.coverIsometry.2
  obtain ⟨J, _, hJ⟩ := differential_exists L.cover L.leaf (projection L.point)
    L.covering.2.1 L.mark
  have hK' := (hJ _ (differential_spec L.cover L.leaf _ L.covering.2.1 L.mark)).trans
    (hJ _ (hK L.mark)).symm
  rw [hK'] at h₂
  exact isometric_linearMap_injective L.coverMetric L.metric L.mark (projection L.point L.mark)
    (K L.mark) (hmet L.mark) h₂

/-- Ambient marked differentials determine based isometries of the leaf covers. -/
theorem basedIsometry_eq_of_markedDifferential {x y : M} (L : MarkedLeaf g E A x) (K : MarkedLeaf g E A y)
    (f j : L.Space ≃ₜ K.Space)
    (hf : P202.KillingHopfData.IsRiemannianIsometry L.coverMetric K.coverMetric f)
    (hj : P202.KillingHopfData.IsRiemannianIsometry L.coverMetric K.coverMetric j)
    (ef : f L.mark = K.mark) (ej : j L.mark = K.mark)
    (hd : ∀ w, K.tangentAtMark (markedDifferential hf.1.1.1 ef w) =
      K.tangentAtMark (markedDifferential hj.1.1.1 ej w)) : f = j := by
  have : ConnectedSpace (leafSet A k x) := L.connected
  have : SimplyConnectedSpace L.Space := (UniversalCover.smoothCover L.leaf L.point).1
  have hfOn := (localIsometryOn_univ_iff L.coverMetric K.coverMetric f).mpr hf.1
  have hjOn := (localIsometryOn_univ_iff L.coverMetric K.coverMetric j).mpr hj.1
  obtain ⟨J, _, hJ⟩ := P202.Geometry.LocalSpaceFormDevelopment.center_data_exists
    L.coverMetric K.coverMetric f univ hfOn L.mark (mem_univ _)
  obtain ⟨e, hD⟩ := hJ
  have e' : f L.mark = K.mark := ef
  let A := J.trans (castTangent K.cover e')
  have hA : markedDifferential hf.1.1.1 ef = A.toLinearMap := by
    obtain ⟨Q, _, hQ⟩ := differential_exists L.cover K.cover f hf.1.1.1 L.mark
    have h := (hQ _ (differential_spec L.cover K.cover f hf.1.1.1 L.mark)).trans
      (hQ _ hD).symm
    unfold markedDifferential
    rw [h]
    ext w
    rfl
  have hAj : markedDifferential hj.1.1.1 ej = A.toLinearMap := by
    rw [← hA]
    exact LinearMap.ext fun w => MarkedLeaf.tangentAtMark_injective K (hd w).symm
  have heq := Rigidity.eqOn_of_centerData hfOn hjOn isPreconnected_univ (mem_univ _)
    (centerData_of_marked hf.1.1.1 ef A hA) (centerData_of_marked hj.1.1.1 ej A hAj)
  exact Homeomorph.ext fun z => heq (mem_univ z)

end MarkedLeaf

section SingleSegment

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ambientConnected : ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {E : BundleData.SmoothSubbundle (tangentBundle S) k}
  {F : BundleData.SmoothSubbundle (tangentBundle S) l}
  {A D : Set (ModelChart n .euclidean M)}

omit ambientConnected in
private theorem transport_change_endpoints {x y x' y' : M} {a b : ℝ}
    (γ : BasedPath S a b x y) (ex : x' = x) (ey : y' = y)
    (w : TangentSpace S x') :
    castTangent S ey (basedTransportValue (leviCivitaConnectionValue g)
      (⟨γ.val, γ.property.1.trans ex.symm, γ.property.2.trans ey.symm⟩ :
        BasedPath S a b x' y') w) =
      basedTransportValue (leviCivitaConnectionValue g) γ (castTangent S ex w) := by
  subst x'
  subst y'
  rfl

omit ambientConnected in
private theorem basedPath_eq_of_values {x y : M} {a b : ℝ}
    {γ δ : BasedPath S a b x y} (heq : ∀ t, γ.val t = δ.val t) : γ = δ := by
  exact Subtype.ext (PiecewiseSmoothPath.ext heq)

include ambientConnected in
/-- The rectangle shift lifts to the marked covers and has the ambient
parallel transport of the given geodesic as its marked differential. -/
theorem geodesicShift (hg : LengthMetricComplete g)
    (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    {x y : M} (v : TangentSpace S x) (hv : v ∈ F.fiber x)
    (he : geodesicEnd g x v = y)
    (L : MarkedLeaf g E A x) (K : MarkedLeaf g E A y)
    (γ : BasedPath S 0 1 x y)
    (hγ : ∀ t : I, γ.val t = ((riemannianGeodesicFamilyValue g).curve ⟨x, v⟩ t).1) :
    ∃ (B : L.Space ≃ₜ K.Space) (hb : B L.mark = K.mark)
      (hB : P202.KillingHopfData.IsRiemannianIsometry L.coverMetric K.coverMetric B),
      (∀ w, K.tangentAtMark (markedDifferential hB.1.1.1 hb w) =
        basedTransportValue (leviCivitaConnectionValue g) γ (L.tangentAtMark w)) ∧
      ∃ f : L.Space → leafSet A k y,
        HasRectangleEndpoints (T := L.leaf) g Subtype.val Subtype.val L.point
          (castTangent S L.point_val.symm v) f ∧
        ∀ z, projection K.point (B z) = f z := by
  subst y
  obtain ⟨f, hf, hfm, hrectangle, hd, _, _, B, hB, hb, hproj, _⟩ :=
    LeafShift.leafShift g hg E F hsplit hE hF A hA x v hv L.leaf K.leaf L.metric K.metric
      L.connected K.connected L.plaques K.plaques L.integral K.integral L.induced K.induced
      L.point K.point L.point_val K.point_val L.cover K.cover L.coverMetric K.coverMetric
      L.covering K.covering L.coverIsometry K.coverIsometry
  obtain ⟨δ, hδ, hd⟩ := hd L.mark
  let α : BasedPath L.leaf 0 1 L.point L.point := BasedPath.constant L.leaf L.point zero_le_one
  let η : BasedPath S 0 1 L.point.val L.point.val := BasedPath.constant S L.point.val zero_le_one
  have hclass : P202Specs.Topology.SubgroupCover.mk ⊥ α.toPath = L.mark := by
    rw [BasedPath.toPath_constant]
    rfl
  have htrace (t : I) := hδ L.point α η (fun _ => rfl) hclass t
  have hv' : castTangent S (L.point_val.symm.trans η.property.1.symm) v =
      castTangent S η.property.1.symm (castTangent S L.point_val.symm v) := by
    exact (castTangent_trans _ _ _).symm
  have hphase (t : I) : δ.val t = γ.val t := by
    have ht : basedTransportValue (leviCivitaConnectionValue g) η
        (castTangent S L.point_val.symm v) = castTangent S L.point_val.symm v :=
      BasedPath.parallelTransport_constant (leviCivitaConnectionValue g) η (fun _ => rfl)
        (castTangent S L.point_val.symm v)
    rw [htrace, hv', terminal_rectangle, ht, hγ]
    apply congrArg (fun q : Phase S => ((riemannianGeodesicFamilyValue g).curve q t).1)
    exact Sigma.ext L.point_val (by
      rw [castTangent_eq_fiberCast]
      exact (eqRec_heq L.point_val.symm v))
  have heδ : δ = (⟨γ.val, γ.property.1.trans L.point_val.symm,
      γ.property.2.trans (congrArg Subtype.val hfm |>.trans K.point_val).symm⟩ :
      BasedPath S 0 1 L.point.val (f L.mark).val) :=
    basedPath_eq_of_values hphase
  refine ⟨B, hb, hB, ?_, f, hrectangle, hproj⟩
  intro w
  have hs : IsSmoothMap L.cover K.leaf (projection K.point ∘ B) :=
    fun z => SmoothManifolds.manifoldContDiffAt_comp K.cover.smoothStructure.property.1.1
      (hB.1.1.1 z) (K.covering.2.1 (B z))
  have hefun : projection K.point ∘ B = f := funext hproj
  have hprojmark : (projection K.point ∘ B) L.mark = K.point := congrArg (projection K.point) hb
  have hc : markedDifferential hs hprojmark w = markedDifferential hf.1.1 hfm w := by
    subst f
    rfl
  have hchain := markedDifferential_comp hB.1.1.1 K.covering.2.1 hs hb
    (show projection K.point K.mark = K.point from rfl) w
  change markedDifferential hs hprojmark w =
    differential K.cover K.leaf (projection K.point) K.covering.2.1 K.mark
      (markedDifferential hB.1.1.1 hb w) at hchain
  rw [MarkedLeaf.tangentAtMark_formula, ← hchain, hc]
  have hout := cast_differential K.integral.1 hfm
    (differential L.cover K.leaf f hf.1.1 L.mark w)
  change castTangent S (congrArg Subtype.val hfm)
    (differential K.leaf S Subtype.val K.integral.1 (f L.mark)
      (differential L.cover K.leaf f hf.1.1 L.mark w)) = _ at hout
  let w₀ := differential L.leaf S Subtype.val L.integral.1 L.point
    (differential L.cover L.leaf (projection L.point) L.covering.2.1 L.mark w)
  calc
    _ = castTangent S ((congrArg Subtype.val hfm).trans K.point_val)
        (differential K.leaf S Subtype.val K.integral.1 (f L.mark)
          (differential L.cover K.leaf f hf.1.1 L.mark w)) :=
      (congrArg (castTangent S K.point_val) hout.symm).trans (castTangent_trans _ _ _)
    _ = castTangent S ((congrArg Subtype.val hfm).trans K.point_val)
        (basedTransportValue (leviCivitaConnectionValue g) δ w₀) :=
      congrArg (castTangent S _) (hd w)
    _ = basedTransportValue (leviCivitaConnectionValue g) γ (L.tangentAtMark w) := by
      rw [heδ]
      exact (transport_change_endpoints γ L.point_val
        ((congrArg Subtype.val hfm).trans K.point_val) w₀).trans
          (congrArg (basedTransportValue (leviCivitaConnectionValue g) γ)
            (MarkedLeaf.tangentAtMark_formula L w).symm)

include ambientConnected in
private theorem affineShift (hg : LengthMetricComplete g)
    (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    {p : M} (R : MarkedLeaf g F D p)
    {x y : leafSet D l p} (L : MarkedLeaf g E A x.val) (K : MarkedLeaf g E A y.val)
    (q : Path x y) (hq : AffinePath R.metric q)
    (β : BasedPath R.leaf 0 1 x y) (hβ : β.toPath = q) :
    ∃ (B : L.Space ≃ₜ K.Space) (hb : B L.mark = K.mark)
      (hB : P202.KillingHopfData.IsRiemannianIsometry L.coverMetric K.coverMetric B),
      ∀ w, K.tangentAtMark (markedDifferential hB.1.1.1 hb w) =
        basedTransportValue (leviCivitaConnectionValue g)
          (imagePath R.integral.1 β) (L.tangentAtMark w) := by
  obtain ⟨s, htrace⟩ := hq
  obtain ⟨J, r, hJ, hr, hphase⟩ := s.extends_geodesic
  let hi := R.integral.1
  let m (w : Phase R.leaf) : Phase S :=
    ⟨w.1.val, differential R.leaf S Subtype.val hi w.1 w.2⟩
  let w := m (r 0)
  have hgeo : IsGeodesicOn S (leviCivitaConnectionValue g) J.carrier (m ∘ r) :=
    LocalProduct.leaves_totally_geodesic g R.metric (leviCivitaConnectionValue g)
      (leviCivitaConnectionValue R.metric) F Subtype.val hi
      (Geo0702.leviCivitaConnection_spec g) (Geo0702.leviCivitaConnection_spec R.metric)
      hF (leaf_differential_range R.integral hi) R.induced J.carrier J.isOpen r hr
  have hw : w.1 = x.val := congrArg Subtype.val
    ((congrArg Sigma.fst (hphase 0)).trans ((htrace 0).symm.trans q.source))
  let v := castTangent S hw w.2
  have hwv : w = ⟨x.val, v⟩ := Sigma.ext hw (by
    change w.2 ≍ castTangent S hw w.2
    rw [castTangent_eq_fiberCast]
    exact (eqRec_heq hw _).symm)
  have hv : v ∈ F.fiber x.val := by
    rw [castTangent_mem, ← leaf_differential_range R.integral hi]
    exact LinearMap.mem_range_self _ _
  have heq := ((Geo0702.riemannianGeodesicFamily_spec g w).2.2.2 J (m ∘ r)
    (hJ (show (0 : ℝ) ∈ I from unitInterval.zero_mem)) rfl hgeo).2
  have ht (t : I) : (q t).val = ((riemannianGeodesicFamilyValue g).curve ⟨x.val, v⟩ t).1 := by
    rw [← hwv]
    exact (congrArg Subtype.val (htrace t)).trans
      ((congrArg (fun z => (m z).1) (hphase t)).symm.trans
        (congrArg Sigma.fst (heq (hJ t.property))).symm)
  have hβtrace (t : I) : (imagePath hi β).val t =
      ((riemannianGeodesicFamilyValue g).curve ⟨x.val, v⟩ t).1 := by
    have hp := congrArg (fun (p : Path x y) => (p t).val) hβ
    have hunit : β.toPath t = β.val t := by
      change β.val (BasedPath.unitParameter β.val.ordered t) = _
      rw [unitParameter_unit]
    exact (imagePath_spec hi β t).trans ((congrArg Subtype.val hunit).symm.trans (hp.trans (ht t)))
  obtain ⟨B, hb, hB, hd, _⟩ := geodesicShift hg hsplit hE hF hA v hv
    ((ht 1).symm.trans (congrArg Subtype.val q.target)) L K (imagePath hi β) hβtrace
  exact ⟨B, hb, hB, hd⟩

end SingleSegment

section Classes

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ambientConnected : ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {E : BundleData.SmoothSubbundle (tangentBundle S) k}
  {F : BundleData.SmoothSubbundle (tangentBundle S) l}
  {A D : Set (ModelChart n .euclidean M)} {p : M}
  (R : MarkedLeaf g F D p) (first : (b : leafSet D l p) → MarkedLeaf g E A b.val)

private def Realizes {x y : leafSet D l p} (c : Path.Homotopic.Quotient x y)
    (B : (first x).Space ≃ₜ (first y).Space) : Prop :=
  ∃ (hb : B (first x).mark = (first y).mark)
    (hB : P202.KillingHopfData.IsRiemannianIsometry (first x).coverMetric (first y).coverMetric B),
    ∀ {a b : ℝ} (β : BasedPath R.leaf a b x y), Path.Homotopic.Quotient.mk β.toPath = c →
      ∀ w, (first y).tangentAtMark (markedDifferential hB.1.1.1 hb w) =
        basedTransportValue (leviCivitaConnectionValue g)
          (imagePath R.integral.1 β) ((first x).tangentAtMark w)

omit ambientConnected in
private theorem representative {x y : leafSet D l p} (c : Path.Homotopic.Quotient x y) :
    ∃ β : BasedPath R.leaf 0 1 x y, Path.Homotopic.Quotient.mk β.toPath = c := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk q =>
    obtain ⟨β, _, hβ⟩ := exists_smoothRepresentative R.metric q univ isOpen_univ (subset_univ _)
    exact ⟨β, Quotient.sound hβ⟩

omit ambientConnected in
private theorem transport_eq_of_class (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    {x y : leafSet D l p} {a b d e : ℝ}
    (β : BasedPath R.leaf a b x y) (δ : BasedPath R.leaf d e x y)
    (hc : Path.Homotopic.Quotient.mk β.toPath = Path.Homotopic.Quotient.mk δ.toPath)
    (v : TangentSpace S x.val) (hv : v ∈ E.fiber x.val) :
    basedTransportValue (leviCivitaConnectionValue g) (imagePath R.integral.1 β) v =
      basedTransportValue (leviCivitaConnectionValue g) (imagePath R.integral.1 δ) v := by
  have hs : IsOrthogonalSplitting g F E := fun z =>
    ⟨(hsplit z).1.symm, fun w hw v hv => (g.symmetric z w v).trans ((hsplit z).2 v hv w hw)⟩
  obtain ⟨P, hP⟩ := TransverseTransport.homotopyTransport g (leviCivitaConnectionValue g)
    F E (Geo0702.leviCivitaConnection_spec g) hs hF hE Subtype.val R.integral.1
    (leaf_differential_range R.integral R.integral.1) x y
  let w : E.fiber x.val := ⟨v, hv⟩
  rw [← (hP β).2 _ (imagePath_spec _ β) w, ← (hP δ).2 _ (imagePath_spec _ δ) w, hc]

private theorem realizes_unique {x y : leafSet D l p} {c : Path.Homotopic.Quotient x y}
    {B J : (first x).Space ≃ₜ (first y).Space}
    (hB : Realizes R first c B) (hJ : Realizes R first c J) : B = J := by
  obtain ⟨β, hβ⟩ := representative R c
  obtain ⟨hb, hB, hdB⟩ := hB
  obtain ⟨hj, hJ, hdJ⟩ := hJ
  exact basedIsometry_eq_of_markedDifferential (first x) (first y) B J hB hJ hb hj
    (fun w => (hdB β hβ w).trans (hdJ β hβ w).symm)

variable (hsplit : IsOrthogonalSplitting g E F)
  (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
  (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)

include hsplit hE hF in
private theorem realizes_of_representative {x y : leafSet D l p} {a b : ℝ}
    (β : BasedPath R.leaf a b x y) {B : (first x).Space ≃ₜ (first y).Space}
    (hb : B (first x).mark = (first y).mark)
    (hB : P202.KillingHopfData.IsRiemannianIsometry (first x).coverMetric (first y).coverMetric B)
    (hd : ∀ w, (first y).tangentAtMark (markedDifferential hB.1.1.1 hb w) =
        basedTransportValue (leviCivitaConnectionValue g)
          (imagePath R.integral.1 β) ((first x).tangentAtMark w)) :
    Realizes R first (.mk β.toPath) B := by
  refine ⟨hb, hB, fun δ hδ w => (hd w).trans ?_⟩
  exact transport_eq_of_class R hsplit hE hF β δ hδ.symm _
    (MarkedLeaf.tangentAtMark_mem (first x) w)

include hsplit hE hF in
private theorem realizes_id (x : leafSet D l p) :
    Realizes R first (.refl x) (Homeomorph.refl _) := by
  let β : BasedPath R.leaf 0 1 x x := BasedPath.constant R.leaf x zero_le_one
  let hB : P202.KillingHopfData.IsRiemannianIsometry (first x).coverMetric (first x).coverMetric (Homeomorph.refl _) :=
    ⟨localIsometry_id _, (localIsometry_id (first x).coverMetric).1.1, fun _ _ => rfl⟩
  have hc : Path.Homotopic.Quotient.mk β.toPath = Path.Homotopic.Quotient.refl x := by
    rw [show β.toPath = Path.refl x from BasedPath.toPath_constant R.leaf x zero_le_one]
    rfl
  rw [← hc]
  refine realizes_of_representative R first hsplit hE hF β rfl hB ?_
  intro w
  have hconst : basedTransportValue (leviCivitaConnectionValue g) (imagePath R.integral.1 β)
      ((first x).tangentAtMark w) = (first x).tangentAtMark w :=
    BasedPath.parallelTransport_constant (leviCivitaConnectionValue g)
      (imagePath R.integral.1 β) (fun t => imagePath_spec _ β t) ((first x).tangentAtMark w)
  rw [hconst]
  obtain ⟨J, _, hJ⟩ := differential_exists (first x).cover (first x).cover id hB.1.1.1 (first x).mark
  have he := (hJ _ (differential_spec _ _ _ hB.1.1.1 (first x).mark)).trans
    (hJ _ (SmoothManifolds.differential_id (first x).cover (first x).mark)).symm
  exact congrArg (fun L => (first x).tangentAtMark (L w)) he

include hsplit hE hF in
private theorem realizes_comp {x y z : leafSet D l p}
    {c : Path.Homotopic.Quotient x y} {d : Path.Homotopic.Quotient y z}
    {B : (first x).Space ≃ₜ (first y).Space} {J : (first y).Space ≃ₜ (first z).Space}
    (hB : Realizes R first c B) (hJ : Realizes R first d J) :
    Realizes R first (c.trans d) (B.trans J) := by
  obtain ⟨β, hβ⟩ := representative R c
  obtain ⟨δ, hδ⟩ := representative R d
  obtain ⟨hb, hB, hdB⟩ := hB
  obtain ⟨hj, hJ, hdJ⟩ := hJ
  let K := B.trans J
  have hk : K (first x).mark = (first z).mark := (congrArg J hb).trans hj
  have hK : P202.KillingHopfData.IsRiemannianIsometry (first x).coverMetric (first z).coverMetric K :=
    ⟨localIsometry_comp _ _ _ (f := ⇑B) (p := ⇑J) hB.1 hJ.1,
      fun u => SmoothManifolds.manifoldContDiffAt_comp (first y).cover.smoothStructure.property.1.1
        (hJ.2.1 u) (hB.2.1 (J.symm u)),
      fun u v => (hJ.2.2 (B u) (B v)).trans (hB.2.2 u v)⟩
  let η := β.concat δ
  have hη : Path.Homotopic.Quotient.mk η.toPath = c.trans d := by
    rw [BasedPath.toPath_concat, Path.Homotopic.Quotient.mk_trans, hβ, hδ]
  have htrans : (imagePath R.integral.1 η).toPath =
      (imagePath R.integral.1 β).toPath.trans (imagePath R.integral.1 δ).toPath := by
    simp only [imagePath_toPath, η, BasedPath.toPath_concat, Path.map_trans]
  rw [← hη]
  refine realizes_of_representative R first hsplit hE hF η hk hK fun w => ?_
  change (first z).tangentAtMark (markedDifferential
    (show IsSmoothMap (first x).cover (first z).cover (J ∘ B) from hK.1.1.1) hk w) = _
  rw [markedDifferential_comp hB.1.1.1 hJ.1.1.1 _ hb hj w,
    hdJ δ hδ, hdB β hβ]
  symm
  exact BasedPath.parallelTransport_concat_of_toPath (leviCivitaConnectionValue g)
    (imagePath R.integral.1 β) (imagePath R.integral.1 δ) (imagePath R.integral.1 η) htrans _

include hsplit hE hF ambientConnected in
private theorem concat_realizes (hg : LengthMetricComplete g)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    {m : ℕ} (z : Fin (m + 1) → leafSet D l p)
    (edges : (i : Fin m) → Path (z i.castSucc) (z i.succ))
    (he : ∀ i, AffinePath R.metric (edges i)) :
    ∃ B, Realizes R first (.mk (Path.concat z edges)) B := by
  induction m with
  | zero =>
    rw [Path.concat_zero, Path.Homotopic.Quotient.mk_refl]
    exact ⟨_, realizes_id R first hsplit hE hF _⟩
  | succ m ih =>
    rw [Path.concat_succ, Path.Homotopic.Quotient.mk_trans]
    obtain ⟨B, hB⟩ := ih (z ∘ Fin.castSucc) (fun i => edges i.castSucc) (fun i => he i.castSucc)
    let q := edges (Fin.last m)
    let β := BasedPath.ofPath q (smoothPath_affine R.metric q (he (Fin.last m)))
    obtain ⟨J, hj, hJ, hd⟩ := affineShift hg hsplit hE hF hA R _ _ q
      (he (Fin.last m)) β (BasedPath.toPath_ofPath ..)
    have hr := realizes_of_representative R first hsplit hE hF β hj hJ hd
    rw [BasedPath.toPath_ofPath] at hr
    exact ⟨_, realizes_comp R first hsplit hE hF hB hr⟩

omit ambientConnected in
private theorem realizes_cast {x y x' y' : leafSet D l p}
    {c : Path.Homotopic.Quotient x y} (ex : x' = x) (ey : y' = y)
    (h : ∃ B, Realizes R first c B) : ∃ B, Realizes R first (c.cast ex ey) B := by
  subst x'
  subst y'
  rwa [Path.Homotopic.Quotient.cast_rfl_rfl]

include hsplit hE hF ambientConnected in
private theorem class_realizes (hg : LengthMetricComplete g)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    {x y : leafSet D l p} (c : Path.Homotopic.Quotient x y) :
    ∃ B, Realizes R first c B := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk q =>
    obtain ⟨r, _, ⟨m, t, _, hzero, hone, ht⟩, H, _⟩ :=
      PathReplacements.brokenRepresentative R.metric q univ isOpen_univ (subset_univ _)
    let z := r ∘ t
    obtain ⟨B, hB⟩ := concat_realizes R first hsplit hE hF hg hA z
      (fun i => r.subpath (t i.castSucc) (t i.succ)) ht
    have hhom := Path.Homotopic.concat_subpath r t
    have ex : x = z 0 := (congrArg r hzero |>.trans r.source).symm
    have ey : y = z (Fin.last m) := (congrArg r hone |>.trans r.target).symm
    have heq : (r.subpath (t 0) (t (Fin.last m))).cast ex ey = r := by
      apply Path.ext
      funext s
      change r (Set.Icc.convexComb (t 0) (t (Fin.last m)) s) = r s
      rw [hzero, hone]
      congr 1
      apply Subtype.ext
      simp [Set.Icc.convexComb]
    have hh := congrArg (fun c => Path.Homotopic.Quotient.cast c ex ey)
      (show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _ from Quotient.sound hhom)
    simp only [← Path.Homotopic.Quotient.mk_cast, heq] at hh
    have hcast := realizes_cast R first ex ey ⟨B, hB⟩
    have hqr : Path.Homotopic.Quotient.mk r = Path.Homotopic.Quotient.mk q :=
      Quotient.sound (show Path.Homotopic r q from ⟨H.symm⟩)
    rw [← Path.Homotopic.Quotient.mk_cast, hh, hqr] at hcast
    exact hcast

end Classes

theorem leafContinuation : ContinuationStatement.{u} := by
  classical
  intro n k l M _ _ S g hg E F hsplit hE hF A D hA _ p R first
  choose B hB using fun x y c => class_realizes R first hsplit hE hF hg hA (x := x) (y := y) c
  have hid (x : leafSet D l p) : B x x (.refl x) = Homeomorph.refl _ :=
    realizes_unique R first (hB x x _) (realizes_id R first hsplit hE hF x)
  have hcomp {x y z : leafSet D l p} (c : Path.Homotopic.Quotient x y)
      (d : Path.Homotopic.Quotient y z) : B x z (c.trans d) = (B x y c).trans (B y z d) :=
    realizes_unique R first (hB _ _ _) (realizes_comp R first hsplit hE hF (hB _ _ c) (hB _ _ d))
  refine ⟨fun {x y} => B x y, fun {x y} c => (hB x y c).choose,
    fun {x y} c => (hB x y c).choose_spec.choose, hid, @hcomp, ?_, ?_⟩
  · intro x y c
    have h := hcomp c.symm c
    rw [Path.Homotopic.Quotient.symm_trans, hid] at h
    apply Homeomorph.ext
    intro z
    apply (B x y c).injective
    have hz := congrArg (fun f : (first y).Space ≃ₜ (first y).Space => f z) h
    exact hz.symm.trans ((B x y c).apply_symm_apply z).symm
  · intro x y a b β γ hγ hs w
    rw [TransverseTransport.eq_imagePath R.integral.1 β γ hγ]
    exact (hB x y (.mk β.toPath)).choose_spec.choose_spec β rfl w

end Geo0702.Holonomy.LeafContinuation
