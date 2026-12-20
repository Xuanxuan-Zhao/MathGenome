import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.GermSheets
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.GermCovering

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702

open Set Filter Topology
open scoped Topology
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CompletenessData P202.GeodesicData P202.ExponentialData
  P202.LocalDevelopmentData
open P202.Geometry.GlobalSpaceFormDevelopment P202.Geometry.GeodesicIVP
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Holonomy.PartnerData (Attainable AttainableCurvatureAgreement
  segmentCurveValue segmentCurve_apply segmentTransportValue prefixTransportValue
  transportedIsometryValue)
open Specs.Geo0702.Holonomy.PartnerContinuation
open Specs.Geo0702.Holonomy.GermCovering

universe u
variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
  {g : RiemannianMetric S} {h : RiemannianMetric T} {p : M} {q : N}

private theorem evenlyCovered_of_sheets {X Y J : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π)
    {y : Y} {U : Set Y} (hy : y ∈ U) (hU : IsOpen U)
    (sheet : J → U → X) (hopen : ∀ j, IsOpenEmbedding (sheet j))
    (hproj : ∀ j z, π (sheet j z) = z.val)
    (hcover : ∀ a, π a ∈ U → ∃! j, a ∈ range (sheet j)) :
    IsEvenlyCovered π y (π ⁻¹' {y}) := by
  let : TopologicalSpace J := ⊥
  have : DiscreteTopology J := discreteTopology_bot J
  let F : U × J → π ⁻¹' U := fun z => ⟨sheet z.2 z.1, by
    change π (sheet z.2 z.1) ∈ U
    rw [hproj]
    exact z.1.property⟩
  have hF (j : J) : IsOpenEmbedding (fun z : U => F (z, j)) := by
    have he := hopen j
    refine ⟨IsEmbedding.of_comp (he.continuous.subtype_mk _) continuous_subtype_val
      he.isEmbedding, ?_⟩
    have hr : range (fun z : U => F (z, j)) = Subtype.val ⁻¹' range (sheet j) := by
      ext a
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, rfl⟩
      · rintro ⟨z, hz⟩
        exact ⟨z, Subtype.ext hz⟩
    rw [hr]
    exact he.isOpen_range.preimage continuous_subtype_val
  have hb : Function.Bijective F := by
    constructor
    · rintro ⟨z, j⟩ ⟨w, k⟩ he
      have he' : sheet j z = sheet k w := congrArg Subtype.val he
      have hzw : z = w := Subtype.ext ((hproj j z).symm.trans
        ((congrArg π he').trans (hproj k w)))
      have hjk : j = k := (hcover (sheet k w) ((hproj k w).symm ▸ w.property)).unique
        ⟨z, he'⟩ ⟨w, rfl⟩
      exact Prod.ext hzw hjk
    · intro a
      obtain ⟨j, ⟨z, hz⟩, _⟩ := hcover a.val a.property
      exact ⟨(z, j), Subtype.ext hz⟩
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z, j⟩
    refine ((hF j).continuous.comp continuous_fst).continuousAt.congr ?_
    have hj : ∀ᶠ w : U × J in 𝓝 (z, j), w.2 = j :=
      continuous_snd.continuousAt.eventually ((isOpen_discrete ({j} : Set J)).mem_nhds (mem_singleton j))
    filter_upwards [hj] with w hw
    change F (w.1, j) = F w
    rw [← hw]
  have ho : IsOpenMap F := by
    intro V hV
    have he : F '' V = ⋃ j, (fun z : U => F (z, j)) '' ((fun z : U => (z, j)) ⁻¹' V) := by
      ext a
      constructor
      · rintro ⟨⟨z, j⟩, hz, rfl⟩
        exact mem_iUnion.mpr ⟨j, z, hz, rfl⟩
      · intro ha
        obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp ha
        exact ⟨(z, j), hz, rfl⟩
    rw [he]
    exact isOpen_iUnion fun j => (hF j).isOpenMap _ (hV.preimage
      (continuous_id.prodMk continuous_const))
  let e := (Equiv.ofBijective F hb).toHomeomorphOfContinuousOpen hc ho
  have hE : IsEvenlyCovered π y J := ⟨inferInstance, U, hy, hU, hU.preimage hπ,
    e.symm, fun a => by
      have he : F (e.symm a) = a := e.apply_symm_apply a
      exact (hproj _ _).symm.trans (congrArg (fun b : π ⁻¹' U => π b.val) he)⟩
  exact hE.to_isEvenlyCovered_preimage

variable [ConnectedSpace M] [ConnectedSpace N]

private theorem germProjection_isCoveringMap
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I) :
    IsCoveringMap (attainableGermProjection (I := I)) := by
  intro x
  obtain ⟨r, _, E, d, hE, hd, _⟩ := normalBall_exists g x
  obtain ⟨f, dom, sheet, hs, hu⟩ := attainableGerm_sheets g h hg hh I hc x E hE r d hd
  exact evenlyCovered_of_sheets (attainableGermProjection_continuous I) hd.2.2.1
    d.open_source sheet (fun j => (hs j).2.2.1) (fun j z => ((hs j).2.2.2 z).2) hu

private theorem exists_germ_of_attainable
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I)
    {x : M} {y : N} {A : TangentIsometry g h x y} (ha : Attainable I x y A) :
    ∃ (f : LocalRepresentative g h) (hx : x ∈ f.domain),
      HasCenterData f.toFun x y A.val ∧ IsAttainableGerm I (f.sectionMap ⟨x, hx⟩) := by
  obtain ⟨r, _, E, d, hE, hd, _⟩ := normalBall_exists g x
  obtain ⟨f, dom, sheet, hs, _⟩ := attainableGerm_sheets g h hg hh I hc x E hE r d hd
  let j : {b : Σ y : N, TangentIsometry g h x y // Attainable I x b.1 b.2} := ⟨⟨y, A⟩, ha⟩
  let z : d.source := ⟨x, hd.2.2.1⟩
  refine ⟨f j, (dom j).symm ▸ z.property, (hs j).2.1, ?_⟩
  rw [← ((hs j).2.2.2 z).1]
  exact (sheet j z).property

private theorem germProjection_surjective
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I) :
    Function.Surjective (attainableGermProjection (I := I)) := by
  intro x
  obtain ⟨γ, _, ex, er, _⟩ := minimizingGeodesicSegment_exists g hg p x
  obtain ⟨δ, ey, _, hatt⟩ := attainable_extend hh I I (attainable_initial I) γ ex
  obtain ⟨f, hf, _, ha⟩ := exists_germ_of_attainable hg hh I hc (hatt γ.right)
  exact ⟨⟨f.sectionMap ⟨_, hf⟩, ha⟩, er⟩


open private unitSegment unitSegment_left radial_representative section_eq_of_center
  center_reindex from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.GermSheets
open private segment_unique segment_transport_reparam conjugation_reindex
  iso_reindex_reindex from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerContinuation

/-- The affine arc from `s` to `t`, with time interval normalized to `[0,1]`. -/
private def arcTime {a b : ℝ} (s t : Icc a b) (u : Icc (0 : ℝ) 1) : Icc a b :=
  Set.Icc.convexComb s t u

private theorem arcTime_left {a b : ℝ} (s t : Icc a b) :
    arcTime s t 0 = s := by
  apply Subtype.ext
  simp [arcTime]

private theorem arcTime_right {a b : ℝ} (s t : Icc a b) :
    arcTime s t 1 = t := by
  apply Subtype.ext
  simp [arcTime]

private theorem unitSegment_arc (g : RiemannianMetric S) (hg : LengthMetricComplete g)
    {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (s t : Icc a b) (hst : s ≠ t) :
    let w : Phase S := ⟨(γ.phase s).1, (t.val - s.val) • (γ.phase s).2⟩
    let η := unitSegment g hg w
    ∃ e₀ : (η.phase η.left).1 = (γ.phase s).1,
      ∃ e₁ : (η.phase η.right).1 = (γ.phase t).1,
        (segmentTransportValue g η η.left η.right).reindex e₀ e₁ =
          segmentTransportValue g γ s t := by
  intro w η
  obtain ⟨J, z, hJ, hz, he⟩ := γ.extends_geodesic
  let k := t.val - s.val
  let φ : ℝ → ℝ := fun u => k * u + s.val
  have hk : k ≠ 0 := sub_ne_zero.mpr (fun e => hst (Subtype.ext e.symm))
  have hφ (u : Icc (0 : ℝ) 1) : φ u = (arcTime s t u).val := by
    rw [arcTime, Set.Icc.coe_convexComb]
    dsimp [φ, k]
    ring
  have hm : MapsTo φ (Icc 0 1) (Icc a b) := fun r hr => by
    rw [hφ ⟨r, hr⟩]
    exact (arcTime s t ⟨r, hr⟩).property
  let K := affineInterval J k s.val hk
  let η' := restrictSegmentValue _ K (affineCurve S z k s.val)
    (geodesic_affine _ k s.val hz) zero_lt_one (fun _ hr => hJ (hm hr))
  have he' (u : Icc (0 : ℝ) 1) :
      η'.phase u = ⟨(γ.phase (arcTime s t u)).1, k • (γ.phase (arcTime s t u)).2⟩ := by
    change (⟨(z (φ u)).1, k • (z (φ u)).2⟩ : Phase S) = _
    rw [hφ, he]
  have eη : η' = η := by
    apply segment_unique
    refine (he' _).trans ?_
    rw [show arcTime s t η'.left = s from arcTime_left s t]
    exact (unitSegment_left g hg w).symm
  have hp (u : Icc (0 : ℝ) 1) :
      (η.phase u).1 = (γ.phase ⟨φ u, hm u.property⟩).1 :=
    (congrArg (fun d : Segment (leviCivitaConnectionValue g) 0 1 => (d.phase u).1) eη.symm).trans
      ((congrArg Sigma.fst (he' u)).trans
        (congrArg (fun r : Icc a b => (γ.phase r).1) (Subtype.ext (hφ u).symm)))
  have el : (⟨φ η.left, hm η.left.property⟩ : Icc a b) = s :=
    (Subtype.ext (hφ η.left)).trans (arcTime_left s t)
  have er : (⟨φ η.right, hm η.right.property⟩ : Icc a b) = t :=
    (Subtype.ext (hφ η.right)).trans (arcTime_right s t)
  have hd : Differentiable ℝ φ := by
    dsimp [φ]
    fun_prop
  have ho : Monotone φ ∨ Antitone φ := by
    rcases le_or_gt 0 k with hpos | hneg
    · exact Or.inl fun _ _ huv => by
        dsimp [φ]
        linarith [mul_le_mul_of_nonneg_left huv hpos]
    · exact Or.inr fun _ _ huv => by
        dsimp [φ]
        linarith [mul_le_mul_of_nonpos_left huv hneg.le]
  have ht := segment_transport_reparam g γ η φ hm hp hd ho η.left η.right
  refine ⟨(hp η.left).trans (congrArg (fun u => (γ.phase u).1) el),
    (hp η.right).trans (congrArg (fun u => (γ.phase u).1) er), ?_⟩
  suffices ∀ (l r : Icc a b) (el' : l = s) (er' : r = t)
      (e₀ : (η.phase η.left).1 = (γ.phase l).1)
      (e₁ : (η.phase η.right).1 = (γ.phase r).1),
      (segmentTransportValue g η η.left η.right).reindex e₀ e₁ =
        segmentTransportValue g γ l r →
      (segmentTransportValue g η η.left η.right).reindex
        (e₀.trans (congrArg (fun u => (γ.phase u).1) el'))
        (e₁.trans (congrArg (fun u => (γ.phase u).1) er')) =
        segmentTransportValue g γ s t from this _ _ el er _ _ ht
  intro l r el' er' e₀ e₁ H
  subst l r
  exact H

private def germFor
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I)
    {x : M} {y : N} {A : TangentIsometry g h x y} (ha : Attainable I x y A) :
    AttainableGermSpace I :=
  let H := exists_germ_of_attainable hg hh I hc ha
  ⟨H.choose.sectionMap ⟨x, H.choose_spec.choose⟩, H.choose_spec.choose_spec.2⟩

private theorem germFor_eq_section
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I)
    {x : M} {y : N} {A : TangentIsometry g h x y} (ha : Attainable I x y A)
    (f : LocalRepresentative g h) (hx : x ∈ f.domain)
    (hf : HasCenterData f.toFun x y A.val) :
    (germFor hg hh I hc ha).val = f.sectionMap ⟨x, hx⟩ := by
  let H := exists_germ_of_attainable hg hh I hc ha
  exact section_eq_of_center _ _ _ H.choose_spec.choose hx _ _
    H.choose_spec.choose_spec.1 hf

private theorem germFor_reindex
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I)
    {x x' : M} {y y' : N} {A : TangentIsometry g h x y}
    (ex : x = x') (ey : y = y') (ha : Attainable I x y A)
    (hb : Attainable I x' y' (TangentIsometry.reindex A ex ey)) :
    germFor hg hh I hc ha = germFor hg hh I hc hb := by
  subst x' y'
  rfl


private theorem radial_arc_centerData
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I)
    {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b) (s t : Icc a b)
    (A : TangentIsometry g h (γ.phase s).1 (δ.phase s).1)
    (hm : A.val (γ.phase s).2 = (δ.phase s).2) (ha : Attainable I _ _ A)
    (E : TangentSpace S (γ.phase s).1 ≃ₗ[ℝ] Euclidean n)
    (hE : IsOrthonormalCoordinates g _ E) (r : ℝ) (d : ModelChart n .euclidean M)
    (hd : IsNormalChart g (riemannianGeodesicFamilyValue g) _ E r d)
    (hr : tangentNorm g (γ.phase s).1 ((t.val - s.val) • (γ.phase s).2) < r) :
    HasCenterData (development (riemannianGeodesicFamilyValue h)
      (γ.phase s).1 (δ.phase s).1 A.val E d) (γ.phase t).1 (δ.phase t).1
      (advanceValue γ δ s t A).val := by
  have H := radial_representative hg hh I hc A ha E hE r d hd
  by_cases e : s = t
  · subst t
    rw [advance_refl g h]
    exact H.2.1
  let v := (t.val - s.val) • (γ.phase s).2
  let γ' := unitSegment g hg ⟨(γ.phase s).1, v⟩
  let δ' := unitSegment h hh ⟨(δ.phase s).1, A.val v⟩
  obtain ⟨ex₀, ex₁, hx⟩ := unitSegment_arc g hg γ s t e
  let arcTransport (w : TangentSpace T (δ.phase s).1) : Prop :=
    let η := unitSegment h hh ⟨(δ.phase s).1, w⟩
    ∃ e₀ : (η.phase η.left).1 = (δ.phase s).1,
      ∃ e₁ : (η.phase η.right).1 = (δ.phase t).1,
        (segmentTransportValue h η η.left η.right).reindex e₀ e₁ =
          segmentTransportValue h δ s t
  have hδ : arcTransport (A.val v) := by
    have hev : A.val v = (t.val - s.val) • (δ.phase s).2 := by simp [v, hm]
    rw [hev]
    exact unitSegment_arc h hh δ s t e
  obtain ⟨ey₀, ey₁, hy⟩ := hδ
  let B := TangentIsometry.reindex A ex₀.symm ey₀.symm
  let C := advanceValue γ' δ' γ'.left γ'.right B
  have hC : TangentIsometry.reindex C ex₁ ey₁ = advanceValue γ δ s t A := by
    let P := segmentTransportValue g γ' γ'.left γ'.right
    let Q := segmentTransportValue h δ' δ'.left δ'.right
    have hx' : TangentIsometry.reindex P ex₀ ex₁ = segmentTransportValue g γ s t := hx
    have hy' : TangentIsometry.reindex Q ey₀ ey₁ = segmentTransportValue h δ s t := hy
    have hB : TangentIsometry.reindex B ex₀ ey₀ = A := by
      dsimp only [B]
      rw [iso_reindex_reindex]
      rfl
    calc
      _ = TangentIsometry.trans (TangentIsometry.trans
          (TangentIsometry.symm (TangentIsometry.reindex P ex₀ ex₁))
          (TangentIsometry.reindex B ex₀ ey₀)) (TangentIsometry.reindex Q ey₀ ey₁) :=
        conjugation_reindex P Q B ex₀ ey₀ ex₁ ey₁
      _ = _ := by rw [hx', hy', hB]; rfl
  have H' : HasCenterData _ (γ'.phase γ'.right).1 (δ'.phase δ'.right).1 C.val :=
    H.2.2 v hr
  rw [← hC]
  exact center_reindex C ex₁ ey₁ H'

private theorem continuous_segment_germs
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I)
    {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b)
    (A : TangentIsometry g h (γ.phase γ.left).1 (δ.phase δ.left).1)
    (hm : A.val (γ.phase γ.left).2 = (δ.phase δ.left).2)
    (ha : ∀ t : Icc a b, Attainable I _ _ (advanceValue γ δ γ.left t A)) :
    Continuous (fun t : Icc a b => germFor hg hh I hc (ha t)) := by
  classical
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro s
  let x := (γ.phase s).1
  let y := (δ.phase s).1
  let B := advanceValue γ δ γ.left s A
  obtain ⟨r, _, E, d, hE, hd, _⟩ := normalBall_exists g x
  let f : LocalRepresentative g h := ⟨development (riemannianGeodesicFamilyValue h)
      x y B.val E d, d.source, (radial_representative hg hh I hc B (ha s) E hE r d hd).1⟩
  have hbase : Continuous (fun t : Icc a b => (γ.phase t).1) := by
    apply (continuousOn_iff_continuous_domRestrict.mp (segmentCurveValue γ).continuousOn).congr
    exact segmentCurve_apply γ
  have hnear : ∀ᶠ t : Icc a b in 𝓝 s, (γ.phase t).1 ∈ f.domain :=
    hbase.continuousAt.eventually (d.open_source.mem_nhds hd.2.2.1)
  let z (t : Icc a b) : f.domain :=
    if ht : (γ.phase t).1 ∈ f.domain then ⟨_, ht⟩ else ⟨x, hd.2.2.1⟩
  have hz₀ : (z s).val = x := by simp [z, show (γ.phase s).1 ∈ f.domain from hd.2.2.1, x]
  have hz : ContinuousAt z s := by
    change Tendsto z (𝓝 s) (𝓝 (z s))
    rw [tendsto_subtype_rng, hz₀]
    exact hbase.continuousAt.congr' (by
      filter_upwards [hnear] with t ht
      simp [z, ht])
  have hn : Continuous (fun t : Icc a b => |t.val - s.val| * tangentNorm g x (γ.phase s).2) :=
    ((continuous_subtype_val.sub continuous_const).abs.mul continuous_const)
  have hn₀ : |s.val - s.val| * tangentNorm g x (γ.phase s).2 < r := by simpa using hd.1
  have hsmall := hn.continuousAt.eventually (isOpen_Iio.mem_nhds hn₀)
  apply ((section_isOpenEmbedding f).continuous.continuousAt.comp hz).congr
  filter_upwards [hnear, hsmall] with t ht hsmall_t
  change |t.val - s.val| * tangentNorm g x (γ.phase s).2 < r at hsmall_t
  have hr : tangentNorm g x ((t.val - s.val) • (γ.phase s).2) < r := by
    calc
      _ = |t.val - s.val| * tangentNorm g x (γ.phase s).2 :=
        P202.Geometry.SmoothMetrics.tangentNorm_smul g (γ.phase s).1 _ _
      _ < r := hsmall_t
  have hmatch := advance_velocity g h γ δ γ.left s A hm
  have H := radial_arc_centerData hg hh I hc γ δ s t B hmatch (ha s) E hE r d hd hr
  rw [show advanceValue γ δ s t B = advanceValue γ δ γ.left t A from
    advance_comp g h γ δ γ.left s t A] at H
  change f.sectionMap (z t) = (germFor hg hh I hc (ha t)).val
  rw [show z t = ⟨(γ.phase t).1, ht⟩ from dite_eq_left ht]
  exact (germFor_eq_section hg hh I hc (ha t) f ht H).symm


open private partner_onMesh onMesh phase_match edgeTransport conjugation_comp
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerContinuation

/-- Lift each piece on the common mesh and concatenate at the germs of the
transported break data. -/
private theorem joined_terminal_germ
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I)
    {x : M} {y : N} {B : TangentIsometry g h x y} (hb : Attainable I x y B) :
    Joined (germFor hg hh I hc (attainable_initial I)) (germFor hg hh I hc hb) := by
  have witness := hb
  obtain ⟨γ, δ, H, ex, ey, he⟩ := witness
  obtain ⟨pts, seg, hstart, hend, rfl⟩ := partner_onMesh I γ δ H
  let δ := onMesh γ pts seg hstart hend
  let A (j : Fin (γ.pieces+1)) := transportedIsometryValue I γ δ H.source_start H.target_start j j
  have att (j : Fin (γ.pieces+1)) : Attainable I (γ.point j) (δ.point j) (A j) :=
    partner_attainableAtBreak I γ δ H j
  let base := germFor hg hh I hc (attainable_initial I)
  let vertex (j : Fin (γ.pieces+1)) := germFor hg hh I hc (att j)
  have reach (i : Fin (γ.pieces+1)) : Joined base (vertex i) := by
    refine Fin.induction ?_ (fun j hj => hj.trans ?_) i
    · have h0 : A 0 = TangentIsometry.reindex I H.source_start.symm H.target_start.symm := by
        apply Subtype.ext
        apply LinearEquiv.ext
        intro X
        rfl
      have eq : vertex 0 = base := by
        dsimp only [vertex, base]
        have aux (D : TangentIsometry g h (γ.point 0) (δ.point 0))
            (e : D = TangentIsometry.reindex I H.source_start.symm H.target_start.symm)
            (hD : Attainable I _ _ D) :
            germFor hg hh I hc hD = germFor hg hh I hc (attainable_initial I) := by
          subst D
          exact (germFor_reindex hg hh I hc H.source_start.symm H.target_start.symm
            (attainable_initial I) hD).symm
        exact aux _ h0 _
      rw [eq]
    · let d := γ.segment j
      let f := seg j
      let hs₀ := γ.starts j
      let ht₀ := δ.starts j
      let hs₁ := γ.finishes j
      let ht₁ := δ.finishes j
      let C := TangentIsometry.reindex (A j.castSucc) hs₀.symm ht₀.symm
      have hm : C.val (d.phase d.left).2 = (f.phase f.left).2 := by
        apply (phase_match C hs₀ ht₀ (d.phase d.left).2 (f.phase f.left).2).mp
        change (TangentIsometry.reindex (TangentIsometry.reindex (A j.castSucc)
          hs₀.symm ht₀.symm) hs₀ ht₀).val _ = _
        rw [iso_reindex_reindex]
        exact H.velocities j
      have ha := attainable_advance g h I (A j.castSucc) (att j.castSucc) d f hs₀ ht₀ hm
      let lift (t : Icc (γ.node j.castSucc) (γ.node j.succ)) := germFor hg hh I hc (ha t)
      have hL : lift d.left = vertex j.castSucc := by
        have hrefl : advanceValue d f d.left d.left C = C := advance_refl g h d f d.left C
        have hh' (D : TangentIsometry g h (d.phase d.left).1 (f.phase f.left).1)
            (e : D = C) (hD : Attainable I _ _ D) :
            germFor hg hh I hc hD = vertex j.castSucc := by
          subst D
          exact (germFor_reindex hg hh I hc hs₀.symm ht₀.symm (att j.castSucc) hD).symm
        exact hh' _ hrefl _
      have hrel : TangentIsometry.reindex (advanceValue d f d.left d.right C) hs₁ ht₁ = A j.succ := by
        have Hrew := conjugation_reindex (segmentTransportValue g d d.left d.right)
          (segmentTransportValue h f f.left f.right) C hs₀ ht₀ hs₁ ht₁
        change _ = TangentIsometry.trans (TangentIsometry.trans
          (TangentIsometry.symm (edgeTransport g γ j))
          (TangentIsometry.reindex (TangentIsometry.reindex (A j.castSucc)
            hs₀.symm ht₀.symm) hs₀ ht₀)) (edgeTransport h δ j) at Hrew
        rw [iso_reindex_reindex] at Hrew
        exact Hrew.trans (conjugation_comp (prefixTransportValue g γ j.castSucc)
          (prefixTransportValue h δ j.castSucc) (edgeTransport g γ j) (edgeTransport h δ j)
          (TangentIsometry.reindex I H.source_start.symm H.target_start.symm)).symm
      have hR : lift d.right = vertex j.succ := by
        have aux (D : TangentIsometry g h (γ.point j.succ) (δ.point j.succ))
            (e : TangentIsometry.reindex (advanceValue d f d.left d.right C) hs₁ ht₁ = D)
            (hD : Attainable I _ _ D) : lift d.right = germFor hg hh I hc hD := by
          subst D
          exact germFor_reindex hg hh I hc hs₁ ht₁ (ha d.right) hD
        exact aux _ hrel _
      let time (t : unitInterval) := arcTime d.left d.right t
      have htime : Continuous time := by
        apply continuous_induced_rng.mpr
        change Continuous (fun t : unitInterval => (1 - t.val) * d.left.val + t.val * d.right.val)
        fun_prop
      refine ⟨⟨⟨lift ∘ time, (continuous_segment_germs hg hh I hc d f C hm ha).comp htime⟩,
        ?_, ?_⟩⟩
      · exact (congrArg lift (arcTime_left d.left d.right)).trans hL
      · exact (congrArg lift (arcTime_right d.left d.right)).trans hR
  have eend : vertex (Fin.last γ.pieces) = germFor hg hh I hc hb := by
    have aux (D : TangentIsometry g h x y) (e : TangentIsometry.reindex (A (Fin.last γ.pieces)) ex ey = D)
        (hD : Attainable I x y D) :
        vertex (Fin.last γ.pieces) = germFor hg hh I hc hD := by
      subst D
      exact germFor_reindex hg hh I hc ex ey (att (Fin.last γ.pieces)) hD
    exact aux B he hb
  rw [← eend]
  exact reach _

private theorem germSpace_pathConnected
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I) :
    PathConnectedSpace (AttainableGermSpace I) := by
  let base := germFor hg hh I hc (attainable_initial I)
  have hall (a : AttainableGermSpace I) : Joined base a := by
    obtain ⟨y, A, ha, f, hx, he, hf⟩ := a.property
    have eq : germFor hg hh I hc ha = a := by
      apply Subtype.ext
      refine (germFor_eq_section hg hh I hc ha f hx hf).trans ?_
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext he))
    rw [← eq]
    exact joined_terminal_germ hg hh I hc ha
  exact ⟨⟨base⟩, fun a b => (hall a).symm.trans (hall b)⟩

theorem attainableGerm_covering : AttainableGermCovering.{u} := by
  intro n M N _ _ _ _ S T g h hg hh p q I hc
  exact ⟨germProjection_isCoveringMap hg hh I hc, germProjection_surjective hg hh I hc,
    germSpace_pathConnected hg hh I hc⟩

end Geo0702
