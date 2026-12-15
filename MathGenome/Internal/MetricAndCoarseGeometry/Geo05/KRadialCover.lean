import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KRectifiableLift
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSmallBalls
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KContractible
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KRadialCover
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.DiscreteSubset

/-! Evenly covered CAT(0) balls for complete sources with isometric ball charts. -/

open Set Function unitInterval Topology
open scoped ENNReal
open LinearAlgebraicGroups.Geometry.GeodesicSegment (reverse)

namespace Geo05

universe u v

variable {L : Type u} {X : Type v} [MetricSpace L] [MetricSpace X] {e : L → X}

/-- Rectifiable paths from one image point reach every point of the length space. -/
theorem IsBallLocalIsometry.surjective [CompleteSpace L] [Nonempty L] {e : L → X}
    (he : IsBallLocalIsometry e) (hX : LengthSpace X) : Surjective e := by
  obtain ⟨x⟩ := ‹Nonempty L›
  intro y
  have hfin : intrinsicDist (e x) y < ⊤ := by rw [hX]; exact edist_lt_top _ _
  obtain ⟨a, b, γ, hγ, hstart, hend, hlen⟩ :=
    exists_curveLength_lt_of_intrinsicDist_lt hfin
  obtain ⟨η, _, _, hη, _⟩ := exists_rectifiable_lift he hγ hlen x hstart.symm
  exact ⟨η b, (hη (right_mem_Icc.mpr hγ.1)).trans hend⟩

private theorem lift_segment [CompleteSpace L] (he : IsBallLocalIsometry e)
    {B : Set X} {a b : B} (p : GeodesicSegment a b) (x : L) (hx : e x = (a : X)) :
    ∃ q : I → L, Continuous q ∧ q 0 = x ∧ ∀ t, e (q t) = (p.val t : X) := by
  let γ : ℝ → X := Subtype.val ∘ p.val.extend
  have hγ : IsCurve γ 0 1 :=
    ⟨zero_le_one, (continuous_subtype_val.comp p.val.continuous_extend).continuousOn⟩
  have hfin : Rectifiable γ 0 1 := by
    change curveLength (Subtype.val ∘ p.val.extend) 0 1 < ⊤
    rw [curveLength_comp_isometry _ isometry_subtype_coe, curveLength_geodesicSegment p]
    exact edist_lt_top _ _
  obtain ⟨η, hη, h₀, hproj, _⟩ :=
    exists_rectifiable_lift he hγ hfin x (by simpa [γ] using hx)
  refine ⟨η ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.mp hη, h₀, fun t => ?_⟩
  simpa only [comp_apply, γ, p.val.extend_apply t.property] using hproj t.property

private theorem evenlyCovered_of_sections (he : IsLocalHomeomorph e)
    {B : Set X} (hB : IsOpen B) {y : X} (hy : y ∈ B)
    (s : (e ⁻¹' {y}) → B → L)
    (hs : ∀ i, Continuous (s i)) (hproj : ∀ i z, e (s i z) = (z : X))
    (hinj : Injective (fun iz : B × (e ⁻¹' {y}) => s iz.2 iz.1))
    (hex : ∀ x ∈ e ⁻¹' B, ∃ (i : e ⁻¹' {y}) (z : B), s i z = x) :
    IsEvenlyCovered e y (e ⁻¹' {y}) := by
  have : DiscreteTopology (e ⁻¹' {y}) := by
    apply isDiscrete_iff_discreteTopology.mp
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    obtain ⟨U, hU, hxU, hUinj⟩ := he.isLocallyInjective x
    refine ⟨U, hU, ?_⟩
    ext w
    constructor
    · rintro ⟨hwU, hw⟩
      exact mem_singleton_iff.mpr (hUinj hwU hxU (hw.trans hx.symm))
    · rintro rfl
      exact ⟨hxU, hx⟩
  let S (i : e ⁻¹' {y}) (z : B) : e ⁻¹' B :=
    ⟨s i z, show e (s i z) ∈ B from (hproj i z).symm ▸ z.property⟩
  have hSopen (i : e ⁻¹' {y}) : IsOpenMap (S i) := by
    have hcomp : e ∘ s i = (Subtype.val : B → X) := funext (hproj i)
    have hopen := (he.isOpenEmbedding_of_comp
      (hcomp.symm ▸ hB.isOpenEmbedding_subtypeVal) (hs i)).isOpenMap
    intro U hU
    have hpre : (S i) '' U = Subtype.val ⁻¹' (s i '' U) := by
      ext x
      exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, congrArg Subtype.val h⟩,
        fun ⟨z, hz, h⟩ => ⟨z, hz, Subtype.ext h⟩⟩
    rw [hpre]
    exact (hopen U hU).preimage continuous_subtype_val
  let E : B × (e ⁻¹' {y}) ≃ e ⁻¹' B :=
    Equiv.ofBijective (fun zi => S zi.2 zi.1)
      ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun x => by
        obtain ⟨i, z, hz⟩ := hex x x.property
        exact ⟨(z, i), Subtype.ext hz⟩⟩
  have hEc : Continuous E :=
    continuous_prod_of_discrete_right.mpr fun i => (hs i).subtype_mk _
  -- The image of an open set is the union of its open images on the individual sheets.
  have hEo : IsOpenMap E := by
    intro U hU
    have hsplit : E '' U = ⋃ i : e ⁻¹' {y}, S i '' ((fun z : B => (z, i)) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨z, i⟩, hz, rfl⟩
        exact mem_iUnion.mpr ⟨i, z, hz, rfl⟩
      · intro hx
        obtain ⟨i, z, hz, h⟩ := mem_iUnion.mp hx
        exact ⟨(z, i), hz, h⟩
    rw [hsplit]
    exact isOpen_iUnion fun i => hSopen i _ (hU.preimage (continuous_id.prodMk continuous_const))
  refine ⟨inferInstance, B, hy, hB, hB.preimage he.continuous,
    (E.toHomeomorphOfContinuousOpen hEc hEo).symm, fun x => ?_⟩
  change ((E.symm x).1 : X) = e x
  rw [← hproj (E.symm x).2 (E.symm x).1]
  exact congrArg (fun z : e ⁻¹' B => e z) (E.apply_symm_apply x)

private theorem evenlyCovered_cat_ball [CompleteSpace L] (he : IsBallLocalIsometry e)
    {B : Set X} (hB : IsOpen B) (hcat : CAT 0 B) (o : B) :
    IsEvenlyCovered e (o : X) (e ⁻¹' {(o : X)}) := by
  classical
  let F := e ⁻¹' {(o : X)}
  let p (z : B) : GeodesicSegment z o :=
    Classical.choice (KConvexity.uniquelyGeodesic hcat z o).1
  obtain ⟨H, hH, hseg, _, _, _⟩ := KContractible.geodesicContraction hcat o
  let R : C(I × B, X) :=
    ⟨fun tz => (H (tz.2, σ tz.1) : X), continuous_subtype_val.comp (hH.comp
      (continuous_snd.prodMk (continuous_symm.comp continuous_fst)))⟩
  have hR (z : B) (t : I) : R (t, z) = ((reverse (p z)).val t : X) := by
    exact congrArg Subtype.val (hseg z (p z) (σ t))
  have hRend (z : B) : R (1, z) = (z : X) := by rw [hR, (reverse (p z)).val.target]
  have hlift (i : F) (z : B) :=
    lift_segment he (reverse (p z)) (i : L) (show e i = (o : X) from i.property)
  choose q hq hq₀ hqproj using hlift
  have hproj (i : F) (z : B) (t : I) : e (q i z t) = R (t, z) :=
    (hqproj i z t).trans (hR z t).symm
  have hhomeo := he.isLocalHomeomorph
  have hs (i : F) : Continuous (fun z => q i z 1) := by
    have hc : Continuous (fun tz : I × B => q i tz.2 tz.1) :=
      hhomeo.continuous_lift (T2Space.isSeparatedMap e) R
        (funext fun ⟨t, z⟩ => hproj i z t)
        (continuous_const.congr fun z => (hq₀ i z).symm) (hq i)
    exact hc.comp (continuous_const.prodMk continuous_id)
  have hsend (i : F) (z : B) : e (q i z 1) = (z : X) :=
    (hproj i z 1).trans (hRend z)
  refine evenlyCovered_of_sections hhomeo hB o.property (fun i z => q i z 1)
    hs hsend ?_ ?_
  · rintro ⟨z, i⟩ ⟨w, j⟩ h
    have hzw : z = w := Subtype.ext <|
      (hsend i z).symm.trans ((congrArg e h).trans (hsend j w))
    subst w
    have hqeq := (T2Space.isSeparatedMap e).eq_of_comp_eq hhomeo.isLocallyInjective
      (hq i z) (hq j z) (funext fun t => (hproj i z t).trans (hproj j z t).symm) 1 h
    exact Prod.ext rfl (Subtype.ext ((hq₀ i z).symm.trans
      ((congrFun hqeq 0).trans (hq₀ j z))))
  · -- Lifting toward the center identifies the sheet containing a given lift.
    intro x hx
    let z : B := ⟨e x, hx⟩
    obtain ⟨r, hr, hr₀, hrproj⟩ := lift_segment he (p z) x rfl
    let i : F := ⟨r 1, (hrproj 1).trans (congrArg Subtype.val (p z).val.target)⟩
    have hqr : q i z = r ∘ σ :=
      (T2Space.isSeparatedMap e).eq_of_comp_eq hhomeo.isLocallyInjective
        (hq i z) (hr.comp continuous_symm)
        (funext fun t => (hqproj i z t).trans (hrproj (σ t)).symm) 0
        (by simpa only [comp_apply, symm_zero] using hq₀ i z)
    exact ⟨i, z, by simpa only [comp_apply, symm_one, hr₀] using congrFun hqr 1⟩

/-- Complete metric sources with isometric ball charts evenly cover small CAT(0) balls. -/
theorem IsBallLocalIsometry.isCoveringMap [CompleteSpace L] [Nonempty L] {e : L → X}
    (he : IsBallLocalIsometry e) (hX : LengthSpace X) (hloc : LocallyCATZero X) :
    IsCoveringMap e := by
  intro y
  obtain ⟨R, hR, hballs⟩ := hasConvexCATZeroBalls_of_locallyCATZero hX hloc y
  have hhalf : 0 < R / 2 := half_pos hR
  exact evenlyCovered_cat_ball he Metric.isOpen_ball
    (hballs _ hhalf (half_lt_self hR)).1 ⟨y, Metric.mem_ball_self hhalf⟩

end Geo05
