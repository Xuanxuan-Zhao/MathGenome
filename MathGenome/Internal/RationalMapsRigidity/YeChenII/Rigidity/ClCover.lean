import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClCurve
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClCover
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.OpenMapping

open Set Filter Function Topology
open scoped Topology

noncomputable section

namespace YeChenII.ClCover

open ClCurve
open private recip_zero recip_ne recip_leftInverse quartic_analytic reciprocal_analytic
  simple_root chart_coordinate_inverse swap swap_swap overlap_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClCurve

abbrev branchValues : ClCoverSpec.branchValues_type := ClCoverSpec.branchValues

private theorem quartic_zero_iff (s : Roots) (z : ℂ) :
    quartic s z = 0 ↔ z ∈ range s := by
  classical
  change (∏ i : Fin 4, (z - s i)) = 0 ↔ _
  rw [Finset.prod_eq_zero_iff]
  simp only [mem_range, Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

private theorem recipProjection (s : Roots) (p : ReciprocalPatch s) :
    projection s (reciprocalInclusion s p) = DiskSpec.infinityChart.symm p.val.1 := by
  by_cases h : p.val.1 = 0
  · rw [recip_zero s p h]
    change DiskSpec.sphereInfty = D12Complex.infinityParametrization p.val.1
    rw [h, D12Complex.infinityParametrization_zero]
  · rw [recip_ne s p h]
    exact (D12Complex.infinityParametrization_ne_zero _ h).symm

theorem projection_continuous : ClCoverSpec.projection_continuous_type := by
  intro s
  have hf : Continuous (projection s ∘ finiteInclusion s) :=
    D12Complex.continuous_sphereFinite.comp (continuous_fst.comp continuous_subtype_val)
  have hr : Continuous (projection s ∘ reciprocalInclusion s) := by
    convert D12Complex.continuous_infinityParametrization.comp
      (continuous_fst.comp (continuous_subtype_val : Continuous (Subtype.val :
        ReciprocalPatch s → ℂ × ℂ))) using 1
    exact funext (recipProjection s)
  exact continuous_def.mpr fun U hU => ⟨hU.preimage hf, hU.preimage hr⟩

theorem projection_surjective : ClCoverSpec.projection_surjective_type := by
  intro s y
  induction y using OnePoint.rec with
  | infty => exact ⟨Sum.inr ⟨1, by simp⟩, rfl⟩
  | coe z =>
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (quartic s z) zero_lt_two
    exact ⟨finiteInclusion s ⟨(z, w), hw⟩, rfl⟩

theorem involution_involutive : ClCoverSpec.involution_involutive_type := by
  intro s x
  cases (show FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} from x) with
  | inl p => exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl (neg_neg _)))
  | inr p => exact congrArg Sum.inr (Subtype.ext (neg_neg _))

private theorem projection_involution (s : Roots) (x : Curve s) :
    projection s (involution s x) = projection s x := by
  cases (show FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} from x) <;> rfl

theorem projection_fiber : ClCoverSpec.projection_fiber_type := by
  intro s x
  ext y
  change projection s y = projection s x ↔ y = x ∨ y = involution s x
  refine ⟨?_, fun h => h.elim (fun e => congrArg (projection s) e)
    (fun e => (congrArg (projection s) e).trans (projection_involution s x))⟩
  cases (show FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} from x) <;>
    cases (show FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} from y)
  case inl.inl p q =>
    intro h
    have hz : q.val.1 = p.val.1 := OnePoint.coe_injective h
    have hsq : q.val.2 ^ 2 = p.val.2 ^ 2 := q.property.trans (hz ▸ p.property.symm)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).imp
      (fun hw => congrArg Sum.inl (Subtype.ext (Prod.ext hz hw)))
      (fun hw => congrArg Sum.inl (Subtype.ext (Prod.ext hz hw)))
  case inl.inr p q => exact fun h => (OnePoint.infty_ne_coe _ h).elim
  case inr.inl p q => exact fun h => (OnePoint.coe_ne_infty _ h).elim
  case inr.inr p q =>
    intro _
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (q.property.trans p.property.symm)).imp
      (fun h => congrArg Sum.inr (Subtype.ext h))
      (fun h => congrArg Sum.inr (Subtype.ext h))

private theorem finite_mem_branch (s : Roots) (z : ℂ) :
    DiskSpec.sphereFinite z ∈ branchValues s ↔ quartic s z = 0 := by
  rw [quartic_zero_iff]
  exact ⟨fun ⟨i, h⟩ => ⟨i, OnePoint.coe_injective h⟩,
    fun ⟨i, h⟩ => ⟨i, congrArg DiskSpec.sphereFinite h⟩⟩

private theorem infinity_not_branch (s : Roots) : DiskSpec.sphereInfty ∉ branchValues s :=
  fun ⟨_, h⟩ => OnePoint.coe_ne_infty _ h

theorem involution_fixed : ClCoverSpec.involution_fixed_type := by
  intro s x
  cases (show FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} from x) with
  | inl p =>
    change Sum.inl (⟨(p.val.1, -p.val.2), _⟩ : FinitePatch s) = Sum.inl p ↔
      DiskSpec.sphereFinite p.val.1 ∈ branchValues s
    have hp : p.val.2 ^ 2 = quartic s p.val.1 := p.property
    rw [finite_mem_branch, ← hp, pow_eq_zero_iff (by decide : 2 ≠ 0)]
    constructor
    · intro h
      have hw := congrArg (fun q : FinitePatch s => q.val.2) (Sum.inl.inj h)
      change -(p.val.2) = p.val.2 at hw
      linear_combination -hw / 2
    · intro h
      exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl (by simp [h])))
  | inr p =>
    refine ⟨fun h => ?_, fun h => (infinity_not_branch s h).elim⟩
    have hv := congrArg Subtype.val (Sum.inr.inj h)
    change -p.val = p.val at hv
    have hzero : p.val = 0 := by linear_combination -hv / 2
    have hp := p.property
    rw [hzero] at hp
    norm_num at hp

theorem infinity_fiber : ClCoverSpec.infinity_fiber_type := by
  intro s
  let p : ReciprocalPatch s := ⟨(0, 1), by simp [ClCurveSpec.reciprocalQuartic]⟩
  let m : ReciprocalPatch s := ⟨(0, -1), by simp [ClCurveSpec.reciprocalQuartic]⟩
  have hp := recip_zero s p rfl
  have hm := recip_zero s m rfl
  have hi : involution s (reciprocalInclusion s p) = reciprocalInclusion s m := by
    rw [hp, hm]
    exact congrArg Sum.inr (Subtype.ext rfl)
  have hproj : projection s (reciprocalInclusion s p) = DiskSpec.sphereInfty := by rw [hp]; rfl
  refine ⟨p, m, rfl, rfl, ?_, ?_⟩
  · intro h
    have hb : projection s (reciprocalInclusion s p) ∈ branchValues s :=
      (involution_fixed s _).mp (hi.trans h.symm)
    exact infinity_not_branch s (hproj ▸ hb)
  · change projection s ⁻¹' {DiskSpec.sphereInfty} = {reciprocalInclusion s p, reciprocalInclusion s m}
    rw [← hproj, projection_fiber]
    exact congrArg (fun x => {reciprocalInclusion s p, x}) hi

private theorem patch_cover (s : Roots) :
    range (finiteInclusion s) ∪ range (reciprocalInclusion s) = univ := by
  apply eq_univ_of_forall
  intro x
  cases (show FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} from x) with
  | inl p => exact Or.inl (mem_range_self p)
  | inr v =>
    let p : ReciprocalPatch s := ⟨(0, v.val),
      by simpa [ClCurveSpec.reciprocalQuartic] using v.property⟩
    exact Or.inr ⟨p, recip_zero s p rfl⟩

private theorem compact_piece {P : ℂ → ℂ} (hP : Continuous P) :
    IsCompact {p : Locus P | ‖p.val.1‖ ≤ 1} := by
  let B := Metric.closedBall (0 : ℂ) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := ((hB.image hP).image continuous_norm).bddAbove
  let R := max M 1
  let C : Set (ℂ × ℂ) := {p | p.2 ^ 2 = P p.1}
  have hC : IsClosed C := isClosed_eq (continuous_snd.pow 2) (hP.comp continuous_fst)
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' {p : Locus P | ‖p.val.1‖ ≤ 1} =
      (B ×ˢ Metric.closedBall 0 R) ∩ C := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqB : q.val.1 ∈ B := by simpa [B, mem_closedBall_zero_iff] using hq
      have hbound := hM (show ‖P q.val.1‖ ∈ norm '' (P '' B) from
        ⟨_, ⟨_, hqB, rfl⟩, rfl⟩)
      have hsq : ‖q.val.2‖ ^ 2 = ‖P q.val.1‖ := by rw [← norm_pow, q.property]
      refine ⟨⟨hqB, mem_closedBall_zero_iff.mpr ?_⟩, q.property⟩
      have h1 : 1 ≤ R := le_max_right _ _
      have hMR : M ≤ R := le_max_left _ _
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖q.val.2‖ from lt_of_lt_of_le zero_lt_one
        (h1.trans h.le))]
    · rintro ⟨⟨hz, _⟩, hp⟩
      exact ⟨⟨p, hp⟩, mem_closedBall_zero_iff.mp hz, rfl⟩
  rw [he]
  exact (hB.prod (isCompact_closedBall _ _)).inter_right hC

theorem compact : ClCoverSpec.compact_type := by
  intro s
  have hf := (compact_piece (continuous_iff_continuousAt.mpr fun z =>
    (quartic_analytic s z).continuousAt)).image (finiteInclusion_openEmbedding s).continuous
  have hr := (compact_piece (continuous_iff_continuousAt.mpr fun z =>
    (reciprocal_analytic s z).continuousAt)).image (reciprocalInclusion_openEmbedding s).continuous
  refine ⟨(hf.union hr).of_isClosed_subset isClosed_univ ?_⟩
  intro x _
  change FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} at x
  cases x with
  | inl p =>
    by_cases hz : ‖p.val.1‖ ≤ 1
    · exact Or.inl ⟨p, hz, rfl⟩
    · have hz := lt_of_not_ge hz
      have hn : p.val.1 ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
      let r : ReciprocalPatch s := ⟨swap p.val, reciprocalEquation s _ _ hn p.property⟩
      have hi : reciprocalInclusion s r = finiteInclusion s p := by
        rw [recip_ne s r (inv_ne_zero hn)]
        exact congrArg Sum.inl (Subtype.ext (swap_swap hn))
      refine Or.inr ⟨r, ?_, hi⟩
      change ‖p.val.1⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz.le
  | inr v =>
    let p : ReciprocalPatch s := ⟨(0, v.val),
      by simpa [ClCurveSpec.reciprocalQuartic] using v.property⟩
    exact Or.inr ⟨p, by simp [p], recip_zero s p rfl⟩

private theorem separate_in_patch {A X : Type*} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace X] {f : A → X} (hf : IsOpenEmbedding f) {a b : A} (hab : f a ≠ f b) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ f a ∈ U ∧ f b ∈ V ∧ Disjoint U V := by
  obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation (fun e => hab (congrArg f e))
  refine ⟨f '' U, f '' V, hf.isOpenMap _ hU, hf.isOpenMap _ hV, mem_image_of_mem _ ha,
    mem_image_of_mem _ hb, ?_⟩
  rw [Set.disjoint_left] at hd ⊢
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  exact hd ha (hf.injective he ▸ hb)

theorem hausdorff : ClCoverSpec.hausdorff_type := by
  intro s
  apply (t2Space_iff _).mpr
  intro x y hxy
  by_cases hp : projection s x = projection s y
  · change FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} at x y
    cases x <;> cases y
    case inl.inl p q => exact separate_in_patch (finiteInclusion_openEmbedding s) hxy
    case inl.inr p q => exact (OnePoint.coe_ne_infty _ hp).elim
    case inr.inl p q => exact (OnePoint.infty_ne_coe _ hp).elim
    case inr.inr p q =>
      let v (a : {v : ℂ // v ^ 2 = 1}) : ReciprocalPatch s :=
        ⟨(0, a.val), by simpa [ClCurveSpec.reciprocalQuartic] using a.property⟩
      have hv (a) : reciprocalInclusion s (v a) = Sum.inr a := recip_zero s (v a) rfl
      rw [← hv p, ← hv q] at hxy ⊢
      exact separate_in_patch (reciprocalInclusion_openEmbedding s) hxy
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hp
    exact ⟨_, _, hU.preimage (projection_continuous s), hV.preimage (projection_continuous s),
      hx, hy, hd.preimage _⟩

theorem secondCountable : ClCoverSpec.secondCountable_type := by
  intro s
  let U : Bool → Set (Curve s)
    | false => range (finiteInclusion s)
    | true => range (reciprocalInclusion s)
  let : ∀ b, SecondCountableTopology (U b) := fun b => by
    cases b
    · exact (finiteInclusion_openEmbedding s).isEmbedding.toHomeomorph.symm.secondCountableTopology
    · exact (reciprocalInclusion_openEmbedding s).isEmbedding.toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
  · intro b
    cases b
    · exact (finiteInclusion_openEmbedding s).isOpen_range
    · exact (reciprocalInclusion_openEmbedding s).isOpen_range
  · rw [← patch_cover s]
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨b, hb⟩ => by cases b; exact Or.inl hb; exact Or.inr hb,
      fun h => h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)⟩

private def baseChart (recip : Bool) : OpenPartialHomeomorph DiskSpec.S ℂ :=
  if recip then
    { toPartialEquiv := DiskSpec.infinityChart
      continuousOn_toFun := D12Complex.continuousOn_infinityCoordinate
      continuousOn_invFun := D12Complex.continuous_infinityParametrization.continuousOn
      open_source := D12Complex.infinityChart_homeomorph.1
      open_target := isOpen_univ }
  else
    { toPartialEquiv := DiskSpec.finiteChart
      continuousOn_toFun := D12Complex.continuousOn_finiteCoordinate
      continuousOn_invFun := D12Complex.continuous_sphereFinite.continuousOn
      open_source := D12Complex.finiteChart_homeomorph.1
      open_target := isOpen_univ }

private theorem baseChart_target (b : Bool) : (baseChart b).target = univ := by
  cases b <;> rfl

private theorem baseChart_symm_open (b : Bool) : IsOpenMap (baseChart b).symm :=
  (baseChart b).symm.isOpenEmbedding (baseChart_target b) |>.isOpenMap

private def usesReciprocal : ChartKind → Bool
  | .reciprocal => true
  | _ => false

private theorem projection_patch (s : Roots) (c : Chart s) {x : Curve s}
    (hx : x ∈ c.chart.source) :
    projection s x = (baseChart (usesReciprocal c.kind)).symm
      (coordinates s c.kind x).1 := by
  have hd := c.source_subset hx
  cases hk : c.kind with
  | finite | branch =>
    rw [hk] at hd
    obtain ⟨p, rfl⟩ := hd.1
    rfl
  | reciprocal =>
    rw [hk] at hd
    obtain ⟨p, rfl⟩ := hd.1
    change projection s (reciprocalInclusion s p) =
      DiskSpec.infinityChart.symm (reciprocalCoordinates s (reciprocalInclusion s p)).1
    rw [recip_leftInverse]
    exact recipProjection s p

theorem regular_chart : ClCoverSpec.regular_chart_type := by
  intro s x hx
  change FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} at x
  cases x with
  | inl p =>
    have hw : p.val.2 ≠ 0 := by
      intro h
      apply hx
      apply (finite_mem_branch s _).mpr
      simpa [h] using p.property.symm
    obtain ⟨c, hk, hc⟩ := chart_exists s .finite (finiteInclusion s p) ⟨mem_range_self p, hw⟩
    refine ⟨c, hc, Or.inl ⟨hk, OnePoint.coe_ne_infty _, ?_⟩⟩
    intro y hy
    have h := projection_patch s c hy
    have he := c.coordinate_eq hy
    rw [hk] at h he
    change projection s y = DiskSpec.finiteChart.symm (c.chart y)
    rw [he]
    exact h
  | inr v =>
    let p : ReciprocalPatch s := ⟨(0, v.val),
      by simpa [ClCurveSpec.reciprocalQuartic] using v.property⟩
    have hi : reciprocalInclusion s p = Sum.inr v := recip_zero s p rfl
    have hv : v.val ≠ 0 := by
      intro h
      simpa [h] using v.property
    have hd : reciprocalInclusion s p ∈ chartDomain s .reciprocal := by
      refine ⟨mem_range_self p, ?_⟩
      change (reciprocalCoordinates s (reciprocalInclusion s p)).2 ≠ 0
      rw [recip_leftInverse]
      exact hv
    obtain ⟨c, hk, hc⟩ := chart_exists s .reciprocal _ hd
    refine ⟨c, hi ▸ hc, Or.inr ⟨hk, rfl, ?_⟩⟩
    intro y hy
    have h := projection_patch s c hy
    have he := c.coordinate_eq hy
    rw [hk] at h he
    change projection s y = DiskSpec.infinityChart.symm (c.chart y)
    rw [he]
    exact h

private def restrictChart {s : Roots} (c : Chart s) (U : Set (Curve s)) (hU : IsOpen U) :
    Chart s where
  kind := c.kind
  chart := c.chart.restrOpen U hU
  source_subset := by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left.trans c.source_subset
  coordinate_eq := by rw [OpenPartialHomeomorph.restrOpen_source]; exact c.coordinate_eq.mono inter_subset_left
  first_analytic := fun u hu => c.first_analytic u (show u ∈ c.chart.target ∩ _ from hu).1
  second_analytic := fun u hu => c.second_analytic u (show u ∈ c.chart.target ∩ _ from hu).1

private theorem finite_projection (s : Roots) {x : Curve s}
    (hx : x ∈ range (finiteInclusion s)) :
    DiskSpec.finiteChart (projection s x) = (finiteCoordinates s x).1 := by
  obtain ⟨p, rfl⟩ := hx
  rfl

theorem branch_chart : ClCoverSpec.branch_chart_type := by
  intro s x i hx
  change projection s x = DiskSpec.sphereFinite (s i) at hx
  have hQ : quartic s (s i) = 0 := (quartic_zero_iff s _).mpr (mem_range_self i)
  have hQ' := simple_root s hQ
  have hA := quartic_analytic s (s i)
  let hD := hA.hasStrictDerivAt.hasStrictFDerivAt_equiv hQ'
  let E := hD.toOpenPartialHomeomorph (quartic s)
  have hE : (E : ℂ → ℂ) = quartic s := hD.toOpenPartialHomeomorph_coe
  have hEi : s i ∈ E.source := hD.mem_toOpenPartialHomeomorph_source
  let A := {u | AnalyticAt ℂ E.symm u}
  have hAO : IsOpen A := isOpen_analyticAt ℂ _
  let e := (E.symm.restrOpen A hAO).symm
  have hAe : E (s i) ∈ A := by
    rw [hE]
    exact hA.analyticAt_localInverse hQ'
  have hei : s i ∈ e.source := by
    exact ⟨E.map_source hEi, hAe⟩
      |> fun h => (E.symm.restrOpen A hAO).map_source h
        |> fun hh => (E.left_inv hEi) ▸ hh
  have heEq : (e : ℂ → ℂ) = quartic s := hE
  have hSource : x ∈ range (finiteInclusion s) := by
    change FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} at x
    cases x with
    | inl p => exact mem_range_self p
    | inr v => exact (OnePoint.infty_ne_coe _ hx).elim
  have hz : (finiteCoordinates s x).1 = s i := by
    rw [← finite_projection s hSource, hx]
    rfl
  have hw : (finiteCoordinates s x).2 = 0 := by
    obtain ⟨p, hp⟩ := hSource
    rw [← hp] at hz ⊢
    change p.val.1 = s i at hz
    change p.val.2 = 0
    have hs : p.val.2 ^ 2 = 0 := p.property.trans (hz ▸ hQ)
    simpa using hs
  obtain ⟨c, hk, hc⟩ := chart_exists s .branch x ⟨hSource, hz ▸ hQ'⟩
  let U := c.chart.source ∩ (fun y => (finiteCoordinates s y).1) ⁻¹' e.source
  have hcoord (y) (hy : y ∈ c.chart.source) :=
    finite_projection s (show y ∈ range (finiteInclusion s) from by
      have hd := c.source_subset hy
      rw [hk] at hd
      exact hd.1)
  have hU : IsOpen U := by
    have hf : ContinuousOn (fun y => (finiteCoordinates s y).1) c.chart.source := by
      have hb : ContinuousOn ((baseChart false) ∘ projection s) c.chart.source :=
        (baseChart false).continuousOn.comp (projection_continuous s).continuousOn
          (fun y hy => by
            have hd := c.source_subset hy
            rw [hk] at hd
            obtain ⟨p, rfl⟩ := hd.1
            exact OnePoint.coe_ne_infty _)
      exact hb.congr (fun y hy => (hcoord y hy).symm)
    exact hf.isOpen_inter_preimage c.chart.open_source e.open_source
  have hxU : x ∈ U := ⟨hc, show (finiteCoordinates s x).1 ∈ e.source from hz.symm ▸ hei⟩
  refine ⟨restrictChart c U hU, e, hk, ⟨hc, hxU⟩, ?_, hei, ?_, ?_, ?_, ?_⟩
  · change c.chart x = 0
    have he := c.coordinate_eq hc
    rw [hk] at he
    exact he.trans hw
  · exact fun u _ => congrFun heEq u
  · rw [heEq]
    exact fun z _ => quartic_analytic s z
  · intro u hu
    have hu' : u ∈ E.target ∩ A := hu
    exact hu'.2
  · intro y hy
    have hys : y ∈ c.chart.source ∩ U := hy
    have hd := c.source_subset hys.1
    have he := c.coordinate_eq hys.1
    rw [hk] at hd he
    change DiskSpec.finiteChart (projection s y) ∈ e.source ∧
      e (DiskSpec.finiteChart (projection s y)) = c.chart y ^ 2
    rw [hcoord y hys.1]
    refine ⟨hys.2.2, ?_⟩
    rw [heEq, he]
    obtain ⟨p, rfl⟩ := hd.1
    exact p.property.symm

private theorem projection_local_homeomorph {s : Roots} {x : Curve s}
    (hx : projection s x ∉ branchValues s) :
    ∃ e : OpenPartialHomeomorph (Curve s) DiskSpec.S, x ∈ e.source ∧
      EqOn e (projection s) e.source := by
  obtain ⟨c, hc, h | h⟩ := regular_chart s x hx
  · let e := c.chart.trans (baseChart false).symm
    have hsource : e.source = c.chart.source := by
      rw [OpenPartialHomeomorph.trans_source]
      simp [baseChart_target]
    exact ⟨e, hsource ▸ hc, fun y hy => (h.2.2 (hsource ▸ hy)).symm⟩
  · let e := c.chart.trans (baseChart true).symm
    have hsource : e.source = c.chart.source := by
      rw [OpenPartialHomeomorph.trans_source]
      simp [baseChart_target]
    exact ⟨e, hsource ▸ hc, fun y hy => (h.2.2 (hsource ▸ hy)).symm⟩

theorem projection_open : ClCoverSpec.projection_open_type := by
  intro s U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  by_cases hb : projection s x ∈ branchValues s
  · obtain ⟨i, hi⟩ := hb
    obtain ⟨c, e, hk, hc, hzero, _, _, _, _, hform⟩ := branch_chart s x i hi.symm
    let V := c.chart '' (c.chart.source ∩ U)
    have hV : IsOpen V := c.chart.isOpen_image_source_inter hU
    have hVx : c.chart x ∈ V := mem_image_of_mem _ ⟨hc, hx⟩
    let W := (fun z : ℂ => z ^ 2) '' V
    have hW : IsOpen W := (Complex.isOpenQuotientMap_pow 2).isOpenMap _ hV
    have hw : W ⊆ e.target := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨hmem, he⟩ := hform hq.1
      change c.chart q ^ 2 ∈ e.target
      exact he ▸ e.map_source hmem
    have hN : IsOpen ((baseChart false).symm '' (e.symm '' W)) :=
      baseChart_symm_open false _ (e.isOpen_image_symm_of_subset_target hW hw)
    have hproj (q : Curve s) (hq : q ∈ c.chart.source) :
        (baseChart false).symm (DiskSpec.finiteChart (projection s q)) = projection s q := by
      have hd := c.source_subset hq
      rw [hk] at hd
      obtain ⟨p, rfl⟩ := hd.1
      rfl
    have heq (q : Curve s) (hq : q ∈ c.chart.source) :
        (baseChart false).symm (e.symm (c.chart q ^ 2)) = projection s q := by
      obtain ⟨hm, he⟩ := hform hq
      rw [← he, e.left_inv hm]
      exact hproj q hq
    apply mem_of_superset (hN.mem_nhds ?_) ?_
    · exact ⟨_, ⟨_, ⟨_, hVx, rfl⟩, rfl⟩, heq x hc⟩
    · rintro _ ⟨_, ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨q, hq.2, (heq q hq.1).symm⟩
  · obtain ⟨e, he, hf⟩ := projection_local_homeomorph hb
    apply mem_of_superset ((e.isOpen_image_source_inter hU).mem_nhds ?_) ?_
    · exact ⟨x, ⟨he, hx⟩, hf he⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq.2, (hf hq.1).symm⟩

theorem connected : ClCoverSpec.connected_type := by
  intro s
  have : CompactSpace (Curve s) := compact s
  have : Nonempty (Curve s) := ⟨(projection_surjective s DiskSpec.sphereInfty).choose⟩
  have hpre : PreconnectedSpace (Curve s) := by
    apply preconnectedSpace_iff_clopen.mpr
    intro U hU
    by_cases h₀ : U.Nonempty
    · right
      by_contra h₁
      have hC : Uᶜ.Nonempty := nonempty_compl.mpr h₁
      have hpi (V : Set (Curve s)) (hV : IsClopen V) (hne : V.Nonempty) :
          projection s '' V = univ := by
        have hcl : IsClopen (projection s '' V) :=
          ⟨(projection_continuous s).isClosedMap _ hV.1, projection_open s _ hV.2⟩
        exact ((preconnectedSpace_iff_clopen.mp
          (inferInstance : PreconnectedSpace DiskSpec.S)) _ hcl).resolve_left (hne.image _).ne_empty
      let y := DiskSpec.sphereFinite (s 0)
      obtain ⟨x, hx, hxy⟩ : y ∈ projection s '' U := hpi U hU h₀ ▸ mem_univ y
      obtain ⟨z, hz, hzy⟩ : y ∈ projection s '' Uᶜ := hpi Uᶜ hU.compl hC ▸ mem_univ y
      have hfix : involution s x = x := (involution_fixed s x).mpr (show projection s x ∈ branchValues s from
        hxy.symm ▸ (show y ∈ branchValues s from mem_range_self (0 : Fin 4)))
      have hm : z ∈ projection s ⁻¹' {projection s x} := hzy.trans hxy.symm
      rw [projection_fiber] at hm
      change z = x ∨ z = involution s x at hm
      exact hz (hm.elim id (·.trans hfix) ▸ hx)
    · exact Or.inl (not_nonempty_iff_eq_empty.mp h₀)
  exact { toNonempty := ‹Nonempty (Curve s)›
          toPreconnectedSpace := hpre }

theorem double_cover : ClCoverSpec.double_cover_type := by
  intro s y hy
  change y ∉ branchValues s at hy
  have : T2Space (Curve s) := hausdorff s
  have : CompactSpace (Curve s) := compact s
  obtain ⟨x, hx⟩ := projection_surjective s y
  let z := involution s x
  have hz : projection s z = y := (projection_involution s x).trans hx
  have hne : x ≠ z := fun h => hy (hx ▸ (involution_fixed s x).mp h.symm)
  obtain ⟨U, V, hU, hV, hxU, hzV, hUV⟩ := t2_separation hne
  obtain ⟨a, ha, haEq⟩ := projection_local_homeomorph (hx.symm ▸ hy)
  obtain ⟨b, hb, hbEq⟩ := projection_local_homeomorph (hz.symm ▸ hy)
  let A := a.restrOpen U hU
  let B := b.restrOpen V hV
  have hxa : x ∈ A.source := ⟨ha, hxU⟩
  have hzb : z ∈ B.source := ⟨hb, hzV⟩
  have hya : y ∈ A.target := (haEq ha |>.trans hx) ▸ A.map_source hxa
  have hyb : y ∈ B.target := (hbEq hb |>.trans hz) ▸ B.map_source hzb
  let K := (A.source ∪ B.source)ᶜ
  have hK : IsClosed K := (A.open_source.union B.open_source).isClosed_compl
  have hyK : y ∉ projection s '' K := by
    rintro ⟨p, hp, hpy⟩
    have hh : p ∈ projection s ⁻¹' {projection s x} := hpy.trans hx.symm
    rw [projection_fiber] at hh
    change p = x ∨ p = z at hh
    exact hp (hh.elim (fun h => Or.inl (h.symm ▸ hxa)) (fun h => Or.inr (h.symm ▸ hzb)))
  have hbranch : IsClosed (branchValues s) := (finite_range _).isClosed
  let W := (A.target ∩ B.target) ∩ (projection s '' K ∪ branchValues s)ᶜ
  have hW : IsOpen W := (A.open_target.inter B.open_target).inter
    (((projection_continuous s).isClosedMap _ hK).union hbranch).isOpen_compl
  have hyW : y ∈ W := ⟨⟨hya, hyb⟩, fun h => h.elim hyK hy⟩
  let e₁ := (A.symm.restrOpen W hW).symm
  let e₂ := (B.symm.restrOpen W hW).symm
  have h₁ : e₁.target = W := inter_eq_right.mpr (fun _ h => h.1.1)
  have h₂ : e₂.target = W := inter_eq_right.mpr (fun _ h => h.1.2)
  have hs₁ : e₁.source = A.source ∩ A ⁻¹' W := rfl
  have hs₂ : e₂.source = B.source ∩ B ⁻¹' W := rfl
  refine ⟨e₁, e₂, h₁.symm ▸ hyW, h₁.trans h₂.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁]
    exact fun _ h hb => h.2 (Or.inr hb)
  · rw [hs₁, hs₂]
    exact hUV.mono (fun _ h => h.1.2) (fun _ h => h.1.2)
  · rw [h₁, hs₁, hs₂]
    change projection s ⁻¹' W = _
    ext p
    constructor
    · intro hp
      have hAB : p ∈ A.source ∪ B.source := by
        by_contra h
        exact hp.2 (Or.inl ⟨p, h, rfl⟩)
      exact hAB.elim (fun h => Or.inl ⟨h, show A p ∈ W from (haEq h.1).symm ▸ hp⟩)
        (fun h => Or.inr ⟨h, show B p ∈ W from (hbEq h.1).symm ▸ hp⟩)
    · intro hp
      exact hp.elim (fun h => show projection s p ∈ W from haEq h.1.1 ▸ h.2)
        (fun h => show projection s p ∈ W from hbEq h.1.1 ▸ h.2)
  · intro p hp
    exact haEq (show p ∈ A.source ∩ A ⁻¹' W from hp).1.1
  · intro p hp
    exact hbEq (show p ∈ B.source ∩ B ⁻¹' W from hp).1.1

private def sphereCoordinateKind : Bool → D12Complex.SphereCoordinate
  | false => .finite
  | true => .reciprocal

private theorem baseChart_partial (b : Bool) :
    (baseChart b).toPartialEquiv = D12Complex.sphereCoordinate (sphereCoordinateKind b) := by
  cases b <;> rfl

theorem projection_holomorphic : ClCoverSpec.projection_holomorphic_type := by
  intro s c
  let f := projection s ∘ c.chart.symm
  refine ⟨c.chart.open_target, ?_⟩
  intro u hu
  let b := usesReciprocal c.kind
  have hformula (v : ℂ) (hv : v ∈ c.chart.target) :
      f v = (baseChart b).symm (coordinates s c.kind (c.chart.symm v)).1 := by
    have h := projection_patch s c (c.chart.map_target hv)
    exact h
  have hbase : ∀ v ∈ c.chart.target, f v ∈ (baseChart b).source := by
    intro v hv
    rw [hformula v hv]
    exact (baseChart b).map_target (by rw [baseChart_target]; trivial)
  refine ⟨(projection_continuous s).continuousAt.comp
    (c.chart.continuousOn_symm.continuousAt (c.chart.open_target.mem_nhds hu)),
    sphereCoordinateKind b, ?_, ?_⟩
  · rw [← baseChart_partial]
    exact hbase u hu
  · refine ⟨c.chart.target, hu, c.chart.open_target, ?_⟩
    intro v hv
    apply AnalyticAt.differentiableAt
    apply (c.first_analytic v hv).congr
    filter_upwards [c.chart.open_target.mem_nhds hv] with w hw
    have he : (baseChart b) (f w) = (coordinates s c.kind (c.chart.symm w)).1 := by
      rw [hformula w hw]
      exact (baseChart b).right_inv (by rw [baseChart_target]; trivial)
    rw [← baseChart_partial]
    exact he.symm

theorem omega_holomorphic_nonzero : ClCoverSpec.omega_holomorphic_nonzero_type := by
  intro s c
  change AnalyticOnNhd ℂ (omega c) c.chart.target ∧ _
  have h (u : ℂ) (hu : u ∈ c.chart.target) : c.chart.symm u ∈ chartDomain s c.kind :=
    c.source_subset (c.chart.map_target hu)
  constructor
  · intro u hu
    have h₁ := c.first_analytic u hu
    have h₂ := c.second_analytic u hu
    have hd := h u hu
    unfold omega ClCurveSpec.omega
    cases hk : c.kind with
    | finite =>
      rw [hk] at h₂ hd
      exact analyticAt_const.div h₂ hd.2
    | branch =>
      rw [hk] at h₁ hd
      exact analyticAt_const.div ((quartic_analytic s _).deriv.comp h₁) hd.2
    | reciprocal =>
      rw [hk] at h₂ hd
      exact analyticAt_const.div h₂ hd.2
  · intro u hu
    have hd := h u hu
    change omega c u ≠ 0
    unfold omega ClCurveSpec.omega
    cases hk : c.kind <;> rw [hk] at hd <;> exact div_ne_zero (by norm_num) hd.2

theorem omega_square : ClCoverSpec.omega_square_type := by
  intro s c u hu
  dsimp only
  have hd := c.source_subset (c.chart.map_target hu)
  have h₁ := c.first_analytic u hu
  have hcoord (v) (hv : v ∈ c.chart.target) := chart_coordinate_inverse c hv
  have hn := c.chart.open_target.mem_nhds hu
  change _ = _ * omega c u ^ 2
  unfold omega ClCurveSpec.omega
  cases hk : c.kind with
  | finite =>
    rw [hk] at hd
    let z (v : ℂ) := (finiteCoordinates s (c.chart.symm v)).1
    let w (v : ℂ) := (finiteCoordinates s (c.chart.symm v)).2
    change deriv z u ^ 2 = quartic s (z u) * (1 / w u) ^ 2
    have hid : z =ᶠ[𝓝 u] id := Filter.mem_of_superset hn fun v hv => by
      have he := hcoord v hv
      rw [hk] at he
      exact he
    have hEq : quartic s (z u) = w u ^ 2 := by
      obtain ⟨p, hp⟩ := hd.1
      rw [show z u = p.val.1 by exact congrArg (fun x => (finiteCoordinates s x).1) hp.symm,
        show w u = p.val.2 by exact congrArg (fun x => (finiteCoordinates s x).2) hp.symm]
      exact p.property.symm
    have hw : w u ≠ 0 := hd.2
    rw [hid.deriv_eq, deriv_id, hEq]
    field_simp
  | reciprocal =>
    rw [hk] at hd
    let z (v : ℂ) := (reciprocalCoordinates s (c.chart.symm v)).1
    let w (v : ℂ) := (reciprocalCoordinates s (c.chart.symm v)).2
    change deriv z u ^ 2 = reciprocalQuartic s (z u) * (-1 / w u) ^ 2
    have hid : z =ᶠ[𝓝 u] id := Filter.mem_of_superset hn fun v hv => by
      have he := hcoord v hv
      rw [hk] at he
      exact he
    have hEq : reciprocalQuartic s (z u) = w u ^ 2 := by
      obtain ⟨p, hp⟩ := hd.1
      have h := (congrArg (reciprocalCoordinates s) hp).symm.trans (recip_leftInverse s p)
      rw [show z u = p.val.1 from congrArg Prod.fst h,
        show w u = p.val.2 from congrArg Prod.snd h]
      exact p.property.symm
    have hw : w u ≠ 0 := hd.2
    rw [hid.deriv_eq, deriv_id, hEq]
    field_simp
  | branch =>
    rw [hk] at hd h₁
    let z (v : ℂ) := (finiteCoordinates s (c.chart.symm v)).1
    let w (v : ℂ) := (finiteCoordinates s (c.chart.symm v)).2
    change deriv z u ^ 2 = quartic s (z u) * (2 / deriv (quartic s) (z u)) ^ 2
    have hEq (v : ℂ) (hv : v ∈ c.chart.target) : quartic s (z v) = v ^ 2 := by
      have hdv := c.source_subset (c.chart.map_target hv)
      have he := hcoord v hv
      rw [hk] at hdv he
      change w v = v at he
      calc
        quartic s (z v) = w v ^ 2 := ?_
        _ = v ^ 2 := congrArg (· ^ 2) he
      obtain ⟨p, hp⟩ := hdv.1
      rw [show z v = p.val.1 by exact congrArg (fun x => (finiteCoordinates s x).1) hp.symm,
        show w v = p.val.2 by exact congrArg (fun x => (finiteCoordinates s x).2) hp.symm]
      exact p.property.symm
    have hdZ : HasDerivAt z (deriv z u) u := h₁.differentiableAt.hasDerivAt
    have hdQ := (quartic_analytic s (z u)).differentiableAt.hasDerivAt.comp u hdZ
    have hder := hdQ.deriv.symm.trans ((show (fun v => quartic s (z v)) =ᶠ[𝓝 u] (fun v => v ^ 2) from
      Filter.mem_of_superset hn hEq).deriv_eq.trans ((hasDerivAt_id u).pow 2).deriv)
    have hQ' : deriv (quartic s) (z u) ≠ 0 := hd.2
    have hD : deriv z u = (2 * u) / deriv (quartic s) (z u) := by
      apply (eq_div_iff hQ').mpr
      rw [mul_comm]
      simpa using hder
    rw [hD, hEq u hu]
    ring

private def negatePair (p : ℂ × ℂ) : ℂ × ℂ := (p.1, -p.2)

private def negatePatch (P : ℂ → ℂ) (p : Locus P) : Locus P :=
  ⟨negatePair p.val, by simpa [negatePair] using p.property⟩

private theorem negatePatch_continuous (P : ℂ → ℂ) : Continuous (negatePatch P) :=
  (continuous_fst.prodMk continuous_snd.neg).comp continuous_subtype_val |>.subtype_mk _

private theorem involution_recip (s : Roots) (p : ReciprocalPatch s) :
    involution s (reciprocalInclusion s p) =
      reciprocalInclusion s (negatePatch (reciprocalQuartic s) p) := by
  let n := negatePatch (reciprocalQuartic s) p
  change involution s (reciprocalInclusion s p) = reciprocalInclusion s n
  by_cases hp : p.val.1 = 0
  · rw [recip_zero s p hp, recip_zero s n hp]
    exact congrArg Sum.inr (Subtype.ext rfl)
  · rw [recip_ne s p hp, recip_ne s n hp]
    apply congrArg Sum.inl
    apply Subtype.ext
    change (p.val.1⁻¹, -(p.val.2 / p.val.1 ^ 2)) =
      (p.val.1⁻¹, -p.val.2 / p.val.1 ^ 2)
    exact Prod.ext rfl (neg_div _ _).symm

private theorem involution_continuous (s : Roots) : Continuous (involution s) := by
  have hf : Continuous (involution s ∘ finiteInclusion s) :=
    (finiteInclusion_openEmbedding s).continuous.comp (negatePatch_continuous (quartic s))
  have hr : Continuous (involution s ∘ reciprocalInclusion s) := by
    convert (reciprocalInclusion_openEmbedding s).continuous.comp
      (negatePatch_continuous (reciprocalQuartic s)) using 1
    exact funext (involution_recip s)
  exact continuous_def.mpr fun U hU => ⟨hU.preimage hf, hU.preimage hr⟩

private theorem coords_involution {s : Roots} {k : ChartKind} {x : Curve s}
    (hx : x ∈ chartDomain s k) :
    coordinates s k (involution s x) = negatePair (coordinates s k x) := by
  cases k with
  | finite | branch =>
    obtain ⟨p, rfl⟩ := hx.1
    rfl
  | reciprocal =>
    obtain ⟨p, rfl⟩ := hx.1
    change reciprocalCoordinates s (involution s (reciprocalInclusion s p)) =
      negatePair (reciprocalCoordinates s (reciprocalInclusion s p))
    rw [involution_recip, recip_leftInverse, recip_leftInverse]
    rfl

private theorem domain_involution {s : Roots} {k : ChartKind} {x : Curve s}
    (hx : x ∈ chartDomain s k) : involution s x ∈ chartDomain s k := by
  have he := coords_involution hx
  cases k with
  | finite =>
    obtain ⟨p, rfl⟩ := hx.1
    exact ⟨mem_range_self (negatePatch (quartic s) p), neg_ne_zero.mpr hx.2⟩
  | branch =>
    obtain ⟨p, rfl⟩ := hx.1
    exact ⟨mem_range_self (negatePatch (quartic s) p), hx.2⟩
  | reciprocal =>
    refine ⟨?_, ?_⟩
    · obtain ⟨p, rfl⟩ := hx.1
      rw [involution_recip]
      exact mem_range_self _
    · change (coordinates s .reciprocal (involution s x)).2 ≠ 0
      rw [he]
      exact neg_ne_zero.mpr hx.2

private def involutionCoordinate : ChartKind → ℂ → ℂ
  | .branch => fun u => -u
  | _ => id

private theorem involutionCoordinate_at {s : Roots} (c b : Chart s) (hk : b.kind = c.kind)
    {u : ℂ} (hu : u ∈ c.chart.target) (hb : involution s (c.chart.symm u) ∈ b.chart.source) :
    b.chart (involution s (c.chart.symm u)) = involutionCoordinate c.kind u := by
  have he := b.coordinate_eq hb
  have hc := chart_coordinate_inverse c hu
  have hσ := coords_involution (c.source_subset (c.chart.map_target hu))
  rw [hk] at he
  cases h : c.kind <;> rw [h] at hc hσ he
  · exact he.trans ((congrArg Prod.fst hσ).trans hc)
  · exact he.trans ((congrArg Prod.snd hσ).trans (congrArg Neg.neg hc))
  · exact he.trans ((congrArg Prod.fst hσ).trans hc)

private theorem involution_chart {s : Roots} (c d : Chart s) {u : ℂ}
    (hu : u ∈ c.chart.target) (hd : involution s (c.chart.symm u) ∈ d.chart.source) :
    ∃ b : Chart s, b.kind = c.kind ∧ involution s (c.chart.symm u) ∈ b.chart.source ∧
      involutionCoordinate c.kind u ∈ transitionDomain b d ∧
      (d.chart ∘ involution s ∘ c.chart.symm) =ᶠ[𝓝 u]
        transition b d ∘ involutionCoordinate c.kind := by
  obtain ⟨b, hk, hb⟩ := chart_exists s c.kind _
    (domain_involution (c.source_subset (c.chart.map_target hu)))
  have hmem : b.chart (involution s (c.chart.symm u)) ∈ transitionDomain b d :=
    ⟨b.chart.map_source hb, show b.chart.symm (b.chart (involution s (c.chart.symm u))) ∈
      d.chart.source from (b.chart.left_inv hb).symm ▸ hd⟩
  refine ⟨b, hk, hb, involutionCoordinate_at c b hk hu hb ▸ hmem, ?_⟩
  have hN := ((involution_continuous s).continuousOn.comp c.chart.continuousOn_symm
    (mapsTo_univ _ _)).isOpen_inter_preimage c.chart.open_target b.chart.open_source
  filter_upwards [hN.mem_nhds ⟨hu, hb⟩] with v hv
  change d.chart (involution s (c.chart.symm v)) =
    d.chart (b.chart.symm (involutionCoordinate c.kind v))
  have hbv : involution s (c.chart.symm v) ∈ b.chart.source := hv.2
  rw [← involutionCoordinate_at c b hk hv.1 hbv, b.chart.left_inv hbv]

theorem involution_holomorphic : ClCoverSpec.involution_holomorphic_type := by
  intro s
  refine ⟨isOpen_univ, (involution_continuous s).continuousOn, ?_⟩
  intro c d u hu
  obtain ⟨b, _, _, hb, he⟩ := involution_chart c d hu.1 hu.2.2
  have hA : AnalyticAt ℂ (involutionCoordinate c.kind) u := by
    cases c.kind <;> first | exact analyticAt_id | exact analyticAt_id.neg
  exact ((transition_analytic s b d _ hb).comp hA).congr he.symm

theorem involution_pull_omega : ClCoverSpec.involution_pull_omega_type := by
  intro s c d u hu
  obtain ⟨b, hk, hb, ht, he⟩ := involution_chart c d hu.1 hu.2
  let l := involutionCoordinate c.kind
  have hl : l u = b.chart (involution s (c.chart.symm u)) :=
    (involutionCoordinate_at c b hk hu.1 hb).symm
  have hinv : b.chart.symm (l u) = involution s (c.chart.symm u) :=
    hl ▸ b.chart.left_inv hb
  have hxy := coords_involution (c.source_subset (c.chart.map_target hu.1))
  have hcoeff := omega_compatible s b d ht
  change omega b (l u) =
    omega d (transition b d (l u)) * deriv (transition b d) (l u) at hcoeff
  have hd : DifferentiableAt ℂ l u := by
    unfold l
    cases c.kind <;> first | exact differentiableAt_id | exact differentiableAt_id.neg
  have hder := ((transition_analytic s b d _ ht).differentiableAt.hasDerivAt.comp u
    hd.hasDerivAt).deriv
  change omega d ((d.chart ∘ involution s ∘ c.chart.symm) u) *
    deriv (d.chart ∘ involution s ∘ c.chart.symm) u = -omega c u
  rw [he.eq_of_nhds, he.deriv_eq, hder]
  change omega d (transition b d (l u)) * (deriv (transition b d) (l u) * deriv l u) =
    -omega c u
  rw [← mul_assoc, ← hcoeff]
  unfold omega ClCurveSpec.omega
  rw [hk, hinv]
  unfold l
  cases hc : c.kind
  · change 1 / (coordinates s .finite (involution s (c.chart.symm u))).2 * deriv id u =
      -(1 / (coordinates s .finite (c.chart.symm u)).2)
    rw [hc] at hxy
    rw [hxy, deriv_id]
    simp [negatePair]
  · change 2 / deriv (quartic s) (coordinates s .branch (involution s (c.chart.symm u))).1 *
      deriv (fun v : ℂ => -v) u = -(2 / deriv (quartic s) (coordinates s .branch (c.chart.symm u)).1)
    rw [hc] at hxy
    have hdneg : deriv (fun v : ℂ => -v) u = -1 := (hasDerivAt_id u).neg.deriv
    rw [hxy, hdneg]
    simp [negatePair]
  · change -1 / (coordinates s .reciprocal (involution s (c.chart.symm u))).2 * deriv id u =
      -(-1 / (coordinates s .reciprocal (c.chart.symm u)).2)
    rw [hc] at hxy
    rw [hxy, deriv_id]
    simp [negatePair, div_eq_mul_inv]

theorem quadratic_reciprocal : ClCoverSpec.quadratic_reciprocal_type := by
  intro s t ht
  have hi : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  have hf (i : Fin 4) : 1 - s i * t = (t⁻¹ - s i) * t := by rw [sub_mul, hi]
  have hR : reciprocalQuartic s t = quartic s t⁻¹ * t ^ 4 := by
    simp only [reciprocalQuartic, quartic, ClCurveSpec.reciprocalQuartic, ClCurveSpec.quartic,
      hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (1 / quartic s t⁻¹) * deriv (fun z : ℂ => z⁻¹) t ^ 2 =
    1 / reciprocalQuartic s t
  rw [hR, (hasDerivAt_inv ht).deriv]
  by_cases hq : quartic s t⁻¹ = 0
  · simp [hq]
  · field_simp

private theorem curve_base_chart_partial (k : ChartKind) :
    ((baseChart (usesReciprocal k)) : DiskSpec.S → ℂ) =
      (match k with
        | .finite | .branch => (DiskSpec.finiteChart : DiskSpec.S → ℂ)
        | .reciprocal => (DiskSpec.infinityChart : DiskSpec.S → ℂ)) := by
  cases k <;> rfl

theorem omega_square_pullback : ClCoverSpec.omega_square_pullback_type := by
  intro s c u hu
  let b := baseChart (usesReciprocal c.kind)
  let a : DiskSpec.S → ℂ := match c.kind with
    | .finite | .branch => DiskSpec.finiteChart
    | .reciprocal => DiskSpec.infinityChart
  let g : ℂ → ℂ := a ∘ projection s ∘ c.chart.symm
  let z : ℂ → ℂ := fun v => (coordinates s c.kind (c.chart.symm v)).1
  let P := match c.kind with
    | .finite | .branch => quartic s
    | .reciprocal => reciprocalQuartic s
  have he (v : ℂ) (hv : v ∈ c.chart.target) : g v = z v := by
    change a (projection s (c.chart.symm v)) = z v
    have ha : a = (b : DiskSpec.S → ℂ) := (curve_base_chart_partial c.kind).symm
    rw [ha]
    rw [projection_patch s c (c.chart.map_target hv)]
    exact b.right_inv (by change z v ∈ (baseChart (usesReciprocal c.kind)).target
                          rw [baseChart_target]; trivial)
  have hder : deriv g u = deriv z u :=
    (show g =ᶠ[𝓝 u] z from Filter.mem_of_superset (c.chart.open_target.mem_nhds hu) he).deriv_eq
  change (P (g u) ≠ 0 → omega c u ^ 2 = (1 / P (g u)) * deriv g u ^ 2) ∧
    (c.kind = .branch → omega c u ^ 2 = (2 / deriv (quartic s) (g u)) ^ 2)
  rw [he u hu, hder]
  constructor
  · intro hp
    have h : deriv z u ^ 2 = P (z u) * omega c u ^ 2 := omega_square s c u hu
    rw [h]
    field_simp
  · intro hk
    unfold z omega ClCurveSpec.omega
    rw [hk]

end YeChenII.ClCover
