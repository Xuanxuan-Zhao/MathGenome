import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClPush
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

open Set Filter Function
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology

noncomputable section

namespace YeChenII

abbrev annulusContourComplement : ClPushSpec.annulusContourComplement_type :=
  @ClPushSpec.annulusContourComplement

abbrev HasAnnulusQuadraticJumps : ClPushSpec.HasAnnulusQuadraticJumps_type :=
  @ClPushSpec.HasAnnulusQuadraticJumps

namespace ClPush

private theorem analyticAt_even_descends (E : ℂ → ℂ)
    (hE : AnalyticAt ℂ E 0) (he : ∀ z, E (-z) = E z) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ z, H (z ^ 2) = E z := by
  classical
  let root (w : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq w (n := 2) (by decide)).choose
  have hroot (w : ℂ) : root w ^ 2 = w :=
    (IsAlgClosed.exists_pow_nat_eq w (n := 2) (by decide)).choose_spec
  let H := E ∘ root
  have hH (z : ℂ) : H (z ^ 2) = E z := by
    have hs := hroot (z ^ 2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact congrArg E h
    · exact (congrArg E h).trans (he z)
  refine ⟨H, ?_, hH⟩
  have hzero : root 0 = 0 := by simpa using hroot 0
  have hcont : ContinuousAt root 0 := by
    rw [ContinuousAt, hzero, tendsto_zero_iff_norm_tendsto_zero]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (pow_pos hε 2)] with w hw
    simp only [Metric.mem_ball, dist_zero_right] at hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hn : ‖root w‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hroot]
    nlinarith [sq_nonneg (‖root w‖ - ε)]
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have hmem : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ E (root w) :=
      hcont (hzero ▸ hE.eventually_analyticAt)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmem] with w hw hw0
    have hne : root w ≠ 0 := by
      intro h
      apply hw0
      simpa [h] using (hroot w).symm
    let sq : ℂ → ℂ := fun z => z ^ 2
    have hsq : ∀ z : ℂ, HasDerivAt sq (2 * z) z := by
      intro z
      simpa [sq, Finset.sum_range_succ, two_mul] using (hasDerivAt_id z).fun_pow' 2
    obtain ⟨A, B, b, hsource, hB, _, hb, _, hbderiv⟩ :=
      D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse univ sq (root w)
        ⟨isOpen_univ, fun z _ => (hsq z).differentiableAt⟩ (mem_univ _)
        (by rw [(hsq _).deriv]; exact mul_ne_zero (by norm_num) hne)
    change sq (root w) ∈ B at hB
    have heq : sq (root w) = w := hroot w
    rw [heq] at hB
    have hbcenter : b w = root w := by
      simpa [heq] using hb.2.2.2.2.1 hsource
    apply ((hbcenter ▸ hw.differentiableAt).comp w (hbderiv w hB).1.differentiableAt).congr_of_eventuallyEq
    filter_upwards [hb.2.1.1.mem_nhds hB] with y hy
    have hy' : sq (b y) = y := hb.2.2.2.2.2 hy
    exact (congrArg H hy').symm.trans (hH (b y))
  · exact (hzero ▸ hE.continuousAt).comp hcont

/-- The two local inverse sheets at a simple critical point have a holomorphic
sum when the quadratic coefficient vanishes at the critical point. -/
theorem analyticAt_simpleBranch_trace {q : ℂ → ℂ} (hq : AnalyticAt ℂ q 0)
    (hzero : q 0 = 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ᶠ u in 𝓝[≠] (0 : ℂ), H (u ^ 2) = (q u + q (-u)) / (4 * u ^ 2) := by
  obtain ⟨F, hF, hTaylor⟩ := hq.exists_eventuallyEq_sum_add_pow_mul 2
  have hTaylor' : ∀ᶠ z in 𝓝 (0 : ℂ), q z = z * deriv q 0 + z ^ 2 * F z := by
    filter_upwards [hTaylor] with z hz
    simpa [Finset.sum_range_succ, hzero] using hz
  let E : ℂ → ℂ := fun z => (F z + F (-z)) / 4
  have hE : AnalyticAt ℂ E 0 := by
    have hneg : AnalyticAt ℂ (fun z : ℂ => -z) 0 := analyticAt_id.neg
    have hFneg : AnalyticAt ℂ (fun z => F (-z)) 0 := hF.comp_of_eq hneg (neg_zero)
    exact (hF.add hFneg).div_const
  obtain ⟨H, hH, heq⟩ := analyticAt_even_descends E hE (by intro z; simp [E, add_comm])
  refine ⟨H, hH, ?_⟩
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto
  have hboth := (hTaylor'.and (hneg.eventually hTaylor')).filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  filter_upwards [hboth, self_mem_nhdsWithin] with u hu hne
  have hu0 : u ≠ 0 := hne
  rw [heq, hu.1, hu.2]
  dsimp [E]
  field_simp
  ring

open DiskSpec (S)
open ClAnnulusdefsSpec (annulusCycleChart annulusCycleDomain annulusCycleNext annulusCircle
  IsRotationAnnulusChart IsAnnulusContourRadius)
open ClRotationSpec (roundAnnulus)

open private cyclePhase cyclePhase_norm cycle_forward sphere_subset_annulus
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus

theorem contourComplement_open {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s) :
    IsOpen (annulusContourComplement (m := m) f φ s) := by
  change IsOpen (⋃ j : Fin m, annulusCircle (annulusCycleChart f φ j) s)ᶜ
  rw [← isClosed_compl_iff, compl_compl]
  apply isClosed_iUnion_of_finite
  intro j
  exact ((isCompact_sphere (0 : ℂ) s).image_of_continuousOn
    ((annulusContours_geometry h hs).2 j).1).isClosed

/-- The forward map preserves every concentric subannulus of the chosen
cycle, so both radial sides of a contour have the indicated orientation. -/
theorem mapsTo_concentricAnnulus {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (j : Fin m) {a b : ℝ} (ha : r ≤ a) (hb : b ≤ R) :
    MapsTo f.val (annulusCycleChart f φ j '' roundAnnulus a b)
      (annulusCycleChart f φ (annulusCycleNext j) '' roundAnnulus a b) := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ roundAnnulus r R := ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩
  let c := cyclePhase j lambda
  have hc : ‖c‖ = 1 := cyclePhase_norm j h.2.2.2.2.2.2.2.2.1
  refine ⟨c * z, ?_, (cycle_forward h j hz').symm⟩
  change a < ‖c * z‖ ∧ ‖c * z‖ < b
  rwa [norm_mul, hc, one_mul]

/-- A point off the contours has no contour preimage. -/
theorem preimage_contourComplement {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s) :
    f.val ⁻¹' annulusContourComplement (m := m) f φ s ⊆
      annulusContourComplement (m := m) f φ s := by
  intro x hx hxc
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxc
  obtain ⟨_, _, _, _, _, _, hbij, _⟩ := (annulusContours_geometry h hs).2 j
  exact hx (mem_iUnion.mpr ⟨annulusCycleNext j, hbij.1 hj⟩)

private theorem cycleNext_injective (m : ℕ) :
    Function.Injective (@ClAnnulusdefsSpec.annulusCycleNext m) := by
  intro j k he
  apply Fin.ext
  have hj := j.isLt
  have hk := k.isLt
  have he' := congrArg Fin.val he
  change (j.val + 1) % m = (k.val + 1) % m at he'
  by_cases hjs : j.val + 1 = m
  · rw [hjs, Nat.mod_self] at he'
    by_cases hks : k.val + 1 = m
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)] at he'
      omega
  · rw [Nat.mod_eq_of_lt (by omega)] at he'
    by_cases hks : k.val + 1 = m
    · rw [hks, Nat.mod_self] at he'
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at he'
      omega

/-- Contour points have exactly one preimage on the union of the contours. -/
theorem contourUnion_bijOn {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s) :
    BijOn f.val (annulusContourComplement (m := m) f φ s)ᶜ
      (annulusContourComplement (m := m) f φ s)ᶜ := by
  let C (j : Fin m) := annulusCircle (annulusCycleChart f φ j) s
  obtain ⟨hdis, hgeom⟩ := annulusContours_geometry h hs
  have hcycle (j : Fin m) : BijOn f.val (C j) (C (annulusCycleNext j)) :=
    (hgeom j).2.2.2.2.2.2.1
  have hc : (annulusContourComplement (m := m) f φ s)ᶜ = ⋃ j, C j := compl_compl _
  rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨annulusCycleNext j, (hcycle j).1 hj⟩
  · intro x hx y hy he
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
    have hjk : j = k := by
      by_contra hn
      exact (Set.disjoint_left.mp (hdis (fun hh => hn (cycleNext_injective m hh))))
        ((hcycle j).1 hxj) (he.symm ▸ (hcycle k).1 hyk)
    subst k
    exact (hcycle j).2.1 hxj hyk he
  · intro y hy
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
    obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.mp (cycleNext_injective m)) k
    obtain ⟨x, hx, hfx⟩ := (hcycle j).2.2 hyk
    exact ⟨x, mem_iUnion.mpr ⟨j, hx⟩, hfx⟩

/-- A common target neighborhood captures the whole fiber in any chosen
open neighborhoods of the original preimages. -/
theorem fullFiber_in_neighborhoods {f : S → S} (hf : Continuous f)
    (y : S) (W : {x : S // f x = y} → Set S)
    (ho : ∀ x, IsOpen (W x)) (hx : ∀ x, x.val ∈ W x) :
    ∃ V : Set S, IsOpen V ∧ y ∈ V ∧ f ⁻¹' V ⊆ ⋃ x, W x := by
  let L := ⋃ x, W x
  let V := (f '' Lᶜ)ᶜ
  refine ⟨V, (hf.isClosedMap _ (isOpen_iUnion ho).isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hnx, he⟩
    exact hnx (mem_iUnion.mpr ⟨⟨x, he⟩, hx ⟨x, he⟩⟩)
  · intro x hfx
    by_contra hnot
    exact hfx ⟨x, hnot, rfl⟩

open ClQuadSpec (SphereQuadraticDifferential sphereDifferentialIn sphereDifferentialDomain
  sphereDifferentialChart sphereQuadraticHolomorphic)
open GermSpec (Model chart chosenChart)
open private chart_inverse_open_preimage chart_open_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private stored_coefficient from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

private theorem sphereChart_target (c : SphereCoordinate) :
    (sphereCoordinate c).target = univ := by cases c <;> rfl

private theorem open_sphereCoefficientDomain {V : Set S} (hV : IsOpen V) (c : SphereCoordinate) :
    IsOpen (sphereDifferentialDomain c V) := by
  have h := chart_inverse_open_preimage (M := .sphere) c hV
  change IsOpen ((sphereCoordinate c).target ∩ (sphereCoordinate c).symm ⁻¹' V) at h
  simpa [sphereChart_target, ClQuadSpec.sphereDifferentialDomain] using h

private theorem dense_sphereCoefficientDomain {G : Set S} (hG : Dense G) (c : SphereCoordinate) :
    Dense (sphereDifferentialDomain c G) := by
  apply dense_iff_inter_open.mpr
  intro O hO hOne
  obtain ⟨z, hz⟩ := hOne
  let W := (sphereCoordinate c).source ∩ sphereCoordinate c ⁻¹' O
  have hW : IsOpen W :=
    chart_open_preimage (M := .sphere) c hO
  have hzT : z ∈ (sphereCoordinate c).target := by rw [sphereChart_target]; trivial
  have hWne : W.Nonempty :=
    ⟨(sphereCoordinate c).symm z, (sphereCoordinate c).map_target hzT, by
      change (sphereCoordinate c) ((sphereCoordinate c).symm z) ∈ O
      rwa [(sphereCoordinate c).right_inv hzT]⟩
  obtain ⟨p, hp, hpG⟩ := hG.inter_open_nonempty W hW hWne
  exact ⟨sphereCoordinate c p, hp.2, by
    change (sphereCoordinate c).symm (sphereCoordinate c p) ∈ G
    rwa [(sphereCoordinate c).left_inv hp.1]⟩

private theorem coefficientIn_congr {V W : Set S}
    (a : SphereQuadraticDifferential V) (b : SphereQuadraticDifferential W)
    {c : SphereCoordinate} {z : ℂ}
    (hv : (sphereCoordinate c).symm z ∈ V)
    (hw : (sphereCoordinate c).symm z ∈ W)
    (he : a.coefficient ⟨_, hv⟩ = b.coefficient ⟨_, hw⟩) :
    sphereDifferentialIn c a z = sphereDifferentialIn c b z := by
  cases c <;> simp only [ClQuadSpec.sphereDifferentialIn, dite_eq_left hv, dite_eq_left hw, he]

/-- If functions representing a quadratic differential on a dense locus have
holomorphic extensions around all sphere points, those extensions glue. -/
theorem glue_quadratic_on_dense {G : Set S} (hG : Dense G) (a : G → ℂ)
    (hloc : ∀ p : S, ∃ (V : Set S) (q : SphereQuadraticDifferential V),
      IsOpen V ∧ p ∈ V ∧ sphereQuadraticHolomorphic q ∧
      ∀ (x : V) (hx : x.val ∈ G), q.coefficient x = a ⟨x.val, hx⟩) :
    ∃ q : SphereQuadraticDifferential (univ : Set S), sphereQuadraticHolomorphic q ∧
      ∀ x : G, q.coefficient ⟨x.val, mem_univ _⟩ = a x := by
  classical
  choose V q ho hp hq ha using hloc
  let Q : SphereQuadraticDifferential (univ : Set S) :=
    ⟨fun x => (q x.val).coefficient ⟨x.val, hp x.val⟩⟩
  have hover (x p : S) (hx : x ∈ V p) :
      (q x).coefficient ⟨x, hp x⟩ = (q p).coefficient ⟨x, hx⟩ := by
    let c := sphereDifferentialChart x
    let z := sphereCoordinate c x
    have hc : x ∈ (sphereCoordinate c).source := by
      change x ∈ (chart (M := .sphere) (chosenChart .sphere x)).source
      exact Germs.chart_valid .sphere x
    have hz : (sphereCoordinate c).symm z = x := (sphereCoordinate c).left_inv hc
    have hz₁ : z ∈ sphereDifferentialDomain c (V x) := by
      change (sphereCoordinate c).symm z ∈ V x
      rw [hz]
      exact hp x
    have hz₂ : z ∈ sphereDifferentialDomain c (V p) := by
      change (sphereCoordinate c).symm z ∈ V p
      rwa [hz]
    have hn₁ := (open_sphereCoefficientDomain (ho x) c).mem_nhds hz₁
    have hn₂ := (open_sphereCoefficientDomain (ho p) c).mem_nhds hz₂
    have hcont₁ := ((hq x c).2 z hz₁).continuousAt
    have hcont₂ := ((hq p c).2 z hz₂).continuousAt
    have hfreq : ∃ᶠ w in 𝓝 z, w ∈ sphereDifferentialDomain c G :=
      mem_closure_iff_frequently.mp (dense_sphereCoefficientDomain hG c z)
    have hre := tendsto_nhds_unique_of_frequently_eq hcont₁ hcont₂
      ((hfreq.and_eventually (inter_mem hn₁ hn₂)).mono fun w ⟨hw, hw₁, hw₂⟩ =>
        coefficientIn_congr (q x) (q p) hw₁ hw₂ ((ha x ⟨_, hw₁⟩ hw).trans (ha p ⟨_, hw₂⟩ hw).symm))
    exact (stored_coefficient (q x) ⟨x, hp x⟩).symm.trans
      (hre.trans (stored_coefficient (q p) ⟨x, hx⟩))
  refine ⟨Q, fun c => ⟨?_, ?_⟩, fun x => ha x.val ⟨x.val, hp x.val⟩ x.property⟩
  · exact open_sphereCoefficientDomain isOpen_univ c
  · intro z _
    let p := (sphereCoordinate c).symm z
    have hz : z ∈ sphereDifferentialDomain c (V p) := hp p
    have he : sphereDifferentialIn c (q p) =ᶠ[𝓝 z] sphereDifferentialIn c Q := by
      filter_upwards [(open_sphereCoefficientDomain (ho p) c).mem_nhds hz] with w hw
      exact coefficientIn_congr (q p) Q hw (mem_univ _) (hover _ p hw).symm
    exact ((hq p c).2 z hz).congr_of_eventuallyEq he.symm

open MeasureTheory
open DiskSpec (sphericalArea sphericalDisk sphericalDist)
open DegreeDefsSpec (criticalSet)
open private sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private rat_nonconstant_on_sphere from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus

private theorem sphericalArea_pos_of_open {O : Set S} (ho : IsOpen O) (hO : O.Nonempty) :
    0 < sphericalArea O := by
  obtain ⟨x, hx⟩ := hO
  obtain ⟨metric, ht, hd, _⟩ := sphericalMetric
  have ho' : @IsOpen S metric.toUniformSpace.toTopologicalSpace O := ht.symm ▸ ho
  obtain ⟨ε, hε, hball⟩ := @Metric.isOpen_iff S metric.toPseudoMetricSpace O |>.mp ho' x hx
  let t := min ε (Real.pi / 2)
  have htpos : 0 < t := lt_min hε (by positivity)
  have hsub : sphericalDisk x t ⊆ O := by
    intro y hy
    apply hball
    change @dist S metric.toDist y x < ε
    rw [hd, sphericalDist_comm]
    exact (show sphericalDist x y < t from hy).trans_le (min_le_left _ _)
  have hp : 0 < (4 / Real.pi) * t ^ 2 := by positivity
  exact (ENNReal.ofReal_pos.mpr hp).trans_le
    ((sphericalArea_disk_bounds x t htpos.le (min_le_right _ _)).1.trans (measure_mono hsub))

theorem contourComplement_dense {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s) :
    Dense (annulusContourComplement (m := m) f φ s) := by
  let C (j : Fin m) := annulusCircle (annulusCycleChart f φ j) s
  have hnull : sphericalArea (⋃ j, C j) = 0 :=
    measure_iUnion_null_iff.mpr fun j => ((annulusContours_geometry h hs).2 j).2.2.2.1
  refine dense_iff_inter_open.mpr fun O ho hO => ?_
  by_contra hn
  have hsub : O ⊆ ⋃ j, C j := by
    intro p hp
    by_contra hp'
    exact hn ⟨p, hp, hp'⟩
  exact (sphericalArea_pos_of_open ho hO).ne' (measure_mono_null hsub hnull)

private theorem dense_compl_countable_sphere {B : Set S} (hc : B.Countable) :
    Dense Bᶜ := by
  refine dense_iff_inter_open.mpr fun O ho hO => ?_
  let ι : ℂ → S := DiskSpec.sphereFinite
  have hi : Continuous ι := D12Complex.continuous_sphereFinite
  have hι : DenseRange ι := OnePoint.denseRange_coe
  obtain ⟨p, hp, z, hz⟩ := Dense.inter_open_nonempty hι O ho hO
  have hn : (ι ⁻¹' O).Nonempty := ⟨z, by change ι z ∈ O; rwa [hz]⟩
  have hd := (hc.preimage D12Complex.sphereFinite_injective).dense_compl (𝕜 := ℝ)
  obtain ⟨w, hw, hwB⟩ := hd.inter_open_nonempty (ι ⁻¹' O) (ho.preimage hi) hn
  exact ⟨ι w, hw, hwB⟩

theorem regularContourComplement_dense {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s) :
    Dense (annulusContourComplement (m := m) f φ s \ (f.val '' criticalSet univ f.val)) := by
  have hcount := (Germs.discrete_critical (M := .sphere) (N := .sphere)
    (rat_holomorphic f) (rat_nonconstant_on_sphere f)).2
  exact (contourComplement_dense h hs).inter_of_isOpen_left
    (dense_compl_countable_sphere (hcount.image f.val)) (contourComplement_open h hs)

/-- Local holomorphic extensions of the difference determine the regular
fiber sum globally. The local extension condition is the sheet calculation. -/
theorem push_eq_of_local_difference {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s)
    (q : SphereQuadraticDifferential (annulusContourComplement (m := m) f φ s))
    (finiteFiber : ∀ y : annulusContourComplement (m := m) f φ s,
      {x : annulusContourComplement (m := m) f φ s | f.val x.val = y.val}.Finite)
    (hloc : ∀ p : S, ∃ (V : Set S) (D : SphereQuadraticDifferential V),
      IsOpen V ∧ p ∈ V ∧ sphereQuadraticHolomorphic D ∧
      ∀ (x : V) (hx : x.val ∈ annulusContourComplement (m := m) f φ s),
        x.val ∉ f.val '' criticalSet univ f.val →
          D.coefficient x =
            (ClQuadSpec.sphereQuadraticPush f.val q finiteFiber).coefficient ⟨x.val, hx⟩ -
              q.coefficient ⟨x.val, hx⟩)
    (y : annulusContourComplement (m := m) f φ s)
    (hy : y.val ∉ f.val '' criticalSet univ f.val) :
    (ClQuadSpec.sphereQuadraticPush f.val q finiteFiber).coefficient y = q.coefficient y := by
  let G := annulusContourComplement (m := m) f φ s \ (f.val '' criticalSet univ f.val)
  let A (x : G) : ℂ :=
    (ClQuadSpec.sphereQuadraticPush f.val q finiteFiber).coefficient ⟨x.val, x.property.1⟩ -
      q.coefficient ⟨x.val, x.property.1⟩
  obtain ⟨D, hD, he⟩ := glue_quadratic_on_dense (regularContourComplement_dense h hs) A (by
    intro p
    obtain ⟨V, D, hv, hp, hd, hdiff⟩ := hloc p
    exact ⟨V, D, hv, hp, hd, fun x hx => hdiff x hx.1 hx.2⟩)
  let z : G := ⟨y.val, y.property, hy⟩
  exact sub_eq_zero.mp ((he z).symm.trans (sphereQuadraticHolomorphic_zero D hD ⟨z.val, mem_univ _⟩))

open GermSpec (Holomorphic coordinateMap)
open ClQuadSpec (sphereQuadraticPull quadraticPull)
open private sphereQuadraticPull_in_charts from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc
open private biholomorphic_deriv_product from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
open private analytic_germ chart_open chart_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem quadraticChart_valid (x : S) :
    x ∈ (sphereCoordinate (sphereDifferentialChart x)).source :=
  Germs.chart_valid .sphere x

private theorem sphereMap_coordinates_analytic {V : Set S} {f : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) V f) {x : S} (hx : x ∈ V)
    {c d : SphereCoordinate} (hc : x ∈ (sphereCoordinate c).source)
    (hd : f x ∈ (sphereCoordinate d).source) :
    AnalyticAt ℂ (coordinateMap (M := .sphere) (N := .sphere) c d f)
      (sphereCoordinate c x) :=
  analytic_germ.mp (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V f).mp hf).2 x hx |>.2 c d hc hd)

theorem pull_holomorphic {V W : Set S} {g : S → S}
    (hg : Holomorphic (M := .sphere) (N := .sphere) V g) (hm : MapsTo g V W)
    (q : SphereQuadraticDifferential W) (hq : sphereQuadraticHolomorphic q) :
    sphereQuadraticHolomorphic (sphereQuadraticPull (U := V) g q) := by
  obtain ⟨ho, hgerm⟩ := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) V g).mp hg
  intro c
  refine ⟨open_sphereCoefficientDomain ho c, ?_⟩
  intro z hz
  let x := (sphereCoordinate c).symm z
  let d := sphereDifferentialChart (g x)
  have ht : z ∈ (sphereCoordinate c).target := by rw [sphereChart_target]; trivial
  have hd : g x ∈ (sphereCoordinate d).source := quadraticChart_valid _
  let b := coordinateMap (M := .sphere) (N := .sphere) c d g
  have hb := sphereMap_coordinates_analytic hg hz ((sphereCoordinate c).map_target ht) hd
  change AnalyticAt ℂ b (sphereCoordinate c x) at hb
  rw [(sphereCoordinate c).right_inv ht] at hb
  have hbmem : b z ∈ sphereDifferentialDomain d W := by
    change (sphereCoordinate d).symm (sphereCoordinate d (g x)) ∈ W
    rw [(sphereCoordinate d).left_inv hd]
    exact hm hz
  have hqd : DifferentiableOn ℂ (sphereDifferentialIn d q) (sphereDifferentialDomain d W) :=
    fun w hw => ((hq d).2 w hw).differentiableWithinAt
  have hq' : AnalyticAt ℂ (sphereDifferentialIn d q) (b z) :=
    hqd.analyticAt ((hq d).1.mem_nhds hbmem)
  have hterm : AnalyticAt ℂ (quadraticPull b (sphereDifferentialIn d q)) z :=
    (hq'.comp hb).mul (hb.deriv.pow 2)
  have hnear : ∀ᶠ w in 𝓝 z, g ((sphereCoordinate c).symm w) ∈ (sphereCoordinate d).source :=
    ((hgerm x hz).1.comp (chart_inverse_continuous (M := .sphere) c ht)).eventually
      ((chart_open (M := .sphere) d).mem_nhds hd)
  apply hterm.differentiableAt.congr_of_eventuallyEq
  filter_upwards [(open_sphereCoefficientDomain ho c).mem_nhds hz, hnear] with w hw hwd
  exact sphereQuadraticPull_in_charts hg q c d w hw hwd

/-- The coefficient of pullback by a regular inverse sheet equals its
forward-derivative summand in the pushforward. -/
theorem inverseSheet_coefficient {V W D : Set S} {f g : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) D f)
    (hg : Holomorphic (M := .sphere) (N := .sphere) V g)
    (hm : MapsTo g V D) (hi : RightInvOn g f V)
    (q : SphereQuadraticDifferential W) {y : V} (hy : g y.val ∈ W) :
    (sphereQuadraticPull g q).coefficient y =
      q.coefficient ⟨g y.val, hy⟩ /
        deriv (coordinateMap (M := .sphere) (N := .sphere)
          (sphereDifferentialChart (g y.val)) (sphereDifferentialChart y.val) f)
          (sphereCoordinate (sphereDifferentialChart (g y.val)) (g y.val)) ^ 2 := by
  let c := sphereDifferentialChart y.val
  let d := sphereDifferentialChart (g y.val)
  let a := sphereCoordinate c y.val
  let b := coordinateMap (M := .sphere) (N := .sphere) c d g
  let F := coordinateMap (M := .sphere) (N := .sphere) d c f
  have hc : y.val ∈ (sphereCoordinate c).source := quadraticChart_valid _
  have hd : g y.val ∈ (sphereCoordinate d).source := quadraticChart_valid _
  have hs : (sphereCoordinate c).symm a = y.val := (sphereCoordinate c).left_inv hc
  have hp := biholomorphic_deriv_product (M := .sphere) (N := .sphere)
    hg hf hm hi y.property hc hd
  change deriv F (sphereCoordinate d (g y.val)) * deriv b a = 1 at hp
  have hF : deriv F (sphereCoordinate d (g y.val)) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact zero_ne_one hp
  have hder : deriv b a = (deriv F (sphereCoordinate d (g y.val)))⁻¹ := by
    apply mul_left_cancel₀ hF
    rw [hp, mul_inv_cancel₀ hF]
  have hcoord : b a = sphereCoordinate d (g y.val) := by
    change sphereCoordinate d (g ((sphereCoordinate c).symm a)) = _
    rw [hs]
  have hcoef := sphereQuadraticPull_in_charts hg q c d a
      (show (sphereCoordinate c).symm a ∈ V by rw [hs]; exact y.property)
      (show g ((sphereCoordinate c).symm a) ∈ (sphereCoordinate d).source by rwa [hs])
  rw [stored_coefficient (sphereQuadraticPull g q) y] at hcoef
  change _ = sphereDifferentialIn d q (b a) * deriv b a ^ 2 at hcoef
  change _ = _ / deriv F (sphereCoordinate d (g y.val)) ^ 2
  rw [hcoef, hder, hcoord, stored_coefficient q ⟨g y.val, hy⟩, inv_pow, div_eq_mul_inv]

/-- In fixed source and target coordinates the normal form gives the
holomorphic sum of the two forward-derivative terms. -/
theorem simpleBranch_trace_in_coordinates {F ψ q : ℂ → ℂ} {v : ℂ}
    (hψ : AnalyticAt ℂ ψ 0) (hF : AnalyticAt ℂ F (ψ 0))
    (hq : AnalyticAt ℂ q (ψ 0)) (hq0 : q (ψ 0) = 0)
    (hform : ∀ᶠ u in 𝓝 (0 : ℂ), F (ψ u) = v + u ^ 2) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H v ∧
      ∀ᶠ u in 𝓝[≠] (0 : ℂ), H (v + u ^ 2) =
        q (ψ u) / deriv F (ψ u) ^ 2 + q (ψ (-u)) / deriv F (ψ (-u)) ^ 2 := by
  let Q : ℂ → ℂ := fun u => q (ψ u) * deriv ψ u ^ 2
  have hQ : AnalyticAt ℂ Q 0 := (hq.comp hψ).mul (hψ.deriv.pow 2)
  have hQ0 : Q 0 = 0 := by simp [Q, hq0]
  obtain ⟨K, hK, hKform⟩ := analyticAt_simpleBranch_trace hQ hQ0
  let H : ℂ → ℂ := fun w => K (w - v)
  refine ⟨H, hK.comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self v), ?_⟩
  have hdiffF : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ F (ψ u) :=
    (hψ.continuousAt.eventually hF.eventually_analyticAt).mono fun _ hu => hu.differentiableAt
  have hdiffψ : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ ψ u :=
    hψ.eventually_analyticAt.mono fun _ hu => hu.differentiableAt
  have heq : (F ∘ ψ) =ᶠ[𝓝 (0 : ℂ)] (fun u => v + u ^ 2) := hform
  have hd : ∀ᶠ u in 𝓝 (0 : ℂ), deriv F (ψ u) * deriv ψ u = 2 * u := by
    filter_upwards [hdiffF, hdiffψ, heq.eventuallyEq_nhds] with u huF huψ huform
    have hder : HasDerivAt (fun z : ℂ => v + z ^ 2) (2 * u) u := by
      simpa [Finset.sum_range_succ, two_mul] using ((hasDerivAt_id u).fun_pow' 2).const_add v
    exact (deriv_comp u huF huψ).symm.trans (huform.deriv_eq.trans hder.deriv)
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto
  have hboth := (hd.and (hneg.eventually hd)).filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have hterm (u : ℂ) (hu : u ≠ 0) (he : deriv F (ψ u) * deriv ψ u = 2 * u) :
      Q u / (4 * u ^ 2) = q (ψ u) / deriv F (ψ u) ^ 2 := by
    have hfne : deriv F (ψ u) ≠ 0 := by
      intro hf0
      rw [hf0, zero_mul] at he
      exact (mul_ne_zero (by norm_num) hu) he.symm
    have he' := congrArg (fun z : ℂ => z ^ 2) he
    change (deriv F (ψ u) * deriv ψ u) ^ 2 = (2 * u) ^ 2 at he'
    rw [mul_pow, mul_pow, show (2 : ℂ) ^ 2 = 4 by norm_num] at he'
    unfold Q
    apply (div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) (pow_ne_zero _ hfne)).mpr
    linear_combination q (ψ u) * he'
  filter_upwards [hKform, hboth, self_mem_nhdsWithin] with u hu hdu hne
  have hu₀ : u ≠ 0 := hne
  change K (v + u ^ 2 - v) = _
  rw [add_sub_cancel_left, hu, add_div, hterm u hu₀ hdu.1, ← neg_sq u]
  rw [hterm (-u) (neg_ne_zero.mpr hu₀) hdu.2]

private theorem pull_coefficient {V W : Set S} {g : S → S}
    (hg : Holomorphic (M := .sphere) (N := .sphere) V g)
    (q : SphereQuadraticDifferential W) {x : V} (hx : g x.val ∈ W) :
    (sphereQuadraticPull g q).coefficient x =
      q.coefficient ⟨g x.val, hx⟩ * deriv
        (coordinateMap (M := .sphere) (N := .sphere)
          (sphereDifferentialChart x.val) (sphereDifferentialChart (g x.val)) g)
        (sphereCoordinate (sphereDifferentialChart x.val) x.val) ^ 2 := by
  let c := sphereDifferentialChart x.val
  let d := sphereDifferentialChart (g x.val)
  let z := sphereCoordinate c x.val
  have hc : x.val ∈ (sphereCoordinate c).source := quadraticChart_valid _
  have hd : g x.val ∈ (sphereCoordinate d).source := quadraticChart_valid _
  have hs : (sphereCoordinate c).symm z = x.val := (sphereCoordinate c).left_inv hc
  have h := sphereQuadraticPull_in_charts hg q c d z
    (show (sphereCoordinate c).symm z ∈ V by rw [hs]; exact x.property)
    (show g ((sphereCoordinate c).symm z) ∈ (sphereCoordinate d).source by rwa [hs])
  rw [stored_coefficient (sphereQuadraticPull g q) x] at h
  change _ = sphereDifferentialIn d q (sphereCoordinate d (g ((sphereCoordinate c).symm z))) *
    deriv (coordinateMap (M := .sphere) (N := .sphere) c d g) z ^ 2 at h
  rwa [hs, stored_coefficient q ⟨g x.val, hx⟩] at h

/-- Transport of the jump of the sole contour inverse branch. -/
theorem inverseSheet_jump {A B V W : Set S} {f g : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) A f)
    (hg : Holomorphic (M := .sphere) (N := .sphere) W g)
    (hWV : MapsTo g W V) (hVA : V ⊆ A) (hWB : W ⊆ B)
    (hi : RightInvOn g f W)
    (jA : SphereQuadraticDifferential A) (jB : SphereQuadraticDifferential B)
    (hInv : sphereQuadraticPull (U := A) f jB = jA)
    (qL qR : SphereQuadraticDifferential V)
    (hjump : ∀ x : V, qL.coefficient x - qR.coefficient x =
      jA.coefficient ⟨x.val, hVA x.property⟩) (y : W) :
    (sphereQuadraticPull g qL).coefficient y - (sphereQuadraticPull g qR).coefficient y =
      jB.coefficient ⟨y.val, hWB y.property⟩ := by
  let x : A := ⟨g y.val, hVA (hWV y.property)⟩
  have hfx : f x.val = y.val := hi y.property
  have hfxB : f x.val ∈ B := by rw [hfx]; exact hWB y.property
  have hq := pull_coefficient hf jB (x := x) hfxB
  rw [hInv] at hq
  let c := sphereDifferentialChart y.val
  let d := sphereDifferentialChart x.val
  let a := sphereCoordinate c y.val
  let b := sphereCoordinate d x.val
  let Dg := deriv (coordinateMap (M := .sphere) (N := .sphere) c d g) a
  let Df := deriv (coordinateMap (M := .sphere) (N := .sphere) d c f) b
  simp only [hfx] at hq
  change jA.coefficient x = jB.coefficient ⟨y.val, hWB y.property⟩ * Df ^ 2 at hq
  have hp := biholomorphic_deriv_product (M := .sphere) (N := .sphere)
    hg hf (fun _ hy => hVA (hWV hy)) hi y.property (quadraticChart_valid y.val) (quadraticChart_valid x.val)
  change Df * Dg = 1 at hp
  rw [pull_coefficient hg qL (hWV y.property), pull_coefficient hg qR (hWV y.property)]
  change qL.coefficient ⟨x.val, hWV y.property⟩ * Dg ^ 2 -
    qR.coefficient ⟨x.val, hWV y.property⟩ * Dg ^ 2 = _
  rw [← sub_mul, hjump, hq, mul_assoc, ← mul_pow, hp, one_pow, mul_one]

private theorem coefficientIn_sum {ι : Type} {V : Set S} (I : Finset ι)
    (q : ι → SphereQuadraticDifferential V) (c : SphereCoordinate) (z : ℂ) :
    sphereDifferentialIn c (⟨fun x => ∑ i ∈ I, (q i).coefficient x⟩ :
      SphereQuadraticDifferential V) z = ∑ i ∈ I, sphereDifferentialIn c (q i) z := by
  classical
  by_cases h : (sphereCoordinate c).symm z ∈ V
  · cases c <;> simp only [ClQuadSpec.sphereDifferentialIn, dite_eq_left h, Finset.sum_mul]
  · simp [ClQuadSpec.sphereDifferentialIn, h]

theorem holomorphic_sum {ι : Type} {V : Set S} (I : Finset ι)
    (hV : IsOpen V) (q : ι → SphereQuadraticDifferential V)
    (hq : ∀ i ∈ I, sphereQuadraticHolomorphic (q i)) :
    sphereQuadraticHolomorphic (⟨fun x => ∑ i ∈ I, (q i).coefficient x⟩ :
      SphereQuadraticDifferential V) := by
  intro c
  refine ⟨open_sphereCoefficientDomain hV c, fun z hz => ?_⟩
  apply DifferentiableAt.congr_of_eventuallyEq
    (DifferentiableAt.fun_sum (fun i hi => ((hq i hi) c).2 z hz))
  exact Eventually.of_forall (coefficientIn_sum I q c)

theorem restrict_quadratic_holomorphic {V W : Set S} {q : SphereQuadraticDifferential V}
    (hq : sphereQuadraticHolomorphic q) (hW : IsOpen W) (h : W ⊆ V) :
    sphereQuadraticHolomorphic (ClQuadSpec.sphereDifferentialRestrict q h) := by
  intro c
  refine ⟨open_sphereCoefficientDomain hW c, fun z hz => ?_⟩
  apply ((hq c).2 z (h hz)).congr_of_eventuallyEq
  filter_upwards [(open_sphereCoefficientDomain hW c).mem_nhds hz] with w hw
  exact coefficientIn_congr _ _ hw (h hw) rfl

theorem holomorphic_sub {V : Set S} {q r : SphereQuadraticDifferential V}
    (hq : sphereQuadraticHolomorphic q) (hr : sphereQuadraticHolomorphic r) :
    sphereQuadraticHolomorphic (⟨fun x => q.coefficient x - r.coefficient x⟩ :
      SphereQuadraticDifferential V) := by
  intro c
  refine ⟨(hq c).1, fun z hz => ?_⟩
  have he : ∀ w : ℂ,
      sphereDifferentialIn c (⟨fun x => q.coefficient x - r.coefficient x⟩ :
        SphereQuadraticDifferential V) w = sphereDifferentialIn c q w - sphereDifferentialIn c r w := by
    intro w
    by_cases hw : (sphereCoordinate c).symm w ∈ V
    · cases c <;> simp only [ClQuadSpec.sphereDifferentialIn, dite_eq_left hw, sub_mul]
    · simp [ClQuadSpec.sphereDifferentialIn, hw]
  exact (((hq c).2 z hz).fun_sub ((hr c).2 z hz)).congr_of_eventuallyEq (Eventually.of_forall he)

open scoped BigOperators

/-- Partition a nearby fiber into disjoint pieces corresponding to the
original preimages, counting all sheets in every piece. -/
theorem sum_partition_fiber {X ι : Type*} [Fintype ι] {F : Finset X}
    (W : ι → Set X) (hW : Pairwise (Disjoint on W))
    (hcover : ∀ x ∈ F, x ∈ ⋃ i, W i) (w : X → ℂ) :
    ∑ x ∈ F, w x = (by classical exact ∑ i, ∑ x ∈ F.filter (fun x => x ∈ W i), w x) := by
  classical
  let K (i : ι) := F.filter (fun x => x ∈ W i)
  have hpair : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint K := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun x hxa hxb =>
      (Set.disjoint_left.mp (hW hab)) (Finset.mem_filter.mp hxa).2 (Finset.mem_filter.mp hxb).2
  have he : Finset.univ.biUnion K = F := by
    ext x
    simp only [K, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun hx =>
      let ⟨i, hi⟩ := mem_iUnion.mp (hcover x hx)
      ⟨i, hx, hi⟩⟩
  rw [← Finset.sum_biUnion hpair, he]

/-- Sum the analytic contributions of the separate neighborhoods in a fiber
using a common target neighborhood. In particular no restriction on the
number of critical points over the center is needed. -/
private theorem assemble_corrected_fiber_traces {f : S → S} (hf : Continuous f) {y : S}
    (hfinite : {x : S | f x = y}.Finite) {U G : Set S}
    (finiteFiber : ∀ z : G, {x : U | f x.val = z.val}.Finite) (w : U → G → ℂ) (correction : S → G → ℂ)
    (htrace : ∀ (p : {x : S | f x = y}) (O : Set S), IsOpen O → p.val ∈ O →
      ∃ (W V : Set S) (q : SphereQuadraticDifferential V),
        IsOpen W ∧ p.val ∈ W ∧ W ⊆ O ∧ IsOpen V ∧ y ∈ V ∧
        sphereQuadraticHolomorphic q ∧
        ∀ (z : V) (hz : z.val ∈ G), q.coefficient z = (by
          classical
          exact ∑ x ∈ (finiteFiber ⟨z.val, hz⟩).toFinset.filter (fun x => x.val ∈ W),
            w x ⟨z.val, hz⟩) - correction p.val ⟨z.val, hz⟩) :
    ∃ (V : Set S) (q : SphereQuadraticDifferential V),
      IsOpen V ∧ y ∈ V ∧ sphereQuadraticHolomorphic q ∧
      ∀ (z : V) (hz : z.val ∈ G), q.coefficient z =
        (∑ x ∈ (finiteFiber ⟨z.val, hz⟩).toFinset, w x ⟨z.val, hz⟩) -
          ∑ p ∈ hfinite.toFinset, correction p ⟨z.val, hz⟩ := by
  classical
  let P := {x : S | f x = y}
  let : Fintype P := hfinite.fintype
  obtain ⟨O, hO, hd⟩ := hfinite.t2_separation
  choose W V q hw hp hWO hv hy hq hqeq using
    fun p : P => htrace p (O p) (hO p).2 (hO p).1
  obtain ⟨N, hN, hyN, hcover⟩ := fullFiber_in_neighborhoods hf y W hw hp
  let B := N ∩ ⋂ p, V p
  have hB : IsOpen B := hN.inter (isOpen_iInter_of_finite hv)
  have hyB : y ∈ B := ⟨hyN, mem_iInter.mpr hy⟩
  have hsub (p : P) : B ⊆ V p := fun _ hz => mem_iInter.mp hz.2 p
  let Q (p : P) : SphereQuadraticDifferential B :=
    ClQuadSpec.sphereDifferentialRestrict (q p) (hsub p)
  refine ⟨B, ⟨fun z => ∑ p : P, (Q p).coefficient z⟩, hB, hyB,
    holomorphic_sum Finset.univ hB Q (fun p _ => restrict_quadratic_holomorphic (hq p) hB (hsub p)), ?_⟩
  intro z hz
  let T := (finiteFiber ⟨z.val, hz⟩).toFinset
  have hpart : Pairwise (Disjoint on fun p : P => (Subtype.val : U → S) ⁻¹' W p) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    exact Set.disjoint_left.mp
      (hd a.property b.property (fun he => hab (Subtype.ext he)))
      (hWO a hxa) (hWO b hxb)
  have hcov : ∀ x ∈ T, x ∈ ⋃ p : P, (Subtype.val : U → S) ⁻¹' W p := by
    intro x hx
    have he : f x.val = z.val := (finiteFiber ⟨z.val, hz⟩).mem_toFinset.mp hx
    obtain ⟨p, hp'⟩ := mem_iUnion.mp (hcover (show f x.val ∈ N by rw [he]; exact z.property.1))
    exact mem_iUnion.mpr ⟨p, hp'⟩
  change ∑ p : P, (q p).coefficient ⟨z.val, hsub p z.property⟩ = _
  calc
    _ = ∑ p : P, ((∑ x ∈ T.filter (fun x => x.val ∈ W p), w x ⟨z.val, hz⟩) -
        correction p.val ⟨z.val, hz⟩) := by
      apply Finset.sum_congr rfl
      intro p _
      exact hqeq p ⟨z.val, hsub p z.property⟩ hz
    _ = _ := by
      have hsum : (∑ x ∈ T, w x ⟨z.val, hz⟩) =
          ∑ p : P, ∑ x ∈ T.filter (fun x => x.val ∈ W p), w x ⟨z.val, hz⟩ :=
        sum_partition_fiber _ hpart hcov (fun x => w x ⟨z.val, hz⟩)
      rw [Finset.sum_sub_distrib, ← hsum]
      congr 1
      exact (Finset.sum_subtype hfinite.toFinset (fun x => hfinite.mem_toFinset)
        (fun x => correction x ⟨z.val, hz⟩)).symm

theorem assemble_local_fiber_traces {f : S → S} (hf : Continuous f) {y : S}
    (hfinite : {x : S | f x = y}.Finite) {U G : Set S}
    (finiteFiber : ∀ z : G, {x : U | f x.val = z.val}.Finite) (w : U → G → ℂ)
    (htrace : ∀ (p : {x : S | f x = y}) (O : Set S), IsOpen O → p.val ∈ O →
      ∃ (W V : Set S) (q : SphereQuadraticDifferential V),
        IsOpen W ∧ p.val ∈ W ∧ W ⊆ O ∧ IsOpen V ∧ y ∈ V ∧
        sphereQuadraticHolomorphic q ∧
        ∀ (z : V) (hz : z.val ∈ G), q.coefficient z = (by
          classical
          exact ∑ x ∈ (finiteFiber ⟨z.val, hz⟩).toFinset.filter (fun x => x.val ∈ W),
            w x ⟨z.val, hz⟩)) :
    ∃ (V : Set S) (q : SphereQuadraticDifferential V),
      IsOpen V ∧ y ∈ V ∧ sphereQuadraticHolomorphic q ∧
      ∀ (z : V) (hz : z.val ∈ G), q.coefficient z =
        ∑ x ∈ (finiteFiber ⟨z.val, hz⟩).toFinset, w x ⟨z.val, hz⟩ := by
  simpa only [Finset.sum_const_zero, sub_zero] using
    assemble_corrected_fiber_traces hf hfinite finiteFiber w (fun _ _ => 0)
      (by simpa only [sub_zero] using htrace)

/-- The summand in the stored-coordinate convention of `sphereQuadraticPush`. -/
def fiberWeight {U : Set S} (f : S → S) (q : SphereQuadraticDifferential U)
    (x : U) (z : S) : ℂ :=
  q.coefficient x / deriv (coordinateMap (M := .sphere) (N := .sphere)
    (sphereDifferentialChart x.val) (sphereDifferentialChart z) f)
    (sphereCoordinate (sphereDifferentialChart x.val) x.val) ^ 2

open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs in
/-- A regular preimage outside the contours contributes a holomorphic
local term with exactly one point of the nearby fiber. -/
theorem regular_local_fiber_trace {f : S → S} {p : S} {U G O : Set S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hp : GermSpec.degree (M := .sphere) (N := .sphere) f p = 1)
    (hU : IsOpen U) (hpU : p ∈ U) (hO : IsOpen O) (hpO : p ∈ O)
    (q : SphereQuadraticDifferential U) (hq : sphereQuadraticHolomorphic q)
    (finiteFiber : ∀ z : G, {x : U | f x.val = z.val}.Finite) :
    ∃ (W V : Set S) (Q : SphereQuadraticDifferential V),
      IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧ IsOpen V ∧ f p ∈ V ∧ sphereQuadraticHolomorphic Q ∧
      ∀ (z : V) (hz : z.val ∈ G), Q.coefficient z = (by
        classical
        exact ∑ x ∈ (finiteFiber ⟨z.val, hz⟩).toFinset.filter (fun x => x.val ∈ W),
          fiberWeight f q x z.val) := by
  classical
  have hlocal : Holomorphic (M := .sphere) (N := .sphere) (U ∩ O) f :=
    holomorphic_restrict hf (hU.inter hO) (subset_univ _)
  obtain ⟨W, V, g, hpW, hfV, hWO, hfW, hgV, _, hgW, hl, hr⟩ :=
    Germs.local_inverse hlocal ⟨hpU, hpO⟩ hp
  have hW := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) W f).mp hfW).1
  have hV := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V g).mp hgV).1
  have hgU : MapsTo g V U := fun _ hz => (hWO (hgW hz)).1
  refine ⟨W, V, sphereQuadraticPull g q, hW, hpW, hWO.trans inter_subset_right,
    hV, hfV, pull_holomorphic hgV hgU q hq, ?_⟩
  intro z hz
  let x : U := ⟨g z.val, hgU z.property⟩
  have he : (finiteFiber ⟨z.val, hz⟩).toFinset.filter (fun x => x.val ∈ W) = {x} := by
    ext u
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, huW⟩
      exact Subtype.ext ((hl huW).symm.trans (congrArg g hu))
    · rintro rfl
      exact ⟨hr z.property, hgW z.property⟩
  rw [he, Finset.sum_singleton]
  exact inverseSheet_coefficient hf hgV (mapsTo_univ g V) hr q (hgU z.property)

open private degree_positive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper

/-- Off the contours and critical values, the fiber sum has its expected
holomorphic representative in a full target neighborhood. -/
theorem regular_push_local {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s)
    (q : SphereQuadraticDifferential (annulusContourComplement (m := m) f φ s))
    (hq : sphereQuadraticHolomorphic q)
    (finiteFiber : ∀ y : annulusContourComplement (m := m) f φ s,
      {x : annulusContourComplement (m := m) f φ s | f.val x.val = y.val}.Finite)
    (y : annulusContourComplement (m := m) f φ s)
    (hy : y.val ∉ f.val '' criticalSet univ f.val) :
    ∃ (V : Set S) (Q : SphereQuadraticDifferential V),
      IsOpen V ∧ y.val ∈ V ∧ sphereQuadraticHolomorphic Q ∧
      ∀ (z : V) (hz : z.val ∈ annulusContourComplement (m := m) f φ s),
        Q.coefficient z = (ClQuadSpec.sphereQuadraticPush f.val q finiteFiber).coefficient ⟨z.val, hz⟩ := by
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hnc := rat_nonconstant_on_sphere f
  have hc : Continuous f.val := continuous_iff_continuousAt.mpr fun x =>
    ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp hf).2 x (mem_univ x) |>.1
  apply assemble_local_fiber_traces hc (rat_fibers_finite f y.val) finiteFiber
    (fun x z => fiberWeight f.val q x z.val)
  intro p O ho hp
  have hn : ¬ 1 < GermSpec.degree (M := .sphere) (N := .sphere) f.val p.val :=
    fun he => hy ⟨p.val, ⟨mem_univ _, he⟩, p.property⟩
  have hpos := degree_positive hf hnc (mem_univ p.val)
  have hdeg : GermSpec.degree (M := .sphere) (N := .sphere) f.val p.val = 1 := by omega
  have hpC : p.val ∈ annulusContourComplement (m := m) f φ s :=
    preimage_contourComplement h hs (show f.val p.val ∈ annulusContourComplement (m := m) f φ s by
      rw [p.property]; exact y.property)
  have he : f.val p.val = y.val := p.property
  simpa only [he] using regular_local_fiber_trace hf hdeg
    (contourComplement_open h hs) hpC ho hp q hq finiteFiber

open DiskSpec (sphereFinite sphereInfty)
open ClQuadSpec (sphereDifferentialOfCharts)

private def coordinateQuadratic {V : Set S} (c : SphereCoordinate) (H : ℂ → ℂ) :
    SphereQuadraticDifferential V :=
  match c with
  | .finite => sphereDifferentialOfCharts H 0
  | .reciprocal => sphereDifferentialOfCharts (fun z => H z⁻¹ * (z ^ 2)⁻¹ ^ 2) (H 0)

open private finite_param reciprocal_param from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

private theorem coefficientOfChart {V : Set S} (c : SphereCoordinate) (H : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ sphereDifferentialDomain c V) :
    sphereDifferentialIn c (coordinateQuadratic c H : SphereQuadraticDifferential V) z = H z := by
  classical
  cases c
  · have h : (↑z : S) ∈ V := hz
    simp [ClQuadSpec.sphereDifferentialIn, coordinateQuadratic,
      ClQuadSpec.sphereDifferentialOfCharts, h, D12Complex.sphereFinite, OnePoint.elim]
    rfl
  · by_cases h0 : z = 0
    · subst z
      have h : (OnePoint.infty : S) ∈ V := by
        simpa [ClQuadSpec.sphereDifferentialDomain, D12Complex.infinityParametrization_zero,
          D12Complex.sphereInfty] using hz
      simp [ClQuadSpec.sphereDifferentialIn, coordinateQuadratic,
        ClQuadSpec.sphereDifferentialOfCharts, h, D12Complex.infinityParametrization_zero,
        D12Complex.sphereInfty, OnePoint.elim]
      rfl
    · have hinf := D12Complex.infinityParametrization_ne_zero z h0
      have h : (↑(z⁻¹) : S) ∈ V := by
        change D12Complex.sphereFinite z⁻¹ ∈ V
        rw [← hinf]
        exact hz
      simp [ClQuadSpec.sphereDifferentialIn, coordinateQuadratic,
        ClQuadSpec.sphereDifferentialOfCharts, hinf, D12Complex.sphereFinite,
        h, OnePoint.elim, h0]
      change H ((z⁻¹)⁻¹) * (((z⁻¹) ^ 2) ^ 2)⁻¹ * ((z ^ 2) ^ 2)⁻¹ = H z
      rw [inv_inv]
      field_simp

/-- Construct a holomorphic quadratic differential from one chart
coefficient on any open sphere subset of that chart. -/
private theorem coordinateQuadratic_holomorphic {V : Set S} (hV : IsOpen V)
    (c : SphereCoordinate) (hVc : V ⊆ (sphereCoordinate c).source)
    (H : ℂ → ℂ) (hH : ∀ z ∈ sphereDifferentialDomain c V, AnalyticAt ℂ H z) :
    sphereQuadraticHolomorphic (coordinateQuadratic c H : SphereQuadraticDifferential V) := by
  intro d
  refine ⟨open_sphereCoefficientDomain hV d, fun z hz => ?_⟩
  by_cases hcd : c = d
  · subst d
    apply (hH z hz).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(open_sphereCoefficientDomain hV c).mem_nhds hz] with w hw
    exact coefficientOfChart c H hw
  cases c <;> cases d <;> try contradiction
  · have hz0 : z ≠ 0 := by
      rintro rfl
      exact hVc hz D12Complex.infinityParametrization_zero
    have hin : z⁻¹ ∈ sphereDifferentialDomain .finite V := by
      change D12Complex.sphereFinite z⁻¹ ∈ V
      rw [← D12Complex.infinityParametrization_ne_zero z hz0]
      exact hz
    have ha : AnalyticAt ℂ (fun w : ℂ => H w⁻¹ * (w ^ 2)⁻¹ ^ 2) z :=
      ((hH _ hin).comp (analyticAt_inv hz0)).mul
        (((analyticAt_id.pow 2).inv (pow_ne_zero 2 hz0)).pow 2)
    apply ha.differentiableAt.congr_of_eventuallyEq
    filter_upwards [(open_sphereCoefficientDomain hV .reciprocal).mem_nhds hz,
      (isOpen_ne (x := (0 : ℂ))).mem_nhds hz0] with w hw hw0
    have hh : (sphereCoordinate .reciprocal).symm w ∈ V := hw
    rw [ClQuadSpec.sphereDifferentialIn, dite_eq_left hh]
    simp only [coordinateQuadratic, ClQuadSpec.sphereDifferentialOfCharts, reciprocal_param,
      D12Complex.infinityParametrization_ne_zero w hw0, ite_eq_right hw0,
      D12Complex.sphereFinite, OnePoint.elim, neg_sq]
    rfl
  · have hz0 : z ≠ 0 := by
      rintro rfl
      exact hVc hz rfl
    have hin : z⁻¹ ∈ sphereDifferentialDomain .reciprocal V := by
      change D12Complex.infinityParametrization z⁻¹ ∈ V
      rw [D12Complex.infinityParametrization_ne_zero _ (inv_ne_zero hz0), inv_inv]
      exact hz
    have ha : AnalyticAt ℂ (fun w : ℂ => H w⁻¹ * (w ^ 2)⁻¹ ^ 2) z :=
      ((hH _ hin).comp (analyticAt_inv hz0)).mul
        (((analyticAt_id.pow 2).inv (pow_ne_zero 2 hz0)).pow 2)
    apply ha.differentiableAt.congr_of_eventuallyEq
    filter_upwards [(open_sphereCoefficientDomain hV .finite).mem_nhds hz] with w hw
    have hh : (↑w : S) ∈ V := hw
    simp [ClQuadSpec.sphereDifferentialIn, coordinateQuadratic, ClQuadSpec.sphereDifferentialOfCharts, hh,
      D12Complex.sphereFinite, OnePoint.elim]
    rfl

private def coefficientFactor (c : SphereCoordinate) (z : ℂ) : ℂ :=
  match c with
  | .finite => 1
  | .reciprocal => if z = 0 then 1 else (-(z ^ 2)⁻¹) ^ 2

private theorem coefficientFactor_ne_zero (c : SphereCoordinate) (z : ℂ) :
    coefficientFactor c z ≠ 0 := by
  cases c
  · simp [coefficientFactor]
  · by_cases hz : z = 0 <;> simp [coefficientFactor, hz]

private theorem coefficient_in_eq_mul {V : Set S} (q : SphereQuadraticDifferential V)
    (c : SphereCoordinate) (z : ℂ) (hz : z ∈ sphereDifferentialDomain c V) :
    sphereDifferentialIn c q z =
      q.coefficient ⟨(sphereCoordinate c).symm z, hz⟩ * coefficientFactor c z := by
  have hz' : (sphereCoordinate c).symm z ∈ V := hz
  change ClQuadSpec.sphereDifferentialIn c q z = _
  unfold ClQuadSpec.sphereDifferentialIn
  rw [dite_eq_left hz']
  cases c
  · simp only [coefficientFactor, one_pow]
  · by_cases h : z = 0 <;>
      simp only [coefficientFactor, h, ite_true, ite_false, one_pow]

private theorem fiberWeight_in_chart {f : S → S} {U : Set S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (q : SphereQuadraticDifferential U) (x : U)
    (hreg : GermSpec.degree (M := .sphere) (N := .sphere) f x.val = 1)
    (c d : SphereCoordinate) (hc : x.val ∈ (sphereCoordinate c).source)
    (hd : f x.val ∈ (sphereCoordinate d).source) :
    fiberWeight f q x (f x.val) * coefficientFactor d (sphereCoordinate d (f x.val)) =
      sphereDifferentialIn c q (sphereCoordinate c x.val) /
        deriv (coordinateMap (M := .sphere) (N := .sphere) c d f) (sphereCoordinate c x.val) ^ 2 := by
  obtain ⟨W, V, g, hxW, hyV, _, hfW, hgV, _, hgW, hl, hr⟩ :=
    Germs.local_inverse hf (mem_univ x.val) hreg
  let y : V := ⟨f x.val, hyV⟩
  have hgx : g y.val = x.val := hl hxW
  let z := sphereCoordinate d y.val
  let b := coordinateMap (M := .sphere) (N := .sphere) d c g
  let F := coordinateMap (M := .sphere) (N := .sphere) c d f
  have hz : (sphereCoordinate d).symm z = y.val := (sphereCoordinate d).left_inv hd
  have hgyc : g y.val ∈ (sphereCoordinate c).source := hgx ▸ hc
  have hgyU : g y.val ∈ U := hgx ▸ x.property
  have hstored := inverseSheet_coefficient hfW hgV hgW hr q (y := y) hgyU
  change (sphereQuadraticPull g q).coefficient y = fiberWeight f q ⟨g y.val, hgyU⟩ y.val at hstored
  simp only [hgx] at hstored
  have hcharts := sphereQuadraticPull_in_charts hgV q d c z
    (show (sphereCoordinate d).symm z ∈ V by rw [hz]; exact y.property)
    (show g ((sphereCoordinate d).symm z) ∈ (sphereCoordinate c).source by rwa [hz])
  have hp := biholomorphic_deriv_product (M := .sphere) (N := .sphere)
    hgV hfW hgW hr y.property hd hgyc
  change deriv F (sphereCoordinate c (g y.val)) * deriv b z = 1 at hp
  rw [hgx] at hp
  have hF : deriv F (sphereCoordinate c x.val) ≠ 0 := by
    intro he
    simp [he] at hp
  have hb : deriv b z = (deriv F (sphereCoordinate c x.val))⁻¹ := by
    apply mul_left_cancel₀ hF
    rw [hp, mul_inv_cancel₀ hF]
  have hba : b z = sphereCoordinate c x.val := by
    change sphereCoordinate c (g ((sphereCoordinate d).symm z)) = _
    rw [hz, hgx]
  change _ = sphereDifferentialIn c q (b z) * deriv b z ^ 2 at hcharts
  rw [coefficient_in_eq_mul _ _ _ (show z ∈ sphereDifferentialDomain d V by
      change (sphereCoordinate d).symm z ∈ V; rw [hz]; exact y.property),
    hb, hba, inv_pow, ← div_eq_mul_inv] at hcharts
  simp only [hz] at hcharts
  rwa [hstored] at hcharts

private theorem regular_degree_of_regular_value {f : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hnc : GermSpec.ComponentwiseNonconstant univ f) {x : S}
    (h : f x ∉ f '' criticalSet univ f) :
    GermSpec.degree (M := .sphere) (N := .sphere) f x = 1 := by
  have hp := degree_positive hf hnc (mem_univ x)
  have hn : ¬ 1 < GermSpec.degree (M := .sphere) (N := .sphere) f x :=
    fun hh => h ⟨x, ⟨mem_univ _, hh⟩, rfl⟩
  omega

private theorem critical_local_fiber_trace {f : S → S} {p : S} {U G O : Set S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hnc : GermSpec.ComponentwiseNonconstant univ f)
    (hp : GermSpec.degree (M := .sphere) (N := .sphere) f p = 2)
    (hU : IsOpen U) (hpU : p ∈ U) (hO : IsOpen O) (hpO : p ∈ O)
    (hG : ∀ z ∈ G, z ∉ f '' criticalSet univ f)
    (q : SphereQuadraticDifferential U) (hq : sphereQuadraticHolomorphic q)
    (hq0 : q.coefficient ⟨p, hpU⟩ = 0)
    (finiteFiber : ∀ z : G, {x : U | f x.val = z.val}.Finite) :
    ∃ (W V : Set S) (Q : SphereQuadraticDifferential V),
      IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧ IsOpen V ∧ f p ∈ V ∧ sphereQuadraticHolomorphic Q ∧
      ∀ (z : V) (hz : z.val ∈ G), Q.coefficient z = (by
        classical
        exact ∑ x ∈ (finiteFiber ⟨z.val, hz⟩).toFinset.filter (fun x => x.val ∈ W),
          fiberWeight f q x z.val) := by
  classical
  let c := sphereDifferentialChart p
  let d := sphereDifferentialChart (f p)
  let a := sphereCoordinate c p
  let v := sphereCoordinate d (f p)
  let F := coordinateMap (M := .sphere) (N := .sphere) c d f
  let C := sphereCoordinate c
  let D := sphereCoordinate d
  have hc : p ∈ C.source := quadraticChart_valid p
  have hd : f p ∈ D.source := quadraticChart_valid (f p)
  have hC (z : ℂ) : z ∈ C.target := by change z ∈ (sphereCoordinate c).target; rw [sphereChart_target]; trivial
  have hD (z : ℂ) : z ∈ D.target := by change z ∈ (sphereCoordinate d).target; rw [sphereChart_target]; trivial
  obtain ⟨ρ, P, φ, ψ, hρ, _, ha, hP, hpair, hφ0, hform, _, _, _⟩ :=
    Germs.power_normal_form (M := .sphere) (N := .sphere) c d hf hnc (mem_univ p) hc hd
  have hψ0 : ψ 0 = a := by
    rw [← hφ0]
    exact hpair.2.2.2.2.1 ha
  have hψ : AnalyticAt ℂ ψ 0 := by
    have hψD : DifferentiableOn ℂ ψ (Metric.ball 0 ρ) :=
      fun z hz => (hpair.2.1.2 z hz).differentiableWithinAt
    exact hψD.analyticAt (Metric.ball_mem_nhds _ hρ)
  have hFu : ∀ᶠ u in 𝓝 (0 : ℂ), F (ψ u) = v + u ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with u hu
    have h := hform (ψ u) (hpair.2.2.2.1 hu)
    change F (ψ u) - v = _ at h
    rw [hp, hpair.2.2.2.2.2 hu] at h
    linear_combination h
  let Qc := sphereDifferentialIn c q
  have hqa : a ∈ sphereDifferentialDomain c U := by
    change C.symm (C p) ∈ U
    rwa [C.left_inv hc]
  have hqD : DifferentiableOn ℂ Qc (sphereDifferentialDomain c U) :=
    fun z hz => ((hq c).2 z hz).differentiableWithinAt
  have hqA := hqD.analyticAt ((hq c).1.mem_nhds hqa)
  have hqa0 : Qc a = 0 := stored_coefficient q ⟨p, hpU⟩ |>.trans hq0
  have hFa : AnalyticAt ℂ F a := sphereMap_coordinates_analytic hf (mem_univ p) hc hd
  obtain ⟨H, hH, htrace⟩ := simpleBranch_trace_in_coordinates hψ
    (hψ0.symm ▸ hFa) (hψ0.symm ▸ hqA) (hψ0.symm ▸ hqa0) hFu
  let W := (O ∩ U) ∩ (C.source ∩ C ⁻¹' P)
  have hW : IsOpen W := (hO.inter hU).inter (chart_open_preimage (M := .sphere) c hpair.1.1)
  have hpW : p ∈ W := ⟨⟨hpO, hpU⟩, hc, ha⟩
  have hψW : ∀ᶠ u in 𝓝 (0 : ℂ), C.symm (ψ u) ∈ W := by
    have hcont := (chart_inverse_continuous (M := .sphere) c (hC (ψ 0))).comp hψ.continuousAt
    apply hcont.eventually
    change W ∈ 𝓝 (C.symm (ψ 0))
    rw [hψ0, C.left_inv hc]
    exact hW.mem_nhds hpW
  have hnearρ : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ Metric.ball 0 ρ := Metric.ball_mem_nhds _ hρ
  have hnear := hψW.and ((eventually_nhdsWithin_iff.mp htrace).and (hnearρ.and hFu))
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨δ, hδ, hδH⟩ := Metric.eventually_nhds_iff_ball.mp hH.eventually_analyticAt
  let σ := min δ (ε ^ 2)
  have hσ : 0 < σ := lt_min hδ (pow_pos hε _)
  let V := D.source ∩ D ⁻¹' Metric.ball v σ
  have hV : IsOpen V := chart_open_preimage (M := .sphere) d Metric.isOpen_ball
  have hpV : f p ∈ V := ⟨hd, Metric.mem_ball_self hσ⟩
  let Q : SphereQuadraticDifferential V := coordinateQuadratic d H
  refine ⟨W, V, Q, hW, hpW, fun _ hx => hx.1.1, hV, hpV,
    coordinateQuadratic_holomorphic hV d inter_subset_left H (fun z hz => ?_), ?_⟩
  · have hz' : D.symm z ∈ V := hz
    have hball : D (D.symm z) ∈ Metric.ball v σ := hz'.2
    rw [D.right_inv (hD z)] at hball
    exact hδH z (Metric.ball_subset_ball (min_le_left _ _) hball)
  intro z hz
  let w := D z.val
  have hzw : D.symm w = z.val := D.left_inv z.property.1
  have hne : w ≠ v := by
    intro he
    have hzfp : z.val = f p := D.injOn z.property.1 hd he
    exact hG _ hz ⟨p, ⟨mem_univ _, by change 1 < GermSpec.degree (M := .sphere) (N := .sphere) f p; rw [hp]; decide⟩, hzfp.symm⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (w - v) (n := 2) (by decide)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (by simpa using hu.symm))
  have huv : v + u ^ 2 = w := by rw [hu]; ring
  have hub : u ∈ Metric.ball (0 : ℂ) ε := by
    have hw : ‖w - v‖ < ε ^ 2 := by
      have hw' : dist w v < σ := z.property.2
      rw [← dist_eq_norm]
      exact hw'.trans_le (min_le_right _ _)
    rw [Metric.mem_ball, dist_zero_right]
    rw [← hu, norm_pow] at hw
    nlinarith [norm_nonneg u]
  have hnb : -u ∈ Metric.ball (0 : ℂ) ε := by
    simpa [Metric.mem_ball, dist_zero_right] using hub
  obtain ⟨huW, huT, huρ, huF⟩ := hεU u hub
  obtain ⟨hnW, _, hnρ, hnF⟩ := hεU (-u) hnb
  have hfp (t : ℂ) (htρ : t ∈ Metric.ball (0 : ℂ) ρ) (htF : F (ψ t) = w) :
      f (C.symm (ψ t)) = z.val := by
    have hmem := hP (hpair.2.2.2.1 htρ)
    exact D.injOn hmem.2.2 z.property.1 htF
  have hfu := hfp u huρ (huF.trans huv)
  have hfn := hfp (-u) hnρ (by rw [hnF, neg_sq, huv])
  let x₁ : U := ⟨C.symm (ψ u), huW.1.2⟩
  let x₂ : U := ⟨C.symm (ψ (-u)), hnW.1.2⟩
  have h12 : x₁ ≠ x₂ := by
    intro he
    have hψeq : ψ u = ψ (-u) :=
      C.symm.injOn (hC _) (hC _) (congrArg Subtype.val he)
    exact (neg_ne_self.mpr hu0) ((hpair.2.2.2.2.2 hnρ).symm.trans
      ((congrArg φ hψeq).symm.trans (hpair.2.2.2.2.2 huρ)))
  have hfin : (finiteFiber ⟨z.val, hz⟩).toFinset.filter (fun x => x.val ∈ W) = {x₁, x₂} := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hfx, hx⟩
      have hxP : C x.val ∈ P := hx.2.2
      have hFz := hform (C x.val) hxP
      change D (f (C.symm (C x.val))) - v = _ at hFz
      rw [C.left_inv hx.2.1, hfx, hp, ← hu] at hFz
      have hleft := hpair.2.2.2.2.1 hxP
      have hxnorm : C.symm (ψ (φ (C x.val))) = x.val := by rw [hleft, C.left_inv hx.2.1]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hFz.symm with he | he
      · exact Or.inl (Subtype.ext (by change x.val = C.symm (ψ u); exact hxnorm.symm.trans (by rw [he])))
      · exact Or.inr (Subtype.ext (by change x.val = C.symm (ψ (-u)); exact hxnorm.symm.trans (by rw [he])))
    · rintro (rfl | rfl)
      · exact ⟨hfu, huW⟩
      · exact ⟨hfn, hnW⟩
  have hsum := congrArg (fun I : Finset U => ∑ x ∈ I, fiberWeight f q x z.val) hfin
  change (∑ x ∈ _, fiberWeight f q x z.val) = ∑ x ∈ ({x₁, x₂} : Finset U), _ at hsum
  refine (show Q.coefficient z = ∑ x ∈ ({x₁, x₂} : Finset U), fiberWeight f q x z.val
    from ?_).trans ?_
  swap
  · convert hsum.symm using 4
  rw [Finset.sum_pair h12]
  have weight (t : ℂ) (htW : C.symm (ψ t) ∈ W) (htf : f (C.symm (ψ t)) = z.val) :
      fiberWeight f q ⟨C.symm (ψ t), htW.1.2⟩ z.val * coefficientFactor d w =
        Qc (ψ t) / deriv F (ψ t) ^ 2 := by
    have hreg := regular_degree_of_regular_value hf hnc
      (show f (C.symm (ψ t)) ∉ f '' criticalSet univ f by rw [htf]; exact hG _ hz)
    have hterm := fiberWeight_in_chart hf q ⟨C.symm (ψ t), htW.1.2⟩
      hreg c d htW.2.1 (show f (C.symm (ψ t)) ∈ D.source by rw [htf]; exact z.property.1)
    change fiberWeight f q ⟨_, _⟩ (f (C.symm (ψ t))) *
      coefficientFactor d (D (f (C.symm (ψ t)))) =
      Qc (C (C.symm (ψ t))) / deriv F (C (C.symm (ψ t))) ^ 2 at hterm
    rwa [htf, C.right_inv (hC _)] at hterm
  have hwV : w ∈ sphereDifferentialDomain d V := by
    change D.symm w ∈ V
    rw [hzw]
    exact z.property
  have hcoeff := coefficientOfChart d H hwV
  rw [coefficient_in_eq_mul _ _ _ hwV] at hcoeff
  apply mul_right_cancel₀ (coefficientFactor_ne_zero d w)
  rw [add_mul, weight u huW hfu, weight (-u) hnW hfn]
  have hh := huT (show u ∈ ({0}ᶜ : Set ℂ) from hu0)
  rw [huv] at hh
  have hzeq : (⟨(sphereCoordinate d).symm w, hwV⟩ : V) = z := Subtype.ext hzw
  change Q.coefficient ⟨(sphereCoordinate d).symm w, hwV⟩ * coefficientFactor d w = H w at hcoeff
  rw [hzeq] at hcoeff
  exact hcoeff.trans hh

open ClAnnulusdefsSpec (annulusCycleQuadratic annulusCircleLeft annulusCircleRight)

private theorem inverse_concentricAnnulus {d m : ℕ} {f : Rat d} {U : Set S} {r R : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (j : Fin m) {g : S → S} (hg : LeftInvOn g f.val (annulusCycleDomain f φ r R j))
    {a b : ℝ} (ha : r ≤ a) (hb : b ≤ R) :
    MapsTo g (annulusCycleChart f φ (annulusCycleNext j) '' roundAnnulus a b)
      (annulusCycleChart f φ j '' roundAnnulus a b) := by
  rintro _ ⟨z, hz, rfl⟩
  let c := cyclePhase j lambda
  have hc : ‖c‖ = 1 := cyclePhase_norm j h.2.2.2.2.2.2.2.2.1
  have hc0 : c ≠ 0 := by intro e; simp [e] at hc
  have ht : c⁻¹ * z ∈ roundAnnulus a b := by
    change a < ‖c⁻¹ * z‖ ∧ ‖c⁻¹ * z‖ < b
    rwa [norm_mul, norm_inv, hc, inv_one, one_mul]
  have ht' : c⁻¹ * z ∈ roundAnnulus r R :=
    ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  have he := cycle_forward h j ht'
  change f.val (annulusCycleChart f φ j (c⁻¹ * z)) =
    annulusCycleChart f φ (annulusCycleNext j) (c * (c⁻¹ * z)) at he
  rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at he
  rw [← he, hg (mem_image_of_mem _ ht')]
  exact mem_image_of_mem _ ht

private theorem annulus_sides_cover {d m : ℕ} {f : Rat d} {r R s : ℝ}
    {φ : ℂ → S} {j : Fin m} {z : S}
    (hz : z ∈ annulusCycleDomain f φ r R j)
    (hC : z ∈ annulusContourComplement (m := m) f φ s) :
    z ∈ annulusCircleLeft (annulusCycleChart f φ j) r s ∨
      z ∈ annulusCircleRight (annulusCycleChart f φ j) s R := by
  obtain ⟨u, hu, rfl⟩ := hz
  rcases lt_trichotomy ‖u‖ s with hl | he | hr
  · exact Or.inl (mem_image_of_mem _ ⟨hu.1, hl⟩)
  · exact False.elim (hC (mem_iUnion.mpr ⟨j, mem_image_of_mem _
      (show u ∈ Metric.sphere (0 : ℂ) s by simpa [Metric.mem_sphere, dist_zero_right] using he)⟩))
  · exact Or.inr (mem_image_of_mem _ ⟨hr, hu.2⟩)

open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs in
private theorem contour_local_corrected_trace {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {lambda : ℂ}
    (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s)
    {q : SphereQuadraticDifferential (annulusContourComplement (m := m) f φ s)}
    (hjumps : HasAnnulusQuadraticJumps f φ r R s q)
    (j : Fin m) {p : S} (hp : p ∈ annulusCircle (annulusCycleChart f φ j) s)
    {O G : Set S} (ho : IsOpen O) (hpO : p ∈ O)
    (hG : G ⊆ annulusContourComplement (m := m) f φ s)
    (finiteFiber : ∀ y : G,
      {x : annulusContourComplement (m := m) f φ s | f.val x.val = y.val}.Finite) :
    ∃ (W V : Set S) (D : SphereQuadraticDifferential V),
      IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧ IsOpen V ∧ f.val p ∈ V ∧ sphereQuadraticHolomorphic D ∧
      ∀ (z : V) (hz : z.val ∈ G), D.coefficient z = (by
        classical
        exact ∑ x ∈ (finiteFiber ⟨z.val, hz⟩).toFinset.filter (fun x => x.val ∈ W),
          fiberWeight f.val q x z.val) - q.coefficient ⟨z.val, hG hz⟩ := by
  classical
  let k := annulusCycleNext j
  let A := annulusCycleDomain f φ r R j
  let B := annulusCycleDomain f φ r R k
  have hpB : f.val p ∈ annulusCircle (annulusCycleChart f φ k) s :=
    ((annulusContours_geometry h hs).2 j).2.2.2.2.2.2.1.1 hp
  obtain ⟨E, hEA, qL, qR, hpE, hE, hqL, hqR, hqEq, hqJump⟩ := hjumps j p hp
  obtain ⟨T, hTB, rL, rR, hpT, hT, hrL, hrR, hrEq, hrJump⟩ := hjumps k (f.val p) hpB
  obtain ⟨_, _, _, _, _, _, hfA, g, hgB, _, _, hl, hr⟩ := (annulusCycle_conformal h).2 j
  have hgB' : Holomorphic (M := .sphere) (N := .sphere) B g := hgB
  have hfA' : Holomorphic (M := .sphere) (N := .sphere) A f.val := hfA
  have hgCont : ContinuousOn g B :=
    fun x hx => (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) B g).mp hgB').2 x hx).1.continuousWithinAt
  let W := O ∩ E
  let V := T ∩ g ⁻¹' W
  have hW : IsOpen W := ho.inter hE
  have hpW : p ∈ W := ⟨hpO, hpE⟩
  have hV : IsOpen V := (hgCont.mono hTB).isOpen_inter_preimage hT hW
  have hpV : f.val p ∈ V := ⟨hpT, by change g (f.val p) ∈ W; rw [hl (hEA hpE)]; exact hpW⟩
  have hVT : V ⊆ T := inter_subset_left
  have hVB : V ⊆ B := hVT.trans hTB
  have hgE : MapsTo g V E := fun _ hz => hz.2.2
  have hgV : Holomorphic (M := .sphere) (N := .sphere) V g := holomorphic_restrict hgB' hV hVB
  have hright : RightInvOn g f.val V := fun _ hx => hr (hVB hx)
  let D : SphereQuadraticDifferential V :=
    ⟨fun z => (sphereQuadraticPull g qL).coefficient z - rL.coefficient ⟨z.val, hVT z.property⟩⟩
  have hD : sphereQuadraticHolomorphic D :=
    holomorphic_sub (pull_holomorphic hgV hgE qL hqL) (restrict_quadratic_holomorphic hrL hV hVT)
  have hside (z : V) : D.coefficient z =
      (sphereQuadraticPull g qR).coefficient z - rR.coefficient ⟨z.val, hVT z.property⟩ := by
    have hlr := inverseSheet_jump hfA' hgV hgE hEA hVB hright
      (annulusCycleQuadratic f φ r R j) (annulusCycleQuadratic f φ r R k)
      (annulusQuadratic_invariant h j).2.2 qL qR hqJump z
    have hr := hrJump ⟨z.val, hVT z.property⟩
    change (sphereQuadraticPull g qL).coefficient z - rL.coefficient ⟨z.val, hVT z.property⟩ = _
    linear_combination hlr - hr
  refine ⟨W, V, D, hW, hpW, inter_subset_left, hV, hpV, hD, ?_⟩
  intro z hz
  have hxC : g z.val ∈ annulusContourComplement (m := m) f φ s :=
    preimage_contourComplement h hs (show f.val (g z.val) ∈ annulusContourComplement (m := m) f φ s by
      rw [hright z.property]; exact hG hz)
  let x : annulusContourComplement (m := m) f φ s := ⟨g z.val, hxC⟩
  have he : (finiteFiber ⟨z.val, hz⟩).toFinset.filter (fun x => x.val ∈ W) = {x} := by
    ext w
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hwW⟩
      exact Subtype.ext ((hl (hEA hwW.2)).symm.trans (congrArg g hw))
    · rintro rfl
      exact ⟨hright z.property, z.property.2⟩
  have hsum := congrArg (fun I : Finset (annulusContourComplement (m := m) f φ s) =>
    ∑ x ∈ I, fiberWeight f.val q x z.val) he
  change (∑ x ∈ _, fiberWeight f.val q x z.val) = ∑ x' ∈ ({x} : Finset _), _ at hsum
  rw [Finset.sum_singleton] at hsum
  refine (show D.coefficient z = fiberWeight f.val q x z.val - q.coefficient ⟨z.val, hG hz⟩
    from ?_).trans ?_
  swap
  · convert (congrArg (fun a => a - q.coefficient ⟨z.val, hG hz⟩) hsum.symm) using 5
  rcases annulus_sides_cover (hVB z.property) (hG hz) with hL | hR
  · have hpre : x.val ∈ annulusCircleLeft (annulusCycleChart f φ j) r s :=
      inverse_concentricAnnulus h j hl le_rfl hs.2.1.le hL
    have hsrc := (hqEq ⟨x.val, hgE z.property⟩ x.property).1 hpre
    have htgt := (hrEq ⟨z.val, hVT z.property⟩ (hG hz)).1 hL
    have hweight := inverseSheet_coefficient hfA' hgV (fun _ hz => hEA (hgE hz))
      hright qL (y := z) (hgE z.property)
    change _ = qL.coefficient ⟨x.val, hgE z.property⟩ / _ at hweight
    change (sphereQuadraticPull g qL).coefficient z - rL.coefficient ⟨z.val, hVT z.property⟩ = _
    rw [hweight, hsrc, htgt]
    rfl
  · have hpre : x.val ∈ annulusCircleRight (annulusCycleChart f φ j) s R :=
      inverse_concentricAnnulus h j hl hs.1.le le_rfl hR
    have hsrc := (hqEq ⟨x.val, hgE z.property⟩ x.property).2 hpre
    have htgt := (hrEq ⟨z.val, hVT z.property⟩ (hG hz)).2 hR
    have hweight := inverseSheet_coefficient hfA' hgV (fun _ hz => hEA (hgE hz))
      hright qR (y := z) (hgE z.property)
    change _ = qR.coefficient ⟨x.val, hgE z.property⟩ / _ at hweight
    rw [hside z, hweight, hsrc, htgt]
    rfl

private theorem annulusLocalDifference
    {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {lambda : ℂ} (h : IsRotationAnnulusChart f U m r R φ ψ lambda)
    (hs : IsAnnulusContourRadius f m φ r R s)
    (hsimple : ∀ p ∈ criticalSet univ f.val, DegreeDefsSpec.localDegree f.val p = 2)
    {q : SphereQuadraticDifferential (annulusContourComplement (m := m) f φ s)}
    (hq : sphereQuadraticHolomorphic q) (hj : HasAnnulusQuadraticJumps f φ r R s q)
    (hq0 : ∀ x, x.val ∈ criticalSet univ f.val → q.coefficient x = 0)
    (finiteFiber : ∀ y : annulusContourComplement (m := m) f φ s,
      {x : annulusContourComplement (m := m) f φ s | f.val x.val = y.val}.Finite)
    (y : S) :
    ∃ (V : Set S) (D : SphereQuadraticDifferential V),
      IsOpen V ∧ y ∈ V ∧ sphereQuadraticHolomorphic D ∧
      ∀ (x : V) (hx : x.val ∈ annulusContourComplement (m := m) f φ s),
        x.val ∉ f.val '' criticalSet univ f.val →
          D.coefficient x =
            (ClQuadSpec.sphereQuadraticPush f.val q finiteFiber).coefficient ⟨x.val, hx⟩ -
              q.coefficient ⟨x.val, hx⟩ := by
  classical
  let C := annulusContourComplement (m := m) f φ s
  let G := C \ (f.val '' criticalSet univ f.val)
  let w (x : C) (z : G) := fiberWeight f.val q x z.val
  let FiniteG (z : G) : {x : C | f.val x.val = z.val}.Finite :=
    finiteFiber ⟨z.val, z.property.1⟩
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hnc := rat_nonconstant_on_sphere f
  have hc : Continuous f.val := continuous_iff_continuousAt.mpr fun x =>
    ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp hf).2 x (mem_univ x) |>.1
  have hC : IsOpen C := contourComplement_open h hs
  have hfinite := rat_fibers_finite f y
  by_cases hy : y ∈ C
  · obtain ⟨V, P, hV, hyV, hP, he⟩ := assemble_local_fiber_traces hc hfinite FiniteG w (by
      intro p O hO hpO
      have hpC : p.val ∈ C :=
        preimage_contourComplement h hs (show f.val p.val ∈ C by rw [p.property]; exact hy)
      by_cases hcrit : p.val ∈ criticalSet univ f.val
      · have hdeg : GermSpec.degree (M := .sphere) (N := .sphere) f.val p.val = 2 :=
          hsimple p.val hcrit
        have H := critical_local_fiber_trace hf hnc hdeg hC hpC hO hpO
          (G := G) (fun _ hx => hx.2) q hq (hq0 ⟨p.val, hpC⟩ hcrit) FiniteG
        have hpy : f.val p.val = y := p.property
        simpa only [w, hpy] using H
      · have hpos := degree_positive hf hnc (mem_univ p.val)
        have hn : ¬ 1 < GermSpec.degree (M := .sphere) (N := .sphere) f.val p.val :=
          fun hl => hcrit ⟨mem_univ _, hl⟩
        have hdeg : GermSpec.degree (M := .sphere) (N := .sphere) f.val p.val = 1 := by omega
        have H := regular_local_fiber_trace hf hdeg hC hpC hO hpO q hq FiniteG
        have hpy : f.val p.val = y := p.property
        simpa only [w, hpy] using H)
    let B := V ∩ C
    have hB : IsOpen B := hV.inter hC
    let QP : SphereQuadraticDifferential B := ClQuadSpec.sphereDifferentialRestrict P inter_subset_left
    let QQ : SphereQuadraticDifferential B := ClQuadSpec.sphereDifferentialRestrict q inter_subset_right
    refine ⟨B, ⟨fun z => QP.coefficient z - QQ.coefficient z⟩, hB, ⟨hyV, hy⟩,
      holomorphic_sub (restrict_quadratic_holomorphic hP hB inter_subset_left)
        (restrict_quadratic_holomorphic hq hB inter_subset_right), ?_⟩
    intro z hz hr
    exact congrArg (fun b => b - q.coefficient ⟨z.val, hz⟩)
      (he ⟨z.val, z.property.1⟩ ⟨hz, hr⟩)
  · have hyC : y ∈ Cᶜ := hy
    have hb := contourUnion_bijOn h hs
    obtain ⟨x, hx, hxy⟩ := hb.2.2 hyC
    have hxUnion : x ∈ ⋃ j : Fin m, annulusCircle (annulusCycleChart f φ j) s := by
      have hx' : x ∈ (⋃ j : Fin m, annulusCircle (annulusCycleChart f φ j) s)ᶜᶜ := hx
      rwa [compl_compl] at hx'
    obtain ⟨j, hjx⟩ := mem_iUnion.mp hxUnion
    have hregular : y ∉ f.val '' criticalSet univ f.val := by
      rw [← hxy]
      exact (Set.disjoint_left.mp (hs.2.2 (annulusCycleNext j)))
        (((annulusContours_geometry h hs).2 j).2.2.2.2.2.2.1.1 hjx)
    let correction (p : S) (z : G) : ℂ :=
      if p = x then q.coefficient ⟨z.val, z.property.1⟩ else 0
    obtain ⟨V, P, hV, hyV, hP, he⟩ := assemble_corrected_fiber_traces hc hfinite FiniteG w
      correction (by
      intro p O hO hpO
      by_cases hp : p.val = x
      · obtain ⟨W, V, D, hW, hxW, hWO, hV, hyV, hD, hE⟩ :=
          contour_local_corrected_trace h hs hj j hjx hO (hp ▸ hpO)
            (G := G) (fun _ hz => hz.1) FiniteG
        refine ⟨W, V, D, hW, hp.symm ▸ hxW, hWO, hV, hxy ▸ hyV, hD, ?_⟩
        intro z hz
        simpa only [w, correction, hp, ite_true] using hE z hz
      · have hpC : p.val ∈ C := by
          by_contra hp'
          exact hp (hb.2.1 (show p.val ∈ Cᶜ from hp') hx (p.property.trans hxy.symm))
        have hreg := regular_degree_of_regular_value hf hnc
          (show f.val p.val ∉ f.val '' criticalSet univ f.val by rw [p.property]; exact hregular)
        have H := regular_local_fiber_trace hf hreg hC hpC hO hpO q hq FiniteG
        have hpy : f.val p.val = y := p.property
        simpa only [w, correction, hp, ite_false, sub_zero, hpy] using H)
    refine ⟨V, P, hV, hyV, hP, fun z hz hr => ?_⟩
    have hcorr : (∑ p ∈ hfinite.toFinset, correction p ⟨z.val, ⟨hz, hr⟩⟩) =
        q.coefficient ⟨z.val, hz⟩ := by
      simp [correction, Finset.sum_ite_eq', hfinite.mem_toFinset.mpr hxy]
    have H := he z (show z.val ∈ G from ⟨hz, hr⟩)
    rw [hcorr] at H
    exact H

end ClPush

theorem annulusQuadratic_push_eq : ClPushSpec.annulusQuadratic_push_eq_type := by
  intro d m f U r R s φ ψ lambda h hs hsimple q hq hj hq0 finiteFiber y hy
  exact ClPush.push_eq_of_local_difference h hs q finiteFiber
    (ClPush.annulusLocalDifference h hs hsimple hq hj hq0 finiteFiber) y hy

end YeChenII
