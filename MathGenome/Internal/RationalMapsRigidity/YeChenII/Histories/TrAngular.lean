import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrAngular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRotations
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Analysis.Complex.OpenMapping

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open TrAngularSpec

universe u₀

theorem trAngular_transport : trAngular_transport_type.{u₀} :=
  angularSingularity_transport

theorem trAngular_countable : trAngular_countable_type.{u₀} :=
  angularSingularities_countable

theorem trAngular_critical_center : trAngular_critical_center_type.{u₀} :=
  criticalField_not_angular

open GermSpec CompactConvergenceSpec CoefficientLawsSpec
open D12Complex.Mobius (mobiusMap mobiusMap_bijective inverseCoefficients
  regular_inverseCoefficients mobiusMap_inverse)
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private rat_localDegree_eq_one_of_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
open private scaled_symmetry_convergence physical_holomorphic physical_injective
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRotations

private theorem squareScaleRatio {ι : Type*} (l : Ultrafilter ι) {s t : ι → ℝ}
    (hs : ∀ᶠ i in (l : Filter ι), 0 < s i)
    (hcomp : ∃ b B : ℝ, 0 < b ∧ ∀ᶠ i in (l : Filter ι),
      b * (s i)^2 ≤ t i ∧ t i ≤ B * (s i)^2) :
    (∀ᶠ i in (l : Filter ι), 0 < t i) ∧
      ∃ scale : ℝ, 0 < scale ∧ Tendsto (fun i => (s i)^2 / t i) (l : Filter ι) (𝓝 scale) := by
  obtain ⟨b, B, hb, hbB⟩ := hcomp
  have ht : ∀ᶠ i in (l : Filter ι), 0 < t i := by
    filter_upwards [hs, hbB] with i hi h
    exact (mul_pos hb (pow_pos hi 2)).trans_le h.1
  have hB : 0 < B := by
    obtain ⟨i, hi, ht', h⟩ := (hs.and (ht.and hbB)).exists
    exact pos_of_mul_pos_left (ht'.trans_le h.2) (sq_nonneg (s i))
  let f : ι → ℝ := fun i => (s i)^2 / t i
  have hm : ∀ᶠ i in (l : Filter ι), f i ∈ Icc (1 / B) (1 / b) := by
    filter_upwards [ht, hbB] with i hi h
    refine ⟨(div_le_div_iff₀ hB hi).mpr ?_, (div_le_div_iff₀ hi hb).mpr ?_⟩
    · simpa [mul_comm] using h.2
    · simpa [mul_comm] using h.1
  obtain ⟨scale, hscale, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map f) hm
  exact ⟨ht, scale, (one_div_pos.mpr hB).trans_le hscale.1, hlim⟩

/-- Use rotations in the source and target before applying the power normal form. -/
private theorem physical_squareForm {d : ℕ} (f : Rat d) {p : S}
    {c k : SphereCoordinate} (u v : UnitPhase)
    (hp : p ∈ (sphereCoordinate c).source)
    (hv : f.val p ∈ (sphereCoordinate k).source)
    (he : localDegree f.val p = 2) :
    ∃ W : Set ℂ, ∃ φ : ℂ → ℂ, ∃ b : ℂ, 0 ∈ W ∧
      Holomorphic (M := .plane) (N := .plane) W φ ∧
      φ 0 = 0 ∧ HasDerivAt φ b 0 ∧ b ≠ 0 ∧
      EqOn (fun z => f.val (A c u p 1 z))
        (fun z => A k v (f.val p) 1 (φ z ^ 2)) W := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u p
  obtain ⟨K, hK, htarget⟩ := rotationAt_mobius k v (f.val p)
  obtain ⟨R, hR⟩ := (degree_one_iff_mobius (rotationAt c u p)).mpr ⟨M, hM, hrot⟩
  obtain ⟨T, hT⟩ := (degree_one_iff_mobius (mobiusMap (inverseCoefficients K))).mpr
    ⟨_, regular_inverseCoefficients K hK, rfl⟩
  have hr0 : R.val (sphereFinite 0) = p := hR ▸ rotationAt_center c u p hp
  have ht0 : T.val (f.val p) = sphereFinite 0 := by
    have h := rotationAt_center k v (f.val p) hv
    change rotationAt k v (f.val p) (sphereFinite 0) = f.val p at h
    rw [htarget] at h
    rw [hT, ← h]
    exact (mobiusMap_inverse K hK).1 _
  have hrbij : Bijective R.val := by rw [hR, hrot]; exact mobiusMap_bijective M hM
  have htbij : Bijective T.val := by
    rw [hT]
    exact mobiusMap_bijective _ (regular_inverseCoefficients K hK)
  have hnr := componentwiseNonconstant_of_injOn (M := .sphere) (N := .sphere)
    isOpen_univ hrbij.1.injOn
  have hnt := componentwiseNonconstant_of_injOn (M := .sphere) (N := .sphere)
    isOpen_univ htbij.1.injOn
  have nonconstant (g : S → S) (hg : ¬ ∃ a, g = fun _ => a) :
      ComponentwiseNonconstant (univ : Set S) g := by
    intro x hx h
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h
    exact hg ⟨g x, funext fun y => h (mem_univ y)⟩
  have hnf := nonconstant f.val (rat_nonconstant f)
  have hnfr : ComponentwiseNonconstant (univ : Set S) (f.val ∘ R.val) := by
    apply nonconstant
    rintro ⟨a, ha⟩
    apply rat_nonconstant f
    refine ⟨a, funext fun y => ?_⟩
    obtain ⟨z, rfl⟩ := hrbij.2 y
    exact congrFun ha z
  have hfr := Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere)
    (rat_holomorphic R) (rat_holomorphic f) (mapsTo_univ _ _)
  let F := T.val ∘ (f.val ∘ R.val)
  have hF := Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere)
    hfr (rat_holomorphic T) (mapsTo_univ _ _)
  have hnF : ComponentwiseNonconstant (univ : Set S) F := by
    apply nonconstant
    rintro ⟨a, ha⟩
    apply rat_nonconstant f
    refine ⟨f.val (R.val (sphereFinite 0)), funext fun y => ?_⟩
    obtain ⟨z, rfl⟩ := hrbij.2 y
    apply htbij.1
    exact (congrFun ha z).trans (congrFun ha (sphereFinite 0)).symm
  have hdeg : degree (M := .sphere) (N := .sphere) F (sphereFinite 0) = 2 := by
    change degree (M := .sphere) (N := .sphere) (T.val ∘ (f.val ∘ R.val)) _ = _
    rw [Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere) hfr (rat_holomorphic T) (mapsTo_univ _ _) hnfr hnt (mem_univ _),
      Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere) (rat_holomorphic R) (rat_holomorphic f) (mapsTo_univ _ _) hnr hnf
        (mem_univ _)]
    change localDegree R.val _ * localDegree f.val (R.val _) * localDegree T.val _ = _
    rw [rat_localDegree_eq_one_of_injective R hrbij.1, rat_localDegree_eq_one_of_injective T htbij.1,
      hr0, he, one_mul, mul_one]
  have hf0 : F (sphereFinite 0) = sphereFinite 0 := by
    change T.val (f.val (R.val (sphereFinite 0))) = _
    rw [hr0, ht0]
  have hx : sphereFinite 0 ∈ (chart (M := .sphere) .finite).source :=
    OnePoint.coe_ne_infty 0
  have hy : F (sphereFinite 0) ∈ (chart (M := .sphere) .finite).source := by rw [hf0]; exact hx
  obtain ⟨r, W, φ, ψ, hr, _, hW, hsub, hpair, hφ, hpow, _⟩ :=
    Germs.power_normal_form (M := .sphere) (N := .sphere) .finite .finite hF hnF
      (mem_univ (sphereFinite 0)) hx hy
  change (0 : ℂ) ∈ W at hW
  change φ 0 = 0 at hφ
  rw [hdeg] at hpow
  rcases hpair with ⟨hφhol, hψhol, _, _, hleft, _⟩
  have hφ' := (hφhol.2 0 hW).hasDerivAt
  have hψ' : HasDerivAt ψ (deriv ψ 0) (φ 0) := by
    rw [hφ]
    exact (hψhol.2 _ (Metric.mem_ball_self hr)).hasDerivAt
  have hid : ψ ∘ φ =ᶠ[𝓝 0] id :=
    (show ∀ᶠ z in 𝓝 0, z ∈ W from hφhol.1.mem_nhds hW).mono fun z hz => hleft hz
  have hprod : deriv ψ 0 * deriv φ 0 = 1 := by
    rw [← (hψ'.comp 0 hφ').deriv, hid.deriv_eq, deriv_id]
  refine ⟨W, φ, deriv φ 0, hW, hφhol, hφ, hφ', ?_, ?_⟩
  · intro h
    simp [h] at hprod
  · intro z hz
    have hpz := hpow z hz
    change finiteChart (F (sphereFinite z)) - finiteChart (F (sphereFinite 0)) = _ at hpz
    rw [hf0] at hpz
    change finiteChart (F (sphereFinite z)) - 0 = φ z ^ 2 at hpz
    rw [sub_zero] at hpz
    have hm : F (sphereFinite z) ∈ (sphereCoordinate .finite).source := (hsub hz).2.2
    have heq : F (sphereFinite z) = sphereFinite (φ z ^ 2) := by
      apply (sphereCoordinate .finite).injOn hm (OnePoint.coe_ne_infty _)
      exact hpz
    have hfz := congrArg (rotationAt k v (f.val p)) heq
    have hL : rotationAt k v (f.val p) (F (sphereFinite z)) =
        f.val (rotationAt c u p (sphereFinite z)) := by
      change rotationAt k v (f.val p) (T.val (f.val (R.val (sphereFinite z)))) = _
      rw [htarget, hT, (mobiusMap_inverse K hK).2, hR]
    rw [hL] at hfz
    simpa only [DiskSpec.A, Complex.ofReal_one, one_mul] using hfz


open private compact_convergence_complex from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem scaled_square_convergence {ι : Type*} {l : Filter ι}
    {s t : ι → ℝ} {scale : ℝ} {W D : Set ℂ} {φ : ℂ → ℂ} {b : ℂ}
    (hs : Tendsto s l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < s i)
    (hscale : Tendsto (fun i => (s i)^2 / t i) l (𝓝 scale))
    (hD : IsOpen D) (hW : 0 ∈ W)
    (hφ : Holomorphic (M := .plane) (N := .plane) W φ) (hφ0 : φ 0 = 0)
    (hφ' : HasDerivAt φ b 0) :
    HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun i => (fun z : ℂ => (s i : ℂ) * z) ⁻¹' W)
      (fun i z => φ ((s i : ℂ) * z) ^ 2 / (t i : ℂ)) D
      (fun z => ((scale : ℂ) * b ^ 2) * z ^ 2) := by
  let P := fun i (z : ℂ) => φ ((s i : ℂ) * z) / (s i : ℂ)
  let R := fun z : ℂ => b * z
  have hp := scaled_symmetry_convergence hs hpos hD hW hφ hφ0 hφ'
  have hu : TendstoLocallyUniformlyOn P R l D := compact_convergence_complex hD hp.2.2
  have hc : Continuous R := continuous_const.mul continuous_id
  have hscale' : Tendsto (fun i => (((s i)^2 / t i : ℝ) : ℂ)) l (𝓝 (scale : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hscale
  have hconst : TendstoLocallyUniformlyOn
      (fun i (_ : ℂ) => (((s i)^2 / t i : ℝ) : ℂ)) (fun _ => (scale : ℂ)) l D :=
    (hscale'.tendstoUniformlyOn_const D).tendstoLocallyUniformlyOn
  have hh := hconst.mul₀ (hu.mul₀ hu hc.continuousOn hc.continuousOn)
    continuous_const.continuousOn (hc.mul hc).continuousOn
  refine ⟨hD, ?_, hp.2.2.1, ?_⟩
  · exact Eventually.of_forall fun i => ⟨
      hφ.1.preimage (continuous_const.mul continuous_id), fun z hz =>
      (((hφ.2 _ hz).comp z ((hasDerivAt_id z).const_mul (s i : ℂ)).differentiableAt).pow 2).div_const _⟩
  · intro L hL hLD ε hε
    have h := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hh L hLD hL) ε hε
    filter_upwards [hpos, h] with i hi hh' z hz
    specialize hh' z hz
    have hi' : (s i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    have hleft : (((s i)^2 / t i : ℝ) : ℂ) * (P i z * P i z) =
        φ ((s i : ℂ) * z)^2 / (t i : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_pow]
      dsimp [P]
      field_simp
    have hright : (scale : ℂ) * (R z * R z) = ((scale : ℂ) * b ^ 2) * z ^ 2 := by
      dsimp [R]
      ring
    change dist ((scale : ℂ) * (R z * R z))
      ((((s i)^2 / t i : ℝ) : ℂ) * (P i z * P i z)) < ε at hh'
    rw [hright, hleft, dist_comm] at hh'
    exact hh'

/-- Invariance in the physical charts on a regular patch of the intervening map. -/
private theorem physical_field_intertwining {d : ℕ} (f : Rat d)
    {p : S} {c k : SphereCoordinate} {u v : UnitPhase} {s t : ℝ} (hs : 0 < s)
    {U : Set ℂ} {H : ℂ → ℂ}
    (hH : Holomorphic (M := .plane) (N := .plane) U H)
    (hnH : ComponentwiseNonconstant U H)
    (he : EqOn (f.val ∘ A c u p s) (A k v (f.val p) t ∘ H) U)
    {μ : SphereCoefficient univ} (hμ : CoefficientSpec.sphereCoefficientInvariant f.val μ) :
    planeSphereBeltramiPull (A c u p s) μ =ᵐ[planeArea.restrict U]
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) H (planeSphereBeltramiPull (A k v (f.val p) t) μ) := by
  let P := A c u p s
  let Q := A k v (f.val p) t
  have hP := physical_holomorphic c u p s
  have hQ := physical_holomorphic k v (f.val p) t
  have hnP := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) isOpen_univ
    (physical_injective c u p hs).injOn
  have hI : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere)
      (f.val ∘ P) (μ : S → ℂ) =ᵐ[planeArea.restrict univ]
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) P (μ : S → ℂ) :=
    (coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere) (μ : S → ℂ) hP hnP (rat_holomorphic f) (mapsTo_univ _ _)).trans
    (coefficientPull_ae (M := .plane) (N := .sphere) hP hnP isOpen_univ (mapsTo_univ _ _)
      (show CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) f.val (μ : S → ℂ) =ᵐ[sphericalArea.restrict univ] μ by
        rwa [coefficientPull_coordinates.2.2]))
  have hcong : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (f.val ∘ P) (μ : S → ℂ)
      =ᵐ[planeArea.restrict U] CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (Q ∘ H) (μ : S → ℂ) := by
    filter_upwards [ae_restrict_mem hH.1.measurableSet] with z hz
    have hEq : f.val ∘ P =ᶠ[𝓝 z] Q ∘ H :=
      (show ∀ᶠ w in 𝓝 z, w ∈ U from hH.1.mem_nhds hz).mono fun w hw => he hw
    have hder := (hEq.fun_comp DiskSpec.finiteChart).deriv_eq
    have hpt := hEq.eq_of_nhds
    rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1]
    simp only [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
      hpt, hder]
    congr 1
    rw [hpt]
  have hcomp := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere) (μ : S → ℂ) hH hnH hQ (mapsTo_univ _ _)
  rw [coefficientPull_coordinates.2.1 P] at hI
  rw [coefficientPull_coordinates.2.1 Q] at hcomp
  have hlocal : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere)
      (f.val ∘ P) (μ : S → ℂ) =ᵐ[planeArea.restrict U] planeSphereBeltramiPull P μ :=
    ae_restrict_of_ae_restrict_of_subset (subset_univ U) hI
  exact hlocal.symm.trans (hcong.trans hcomp)


private theorem square_disk_image {a : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    (fun z : ℂ => a * z ^ 2) '' disk 0 r = disk 0 (‖a‖ * r ^ 2) := by
  have ha' := norm_pos_iff.mpr ha
  have hmem (z : ℂ) : a * z^2 ∈ disk 0 (‖a‖ * r ^ 2) ↔ z ∈ disk 0 r := by
    change dist _ 0 < _ ↔ dist _ 0 < _
    rw [dist_zero_right, dist_zero_right, norm_mul, norm_pow, mul_lt_mul_iff_right₀ ha']
    exact sq_lt_sq₀ (norm_nonneg _) hr.le
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hmem z).mpr hz
  · intro hw
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w / a) zero_lt_two
    have h : a * z ^ 2 = w := by rw [hz, mul_comm, div_mul_cancel₀ _ ha]
    exact ⟨z, (hmem z).mp (h ▸ hw), h⟩

/-- Even continuous coefficients descend continuously through the quadratic map,
including at the branch value. -/
private theorem square_descent {a : ℂ} {r : ℝ} {ν : ℂ → ℂ}
    (ha : a ≠ 0) (hr : 0 < r) (hc : ContinuousOn ν (disk 0 r))
    (he : ∀ z ∈ disk 0 r, ν (-z) = ν z) :
    ∃ η : ℂ → ℂ, ContinuousOn η (disk 0 (‖a‖ * r^2)) ∧
      ∀ z ∈ disk 0 r, η (a * z^2) = ν z := by
  let q := fun z : ℂ => a * z^2
  let D := disk (0 : ℂ) r
  let V := disk (0 : ℂ) (‖a‖ * r^2)
  have hq : q '' D = V := square_disk_image ha hr
  have ho : IsOpenMap q :=
    (Homeomorph.mulLeft₀ a ha).isOpenMap.comp (Complex.isOpenQuotientMap_pow 2).isOpenMap
  let η := ν ∘ (invFunOn q D)
  have hη : ∀ z ∈ D, η (q z) = ν z := by
    intro z hz
    have h := (invFunOn_pos (f := q) (s := D) (mem_image_of_mem q hz)).2
    change η (q z) = ν z
    change a * invFunOn q D (q z)^2 = a * z^2 at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ha h) with hh | hh
    · exact congrArg ν hh
    · exact (congrArg ν hh).trans (he z hz)
  refine ⟨η, continuousOn_iff'.mpr ?_, hη⟩
  intro O hO
  refine ⟨q '' (D ∩ ν ⁻¹' O), ho _ (hc.isOpen_inter_preimage Metric.isOpen_ball hO), ?_⟩
  ext w
  constructor
  · rintro ⟨hwO, hwV⟩
    have hw : w ∈ q '' D := by rw [hq]; exact hwV
    obtain ⟨z, hz, rfl⟩ := hw
    have hwO' : η (q z) ∈ O := hwO
    rw [hη z hz] at hwO'
    exact ⟨⟨z, ⟨hz, hwO'⟩, rfl⟩, hwV⟩
  · rintro ⟨⟨z, ⟨hz, hzO⟩, rfl⟩, hwV⟩
    refine ⟨?_, hwV⟩
    change η (q z) ∈ O
    rw [hη z hz]
    exact hzO

private theorem square_push_phase {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    (a * z) / star (a * z) =
      (a / (‖a‖ : ℂ)) * ((a * z^2) / (‖a * z^2‖ : ℂ)) := by
  have han : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ha).ne'
  have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
  have hs : (star (a * z) : ℂ) ≠ 0 := by simpa using mul_ne_zero ha hz
  have hp : (a * z) * star (a * z) = ((‖a‖ : ℂ) * (‖z‖ : ℂ)) ^ 2 := by
    rw [show (a * z) * star (a * z) = (‖a * z‖ : ℂ) ^ 2 from Complex.mul_conj' _,
      norm_mul, Complex.ofReal_mul]
  rw [norm_mul, norm_pow, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp
  linear_combination -hp


open private degree_one_of_chart_derivative lintegral_norm_tendsto
  lintegral_compact_of_local from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private inverse_on_image localL1_mono localL1_congr
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

/-- Transfer the source limit to a target disk on which the limiting map admits
a regular inverse, using the actual inverses of the approximating maps. -/
private theorem inverse_branch_field_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : Set ℂ} {domains : ι → Set ℂ} {F : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {u v : ι → ℂ → ℂ} (U : ι → PlaneCoefficient D) (ν : PlaneCoefficient D) {x : ℂ}
    (hF : HolomorphicConvergence (M := .plane) (N := .plane) l domains F D g)
    (hx : x ∈ D) (hdeg : degree (M := .plane) (N := .plane) g x = 1)
    (hU : ∀ i, (U i : ℂ → ℂ) =ᵐ[planeArea.restrict D] u i)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ᵐ z ∂planeArea.restrict D, ‖U i z‖ ≤ C)
    (hlim : CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => D)
      (fun i z => U i z) D ν)
    (hrel : ∀ᶠ i in l, ∀ E : Set ℂ, E ⊆ domains i →
      Holomorphic (M := .plane) (N := .plane) E (F i) → InjOn (F i) E →
      u i =ᵐ[planeArea.restrict E] CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (F i) (v i)) :
    ∃ δ > 0, ∃ j : ℂ → ℂ,
      let V := disk (g x) δ
      Holomorphic (M := .plane) (N := .plane) V j ∧ MapsTo j V D ∧ RightInvOn j g V ∧
      CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) v V
        (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) j ν) := by
  have step := regularInverseGermConvergence (M := .plane) (N := .plane) () () hF hx
    (mem_univ x) (mem_univ (g x)) hdeg
  change ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
    Metric.closedBall x r ⊆ univ ∩ id ⁻¹' (D ∩ g ⁻¹' univ) ∧
    InjOn g (disk x r) ∧ disk (g x) s ⊆ g '' disk x r ∧
    (∀ᶠ i in l, Metric.closedBall x r ⊆ univ ∩ id ⁻¹' (domains i ∩ F i ⁻¹' univ) ∧
      InjOn (F i) (disk x r) ∧ disk (g x) s ⊆ F i '' disk x r) ∧
    HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => disk (g x) s)
      (fun i => LimitSpec.chartInverse (disk x r) (F i)) (disk (g x) s)
      (LimitSpec.chartInverse (disk x r) g) at step
  obtain ⟨r, δ, _, hδ, hclosed, _, himage, hactual, hinv⟩ := step
  let B := disk x r
  let V := disk (g x) δ
  let j := LimitSpec.chartInverse B g
  let J := fun i => LimitSpec.chartInverse B (F i)
  have hBD : B ⊆ D := fun z hz => (hclosed (Metric.ball_subset_closedBall hz)).2.1
  obtain ⟨hjB, hjInv⟩ := inverse_on_image himage
  have hj := holomorphicLimit hinv
  have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane)
    Metric.isOpen_ball hjInv.injOn
  have hjD := hjB.mono_right hBD
  have htr : CoefficientSpec.CoefficientTendstoLocallyL1 l
      (fun i => V ∩ J i ⁻¹' D)
      (fun i => CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (J i) (U i)) V
      (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) j ν) :=
    baseTransport (M := .plane) (N := .plane) U ν hinv hn hF.1 hjD hb hlim
  have hEq : ∀ᶠ i in l, (v i : ℂ → ℂ) =ᵐ[planeArea.restrict V]
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (J i) (U i) := by
    filter_upwards [hactual, hrel, hinv.2.1, hF.2.1] with i hi hri hJi hFi
    have hBA : B ⊆ domains i := fun z hz => (hi.1 (Metric.ball_subset_closedBall hz)).2.1
    have hFB := holomorphic_restrict hFi Metric.isOpen_ball hBA
    obtain ⟨hm, hright⟩ := inverse_on_image hi.2.2
    have hJn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane)
      Metric.isOpen_ball hright.injOn
    have hleft := coefficientPull_ae (M := .plane) (N := .plane) hJi hJn
      hF.1 (hm.mono_right hBD) (hU i)
    have hright' := coefficientPull_ae (M := .plane) (N := .plane) hJi hJn
      Metric.isOpen_ball hm (hri B hBA hFB hi.2.1)
    exact (hleft.trans (hright'.trans
      (coefficientPull_inverse (M := .plane) (N := .plane) (v i) hFB hJi hm hright))).symm
  refine ⟨δ, hδ, j, hj, hjD, hjInv, ?_⟩
  apply localL1_congr htr (fun K _ _ => Eventually.of_forall fun _ => subset_univ K)
    EventuallyEq.rfl
  intro K _ hKV
  exact hEq.mono fun i hi => ae_restrict_of_ae_restrict_of_subset hKV hi.symm


private theorem quadratic_deriv (a z : ℂ) :
    HasDerivAt (fun w : ℂ => a * w ^ 2) (2 * (a * z)) z := by
  have h : HasDerivAt (fun w : ℂ => a * (w * w)) (a * (1 * z + z * 1)) z :=
    ((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul a
  rw [one_mul, mul_one, ← two_mul, mul_left_comm a 2] at h
  simpa only [pow_two] using h

private theorem pull_through_quadratic_inverse {a : ℂ} (ha : a ≠ 0)
    {V : Set ℂ} {j ν η : ℂ → ℂ} {D : Set ℂ}
    (hj : Holomorphic (M := .plane) (N := .plane) V j) (hm : MapsTo j V D)
    (hi : RightInvOn j (fun z : ℂ => a * z^2) V)
    (he : ∀ z ∈ D, η (a * z^2) = ν z) :
    EqOn (planeBeltramiPull j ν)
      (fun w => (w / (‖w‖ : ℂ)) * (η w * (a / (‖a‖ : ℂ)))) (V \ {0}) := by
  intro w hw
  have hq : a * (j w) ^ 2 = w := hi hw.1
  have hw0 : w ≠ 0 := hw.2
  have hj0 : j w ≠ 0 := by
    intro hz
    exact hw0 (by simpa [hz] using hq.symm)
  have hident : (fun y : ℂ => a * (j y)^2) =ᶠ[𝓝 w] id :=
    (show ∀ᶠ y in 𝓝 w, y ∈ V from hj.1.mem_nhds hw.1).mono fun y hy => hi hy
  have hprod : (2 * (a * j w)) * deriv j w = 1 := by
    have h := (quadratic_deriv a (j w)).comp w (hj.2 w hw.1).hasDerivAt
    rw [← h.deriv]
    change deriv (fun y : ℂ => a * (j y)^2) w = 1
    rw [hident.deriv_eq, deriv_id]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hden : (2 * (a * j w) : ℂ) ≠ 0 := mul_ne_zero h2 (mul_ne_zero ha hj0)
  have hd : deriv j w = (2 * (a * j w))⁻¹ := by
    apply mul_left_cancel₀ hden
    rw [hprod, mul_inv_cancel₀ hden]
  have hphase : star (deriv j w) / deriv j w = (a * j w) / star (a * j w) := by
    rw [hd, star_inv₀, inv_div_inv]
    have hstar2 : star (2 : ℂ) = 2 := by simp
    rw [star_mul, hstar2, mul_comm (star (a * j w)) 2, mul_div_mul_left _ _ h2]
  have heta := he (j w) (hm hw.1)
  rw [hq] at heta
  change ν (j w) * (star (deriv j w) / deriv j w) = _
  rw [hphase, square_push_phase ha hj0, hq, ← heta]
  ring

/-- Local convergence off a null exceptional set upgrades to strong convergence
on compact sets under a uniform essential bound. -/
private theorem assemble_local_field_limit {ι : Type*} {l : Filter ι}
    {V E : Set ℂ} {v : ι → ℂ → ℂ} {ψ : ℂ → ℂ}
    (hvm : ∀ i, AEStronglyMeasurable (v i) planeArea)
    (hv : ∀ᶠ i in l, ∀ᵐ z ∂planeArea, ‖v i z‖ ≤ 1)
    (hψm : AEStronglyMeasurable ψ (planeArea.restrict V))
    (hψ : ∀ᵐ z ∂planeArea.restrict V, ‖ψ z‖ ≤ 1)
    (hE : planeArea E = 0)
    (hloc : ∀ x ∈ V \ E, ∃ δ > 0,
      CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) v (disk x δ) ψ) :
    CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) v V ψ := by
  refine ⟨fun K _ _ => Eventually.of_forall fun _ => subset_univ K, ?_⟩
  intro K hK hKV
  have hψK := ae_restrict_of_ae_restrict_of_subset hKV hψ
  have hψmK := hψm.mono_measure (Measure.restrict_mono hKV le_rfl)
  have hf : planeArea K < ∞ := hK.measure_lt_top (μ := (volume : Measure ℂ))
  have hj : IntegrableOn ψ K planeArea :=
    ⟨hψmK, .restrict_of_bounded (C := 1) hf hψK⟩
  have hi : ∀ᶠ i in l, IntegrableOn (v i) K planeArea :=
    hv.mono fun i hi => Measure.integrableOn_of_bounded hf.ne (hvm i) (ae_restrict_of_ae hi)
  refine ⟨hj, hi, ?_⟩
  let A := fun i z => ‖v i z - ψ z‖ₑ
  have hbound : ∀ᶠ i in l, ∀ᵐ z ∂planeArea.restrict K, A i z ≤ ENNReal.ofReal 2 := by
    filter_upwards [hv] with i hi'
    filter_upwards [ae_restrict_of_ae hi', hψK] with z hvz hψz
    change ‖v i z - ψ z‖ₑ ≤ _
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact (norm_sub_le _ _).trans (by linarith)
  have hgood : ∀ᵐ z ∂planeArea.restrict K, z ∉ E :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa using hE))
  have hEint := lintegral_compact_of_local (M := .plane) hK ENNReal.ofReal_ne_top hbound hgood
    (fun x hx hxe => by
      obtain ⟨δ, hδ, hh⟩ := hloc x ⟨hKV hx, hxe⟩
      let L := Metric.closedBall x (δ / 2)
      have hL : L ⊆ disk x δ := Metric.closedBall_subset_ball (by linarith)
      obtain ⟨hm, hn, ht⟩ := hh.2 L (isCompact_closedBall _ _) hL
      have hLx : x ∈ interior L :=
        interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
          (Metric.mem_ball_self (half_pos hδ))
      exact ⟨L, hLx, lintegral_norm_tendsto (hn.mono fun _ hi' => hi'.sub hm) ht⟩)
  have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hEint
  rw [ENNReal.toReal_zero] at hreal
  refine hreal.congr' ?_
  filter_upwards [hi] with i hi'
  have hm : AEStronglyMeasurable (fun z => ‖v i z - ψ z‖) (planeArea.restrict K) :=
    (hi'.sub hj).aestronglyMeasurable.norm
  change (∫⁻ z in K, A i z ∂planeArea).toReal = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _) hm]
  simp only [A, ofReal_norm]


private theorem physical_field_aestronglyMeasurable (c : SphereCoordinate) (u : UnitPhase)
    (p : S) (s : ℝ) (μ : SphereCoefficient univ) :
    AEStronglyMeasurable (planeSphereBeltramiPull (A c u p s) μ) planeArea := by
  let P := A c u p s
  have hm := coefficientPull_measurable (M := .plane) (N := .sphere)
    (physical_holomorphic c u p s)
  have hf : CoefficientSpec.planeSphereBeltramiFactor P =
      CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) P (fun _ => 1) := by
    rw [coefficientPull_coordinates.2.1]
    funext z
    exact (one_mul _).symm
  have hb : AEMeasurable (CoefficientSpec.planeSphereBeltramiFactor P) (planeArea.restrict univ) := by
    rw [hf]
    exact hm.2
  have hA : AEMeasurable P (planeArea.restrict univ) := hm.1
  have hh : AEStronglyMeasurable (fun z => μ (P z) *
      CoefficientSpec.planeSphereBeltramiFactor P z) (planeArea.restrict univ) :=
    ((μ.measurable.comp_aemeasurable hA).mul hb).aestronglyMeasurable
  have hmU : planeArea.restrict (univ : Set ℂ) = planeArea := Measure.restrict_univ
  exact hh.mono_measure hmU.ge

private theorem physical_field_norm_le (c : SphereCoordinate) (u : UnitPhase)
    (p : S) {s : ℝ} (hs : 0 < s) {μ : SphereCoefficient univ}
    (hμ : CoefficientSpec.CoefficientNormalized μ) :
    ∀ᵐ z ∂planeArea, ‖planeSphereBeltramiPull (A c u p s) μ z‖ ≤ 1 := by
  have hm : ∀ᵐ z ∂sphericalArea.restrict univ, ‖μ z‖ ≤ 1 :=
    hμ.mono fun z hz => hz.elim (fun h => h ▸ zero_le_one) (fun h => h.le)
  have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
    isOpen_univ (physical_injective c u p hs).injOn
  have h := (coefficientPull_norm (M := .plane) (N := .sphere) (μ : S → ℂ)
    (physical_holomorphic c u p s) hn isOpen_univ (mapsTo_univ _ _)).2 1 hm
  rw [coefficientPull_coordinates.2.1] at h
  change ∀ᵐ z ∂planeArea.restrict univ, ‖planeSphereBeltramiPull (A c u p s) μ z‖ ≤ 1 at h
  have hmU : planeArea.restrict (univ : Set ℂ) = planeArea := Measure.restrict_univ
  exact ae_mono hmU.ge h

open private regular_limit_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRotations
open private restrict_puncture from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport

set_option maxHeartbeats 900000 in
theorem trAngular_critical_value : trAngular_critical_value_type := by
  classical
  intro ι l d hd f μ p c k u v s t r hμ hp hs hregular hv hcomp
  obtain ⟨he, heven⟩ := criticalRegularField_degree_two_even hμ hp hs hregular
  obtain ⟨hc, hpos, hr, ω, G, hG, hG0, hG', hlim⟩ := hregular
  obtain ⟨ht, scale, hscale, hscaleLim⟩ := squareScaleRatio l hpos hcomp
  obtain ⟨W, φ, b, hW, hφ, hφ0, hφ', hb, hnormal⟩ := physical_squareForm f u v hc hv he
  let Z := disk (0 : ℂ) r
  let a : ℂ := (scale : ℂ) * b^2
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast hscale.ne') (pow_ne_zero _ hb)
  let q := fun z : ℂ => a * z^2
  let domains := fun i => (fun z : ℂ => (s i : ℂ) * z) ⁻¹' W
  let F := fun i (z : ℂ) => φ ((s i : ℂ) * z)^2 / (t i : ℂ)
  let src := fun i => planeSphereBeltramiPull (A c u p (s i)) μ
  let tgt := fun i => planeSphereBeltramiPull (A k v (f.val p) (t i)) μ
  let ν₀ := planeBeltramiPull G (fun _ => (ω : ℂ))
  have hF : HolomorphicConvergence (M := .plane) (N := .plane) (l : Filter ι)
      domains F Z q :=
    scaled_square_convergence hs hpos hscaleLim Metric.isOpen_ball hW hφ hφ0 hφ'
  have hsrcm (i : ι) : AEStronglyMeasurable (src i) (planeArea.restrict Z) :=
    (physical_field_aestronglyMeasurable c u p (s i) μ).restrict
  have hνc := regular_limit_continuous ω hr hG
  let ν : PlaneCoefficient Z := AEEqFun.mk ν₀ (hνc.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  let U (i : ι) : PlaneCoefficient Z := AEEqFun.mk (src i) (hsrcm i)
  have hν : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict Z] ν₀ := AEEqFun.coeFn_mk _ _
  have hU (i : ι) : (U i : ℂ → ℂ) =ᵐ[planeArea.restrict Z] src i := AEEqFun.coeFn_mk _ _
  have hlimU : CoefficientSpec.CoefficientTendstoLocallyL1 (l : Filter ι) (fun _ => Z)
      (fun i z => U i z) Z ν := by
    apply localL1_congr hlim (fun _ _ hK => Eventually.of_forall fun _ => hK) hν.symm
    intro K _ hK
    exact Eventually.of_forall fun i => ae_restrict_of_ae_restrict_of_subset hK (hU i).symm
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (l : Filter ι),
      ∀ᵐ z ∂planeArea.restrict Z, ‖U i z‖ ≤ C := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hpos] with i hi
    filter_upwards [hU i, ae_restrict_of_ae (s := Z) (physical_field_norm_le c u p hi hμ.2)]
      with z hz hnorm
    rwa [hz]
  have hrel : ∀ᶠ i in (l : Filter ι), ∀ E : Set ℂ, E ⊆ domains i →
      Holomorphic (M := .plane) (N := .plane) E (F i) → InjOn (F i) E →
      src i =ᵐ[planeArea.restrict E]
        CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (F i) (tgt i) := by
    filter_upwards [hpos, ht] with i hsi hti E hE hFE hFi
    have hti' : (t i : ℂ) ≠ 0 := by exact_mod_cast hti.ne'
    refine physical_field_intertwining f hsi hFE
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hFE.1 hFi) ?_ hμ.1.2.1
    intro z hz
    have h := hnormal (hE hz)
    change f.val (A c u p 1 ((s i : ℂ) * z)) =
      A k v (f.val p) 1 (φ ((s i : ℂ) * z)^2) at h
    simpa only [F, Function.comp_apply, DiskSpec.A, Complex.ofReal_one, one_mul,
      mul_div_cancel₀ _ hti'] using h
  let R := ‖a‖ * r^2
  have hR : 0 < R := mul_pos (norm_pos_iff.mpr ha) (pow_pos hr 2)
  let V := disk (0 : ℂ) R
  let V' := V \ ({0} : Set ℂ)
  have hVo : IsOpen V' := Metric.isOpen_ball.sdiff isClosed_singleton
  obtain ⟨η, hηc, hη⟩ := square_descent ha hr hνc (heven ω G hG hG0 hG' hlim)
  let τ := fun w => η w * (a / (‖a‖ : ℂ))
  let ψ := fun w : ℂ => (w / (‖w‖ : ℂ)) * τ w
  have hτc : ContinuousOn τ V := hηc.mul continuousOn_const
  have hνunit (z : ℂ) (hz : z ∈ Z) : ‖ν₀ z‖ = 1 := by
    have hnz := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      Z G ⟨⟨0, Metric.mem_ball_self hr⟩, Metric.isOpen_ball,
        (convex_ball 0 r).isPreconnected⟩ hG.1 hG.2 z hz
    change ‖(ω : ℂ) * (star (deriv G z) / deriv G z)‖ = 1
    rw [norm_mul, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hnz), mul_one]
    exact ω.property
  have himage : q '' Z = V := square_disk_image ha hr
  have hτunit : ∀ w ∈ V, ‖τ w‖ = 1 := by
    intro w hw
    rw [← himage] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    change ‖η (a * z^2) * (a / (‖a‖ : ℂ))‖ = 1
    rw [norm_mul, hη z hz, hνunit z hz, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a), div_self (norm_ne_zero_iff.mpr ha),
      one_mul]
  have hψc : ContinuousOn ψ V' := by
    refine (continuousOn_id.div ((Complex.continuous_ofReal.comp continuous_norm).continuousOn)
      (fun w hw => ?_)).mul (hτc.mono sdiff_subset)
    change (‖w‖ : ℂ) ≠ 0
    exact_mod_cast norm_ne_zero_iff.mpr (show w ≠ 0 from hw.2)
  have hψm := hψc.aestronglyMeasurable (μ := planeArea) hVo.measurableSet
  let ζ : PlaneCoefficient V' := AEEqFun.mk ψ hψm
  have hζ : (ζ : ℂ → ℂ) =ᵐ[planeArea.restrict V'] ψ := AEEqFun.coeFn_mk _ _
  have hlocal (w : ℂ) (hw : w ∈ V') : ∃ δ > 0, disk w δ ⊆ V' ∧
      ∃ j : ℂ → ℂ,
        Holomorphic (M := .plane) (N := .plane) (disk w δ) j ∧
        MapsTo j (disk w δ) Z ∧ InjOn j (disk w δ) ∧
        (ψ =ᵐ[planeArea.restrict (disk w δ)]
          CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) j ν₀) ∧
        CoefficientSpec.CoefficientTendstoLocallyL1 (l : Filter ι)
          (fun _ => univ) tgt (disk w δ) ψ := by
    have hwV : w ∈ V := hw.1
    rw [← himage] at hwV
    obtain ⟨x, hx, rfl⟩ := hwV
    have hx0 : x ≠ 0 := by
      intro h
      exact hw.2 (by simp [q, h])
    have hdeg : degree (M := .plane) (N := .plane) q x = 1 := by
      apply degree_one_of_chart_derivative (c := ()) (d := ()) (holomorphicLimit hF)
        hx (mem_univ _) (mem_univ _)
      change deriv q x ≠ 0
      rw [(quadratic_deriv a x).deriv]
      exact mul_ne_zero (by norm_num) (mul_ne_zero ha hx0)
    obtain ⟨δ₀, hδ₀, j, hj, hm, hi, hstrong⟩ :=
      inverse_branch_field_limit U ν hF hx hdeg hU hbound hlimU hrel
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hVo)
      (q x) ⟨Metric.mem_ball_self hδ₀, hw⟩
    let Q := disk (q x) δ
    have hJ := holomorphic_restrict hj Metric.isOpen_ball (hsub.trans inter_subset_left)
    have hJR := hi.mono (hsub.trans inter_subset_left)
    have hJZ := hm.mono_left (hsub.trans inter_subset_left)
    have hJnon := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane)
      Metric.isOpen_ball hJR.injOn
    have hagree : (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) j ν₀)
        =ᵐ[planeArea.restrict Q] ψ := by
      rw [coefficientPull_coordinates.1]
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      exact pull_through_quadratic_inverse ha hJ hJZ hJR hη ⟨hy, (hsub hy).2.2⟩
    refine ⟨δ, hδ, hsub.trans inter_subset_right, j, hJ, hJZ, hJR.injOn, hagree.symm, ?_⟩
    apply localL1_congr (localL1_mono hstrong (hsub.trans inter_subset_left))
      (fun K _ _ => Eventually.of_forall fun _ => subset_univ K)
      ((coefficientPull_ae (M := .plane) (N := .plane) hJ hJnon Metric.isOpen_ball
        hJZ hν).trans hagree)
    exact fun _ _ _ => Eventually.of_forall fun _ => EventuallyEq.rfl
  refine ⟨R, hR, τ, ζ, hτc, hτunit, ?_, ?_, ?_⟩
  · refine ⟨hVo, fun w hw => ?_⟩
    obtain ⟨δ, hδ, hsub, j, hj, hjmap, hjinj, hagree, _⟩ := hlocal w hw
    have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane)
      hj.1 hjinj
    refine ⟨disk w δ, G ∘ j, ω, Metric.mem_ball_self hδ, hsub,
      ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane) hj hG.1 hjmap,
        hG.2.comp hjinj hjmap⟩, ?_⟩
    have hres : (ζ : ℂ → ℂ) =ᵐ[planeArea.restrict (disk w δ)] ψ :=
      ae_restrict_of_ae_restrict_of_subset hsub hζ
    have hcc := (coefficientPull_comp (M := .plane) (N := .plane) (P := .plane)
      (fun _ => (ω : ℂ)) hj hn hG.1 hjmap).symm
    rw [coefficientPull_coordinates.1 (G ∘ j), coefficientPull_coordinates.1 G] at hcc
    exact hres.trans (hagree.trans hcc)
  · simpa only [sub_zero] using hζ
  · have hpr : planeArea.restrict V' = planeArea.restrict V := restrict_puncture V 0
    have hψmV : AEStronglyMeasurable ψ (planeArea.restrict V) := hpr ▸ hψm
    have hψbound : ∀ᵐ z ∂planeArea.restrict V, ‖ψ z‖ ≤ 1 := by
      rw [← hpr]
      filter_upwards [ae_restrict_mem hVo.measurableSet] with w hw
      change ‖(w / (‖w‖ : ℂ)) * τ w‖ ≤ 1
      rw [norm_mul, hτunit w hw.1, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hw.2), mul_one]
    refine localL1_congr (assemble_local_field_limit
      (fun i => physical_field_aestronglyMeasurable k v (f.val p) (t i) μ)
      (ht.mono fun i hi => physical_field_norm_le k v (f.val p) hi hμ.2)
      hψmV hψbound (show planeArea ({0} : Set ℂ) = 0 from measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
      (fun w hw => by
        obtain ⟨δ, hδ, _, _, _, _, _, _, h⟩ := hlocal w hw
        exact ⟨δ, hδ, h⟩))
      (fun K _ _ => Eventually.of_forall fun _ => subset_univ K) ?_ ?_
    · rw [← hpr]
      exact hζ.symm
    · exact fun _ _ _ => Eventually.of_forall fun _ => EventuallyEq.rfl

end YeChenII
