import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegerCycleTangent
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GoodBallRestrictions
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.IntegerBVLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.IntegerPush
import Mathlib.MeasureTheory.Function.JacobianOneDim
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GoodBallRestrictions
open MeasureTheory Filter TopologicalSpace Set Metric
open scoped Topology ENNReal NNReal Distributions
noncomputable section
namespace A056.IntegerCycleTangent
open GoodBallRestrictions TopDegree
variable {N m : ℕ} {k : ℤ}
set_option maxHeartbeats 800000
lemma massOn_le (T : AmbientCurrent N k) (V : Opens (E N)) :
    currentMassOn T V ≤ currentMass T :=
  iSup_le fun β => iSup_le fun _ => iSup_le fun hb =>
    le_iSup_of_le β (le_iSup_of_le (Set.subset_univ _) (le_iSup_of_le hb le_rfl))

lemma localMass {T : AmbientCurrent N k} (h : currentMass T < ∞) :
    HasLocallyFiniteMass T := fun V _ _ => (massOn_le T V).trans_lt h

lemma sign (ξ : ExteriorVector m m) (h : IsUnitSimple (m := m) ξ) :
    |ξ (dx m)| = 1 := by
  have eq : ξ = ξ (dx m) • standardOrientation m := by
    ext a
    calc
      ξ a = ξ (standardOrientation m a • dx m) := by rw [expand]
      _ = _ := by rw [map_smul, smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  have he := h.2
  rw [eq,length_smul,standardOrientation,
    (orthonormal_unit (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal).2,mul_one] at he
  exact he

def IntegerDensity (T : AmbientCurrent m m) : Prop :=
  ∃ u, L1Loc (⊤ : Opens (E m)) u ∧ Integrates T u ∧
    ∀ᵐ x ∂volume, ∃ z : ℤ, u x = (z : ℝ)


lemma integerDensity_of_rectifiable (hm : 1 ≤ m) {T : AmbientCurrent m m}
    (ht : IsIntegerRectifiable T) : IntegerDensity T := by
  rcases ht with rfl | hp | ⟨M,θ,ξ,h,rfl⟩
  · exact ⟨0,fun _ _ _ => integrableOn_zero,fun α => by simp,
      Eventually.of_forall fun _ => ⟨0,by simp⟩⟩
  · have := hp.1
    omega
  have eq := orientedCurrent_apply h
  obtain ⟨_,_,_,hs,_,hi,hξ,hθ,P,_,ho⟩ := h
  have hv : H (X := E m) (exteriorArity m m) = volume := H_eq_euclideanVolume m
  rw [hv] at hs hi hξ hθ ho
  let v := fun x => θ x * ξ x (dx m)
  have hl : LocallyIntegrableOn v (⊤ : Opens (E m)) (volume.restrict M) := by
    have ha := hi.aestronglyMeasurable
    rw [show ((⊤ : Opens (E m)) : Set (E m)) = univ from rfl, Measure.restrict_univ] at ha
    have hc : Continuous (fun a : ExteriorVector m m => a (dx m)) := by fun_prop
    refine hi.mono (g := v) (ha.mul (hc.comp_aestronglyMeasurable hξ)) ?_
    filter_upwards [ho] with x hx
    simp [v,norm_mul,Real.norm_eq_abs,sign (ξ x) hx.1]
  refine ⟨M.indicator v,?_,?_,?_⟩
  · intro K hk hK
    rw [integrableOn_indicator_iff hs,inter_comm]
    have hh := hl.integrableOn_compact_subset hK hk
    rwa [IntegrableOn, Measure.restrict_restrict hk.measurableSet] at hh
  · intro α
    rw [eq, hv,show ((⊤ : Opens (E m)) : Set (E m)) = univ from rfl,Measure.restrict_univ]
    rw [← integral_indicator₀ hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ M
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      dsimp [v]
      conv_lhs => rw [← expand (α x),map_smul,smul_eq_mul]
      ring
    · simp [hx]
  · filter_upwards [(ae_restrict_iff'₀ hs).mp ((hθ rfl).and ho)] with x hx
    by_cases hxM : x ∈ M
    · obtain ⟨⟨n,_,hn⟩,hp⟩ := hx hxM
      rw [indicator_of_mem hxM]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (sign (ξ x) hp.1) with e|e
      · exact ⟨n,by simp [v,hn,e]⟩
      · exact ⟨-(n : ℤ),by simp [v,hn,e]⟩
    · exact ⟨0,by simp [hxM]⟩

open SmoothPush

lemma smoothLimit {T : AmbientCurrent N k} {f : E N → E m} {L : ℝ≥0}
    {R : AmbientCurrent m k} {χ} (ht : CompactNormal T)
    (hf : LipschitzWith L f) (hs : IsSmoothPush T f χ R) : IsPushLimit T f R := by
  obtain ⟨F,S,a,h⟩ := NormalPush.approxNear ht isOpen_univ (subset_univ _) hf
    (f := f) (fun _ _ => rfl)
  obtain ⟨ψ,hψ⟩ := NormalPush.witness ht h
  have b : NormalPush.Approx T f (fun _ => f) (fun _ => R) L :=
    ⟨Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => Eventually.of_forall fun _ _ _ => by simpa),L.coe_nonneg,fun _ _ _ => norm_fderiv_le_of_lipschitz ℝ hf,
      fun _ => ⟨χ,hs⟩⟩
  exact NormalPush.identify ht b (fun _ => tendsto_const_nhds) ⟨F,ψ,hψ⟩
lemma densityLimit {R : ℕ → AmbientCurrent m m} {T : AmbientCurrent m m}
    (hw : currentWeaklyConverges atTop R T) (hi : ∀ j, IntegerDensity (R j))
    (ha : (⨆ j, currentMass (R j)) < ⊤)
    (hb : (⨆ j, currentMass (currentBoundary (R j))) < ⊤) : IntegerDensity T := by
  have he : volume.restrict ((⊤ : Opens (E m)) : Set (E m)) = volume :=
    Measure.restrict_univ
  obtain ⟨u,hu,ht,hz⟩ := IntegerBVLimit.limit hw
    (fun j => by rw [he]; exact hi j)
    (fun V _ _ => ⟨(iSup_mono fun j => massOn_le (R j) V).trans_lt ha,
      (iSup_mono fun j => massOn_le (currentBoundary (R j)) V).trans_lt hb⟩)
  rw [he] at hz
  exact ⟨u,hu.1,ht,hz⟩


/-- Only tests strictly inside the disk are needed to read its multiplicity. -/
lemma disk {P : ℕ → AmbientCurrent m m} {h : ℝ}
    (hi : ∀ j, IntegerDensity (P j))
    (ha : (⨆ j, currentMass (P j)) < ⊤)
    (hb : (⨆ j, currentMass (currentBoundary (P j))) < ⊤)
    (hw : ∀ α : AmbientTest m m, tsupport α ⊆ ball 0 (1/2 : ℝ) →
      Tendsto (fun j => P j α) atTop
        (𝓝 (h * ∫ y, standardOrientation m (α y)))) :
    ∃ z : ℤ, h = (z : ℝ) := by
  have b : ∀ V : Opens (E m), IsCompact (closure (V : Set (E m))) →
      closure (V : Set (E m)) ⊆ (⊤ : Opens (E m)) →
      (⨆ j, currentMassOn (P j) V) < ⊤ ∧
      (⨆ j, currentMassOn (currentBoundary (P j)) V) < ⊤ :=
    fun V _ _ => ⟨(iSup_mono fun j => massOn_le (P j) V).trans_lt ha,
      (iSup_mono fun j => massOn_le (currentBoundary (P j)) V).trans_lt hb⟩
  obtain ⟨φ,T,hφ,_,ht,_⟩ := Currents.compactness P b
  obtain ⟨u,hu,he,hz⟩ := densityLimit ht (fun j => hi (φ j))
    ((iSup_le fun j => le_iSup (fun l => currentMass (P l)) (φ j)).trans_lt ha)
    ((iSup_le fun j => le_iSup (fun l => currentMass (currentBoundary (P l))) (φ j)).trans_lt hb)
  have hl : LocallyIntegrable u volume :=
    locallyIntegrable_iff.mpr fun K hk => hu K hk (subset_univ _)
  have eq : ∀ᵐ x ∂volume, x ∈ ball (0 : E m) (1/2 : ℝ) → u x - h = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hl.sub (locallyIntegrable_const _)).locallyIntegrableOn _)
    intro g hg hs hsub
    let β : 𝓓((⊤ : Opens (E m)),ℝ) := ⟨g,hg,hs,subset_univ _⟩
    let α := test (dx m) β
    have hh : tsupport α ⊆ ball 0 (1/2 : ℝ) := by
      apply Subset.trans _ hsub
      exact closure_mono fun x hx => show g x ≠ 0 from fun heq =>
        hx (show g x • dx m = 0 by rw [heq,zero_smul])
    have ht' := tendsto_nhds_unique (ht α) ((hw α hh).comp hφ.tendsto_atTop)
    rw [he,show ((⊤ : Opens (E m)) : Set (E m)) = univ from rfl,Measure.restrict_univ] at ht'
    simp only [α,test_apply,map_smul,dx_eval,smul_eq_mul,mul_one] at ht'
    have ig := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hs
    simp only [Pi.sub_apply,smul_eq_mul,mul_sub]
    have iu : Integrable (fun z => g z * u z) volume := hl.integrable_smul_left_of_hasCompactSupport hg.continuous hs
    rw [integral_sub iu (ig.mul_const _),integral_mul_const]
    exact sub_eq_zero.mpr (ht'.trans (mul_comm _ _))
  let : NeZero (volume.restrict (ball (0 : E m) (1/2 : ℝ))) :=
    ⟨mt Measure.restrict_eq_zero.mp (measure_ball_pos _ _ (by norm_num)).ne'⟩
  obtain ⟨x,hx,heq,hn⟩ := ((ae_restrict_mem (s := ball (0 : E m) (1/2 : ℝ)) measurableSet_ball).and
    (ae_restrict_of_ae (eq.and hz))).exists
  exact hn.imp fun _ e => (sub_eq_zero.mp (heq hx)).symm.trans e
lemma projectedLimit (hm : 1 ≤ m) {R : ℕ → AmbientCurrent N m} {T : AmbientCurrent N m}
    (hw : currentWeaklyConverges atTop R T)
    (hi : ∀ j, CompactNormal (R j) ∧ IsIntegerRectifiable (R j))
    (ha : (⨆ j, currentMass (R j)) < ⊤)
    (hb : (⨆ j, currentMass (currentBoundary (R j))) < ⊤)
    {L : ℝ≥0} {f : E N → E m} (hf : LipschitzWith L f)
    {χ} (hc : ∀ j, IsPushCutoff (R j) f χ)
    {Q : AmbientCurrent m m} (hq : IsSmoothPush T f χ Q) : IntegerDensity Q := by
  choose P hp hn using fun j => SmoothPush.push (hi j).1 (hc j)
  have hl (x : E N) : ‖fderiv ℝ f x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hf
  refine densityLimit (R := P) ?_ ?_ ?_ ?_
  · intro α
    simp_rw [(fun j => (hp j).2 α), hq.2 α]
    exact hw _
  · exact fun j => integerDensity_of_rectifiable hm
      (IntegerPush.push (hi j).1 (hi j).2 hf (smoothLimit (hi j).1 hf (hp j)))
  · refine lt_of_le_of_lt (iSup_le fun j =>
      (SmoothPush.mass (hi j).1 (hp j) L.coe_nonneg (fun x _ => hl x)).trans
        (mul_le_mul_right (le_iSup (fun i => currentMass (R i)) j) _)) ?_
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ha
  · refine lt_of_le_of_lt (iSup_le fun j =>
      (SmoothPush.mass (bdNormal (hi j).1) (SmoothPush.boundary (hi j).1 (hp j))
        L.coe_nonneg (fun x _ => hl x)).trans
        (mul_le_mul_right (le_iSup (fun i => currentMass (currentBoundary (R i))) j) _)) ?_
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hb


def GoodProjection (T : AmbientCurrent N m) (ht : HasLocallyFiniteMass T)
    (x : E N) (r : ℝ) : Prop :=
  ∀ {L : ℝ≥0} {f : E N → E m}, LipschitzWith L f →
    ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ {χ : E N → ℝ},
    (∀ y ∈ closedBall x r, χ =ᶠ[𝓝 y] fun _ => 1) →
    ∀ {Q}, IsSmoothPush (cut T ht x r) f χ Q → IntegerDensity Q

lemma goodProjection (ex : extractionSpec) (integ : integralSpec)
    {S : ℕ → AmbientCurrent N m} {T : AmbientCurrent N m}
    (hd : CycleLimitData S T) (hm : 1 ≤ m) (ht : HasLocallyFiniteMass T)
    (x : E N) : ∀ᵐ r ∂volume, 0 < r → GoodProjection T ht x r := by
  obtain ⟨⟨hi,_,⟨C,hC,hb⟩,hw,_⟩,_⟩ := hd
  have b (φ : ℕ → ℕ) : bounded (S ∘ φ) :=
    fun V _ _ => (iSup_le fun j => (massOn_le _ V).trans (hb (φ j)).1).trans_lt hC
  have d (φ : ℕ → ℕ) : bounded (fun j => currentBoundary (S (φ j))) :=
    fun V _ _ => (iSup_le fun j => (massOn_le _ V).trans (hb (φ j)).2).trans_lt hC
  obtain ⟨φ,ν,_,_,_,_,h⟩ := ex S T (fun j => (hi j).1.1.1) ht (b id) hw
  filter_upwards [h x,integ (S ∘ φ) (fun j => (hi (φ j)).1) (b φ) (d φ) x]
    with r hw' hi' hr
  obtain ⟨a,b',ψ,hψ,d'⟩ := hi' hr (subset_univ _)
  have w := (hw' hr (subset_univ _)).2
  intro L f hf hs χ hχ Q hq
  let R := fun j => cut (S (φ j)) (hi (φ j)).1.1.1 x r
  refine projectedLimit (R := R ∘ ψ) hm (fun α => (w α).comp hψ.tendsto_atTop)
    ?_ ?_ d' hf ?_ hq
  · intro j
    obtain ⟨hR,hsub⟩ := a (ψ j)
    exact ⟨⟨(isCompact_closedBall x r).of_isClosed_subset (closedSupport _) hsub,hR.2⟩,hR.1.2.1⟩
  · exact (iSup_le fun j => le_iSup (fun l => currentMass (R l)) (ψ j)).trans_lt b'
  · exact fun j => ⟨hq.1.1,hq.1.2.1,fun y hy => hχ y ((a (ψ j)).2 hy),
      fun _ _ => hs.contDiffAt⟩
lemma goodRadii {f : ℝ → ℝ} (hf : Monotone f) (hpos : ∀ t, 0 ≤ f t)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≤ C * r^m)
    {P : ℝ → Prop} (hp : ∀ᵐ r ∂volume, 0 < r → DifferentiableAt ℝ f r ∧ P r) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧
      ∀ j, 0 < r j ∧ P (r j) ∧ f (r j) ≤ C * r j ^ m ∧
        deriv f (r j) ≤ (C*2^m+1) * r j ^ (m-1) := by
  let D := C*2^m+1
  have hd : 0 < D := by unfold D; positivity
  have ha : ∃ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ P r ∧ f r ≤ C*r^m ∧
      deriv f r ≤ D*r^(m-1) := by
    intro bad
    obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (bad.and hg)
    change 0 < δ at hδ
    let s := δ/3
    have hs : 0 < s := by unfold s; positivity
    have he : 2*s < δ := by unfold s; linarith
    let A := Ioo s (2*s) ∩ {r | DifferentiableAt ℝ f r}
    have hA : MeasurableSet A := measurableSet_Ioo.inter (measurableSet_of_differentiableAt ℝ f)
    have hv : volume A = ENNReal.ofReal s := by
      have eq : A =ᵐ[volume] Ioo s (2*s) := by
        filter_upwards [hp] with r hr
        exact propext ⟨fun h => h.1, fun h => ⟨h,(hr (hs.trans h.1)).1⟩⟩
      rw [measure_congr eq, Real.volume_Ioo,show 2*s-s=s by ring]
    have hu : f '' A ⊆ Icc 0 (f (2*s)) := by
      rintro _ ⟨r,hr,rfl⟩
      exact ⟨hpos _, hf hr.1.2.le⟩
    have hle : (∫⁻ _ in A, ENNReal.ofReal (D*s^(m-1))) ≤
        ∫⁻ r in A, ENNReal.ofReal (deriv f r) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hp] with r hr hr'
      have h := hb (show r ∈ Ioo 0 δ from ⟨hs.trans hr.1.1,hr.1.2.trans he⟩)
      apply ENNReal.ofReal_le_ofReal
      by_contra! hlt
      have h0 := hs.trans hr.1.1
      exact h.1 ⟨h0,(hr' h0).2,h.2,hlt.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs.le hr.1.1.le _) hd.le)⟩
    rw [setLIntegral_const,hv,← ENNReal.ofReal_mul (by positivity),
      lintegral_deriv_eq_volume_image_of_monotoneOn hA
        (fun x hx => hx.2.hasDerivAt.hasDerivWithinAt) (hf.monotoneOn A)] at hle
    have hlt := hle.trans (measure_mono hu)
    rw [Real.volume_Icc,sub_zero] at hlt
    have bound := (ENNReal.ofReal_le_ofReal_iff (hpos _)).mp hlt
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hm] at bound
    have h := (hb (show 2*s ∈ Ioo 0 δ from ⟨by positivity,he⟩)).2
    rw [mul_pow] at h
    unfold D at bound
    nlinarith [show 0 < s^m by positivity]
  exact exists_seq_forall_of_frequently ha
lemma growth {μ : Measure (E N)} [IsFiniteMeasure μ] {x : E N} {ρ : Measure (E N)}
    (hm : tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0) ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), (μ (ball x r)).toReal ≤ C*r^m := by
  obtain ⟨g,h1,_,hs,hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : E N) 1) isClosed_empty
    (by simp : Disjoint (closedBall (0 : E N) 1) (∅ : Set (E N)))
  let C := |∫ z, g z ∂ρ| + 1
  have hc : (∫ z, g z ∂ρ) < C := (le_abs_self _).trans_lt (by unfold C; linarith)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(hm g g.continuous hs).eventually
    (gt_mem_nhds hc)] with r (hr : 0 < r) hbnd
  have hη : Continuous (η x r) := by unfold η; fun_prop
  change (∫ z, g z ∂blowUp m μ x r) < C at hbnd
  rw [blowUp,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le, integral_map hη.measurable.aemeasurable
      g.continuous.aestronglyMeasurable,inv_mul_lt_iff₀ (by positivity),mul_comm] at hbnd
  refine le_trans ?_ hbnd.le
  rw [← Measure.real,← setIntegral_one_eq_measureReal, ← integral_indicator measurableSet_ball]
  have hi := (g.continuous.integrable_of_hasCompactSupport (μ := μ.map (η x r)) hs).comp_measurable
    hη.measurable
  apply integral_mono ((integrable_const _).indicator measurableSet_ball) hi
  intro y
  by_cases hy : y ∈ ball x r
  · rw [indicator_of_mem hy]
    exact (show g (η x r y) = 1 from h1 (ball_subset_closedBall (by
      simpa [η,mem_ball,dist_eq_norm,norm_smul,abs_of_pos hr,inv_mul_lt_iff₀ hr] using
        (show ‖y-x‖ < r by simpa [mem_ball,dist_eq_norm] using hy)))).ge
  · rw [indicator_of_notMem hy]
    exact (hb _).1
lemma cutMass {T : AmbientCurrent N k} (ht : HasLocallyFiniteMass T)
    (x : E N) (r : ℝ) :
    currentMass (cut T ht x r) = currentMeasure T ht (Subtype.val ⁻¹' ball x r) ∧
    currentSupport (cut T ht x r) ⊆ closedBall x r := by
  obtain ⟨hs,he⟩ := (CurrentMeasure.restriction T ht (ball x r) measurableSet_ball).2
  unfold cut
  constructor
  · rw [currentMass,(CurrentMeasure.representation _ hs).2.2,he]
    exact Measure.restrict_apply_univ _
  · rw [CurrentMeasure.support _ hs,he]
    rintro _ ⟨y,hy,rfl⟩
    exact closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage continuous_subtype_val)
      (Measure.support_restrict_subset hy).1

lemma cutError {T : AmbientCurrent N m} (ht : HasLocallyFiniteMass T)
    (htf : currentMass T < ⊤) (x : E N) {r : ℝ} (hr : 0 < r)
    (α : AmbientTest N m) {g : E N → ℝ}
    (hc : Continuous g) (hs : HasCompactSupport g) (hg : ∀ y, 0 ≤ g y)
    (hb : ∀ y ∈ ball x r, ‖α y‖ ≤ r⁻¹ ^ m * g (η x r y)) :
    ‖cut T ht x r α‖ ≤ ∫ z, g z ∂blowUp m ((currentMeasure T ht).map Subtype.val) x r := by
  obtain ⟨⟨ν,hν,_⟩,he,hm⟩ := CurrentMeasure.representation T ht
  obtain ⟨_,τ,hmτ,hτ,hp,_⟩ := id hν
  have hu : currentMass T = ν.variation univ := by
    rw [currentMass,hm,he ν hν]
    rfl
  let : IsFiniteMeasure ν.variation := ⟨hu ▸ htf⟩
  have hη : Continuous (η x r) := by unfold η; fun_prop
  rw [cut,CurrentMeasure.restriction_apply ht hν hmτ hτ hp measurableSet_ball,
    he ν hν,blowUp,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,← inv_pow,
    integral_map hη.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_map (f := fun z => g (η x r z)) measurable_subtype_coe.aemeasurable (hc.comp hη).aestronglyMeasurable,
    ← integral_const_mul]
  have hi : Integrable (fun z => r⁻¹ ^ m * g (η x r z.val)) ν.variation := by
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
    exact (integrable_const C).mono' (hc.comp (hη.comp continuous_subtype_val)).aestronglyMeasurable
      (Eventually.of_forall fun z => hC _) |>.const_mul _
  refine le_trans (norm_integral_le_of_norm_le hi.integrableOn ?_)
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun z => mul_nonneg (by positivity) (hg _)) hi)
  filter_upwards [ae_restrict_of_ae hτ,
    ae_restrict_mem (measurableSet_ball.preimage measurable_subtype_coe)] with z hz hz'
  rw [massNorm_eq_norm] at hz
  exact ((τ z).le_opNorm _).trans (by rw [hz,one_mul]; exact hb _ hz')
def proj (i : E m →ₗᵢ[ℝ] E N) := ContinuousLinearMap.adjoint i.toContinuousLinearMap

lemma proj_left (i : E m →ₗᵢ[ℝ] E N) (y : E m) : proj i (i y) = y :=
  DFunLike.congr_fun i.adjoint_comp_self y

lemma projLip (i : E m →ₗᵢ[ℝ] E N) : LipschitzWith 1 (proj i) := by
  refine (proj i).lipschitzWith.weaken ?_
  rw [← NNReal.coe_le_coe,coe_nnnorm,NNReal.coe_one,proj,
    ContinuousLinearMap.adjoint.norm_map]
  exact i.norm_toContinuousLinearMap_le

lemma etaLip (x : E N) {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨r⁻¹,by positivity⟩ (η x r) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simp [η,dist_eq_norm,← smul_sub,norm_smul,abs_of_pos hr]; exact le_rfl

lemma etaSmooth (x : E N) (r : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (η x r) := by
  unfold η; fun_prop

lemma diskTest (i : E m →ₗᵢ[ℝ] E N) (α : AmbientTest m m)
    (ha : tsupport α ⊆ ball 0 (1/2 : ℝ)) :
    ∃ (β : AmbientTest N m) (g : E N → ℝ),
      tsupport β ⊆ ball 0 1 ∧ Continuous g ∧ HasCompactSupport g ∧
      (∀ y, 0 ≤ g y) ∧ (∀ y, g (i y) = 0) ∧
      (∀ y ∈ ball 0 1, ‖formPullback m (proj i) α y - β y‖ ≤ g y) ∧
      ∀ y, exteriorPullback i.toContinuousLinearMap m (β (i y)) = α y := by
  let p := proj i
  let U : Opens (E N) := ⟨ball 0 1,isOpen_ball⟩
  obtain ⟨χ,_,_,_,h1,b,hb⟩ := pullback_cutoff (U := U) m (α := α)
    (isCompact_closedBall (0 : E N) (1/2 : ℝ))
    (closedBall_subset_ball (by norm_num)) p.contDiff.contDiffOn
    (fun _ _ => α.contDiff.contDiffAt)
  let β : AmbientTest N m := ⟨b,b.contDiff,b.hasCompactSupport,subset_univ _⟩
  have eq (y : E m) : β (i y) = formPullback m p α (i y) := by
    change b (i y) = _
    rw [hb]
    by_cases hy : y ∈ ball 0 (1/2 : ℝ)
    · have hiy : i y ∈ closedBall 0 (1/2 : ℝ) := ball_subset_closedBall
        (by simpa [mem_ball] using hy)
      rw [(h1 _ hiy).eq_of_nhds,one_smul]
    · have hy' : α y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (ha h))
      simp [formPullback,p,proj_left,hy']
  obtain ⟨ψ,hψ,_,hs,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : E N) 1) isClosed_empty (by simp)
  let g := fun y => |ψ y| * ‖formPullback m p α y - β y‖
  refine ⟨β,g,b.tsupport_subset,?_,?_,fun y => by unfold g; positivity,
    fun y => by unfold g; rw [eq,sub_self,norm_zero,mul_zero],?_,?_⟩
  · have ec : Continuous (formPullback m p α) := by
      unfold formPullback; simp only [ContinuousLinearMap.fderiv]
      exact (exteriorPullback p m).continuous.comp (α.continuous.comp p.continuous)
    exact ψ.continuous.abs.mul (ec.sub β.continuous).norm
  · exact hs.abs.mul_right
  · intro y hy
    simp [g,p,show ψ y = 1 from hψ (ball_subset_closedBall hy)]
  · intro y
    rw [eq,formPullback,ContinuousLinearMap.fderiv,show p (i y) = y from proj_left i y]
    ext v
    change α y (fun j => p (i (v j))) = α y v
    simp only [p,proj_left]
open SmoothPush

lemma compareTests {T : AmbientCurrent N m} (ht : HasLocallyFiniteMass T)
    (htf : currentMass T < ⊤) (x : E N) {r : ℝ} (hr : 0 < r)
    (p : E N →L[ℝ] E m) (α : AmbientTest m m) (β : AmbientTest N m)
    (hs : tsupport β ⊆ ball 0 1) {g : E N → ℝ}
    (hc : Continuous g) (hk : HasCompactSupport g) (hg : ∀ y, 0 ≤ g y)
    (hb : ∀ y ∈ ball 0 1, ‖formPullback m p α y - β y‖ ≤ g y)
    {χ ψ : E N → ℝ} (hχ : IsPushCutoff T (η x 1) χ)
    (h1 : ∀ y ∈ ball x r, χ y = 1)
    (hψ : IsPushCutoff (cut T ht x r) (p ∘ η x r) ψ)
    (h2 : ∀ y ∈ ball x r, ψ y = 1) :
    ‖smoothPushPairing (cut T ht x r) (p ∘ η x r) ψ α -
      smoothPushPairing T (η x r) χ β‖ ≤
      ∫ z, g z ∂blowUp m ((currentMeasure T ht).map Subtype.val) x r := by
  have hχ' : IsPushCutoff T (η x r) χ :=
    ⟨hχ.1,hχ.2.1,hχ.2.2.1,fun _ _ => (etaSmooth x r).contDiffAt⟩
  have he : η x r ⁻¹' ball 0 1 = ball x r := by
    ext y
    simp [η,mem_ball,dist_eq_norm,norm_smul,abs_of_pos hr,inv_mul_lt_iff₀ hr]
  have sub : tsupport (cutoffPullback (η x r) χ β) ⊆ ball x r := by
    rw [← he]
    refine Subset.trans (b := η x r ⁻¹' tsupport β) ?_ (preimage_mono hs)
    apply closure_minimal _ ((isClosed_tsupport _).preimage (etaSmooth x r).continuous)
    intro y hy
    by_contra hn
    have hy' : β (η x r y) = 0 := image_eq_zero_of_notMem_tsupport hn
    apply hy
    rw [cutoffPullback_apply hχ',formPullback,hy',map_zero,smul_zero]
  unfold smoothPushPairing
  rw [← CurrentMeasure.restriction_of_support_subset ht measurableSet_ball sub]
  change ‖cut T ht x r _ - cut T ht x r _‖ ≤ _
  rw [← map_sub]
  apply cutError ht htf x hr _ hc hk hg
  intro y hy
  change ‖cutoffPullback (p ∘ η x r) ψ α y - cutoffPullback (η x r) χ β y‖ ≤ _
  rw [cutoffPullback_apply hψ,cutoffPullback_apply hχ',
    h1 y hy,h2 y hy,one_smul,one_smul,pullback_comp m α
      ((etaSmooth x r).differentiable (by simp) y) p.differentiableAt]
  unfold formPullback
  rw [← map_sub,← comass_eq_norm]
  refine (pullback_bound _ _).trans ?_
  rw [comass_eq_norm,Int.toNat_natCast]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
    (norm_fderiv_le_of_lipschitz ℝ (etaLip x hr)) _)
    (hb _ (show y ∈ η x r ⁻¹' ball 0 1 by rwa [he])) (norm_nonneg _) (by positivity)

lemma scaledBound {r : ℝ} (hr : 0 < r) {n : ℕ} {a : ℝ≥0∞} {C : ℝ}
    (ha : a ≤ ENNReal.ofReal (C*r^n)) :
    ENNReal.ofReal r⁻¹ ^ n * a ≤ ENNReal.ofReal C := by
  refine (mul_le_mul_right ha _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    inv_pow,mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),mul_one]

lemma scaledProjection {T : AmbientCurrent N m} (ht : HasLocallyFiniteMass T)
    (x : E N) (i : E m →ₗᵢ[ℝ] E N) {r C D : ℝ} (hr : 0 < r)
    (hg : GoodProjection T ht x r)
    (ha : currentMass (cut T ht x r) ≤ ENNReal.ofReal (C*r^m))
    (hb : currentMass (currentBoundary (cut T ht x r)) ≤ ENNReal.ofReal (D*r^(m-1))) :
    ∃ (Q : AmbientCurrent m m) (ψ : E N → ℝ),
      IsSmoothPush (cut T ht x r) (proj i ∘ η x r) ψ Q ∧
      (∀ y ∈ ball x r, ψ y = 1) ∧ IntegerDensity Q ∧
      currentMass Q ≤ ENNReal.ofReal C ∧
      currentMass (currentBoundary Q) ≤ ENNReal.ofReal D := by
  let R := cut T ht x r
  have hsub := (cutMass ht x r).2
  have hn : CompactNormal R :=
    ⟨(isCompact_closedBall x r).of_isClosed_subset (closedSupport _) hsub,
      ha.trans_lt ENNReal.ofReal_lt_top,hb.trans_lt ENNReal.ofReal_lt_top⟩
  let f := proj i ∘ η x r
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f := (proj i).contDiff.comp (etaSmooth x r)
  have hl : LipschitzWith ⟨r⁻¹,by positivity⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hy := (projLip i).dist_le_mul (η x r y) (η x r z)
    rw [NNReal.coe_one,one_mul] at hy
    exact hy.trans ((etaLip x hr).dist_le_mul y z)
  obtain ⟨ψ,hsψ,hk,_,h1,_⟩ := pullback_cutoff (U := ⊤) m (α := fun _ => 0)
    (isCompact_closedBall x r) (subset_univ _) hs.contDiffOn (fun _ _ => contDiffAt_const)
  have hψ : IsPushCutoff R f ψ :=
    ⟨hsψ,hk,fun y hy => h1 y (hsub hy),fun _ _ => hs.contDiffAt⟩
  obtain ⟨Q,hQ,_⟩ := SmoothPush.push hn hψ
  have hdv (y : E N) : ‖fderiv ℝ f y‖ ≤ r⁻¹ := norm_fderiv_le_of_lipschitz ℝ hl
  refine ⟨Q,ψ,hQ,fun y hy => (h1 y (ball_subset_closedBall hy)).eq_of_nhds,
    hg hl hs h1 hQ,?_,?_⟩
  · exact (SmoothPush.mass hn hQ (inv_nonneg.mpr hr.le)
      (fun y _ => hdv y)).trans (scaledBound hr ha)
  · refine (SmoothPush.mass (bdNormal hn) (SmoothPush.boundary hn hQ)
      (inv_nonneg.mpr hr.le) (fun y _ => hdv y)).trans ?_
    rw [show ((m : ℤ)-1).toNat = m-1 by omega]
    exact scaledBound hr hb

lemma chooseProjections (cy : cycleSpec) (ex : extractionSpec) (integ : integralSpec)
    {S : ℕ → AmbientCurrent N m} {T : AmbientCurrent N m}
    (hd : CycleLimitData S T) (hm : 1 ≤ m) (ht : HasLocallyFiniteMass T)
    (x : E N) (i : E m →ₗᵢ[ℝ] E N) {h : ℝ}
    (hμ : tendstoOnCompactTests
      (blowUp m ((currentMeasure T ht).map Subtype.val) x) (𝓝[>] 0)
      (ENNReal.ofReal h • volume.map i)) :
    ∃ (r : ℕ → ℝ) (P : ℕ → AmbientCurrent m m) (ψ : ℕ → E N → ℝ),
      Tendsto r atTop (𝓝[>] 0) ∧ (∀ j, 0 < r j) ∧
      (∀ j, IsSmoothPush (cut T ht x (r j)) (proj i ∘ η x (r j)) (ψ j) (P j)) ∧
      (∀ j y, y ∈ ball x (r j) → ψ j y = 1) ∧
      (∀ j, IntegerDensity (P j)) ∧ (⨆ j, currentMass (P j)) < ⊤ ∧
      (⨆ j, currentMass (currentBoundary (P j))) < ⊤ := by
  have hn := hd.1.2.2.2.2.1
  have hloc : IsLocallyNormal T := ⟨ht,localMass hn.2⟩
  let μ := currentMeasure T ht
  let : IsFiniteMeasure μ := by
    constructor
    have e := hn.1
    rw [currentMass,(CurrentMeasure.representation T ht).2.2] at e
    exact e
  let f := fun r => (μ (Subtype.val ⁻¹' ball x r)).toReal
  have mono : Monotone f := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
      (preimage_mono (ball_subset_ball hab)))
  obtain ⟨C,hC,hg⟩ := growth hμ
  have hg' : ∀ᶠ r in 𝓝[>] (0:ℝ), f r ≤ C*r^m := by
    simpa only [Measure.map_apply measurable_subtype_coe measurableSet_ball] using hg
  let A := fun r => GoodProjection T ht x r ∧
    currentMass (currentBoundary (cut T ht x r)) ≤ ENNReal.ofReal (deriv f r)
  have ha : ∀ᵐ r ∂volume, 0 < r → DifferentiableAt ℝ f r ∧ A r := by
    filter_upwards [cy T hloc hd.2.2 x, goodProjection ex integ hd hm ht x]
      with r hcy hp hr
    obtain ⟨d,hd',hb⟩ := hcy hr (subset_univ _)
    change HasDerivAt f d r at hd'
    exact ⟨hd'.differentiableAt,hp hr,by rwa [hd'.deriv]⟩
  obtain ⟨r,hr,ha'⟩ := goodRadii mono (fun _ => ENNReal.toReal_nonneg) hm hC hg' ha
  have b (j : ℕ) := by
    obtain ⟨hj,⟨hp,hb⟩,hf,hdv⟩ := ha' j
    have hmass : currentMass (cut T ht x (r j)) ≤ ENNReal.ofReal (C*r j^m) := by
      rw [(cutMass ht x _).1]
      exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hf)
    exact scaledProjection ht x i hj hp hmass
      (hb.trans (ENNReal.ofReal_le_ofReal hdv))
  choose P ψ hs h1 hi hm' hb using b
  exact ⟨r,P,ψ,hr,fun j => (ha' j).1,hs,h1,hi,
    (iSup_le hm').trans_lt ENNReal.ofReal_lt_top,
    (iSup_le hb).trans_lt ENNReal.ofReal_lt_top⟩

/-- Smooth tests on a smaller disk suffice. Their projected pullbacks can
be cut off inside the unit ball with an error vanishing on the plane. -/
theorem integer_conditional (cy : cycleSpec) (ex : extractionSpec)
    (integ : integralSpec) : IntegerCycleTangentSpec.integer := by
  intro N m S T hd hm ht x i h _hh hμ hw
  obtain ⟨r,P,ψ,hr,hpos,hp,hψ,hi,ha,hb⟩ :=
    chooseProjections cy ex integ hd hm ht x i hμ
  apply disk hi ha hb
  intro α hα
  obtain ⟨β,g,hs,hc,hk,hg,h0,hb',he⟩ := diskTest i α hα
  have hz := (hμ g hc hk).comp hr
  rw [integral_smul_measure,integral_map i.continuous.measurable.aemeasurable
    hc.aestronglyMeasurable] at hz
  simp only [h0,integral_zero,smul_zero] at hz
  obtain ⟨χ,hsχ,hkχ,_,h1,_⟩ := pullback_cutoff (U := ⊤) m (α := fun _ => 0)
    (hd.1.2.2.2.2.2.union (isCompact_closedBall x 1)) (subset_univ _)
    (etaSmooth x 1).contDiffOn (fun _ _ => contDiffAt_const)
  have hχ : IsPushCutoff T (η x 1) χ :=
    ⟨hsχ,hkχ,fun y hy => h1 y (Or.inl hy),fun _ _ => (etaSmooth x 1).contDiffAt⟩
  let a := fun j => smoothPushPairing T (η x (r j)) χ β
  have hw' : Tendsto a atTop (𝓝 (h * ∫ y, standardOrientation m (α y))) := by
    have hv := (hw χ hχ β).comp hr
    simp only [he] at hv
    exact hv
  have ht' : Tendsto (fun j => P j α - a j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [(tendsto_nhds_of_tendsto_nhdsWithin hr).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with j hj
    rw [(hp j).2 α]
    exact compareTests ht hd.1.2.2.2.2.1.1 x (hpos j) (proj i) α β hs hc hk hg hb'
      hχ (fun y hy => (h1 y (Or.inr (closedBall_subset_closedBall hj.le
        (ball_subset_closedBall hy)))).eq_of_nhds) (hp j).1 (hψ j)
  simpa only [sub_add_cancel,zero_add] using ht'.add hw'

end A056.IntegerCycleTangent

theorem _root_.«A056».«IntegerCycleTangent».«integer» : _root_.«A056».«IntegerCycleTangentSpec».«integer» :=
  @_root_.«A056».«IntegerCycleTangent».«integer_conditional» (@_root_.«A056».«GoodBallRestrictions».«cycle») (@_root_.«A056».«GoodBallRestrictions».«extraction») (@_root_.«A056».«GoodBallRestrictions».«integral»)
