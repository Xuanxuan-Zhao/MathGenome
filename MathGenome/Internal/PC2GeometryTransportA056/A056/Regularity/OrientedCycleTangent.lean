import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.OrientedCycleTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_FLAT_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CURRENTS

noncomputable section
open MeasureTheory Filter TopologicalSpace Set Metric
open scoped ENNReal Topology MeasureTheory
namespace A056.OrientedCycleTangent
variable {n m : ℕ}

/-- Replace the mass on one finite piece by unweighted area. -/
lemma replacePiece {ρ μ : Measure (E n)} [IsFiniteMeasure μ] {h : E n → ℝ}
    (hm : AEMeasurable h ρ) (hp : ∀ᵐ x ∂ρ, 0 < h x)
    (he : μ = ρ.withDensity (fun y => ENNReal.ofReal (h y)))
    {s : Set (E n)} (hs : MeasurableSet s) (hfin : ρ s < ∞) :
    ∃ (ν : Measure (E n)) (w : E n → ℝ), IsFiniteMeasure ν ∧
      ν.restrict s = ρ.restrict s ∧ EqOn w h s ∧
      (∀ᵐ x ∂ν, 0 < w x) ∧ Integrable w ν ∧
      μ = ν.withDensity (fun y => ENNReal.ofReal (w y)) := by
  classical
  let ν := ρ.restrict s + μ.restrict sᶜ
  let w := s.piecewise h (fun _ => 1)
  have : IsFiniteMeasure (ρ.restrict s) := ⟨by simpa using hfin⟩
  have hws : EqOn w h s := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hwc : EqOn w (fun _ => 1) sᶜ := fun _ hx => piecewise_eq_of_notMem _ _ _ hx
  have hw : w =ᵐ[ρ.restrict s] h := (ae_restrict_mem hs).mono fun _ hx => hws hx
  have hw' : w =ᵐ[μ.restrict sᶜ] (fun _ => 1) :=
    (ae_restrict_mem hs.compl).mono fun _ hx => hwc hx
  have hi : Integrable h ρ := by
    have hi : Integrable (fun _ => (1 : ℝ)) μ := integrable_const _
    rw [he, integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    apply hi.congr
    filter_upwards [hp] with x hx
    simp [ENNReal.toReal_ofReal hx.le]
  refine ⟨ν,w,inferInstance,?_,hws,?_,?_,?_⟩
  · simp [ν, Measure.restrict_add, Measure.restrict_restrict hs]
  · unfold ν; rw [ae_add_measure_iff]
    constructor
    · filter_upwards [hw, ae_restrict_of_ae hp] with x hx hx' using hx.symm ▸ hx'
    · filter_upwards [hw'] with x hx using hx.symm ▸ one_pos
  · exact (hi.restrict.congr hw.symm).add_measure ((integrable_const _).congr hw'.symm)
  · unfold ν
    rw [withDensity_add_measure, withDensity_congr_ae
      (show (fun y => ENNReal.ofReal (w y)) =ᵐ[ρ.restrict s] (fun y => ENNReal.ofReal (h y))
        from hw.mono fun _ hx => congrArg _ hx), ← restrict_withDensity hs, ← he,
      withDensity_congr_ae (show (fun y => ENNReal.ofReal (w y)) =ᵐ[μ.restrict sᶜ] 1
        from hw'.mono fun _ hx => by simp [hx]), withDensity_one, Measure.restrict_add_restrict_compl hs]

open FlatProof

abbrev area (P : G n m) := (H m).restrict (planeSubspace P : Set (E n))

lemma areaFinite (P : G n m) : IsFiniteMeasureOnCompacts (area P) := by
  obtain ⟨f,_,e⟩ := Flat.coordinates P
  unfold area
  rw [e]
  constructor
  intro K hK
  rw [Measure.map_apply f.continuous.measurable hK.measurableSet]
  exact (f.isometry.isClosedEmbedding.isCompact_preimage hK).measure_lt_top

/-- Scalar weights may change sign in the coordinates of a polar. -/
lemma scalarLimit {ν : Measure (E n)} [IsFiniteMeasure ν] {g : E n → ℝ}
    (hi : Integrable g ν) :
    ∀ᵐ x ∂ν, ∀ P : G n m, Good ν x P → Mass m ν x →
      ∀ φ : E n → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun r : ℝ => (r ^ m)⁻¹ * ∫ y, φ (η x r y) * g y ∂ν)
        (𝓝[>] 0) (𝓝 ((∫ y, φ y ∂area P) * g x)) := by
  filter_upwards [ae_tendsto_ball_average_norm_sub hi.locallyIntegrable] with x hx
  intro P hg hd φ hp hc
  simpa only [sub_add_cancel, zero_add] using
    (freeze hd hi.locallyIntegrable hx hp hc).add ((hg φ hp hc).mul_const (g x))

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {N : ℕ} {k : ℤ} : ContinuousENorm (ExteriorVector N k) :=
  normInst (ExteriorVector N k)

def Limit (μ : Measure (E n)) (ξ : E n → ExteriorVector n m)
    (x : E n) (P : G n m) (a : ℝ) : Prop :=
  let σ := ENNReal.ofReal a • area P
  tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0) σ ∧
  ∀ α : TestForm (⊤ : Opens (E n)) m,
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ * ∫ y, ξ y (α (η x r y)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, ξ x (α z) ∂σ))

lemma weightIntegral {ν : Measure (E n)} {w : E n → ℝ} (hi : Integrable w ν)
    (hp : ∀ᵐ x ∂ν, 0 < w x) (g : E n → ℝ) :
    (∫ y, g y ∂ν.withDensity (fun y => ENNReal.ofReal (w y))) = ∫ y, w y * g y ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with y hy
  rw [ENNReal.toReal_ofReal hy.le, smul_eq_mul]

set_option maxHeartbeats 1500000 in
lemma vectorLimit {ν : Measure (E n)} [IsFiniteMeasure ν] {w : E n → ℝ}
    (hi : Integrable w ν) (hp : ∀ᵐ x ∂ν, 0 < w x)
    {ξ : E n → ExteriorVector n m} (hiξ : ∀ a : Covector n m, Integrable (fun y => w y * ξ y a) ν) :
    ∀ᵐ x ∂ν, ∀ P : G n m, Good ν x P → Mass m ν x →
      Limit (m := m) (ν.withDensity fun y => ENNReal.ofReal (w y)) ξ x P (w x) := by
  let b := Module.finBasis ℝ (Covector n m)
  let g := fun i y => (w y • ξ y) (b i)
  have ig (i) : Integrable (g i) ν :=
    hiξ (b i)
  filter_upwards [hp, scalarLimit (m := m) hi,
    ae_all_iff.mpr (fun i => scalarLimit (m := m) (ig i))] with x hx hw hg
  intro P hP hd
  constructor
  · intro φ hc hs
    rw [integral_smul_measure, ENNReal.toReal_ofReal hx.le, smul_eq_mul, mul_comm]
    apply (hw P hP hd φ hc hs).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [test_eq _ x m hc hr, weightIntegral hi hp]
    simp only [mul_comm]
  intro α
  have := areaFinite P
  let φ := fun i => (b.coord i).toContinuousLinearMap ∘ ⇑α
  have hc (i) : Continuous (φ i) :=
    (b.coord i).toContinuousLinearMap.continuous.comp α.continuous
  have hs (i) : HasCompactSupport (φ i) :=
    α.hasCompactSupport.comp_left (map_zero (b.coord i).toContinuousLinearMap)
  have eq (y z : E n) : ∑ i, φ i z * g i y = w y * ξ y (α z) := by
    have e := congrArg (fun a => (w y • ξ y) a) (b.sum_repr (α z))
    simp only [map_sum, map_smul, smul_eq_mul] at e
    exact e
  have ht := tendsto_finsetSum Finset.univ fun i _ => hg i P hP hd (φ i) (hc i) (hs i)
  have et : ∑ i, (∫ y, φ i y ∂area P) * g i x = ∫ z, ξ x (α z) ∂(ENNReal.ofReal (w x) • area P) := by
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun i _ =>
      ((hc i).integrable_of_hasCompactSupport (μ := area P) (hs i)).mul_const (g i x)),
      integral_smul_measure, ENNReal.toReal_ofReal hx.le, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => eq x y)
  rw [et] at ht
  apply ht.congr'
  filter_upwards with r
  have ii (i) : Integrable (fun y => φ i (η x r y) * g i y) ν := by
    obtain ⟨C,hC⟩ := (hs i).exists_bound_of_continuous (hc i)
    exact (ig i).bdd_mul ((hc i).comp (show Continuous (η x r) by unfold η; fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => hC _)
  simp only [← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => ii i), weightIntegral hi hp]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y => eq y _))

/-- Recover the whole measure by weighting the auxiliary measure after transferring
the unweighted limit from the finite piece. -/
lemma pieceLimit (hm : 1 ≤ m) (hn : m ≤ n) {μ : Measure (E n)} [IsFiniteMeasure μ]
    {M : Set (E n)} (hM : NullMeasurableSet M (H m)) (hr : CountablyRectifiable m M)
    {h : E n → ℝ} (ha : AEMeasurable h ((H m).restrict M))
    (hp : ∀ᵐ x ∂(H m).restrict M, 0 < h x)
    (he : μ = ((H m).restrict M).withDensity (fun y => ENNReal.ofReal (h y)))
    {ξ : E n → ExteriorVector n m} (hi : ∀ a : Covector n m, Integrable (fun y => ξ y a) μ)
    {s : Set (E n)} (hs : MeasurableSet s) (hf : (H m).restrict M s < ∞) :
    ∃ P : E n → G n m, ∀ᵐ x ∂((H m).restrict M).restrict s,
      HasApproxTangent (s ∩ M) x (P x) ∧ Limit (m := m) μ ξ x (P x) (h x) := by
  obtain ⟨ν,w,hν,es,ew,hw,iw,eμ⟩ := replacePiece ha hp he hs hf
  have ir : CountablyRectifiable m (s ∩ M) := by
    obtain ⟨D,f,hf,hz⟩ := hr
    refine ⟨D,f,hf,measure_mono_null ?_ hz⟩
    exact fun _ hx => ⟨hx.1.2,hx.2⟩
  rw [Measure.restrict_restrict hs] at es
  have il : IsLocallyFiniteMeasure ((H m).restrict (s ∩ M)) := by rw [← es]; infer_instance
  obtain ⟨P,_,hg,_⟩ := flatBlowup hm hn (hs.nullMeasurableSet.inter hM) ir il
  rw [← es] at hg
  have ht := transfer hm hn hs P (hg.mono fun _ hx => hx.1)
  have iξ (a : Covector n m) : Integrable (fun y => w y * ξ y a) ν := by
    specialize hi a
    rw [eμ, integrable_withDensity_iff_integrable_smul₀' iw.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    apply hi.congr
    filter_upwards [hw] with x hx
    rw [ENNReal.toReal_ofReal hx.le,smul_eq_mul]
  refine ⟨P,?_⟩
  rw [Measure.restrict_restrict hs, ← es]
  filter_upwards [hg,ae_restrict_mem hs, ae_restrict_of_ae ht,
    ae_restrict_of_ae (vectorLimit iw hw iξ)] with x hx hxs ht' hv
  refine ⟨hx.2.2.2.1,?_⟩
  rw [eμ, ← ew hxs]
  exact hv _ (ht' hxs) (mass (consequences hm hn (ht' hxs)).1)

/-- Select the tangent from the first finite piece containing the point. -/
lemma fullLimit (hm : 1 ≤ m) (hn : m ≤ n) {μ : Measure (E n)} [IsFiniteMeasure μ]
    {M : Set (E n)} (hM : NullMeasurableSet M (H m)) (hr : CountablyRectifiable m M)
    [SigmaFinite ((H m).restrict M)]
    {h : E n → ℝ} (ha : AEMeasurable h ((H m).restrict M))
    (hp : ∀ᵐ x ∂(H m).restrict M, 0 < h x)
    (he : μ = ((H m).restrict M).withDensity (fun y => ENNReal.ofReal (h y)))
    {ξ : E n → ExteriorVector n m} (hi : ∀ a : Covector n m, Integrable (fun y => ξ y a) μ) :
    ∃ P : E n → G n m, HasChartTangents M P ∧
      ∀ᵐ x ∂(H m).restrict M, Limit (m := m) μ ξ x (P x) (h x) := by
  let ρ := (H m).restrict M
  let s := fun i => spanningSetsIndex ρ ⁻¹' {i}
  have hs (i) : MeasurableSet (s i) := measurableSet_spanningSetsIndex ρ (measurableSet_singleton i)
  have hf (i) : ρ (s i) < ∞ := by
    apply lt_of_le_of_lt _ (measure_spanningSets_lt_top ρ i)
    exact measure_mono fun x hx => (show spanningSetsIndex ρ x = i from hx) ▸ mem_spanningSetsIndex ρ x
  choose Q hQ using fun i => pieceLimit hm hn hM hr ha hp he hi (hs i) (hf i)
  let P := fun x => Q (spanningSetsIndex ρ x) x
  refine ⟨P,⟨fun i => s i ∩ M,?_,?_⟩,?_⟩
  · apply measure_mono_null _ (measure_empty (μ := H m))
    exact fun x hx => hx.2 (mem_iUnion.mpr ⟨spanningSetsIndex ρ x,rfl,hx.1⟩)
  · intro i
    have hd := (hs i).nullMeasurableSet.inter hM
    refine ⟨inter_subset_right,by simpa [ρ,Measure.restrict_apply (hs i)] using hf i,?_⟩
    have ht : ∀ᵐ x ∂((H m).restrict M).restrict (s i), HasApproxTangent (s i ∩ M) x (P x) := by
      filter_upwards [hQ i,ae_restrict_mem (hs i)] with x hx hxi
      unfold P
      rw [show spanningSetsIndex ρ x = i from hxi]
      exact hx.1
    rw [Measure.restrict_restrict (hs i),ae_iff,Measure.restrict_apply₀' hd] at ht
    apply measure_mono_null _ ht
    exact fun x hx => ⟨hx.2,hx.1⟩
  · filter_upwards [ae_all_iff.mpr (fun i => (ae_restrict_iff' (hs i)).mp (hQ i))] with x hx
    exact (hx (spanningSetsIndex ρ x) rfl).2

abbrev allSpace (n : ℕ) : Opens (E n) := ⊤

lemma cycleD {k : ℤ} (T : Current (allSpace n) (k+1)) (hc : currentBoundary T = 0)
    (β : TestForm (allSpace n) k) : T (formD _ k β) = 0 := by
  have aux (j : ℤ) (h : j = k+1) (S : Current (allSpace n) j)
      (hs : currentBoundary S = 0) :
      S (Eq.mp (congrArg (TestForm (allSpace n)) h.symm) (formD _ k β)) = 0 := by
    have e : j - 1 = k := by omega
    subst k
    have ht := DFunLike.congr_fun hs β
    change S (boundaryD _ j β) = 0 at ht
    unfold boundaryD at ht
    have eq (a b : ℤ) (p : a = b) (f : TestForm (allSpace n) (j-1) →L[ℝ] TestForm (allSpace n) a) :
        (Eq.mp (congrArg (fun t => TestForm (allSpace n) (j-1) →L[ℝ] TestForm (allSpace n) t) p) f) β =
          Eq.mp (congrArg (TestForm (allSpace n)) p) (f β) := by subst b; rfl
    rw [eq _ _ (sub_add_cancel j 1)] at ht
    exact ht
  exact aux _ rfl T hc

lemma rescaleD (β : TestForm (allSpace n) m) (x : E n) {r : ℝ} (hr : 0 < r) :
    ∃ γ : TestForm (allSpace n) m, ∀ y,
      formD _ m γ y = r⁻¹ • formD _ m β (η x r y) := by
  let γ : TestForm (allSpace n) m :=
    ⟨β ∘ η x r, β.contDiff.comp (by unfold η; fun_prop),
      β.hasCompactSupport.comp_homeomorph
        ((Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))),
      subset_univ _⟩
  refine ⟨γ,fun y => ?_⟩
  have e : HasFDerivAt (η x r) (r⁻¹ • ContinuousLinearMap.id ℝ (E n)) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul r⁻¹
  have d := ((β.contDiff.differentiable (by simp)) (η x r y)).hasFDerivAt.comp y e
  have eq : fderiv ℝ γ y = r⁻¹ • fderiv ℝ β (η x r y) := by
    change fderiv ℝ (β ∘ η x r) y = _
    rw [d.fderiv,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id]
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := m) ℝ (E n) ℝ
  change L (TestFunction.fderivCLM ℝ ⊤ ⊤ γ y) =
    r⁻¹ • L (TestFunction.fderivCLM ℝ ⊤ ⊤ β (η x r y))
  rw [TestFunction.fderivCLM_apply_of_le γ le_top, TestFunction.fderivCLM_apply_of_le β le_top,
    eq]
  exact map_smul L _ _

lemma closedLimit {μ : Measure (E n)} {ξ : E n → ExteriorVector n (↑m+1)}
    {T : Current (allSpace n) (↑m+1)} (hc : currentBoundary T = 0)
    (hr : RepresentsCurrent T μ ξ) {x : E n} {P : G n (m+1)} {a : ℝ} (ha : 0 < a)
    (hl : Limit (m := m+1) μ ξ x P a) (β : TestForm (allSpace n) m) :
    (∫ z, ξ x (formD _ m β z) ∂area P) = 0 := by
  have h := hl.2 (formD _ m β)
  have t : Tendsto (fun r : ℝ => (r ^ (m+1))⁻¹ *
      ∫ y, ξ y (formD _ m β (η x r y)) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have hr0 : 0 < r := hr'
    obtain ⟨γ,hγ⟩ := rescaleD β x hr0
    have hz := cycleD T hc γ
    rw [hr.2] at hz
    have hz' : (∫ y, r⁻¹ * ξ y (formD _ m β (η x r y)) ∂μ) = 0 := by
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) hz
      rw [hγ y,map_smul,smul_eq_mul]
    rw [integral_const_mul] at hz'
    rw [(mul_eq_zero.mp hz').resolve_left (inv_ne_zero hr0.ne'), mul_zero]
  have he := tendsto_nhds_unique h t
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ha.ne'

open ContinuousAlternatingMap

/-- Annihilation of linear potentials zero on L implies dependence
only on restriction to L, by induction on the number of free slots. -/
lemma factors (L : Submodule ℝ (E n))
    (ξ : StrongDual ℝ (E n [⋀^Fin (m+1)]→L[ℝ] ℝ))
    (hz : ∀ B : E n →L[ℝ] (E n [⋀^Fin m]→L[ℝ] ℝ),
      (∀ y ∈ L, B y = 0) → ξ (alternatizeUncurryFin B) = 0)
    (a : E n [⋀^Fin (m+1)]→L[ℝ] ℝ)
    (ha : ∀ v : Fin (m+1) → E n, (∀ j, v j ∈ L) → a v = 0) : ξ a = 0 := by
  let Q := ContinuousLinearMap.id ℝ (E n) - L.starProjection
  have hQ (y) (hy : y ∈ L) : Q y = 0 :=
    sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr hy).symm
  suffices aux : ∀ k : ℕ, k ≤ m+1 → ∀ b : E n [⋀^Fin (m+1)]→L[ℝ] ℝ,
      (∀ (v : Fin (m+1) → E n) (s : Finset (Fin (m+1))), s.card + k = m+1 →
        (∀ j ∉ s, v j ∈ L) → b v = 0) → ξ b = 0 from
    aux (m+1) le_rfl a (by intro v s h hv; rw [Finset.card_eq_zero.mp (show s.card = 0 by omega)] at hv; exact ha v fun j => hv j (by simp))
  intro k
  induction k with
  | zero =>
    intro hle b hb
    have he : b = 0 := by
      ext v
      exact hb v Finset.univ (by simp) (by intro j hj; simp at hj)
    rw [he,_root_.map_zero]
  | succ k ih =>
    intro hle b hb
    let B := b.curryLeft.comp Q
    have hB : ξ (alternatizeUncurryFin B) = 0 :=
      hz B fun y hy => by simp [B,hQ y hy]
    have hk : k ≤ m := by omega
    have e := ih (by omega) ((m+1-k) • b - alternatizeUncurryFin B)
    have he : ξ ((m+1-k) • b - alternatizeUncurryFin B) = 0 := by
      apply e
      intro v s hs hv
      rw [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,alternatizeUncurryFin_apply,sub_eq_zero]
      rw [← Finset.sum_subset (Finset.subset_univ s) (by
        intro i _ hi
        simp [B,hQ _ (hv i hi)])]
      rw [show m+1-k = s.card by omega, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      change b v = (-1 : ℤ) ^ (i : ℕ) • b (Matrix.vecCons (Q (v i)) (i.removeNth v))
      rw [← map_insertNth,Fin.insertNth_removeNth]
      change b v = b (Function.update v i (v i - L.starProjection (v i)))
      rw [b.map_update_sub,Function.update_eq_self, hb (Function.update v i (L.starProjection (v i))) (s.erase i) (by
        rw [Finset.card_erase_of_mem hi]; omega),sub_zero]
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [Function.update_self]
        exact L.starProjection_apply_mem _
      rw [Function.update_of_ne hji]
      exact hv j fun h => hj (Finset.mem_erase.mpr ⟨hji,h⟩)
    rw [map_sub,hB,sub_zero,map_nsmul,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (show m+1-k ≠ 0 by omega))

/-- Multiply a linear potential by a bump. On the plane the term differentiating
the bump vanishes, leaving the alternation of the linear map. -/
lemma normalTest (P : G n (m+1)) (ξ : StrongDual ℝ (E n [⋀^Fin (m+1)]→L[ℝ] ℝ))
    (hc : ∀ β : TestForm (allSpace n) m, (∫ z, ξ (formD _ m β z) ∂area P) = 0)
    (B : E n →L[ℝ] (E n [⋀^Fin m]→L[ℝ] ℝ))
    (hB : ∀ y ∈ planeSubspace P, B y = 0) :
    ξ (alternatizeUncurryFin B) = 0 := by
  let χ : ContDiffBump (0 : E n) := ⟨1,2,one_pos,by norm_num⟩
  let β : TestForm (allSpace n) m :=
    ⟨(⇑χ • ⇑B), χ.contDiff.smul B.contDiff, χ.hasCompactSupport.smul_right, subset_univ _⟩
  have hχ : 0 < ∫ z, χ z ∂area P := by
    obtain ⟨f,_,e⟩ := Flat.coordinates P
    unfold area
    rw [e,integral_map f.continuous.aemeasurable χ.continuous.aestronglyMeasurable]
    apply integral_pos_of_integrable_nonneg_nonzero (x := 0) (χ.continuous.comp f.continuous)
    · apply (χ.continuous.comp f.continuous).integrable_of_hasCompactSupport
      exact (f.isometry.isClosedEmbedding.isCompact_preimage χ.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_comp_subset_preimage χ f.continuous)
    · exact fun _ => χ.nonneg
    · simp [χ.one_of_mem_closedBall (show (0 : E n) ∈ closedBall 0 χ.rIn from mem_closedBall_self χ.rIn_pos.le)]
  have hz : (∫ z, χ z * ξ (alternatizeUncurryFin B) ∂area P) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (hc β)
    filter_upwards [ae_restrict_mem (planeSubspace P).closed_of_finiteDimensional.measurableSet] with z hz
    have hd : fderiv ℝ β z = χ z • B := by
      have hd := ((χ.contDiff (n := ⊤)).differentiable (by simp) z).hasFDerivAt.smul (B.hasFDerivAt (x := z))
      rw [hB z hz] at hd
      have t := hd.fderiv
      simp only [ContinuousLinearMap.smulRight_zero,add_zero] at t
      exact t
    erw [formD_apply β z]
    unfold extDeriv
    erw [hd,alternatizeUncurryFin_smul,map_smul,smul_eq_mul]
  rw [integral_mul_const] at hz
  exact (mul_eq_zero.mp hz).resolve_left hχ.ne'

lemma proportional {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l f : StrongDual ℝ V) (hf : ‖f‖ = 1)
    (h : ∀ a, f a = 0 → l a = 0) : ∃ s : ℝ, l = s • f := by
  have hn : ∃ v, f v ≠ 0 := by
    by_contra! hz
    have e : f = 0 := ContinuousLinearMap.ext hz
    simp [e] at hf
  obtain ⟨v,hv⟩ := hn
  refine ⟨l v / f v, ContinuousLinearMap.ext fun a => ?_⟩
  have e := h (f v • a - f a • v) (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at e
  change l a = l v / f v * f a
  field_simp
  nlinarith

lemma orientation (P : G n (m+1)) (ξ : ExteriorVector n ((m : ℤ)+1))
    (hu : massNorm (m := (m : ℤ)+1) ξ = 1)
    (hc : ∀ β : TestForm (allSpace n) m, (∫ z, ξ (formD _ m β z) ∂area P) = 0) :
    OrientsPlane (m := (m : ℤ)+1) ξ P := by
  let L := planeSubspace P
  have hd : Module.finrank ℝ L = m+1 := P.property.2
  let b := (stdOrthonormalBasis ℝ L).reindex (finCongr hd)
  let v : Fin (m+1) → E n := L.subtypeₗᵢ ∘ b
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry _
  have hspan : Submodule.span ℝ (range v) = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact (b j).property)
    · rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin,hd]
  have ker (a : E n [⋀^Fin (m+1)]→L[ℝ] ℝ) (ha : frameVector v a = 0) : ξ a = 0 := by
    apply factors L ξ (normalTest P ξ hc) a
    intro u hu
    let g := a.toAlternatingMap.compLinearMap L.subtype
    have hg : g b.toBasis = 0 := ha
    have he := (g.map_basis_eq_zero_iff b.toBasis).mp hg
    exact DFunLike.congr_fun he (fun j => ⟨u j,hu j⟩)
  obtain ⟨s,es⟩ := proportional ξ (frameVector v) (frame_norm hv) ker
  have hs : |s| = 1 := by
    erw [massNorm_eq_norm,es] at hu
    have aux {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V) (hf : ‖f‖ = 1) : ‖s • f‖ = |s| := by rw [norm_smul,hf,mul_one,Real.norm_eq_abs]
    exact (aux (V := ExteriorVector n (↑(m+1 : ℕ))) (frameVector v) (frame_norm hv)).symm.trans hu
  rw [es]
  let u := Function.update v 0 (s • v 0)
  refine ⟨signed_unit hv hs,u,?_,?_⟩
  · change Submodule.span ℝ (range u) = L
    rw [← hspan]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨j,rfl⟩
      by_cases hj : j = 0
      · subst j
        simp only [u,Function.update_self]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
      simp only [u,Function.update_of_ne hj]
      exact Submodule.subset_span (mem_range_self _)
    · rintro _ ⟨j,rfl⟩
      have hj' : u j ∈ Submodule.span ℝ (range u) := Submodule.subset_span (mem_range_self _)
      by_cases hj : j = 0
      · subst j
        have hn : s ≠ 0 := by intro h; simp [h] at hs
        simpa [u,inv_smul_smul₀ hn] using Submodule.smul_mem _ s⁻¹ hj'
      simpa [u,hj] using hj'
  · apply ContinuousLinearMap.ext
    intro a
    change E n [⋀^Fin (m+1)]→L[ℝ] ℝ at a
    change s • a.toAlternatingMap v = a.toAlternatingMap (Function.update v 0 (s • v 0))
    rw [AlternatingMap.map_update_smul,Function.update_eq_self]

lemma polar {k : ℤ} (T : Current (allSpace n) k) (hf : HasLocallyFiniteMass T)
    (ht : IsNormalCurrent T) :
    let μ := (currentMeasure T hf).map Subtype.val
    IsFiniteMeasure μ ∧ ∃ ξ : E n → ExteriorVector n k,
      StronglyMeasurable ξ ∧ RepresentsCurrent T μ ξ ∧
      (∀ᵐ x ∂μ, massNorm (ξ x) = 1) ∧
      ∀ a : Covector n k, Integrable (fun y => ξ y a) μ := by
  obtain ⟨hν,he,hvol⟩ := Currents.representation T hf
  obtain ⟨ν,hr⟩ := hν.exists
  dsimp only
  have hfin : IsFiniteMeasure (currentMeasure T hf) := by
    constructor
    have h := ht.1
    rw [currentMass,hvol] at h
    exact h
  have fin : IsFiniteMeasure ((currentMeasure T hf).map Subtype.val) := Measure.isFiniteMeasure_map _ _
  refine ⟨fin,?_⟩
  have eq := he ν hr
  rw [eq] at fin ⊢
  obtain ⟨_,τ,hm,hu,_,hT⟩ := hr
  let ξ := fun x : E n => τ ⟨x,mem_univ _⟩
  let := borel (ExteriorVector n k)
  have : BorelSpace (ExteriorVector n k) := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ (ExteriorVector n k)
  have hξ : StronglyMeasurable ξ :=
    (hm.comp (show Measurable (fun x : E n => (⟨x,mem_univ _⟩ : allSpace n)) from measurable_id.subtype_mk)).stronglyMeasurable
  have emb := MeasurableEmbedding.subtype_coe (allSpace n).isOpen.measurableSet
  have unit : ∀ᵐ x ∂ν.variation.map Subtype.val, massNorm (ξ x) = 1 := by
    erw [ae_iff,emb.map_apply]
    exact ae_iff.mp hu
  have norm : ∀ᵐ x ∂ν.variation.map Subtype.val, ‖ξ x‖ = 1 := by
    simpa only [massNorm_eq_norm] using unit
  have hi : Integrable ξ (ν.variation.map Subtype.val) :=
    (integrable_const (1 : ℝ)).mono' (f := ξ) hξ.aestronglyMeasurable (norm.mono fun _ h => h.le)
  refine ⟨ξ,hξ,⟨hi.locallyIntegrable.locallyIntegrableOn _,?_⟩,unit,?_⟩
  · intro α
    erw [emb.integral_map]
    exact hT α
  · intro a
    have hc : Continuous (fun l : ExteriorVector n k => l a) :=
      (ContinuousLinearMap.apply ℝ ℝ a : ExteriorVector n k →L[ℝ] ℝ).continuous
    refine (integrable_const ‖a‖).mono' (hc.comp_stronglyMeasurable hξ).aestronglyMeasurable ?_
    filter_upwards [norm] with y hy
    exact (ξ y).le_of_opNorm_le (le_of_eq hy) a |>.trans (by simp)


/-- The proof argument used to form the intrinsic mass measure is automatic. -/
lemma localMass {k : ℤ} {U : Opens (E n)} {T : Current U k} (ht : IsNormalCurrent T) :
    HasLocallyFiniteMass T := by
  intro V _ _
  refine lt_of_le_of_lt ?_ ht.1
  exact iSup_le fun α => iSup_le fun _ => iSup_le fun h =>
    le_iSup_of_le α (le_iSup_of_le α.tsupport_subset (le_iSup_of_le h le_rfl))

theorem tangent : OrientedCycleTangentSpec.tangent := by
  intro n m hm hn T ht _ hc hf M h hM hr hσ ha hp μ he
  obtain ⟨fin, ξ, hξ, rep, unit, hi⟩ := polar T hf ht
  change IsFiniteMeasure μ at fin
  have ac : (H m).restrict M ≪ μ := by
    rw [he]
    exact withDensity_absolutelyContinuous' ha.ennreal_ofReal
      (hp.mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne')
  have ac' : μ ≪ (H m).restrict M := by
    rw [he]
    exact withDensity_absolutelyContinuous _ _
  have ih : Integrable h ((H m).restrict M) := by
    have i : Integrable (fun _ => (1 : ℝ)) μ := integrable_const _
    rw [he, integrable_withDensity_iff_integrable_smul₀' ha.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at i
    apply i.congr
    filter_upwards [hp] with x hx
    simp [ENNReal.toReal_ofReal hx.le]
  obtain ⟨P,hP,hl⟩ := fullLimit hm hn hM hr ha hp he hi
  have hu := unit.filter_mono ac.ae_le
  have ho : ∀ᵐ x ∂(H m).restrict M, OrientsPlane (m := m) (ξ x) (P x) := by
    filter_upwards [hl,hu,hp] with x hx ux px
    cases m with
    | zero => omega
    | succ k =>
      exact orientation (P x) (ξ x) ux (closedLimit (m := k) hc rep px hx)
  constructor
  · have carrier : OrientedCarrier false (allSpace n) m M h ξ := by
      refine ⟨by omega,by omega,subset_univ _,hM,hr,ih.locallyIntegrable.locallyIntegrableOn _,
        hξ.aestronglyMeasurable,by simp,P,?_,ho⟩
      exact hP
    refine Or.inr (Or.inr ⟨M,h,ξ,carrier,?_⟩)
    apply ContinuousLinearMap.ext
    intro α
    rw [orientedCurrent_apply carrier α,rep.2 α]
    change (∫ y, ξ y (α y) ∂μ) = _
    rw [he,weightIntegral ih hp]
    rfl
  · refine ⟨P,ξ,hP,rep,?_⟩
    apply Eventually.filter_mono ac'.ae_le
    filter_upwards [hu,ho,hl] with x ux ox lx
    exact ⟨ux,ox,lx⟩

end A056.OrientedCycleTangent
