import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.AbelianVectors
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Amenability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FourierLCA
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PlancherelSurjective
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.AbelianVectors
open MeasureTheory Haar Filter FourierAN06.LCA
open scoped ComplexConjugate Topology
open private fourierIntegral_leftTranslate from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PlancherelSurjective
universe u
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

private lemma translate [μ.IsHaarMeasure] {m : Measure (PontryaginDual G)}
    (T : ScalarLp μ 2 ≃ₗᵢ[ℂ] ScalarLp m 2)
    (ht : Specs.FourierAN06.LCA.agreesWithFourierIntegral μ m T.toLinearIsometry)
    (s : G) (x : ScalarLp μ 2) :
    ⇑(T (leftRegular μ hμ s x)) =ᵐ[m] fun χ => conj (χ s : ℂ) * T x χ := by
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp
    (HaarIntegration.scalarDense μ hμ 2 (by simp) x)
  have e (n : ℕ) : ⇑(T (leftRegular μ hμ s (a n))) =ᵐ[m]
      fun χ => conj (χ s : ℂ) * T (a n) χ := by
    obtain ⟨f,hf⟩ := ha n
    have p : MeasurePreserving (fun t => s⁻¹ * t) μ μ :=
      ⟨(continuous_const_mul _).measurable,
        D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
    have b : MemLp f 2 μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
    have c := b.comp_measurePreserving p
    have he : leftRegular μ hμ s (a n) = c.toLp _ :=
      Lp.ext (((leftTranslation_ae μ hμ 2 s (a n)).trans
        (p.quasiMeasurePreserving.ae hf)).trans c.coeFn_toLp.symm)
    have he' : a n = b.toLp _ := Lp.ext (hf.trans b.coeFn_toLp.symm)
    rw [he,he']
    filter_upwards [ht _ (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (f.integrable (μ := μ))).comp_measurePreserving p)) c,
      ht f f.integrable b] with χ h k
    exact h.trans ((fourierIntegral_leftTranslate μ f s χ).trans
      (congrArg (conj (χ s : ℂ) * ·) k.symm))
  have tb := (T.continuous.tendsto x).comp ta
  have tc := ((T.continuous.comp (leftRegular μ hμ s).continuous).tendsto x).comp ta
  obtain ⟨i,hi,ei⟩ := (tendstoInMeasure_of_tendsto_Lp tb).exists_seq_tendsto_ae
  obtain ⟨j,hj,ej⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tc.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [ei,ej,ae_all_iff.mpr e] with χ h k l
  have q := (h.comp hj.tendsto_atTop).const_mul (conj (χ s : ℂ))
  exact tendsto_nhds_unique k (q.congr (fun n => (l (i (j n))).symm))

private lemma approximate (x : ScalarLp μ 2) (hx : ‖x‖ = 1) (δ : ℝ) (hd : 0 < δ) :
    ∃ f : Cc G, ‖Amenability.Spec.ccToLp μ hμ 2 f‖ = 1 ∧
      dist (Amenability.Spec.ccToLp μ hμ 2 f) x < δ := by
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp
    (HaarIntegration.scalarDense μ hμ 2 (by simp) x)
  have hn : ‖x‖ ≠ 0 := by simp [hx]
  have t : Tendsto (fun n => ‖a n‖⁻¹ • a n) atTop (𝓝 x) := by
    simpa only [hx,inv_one,one_smul] using (ta.norm.inv₀ hn).smul ta
  obtain ⟨n,h1,h2⟩ := ((t.eventually (Metric.ball_mem_nhds x hd)).and
    (ta.norm.eventually (isOpen_ne.mem_nhds hn))).exists
  obtain ⟨f,hf⟩ := ha n
  let r := ‖a n‖⁻¹
  have e : Amenability.Spec.ccToLp μ hμ 2 (r • f) = r • a n := by
    apply Lp.ext
    filter_upwards [Amenability.ccToLp_ae μ hμ 2 (r • f),Lp.coeFn_smul r (a n),hf]
      with z h k l
    rw [h,k,Pi.smul_apply,l]
    rfl
  refine ⟨r • f, ?_⟩
  rw [e]
  exact ⟨by simp [r,norm_smul,inv_mul_cancel₀ (show ‖a n‖ ≠ 0 from h2)],h1⟩

private lemma localized (m : Measure (PontryaginDual G)) [m.IsHaarMeasure]
    (K : Set G) (hK : IsCompact K) (δ : ℝ) (hd : 0 < δ) :
    ∃ y : ScalarLp m 2, ‖y‖ = 1 ∧ ∀ s ∈ K,
      ∀ᵐ χ ∂m, ‖conj (χ s : ℂ) * y χ - y χ‖ ≤ δ * ‖y χ‖ := by
  let V := {z : Circle | ‖conj (z : ℂ) - 1‖ < δ}
  have ho : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  let U := {χ : PontryaginDual G | Set.MapsTo χ K V}
  have hu : IsOpen U := isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK ho)
  have hi : (1 : PontryaginDual G) ∈ U := by
    intro s _
    simp [V,hd]
  obtain ⟨B,hB,hx,hs⟩ := exists_compact_subset hu hi
  have hp : 0 < m B := (isOpen_interior.measure_pos m ⟨_,hx⟩).trans_le
    (measure_mono interior_subset)
  have hf : m B ≠ ⊤ := hB.measure_lt_top.ne
  let z := indicatorConstLp 2 hB.measurableSet hf (1 : ℂ)
  have hz : 0 < ‖z‖ := by
    unfold z
    rw [norm_indicatorConstLp (by simp) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hf) _
  let y := ‖z‖⁻¹ • z
  refine ⟨y, by simp [y,norm_smul,inv_mul_cancel₀ hz.ne'], ?_⟩
  intro s h
  have e : ⇑z =ᵐ[m] B.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  filter_upwards [e,Lp.coeFn_smul ‖z‖⁻¹ z] with χ he hy
  by_cases hc : χ ∈ B
  · rw [← sub_one_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (le_of_lt (show ‖conj (χ s : ℂ) - 1‖ < δ from hs hc h)) (norm_nonneg _)
  · have zero : y χ = 0 := by simp [y,hy,he,hc]
    simp [zero]

theorem reiterTwo : Spec.reiterTwo.{u} := by
  intro G _ _ _ _ _ μ hμ K hK ε hε
  obtain ⟨i,_,m,hm,T,_,_,ht,_⟩ := FourierLCA.coordinates.2.2.2 μ hμ
  letI : μ.IsHaarMeasure := i
  letI : m.IsHaarMeasure := hm.1
  obtain ⟨y,hy,hs⟩ := localized m K hK (ε/2) (by positivity)
  let x := T.symm y
  have hx : ‖x‖ = 1 := (T.symm.norm_map y).trans hy
  obtain ⟨f,hf,hd⟩ := approximate μ hμ x hx (ε/4) (by positivity)
  let z := Amenability.Spec.ccToLp μ hμ 2 f
  refine ⟨f,hf,dist z x + ε/2 + dist z x,by change dist z x < ε/4 at hd; linarith,?_⟩
  intro s h
  let L := leftRegular μ hμ s
  have eq : T x = y := T.apply_symm_apply y
  have e : ⇑(T (L x)) =ᵐ[m] fun χ => conj (χ s : ℂ) * y χ := by
    simpa only [eq] using translate μ hμ T ht s x
  have b : dist (L x) x ≤ ε/2 := by
    rw [dist_eq_norm,← T.norm_map,map_sub,eq]
    suffices ‖T (L x) - y‖ ≤ ε/2 * ‖y‖ by simpa only [hy,mul_one] using this
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (T (L x)) y,e,hs s h] with χ h1 h2 h3
    rw [h1,Pi.sub_apply,h2]
    exact h3
  change ‖L z - z‖ ≤ _
  rw [← dist_eq_norm]
  refine (dist_triangle4 (L z) (L x) x z).trans ?_
  rw [L.dist_map,dist_comm x z]
  exact add_le_add_left (add_le_add_right b _) _

end IndexGeometry.AN10.AbelianVectors
