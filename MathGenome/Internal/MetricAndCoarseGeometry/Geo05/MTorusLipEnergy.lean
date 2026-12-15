import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MSlopeDual
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusRademacher
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusParts
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MSlopeBorel
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusLipEnergy
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Geo05

open MTorusLipEnergySpec (pullbackLipschitzL2)
open private derivative_apply_eq_sum from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MSlopeDual

private theorem pullbackLipschitzL2_ae (F : PlaneNorm) [MetricSpace (Flat F)]
    [CompactSpace (Flat F)] [BorelSpace (Flat F)] [IsFiniteMeasure (flatMeasure F)]
    (f : RealLipschitz (Flat F)) :
    (pullbackLipschitzL2 F f : T → ℝ) =ᵐ[haar] f.1 ∘ torusEquiv F := by
  let g := lipschitzToL2 (flatMeasure F) f
  have hg : (g : Flat F → ℝ) =ᵐ[flatMeasure F] f.1 := by
    unfold g lipschitzToL2 Specs.Geo05.MCheeger.lipschitzToL2Value
    exact MemLp.coeFn_toLp _
  exact (Lp.coeFn_compMeasurePreserving g (measurePreserving_torusEquiv F)).trans
    ((ae_flat_iff F _).1 hg)

private theorem energy_eq_fieldEnergy (F : PlaneNorm) [MetricSpace (Flat F)]
    [CompactSpace (Flat F)] [BorelSpace (Flat F)] (f : RealLipschitz (Flat F))
    (G : TorusVectorL2)
    (hslope : ∀ᵐ t ∂haar, lip f.1 (torusEquiv F t) =
      ENNReal.ofReal (dualNorm F (WithLp.ofLp (G t)))) :
    lipschitzEnergy (flatMeasure F) f = ENNReal.ofReal (fieldEnergy F G) := by
  let s : Flat F → ℝ := fun x => (lip f.1 x).toReal ^ 2
  have hs : Integrable s (flatMeasure F) := integrable_lip_sq (flatMeasure F) f
  obtain ⟨K, hK⟩ := f.2
  have hs_ofReal (x : Flat F) : ENNReal.ofReal (s x) = lip f.1 x ^ 2 := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((lip_le_lipschitzConstant hK x).trans_lt ENNReal.coe_lt_top).ne]
  have hJ : fieldEnergy F G = (1 / 2 : ℝ) * ∫ x, s x ∂flatMeasure F := by
    change (1 / 2 : ℝ) * (∫ t, (dualNorm F (WithLp.ofLp (G t))) ^ 2 ∂haar) = _
    congr 1
    change _ = ∫ x, s x ∂Measure.map (torusEquiv F) haar
    rw [integral_map_equiv]
    apply integral_congr_ae
    filter_upwards [hslope] with t ht
    obtain ⟨_, _, h⟩ := dualNorm_attains F (WithLp.ofLp (G t))
    have hnonneg : 0 ≤ dualNorm F (WithLp.ofLp (G t)) := h ▸ abs_nonneg _
    change _ = (lip f.1 (torusEquiv F t)).toReal ^ 2
    rw [ht, ENNReal.toReal_ofReal hnonneg]
  rw [hJ, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun _ => sq_nonneg _)]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hhalf]
  unfold lipschitzEnergy
  simp only [hs_ofReal]

/-- Rademacher's differential gives the distributional gradient of the
pulled-back Lipschitz class and computes its pre-relaxation energy. -/
theorem lipschitz_gradient_energy : MTorusLipEnergySpec.LipschitzGradientEnergy := by
  intro F m _ _ _ hm f
  obtain ⟨K, hK⟩ := f.2
  have hbound : MTorusRademacherSpec.QuotientLipschitzWith F K f.1 := by
    intro p q
    have h := hK.dist_le_mul p q
    change _ ≤ (K : ℝ) * m.toDist.dist p q at h
    rwa [hm] at h
  let u : T → ℝ := f.1 ∘ torusEquiv F
  obtain ⟨g, _, hg, _, G, hG, hdiff⟩ := flat_differential_descent F K f.1 hbound
  have hgrad : HasDistributionalGradient (pullbackLipschitzL2 F f) G := by
    apply hasDistributionalGradient_of_lipschitz F u _ G K hbound
      (pullbackLipschitzL2_ae F f).symm
    filter_upwards [hdiff] with t ht x hx
    obtain ⟨D, hD, hcoord⟩ := ht x hx
    refine ⟨hD.differentiableAt, fun v => ?_⟩
    rw [hD.fderiv, derivative_apply_eq_sum]
    simp only [hcoord]
  have hslope : ∀ᵐ t ∂haar, lip f.1 (torusEquiv F t) =
      ENNReal.ofReal (dualNorm F (WithLp.ofLp (G t))) := by
    filter_upwards [hdiff] with t ht
    let x := torusRepresentative t
    have hx : proj x = t := proj_torusRepresentative t
    obtain ⟨D, hD, hcoord⟩ := ht x hx
    simpa only [hx, funext hcoord] using lip_eq_dualNorm_of_dist F m hm f x D hD
  exact ⟨G, hgrad, hG.mono fun t ht i => by rw [ht, hg],
    energy_eq_fieldEnergy F f G hslope⟩

/-- Every smooth periodic lift gives a flat-Lipschitz representative, with
its classical coordinate derivatives as its distributional gradient. -/
theorem smooth_periodic_gradient_energy : MTorusLipEnergySpec.SmoothGradientEnergy := by
  intro F m _ _ _ hm φ hφ
  obtain ⟨K, hK⟩ := smoothPeriodic_flatDist_bound F φ hφ
  let f : RealLipschitz (Flat F) :=
    ⟨φ ∘ (torusEquiv F).symm, ⟨K, LipschitzWith.of_dist_le_mul fun p q => by
      change dist (φ p.toTorus) (φ q.toTorus) ≤ (K : ℝ) * m.toDist.dist p q
      rw [hm]
      exact hK p q⟩⟩
  obtain ⟨G, hgrad, hcoord, henergy⟩ := lipschitz_gradient_energy F hm f
  have hφ_eq : f.1 ∘ torusEquiv F = φ :=
    funext fun t => congrArg φ ((torusEquiv F).symm_apply_apply t)
  exact ⟨f, G, rfl, hgrad, hφ_eq ▸ hcoord, henergy⟩

end Geo05
