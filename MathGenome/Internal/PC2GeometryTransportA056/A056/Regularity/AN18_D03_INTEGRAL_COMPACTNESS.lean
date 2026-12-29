import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_INTEGRAL_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_WEAK
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_DENSITY_TRANSFER
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_RECTIFIABILITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiagonalPlaneSequence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PlaneMultiplicityInteger

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal CompactlySupported
namespace A056
namespace IntegralCompactness
variable {N m : ℕ} {U M : Set (E N)} {V : Varifold U m}
  {θ : U → ℝ} {T : E N → G N m}

lemma lower (hm : 1 ≤ m) (hi : V.IsIntegral) :
    ∀ᵐ x ∂V.weight, ENNReal.ofReal 1 ≤ V.lowerTheta x.val := by
  obtain ⟨M,θ,T,h,hk⟩ := hi
  have ha : V.weight ≪ surfaceMeasure U m M := by
    rw [h.weight_eq]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [VarifoldTheory.tangent hm h, ha.ae_le hk, ha.ae_le h.1.2.2.2.2.2.2.1]
    with x hx he hp
  have hd : Tendsto (densityRatio m V.ambientWeight x.val) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (θ x))) := hx.1
  rw [Varifold.lowerTheta,hd.liminf_eq]
  obtain ⟨k,hk⟩ := he
  rw [hk] at hp ⊢
  have hkpos : 0 < k := by exact_mod_cast hp
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (Nat.succ_le_of_lt hkpos))

lemma planeInteger {D : ℕ → Set (E N)} (W : ∀ i, Varifold (D i) m)
    (hm : 1 ≤ m) (hi : ∀ i, (W i).IsIntegral)
    (hex : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ D i)
    (P : G N m) (b : ℝ) (hb : 0 < b)
    (hc : ∀ φ : C_c(E N × G N m, ℝ),
        Tendsto (fun i => ∫ z, φ (z.1.val, z.2) ∂(W i).val) atTop
          (𝓝 (b * ∫ y, φ (y, P) ∂(H m).restrict (planeSubspace P : Set (E N)))))
    (σ : ∀ i, Measure (D i)) (hs : ∀ i, (W i).HasFirstVariationNorm (σ i))
    (ht : ∀ R : ℝ, Tendsto (fun i => σ i (Subtype.val ⁻¹' ball 0 R)) atTop (𝓝 0)) :
    ∃ k : ℕ, b = k := by
  have hd : Module.finrank ℝ (planeSubspace P) = m := P.property.2
  let e : E m ≃ₗᵢ[ℝ] planeSubspace P :=
    ((stdOrthonormalBasis ℝ (planeSubspace P)).reindex (finCongr hd)).repr.symm
  let f := (planeSubspace P).subtypeₗᵢ.comp e.toLinearIsometry
  have he : range f = (planeSubspace P : Set (E N)) := by
    ext y
    exact ⟨by rintro ⟨x,rfl⟩; exact (e x).property,
      fun hy => ⟨e.symm ⟨y,hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  have hmap : (H m).restrict (planeSubspace P : Set (E N)) = volume.map f := by
    ext s hs'
    rw [Measure.restrict_apply hs', ← he, ← image_preimage_eq_inter_range,
      Measure.map_apply f.continuous.measurable hs']
    exact (H_affineIsometry_image f.toAffineIsometry _).trans (lebesgueVolume_apply _)
  have hv : VaguelyConverges atTop (fun i => Projected.ambient (W i))
      (Projected.flat P e b) := by
    intro φ
    rw [Projected.flat_integral, ENNReal.toReal_ofReal hb.le]
    have Hc := hc φ
    rw [hmap, integral_map (f := fun y : E N => φ (y,P)) f.continuous.measurable.aemeasurable
      (φ.continuous.comp (continuous_id.prodMk (continuous_const (y := P)))).aestronglyMeasurable] at Hc
    apply Hc.congr'
    filter_upwards with i
    rw [Projected.ambient, integral_map (f := ⇑φ) (measurable_subtype_coe.prodMap measurable_id).aemeasurable
      φ.continuous.aestronglyMeasurable]
    rfl
  obtain ⟨z,hz⟩ := Projected.planeMultiplicityInteger hm W hi hex P e b hb.le hv σ hs (fun R _ => ht R)
  rw [hz] at hb ⊢
  have hz' : 0 < z := by exact_mod_cast hb
  exact ⟨z.toNat, by exact_mod_cast (Int.toNat_of_nonneg hz'.le).symm⟩

lemma integralLimit (hm : 1 ≤ m) (v : ℕ → Varifold U m)
    (hi : ∀ i, (v i).IsIntegral) (hw : Varifold.WeaklyConverges atTop v V)
    (hb : ∀ K : Set U, IsCompact K → (⨆ i, (v i).weight K) < ∞)
    (σ : ℕ → Measure U) (hs : ∀ i, (v i).HasFirstVariationNorm (σ i))
    (hc : ∀ K : Set U, IsCompact K → (⨆ i, σ i K) < ∞)
    (ν : Measure U) (hn : IsRadon ν) (ht : VaguelyConverges atTop σ ν)
    (hv : V.LocallyBoundedFirstVariation) : V.IsIntegral := by
  let D := fun i => {x : U | ¬ ENNReal.ofReal 1 ≤ (v i).lowerTheta x.val}
  have hd (K : Set U) (_ : IsCompact K) :
      Tendsto (fun i => (v i).weight (D i ∩ K)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun i =>
      (measure_mono_null inter_subset_left (ae_iff.mp (lower hm (hi i)))).symm
  have hl := Varifold.density_transfer v V hm hw σ hs hb hc 1 one_pos D hd
    (fun i x hx => not_not.mp hx)
  have hp : ∀ᵐ x ∂V.weight, 0 < V.theta x.val := by
    filter_upwards [hl, Varifold.finite_density_ae V hm hv] with x hx hy
    obtain ⟨c,_,hc'⟩ := hy
    rw [V.theta_eq_lowerTheta _ ⟨c,hc'⟩]
    exact (ENNReal.ofReal_pos.mpr one_pos).trans_le hx
  obtain ⟨M,θ,T,h,_⟩ := positiveDensityRectifiability V hm hv hp
  refine ⟨M,θ,T,h,?_⟩
  have hg := DiagonalPlane.diagonal v σ ν hm h hi hw
    (fun K hK => ⟨_,hb K hK,fun i => le_iSup (fun j => (v j).weight K) i⟩) hs hn ht
  rw [h.weight_eq, surfaceWeight, ae_withDensity_iff' h.1.2.2.2.2.2.1.ennreal_ofReal] at hg
  filter_upwards [hg,h.1.2.2.2.2.2.2.1] with x hx hpos
  obtain ⟨r,j,hr,W,τ,_,ht',_,hW,hconv,hτ⟩ := hx (ENNReal.ofReal_pos.mpr hpos).ne'
  refine planeInteger W hm (fun i => (hW i).2.1) ?_ (T x.val) _ hpos hconv τ
    (fun i => (hW i).2.2) hτ
  obtain ⟨R,hR,he⟩ := TangentExtraction.expand x.property V.property.1 hr
    (ht'.mono_right nhdsWithin_le_nhds)
  intro K hK
  obtain ⟨s,_,hsub⟩ := hK.isBounded.subset_ball_lt 0 0
  filter_upwards [hR.eventually (eventually_ge_atTop s)] with i hi'
  exact hsub.trans ((ball_subset_ball hi').trans (ball_subset_closedBall.trans (he i)))

end IntegralCompactness

theorem integralCompactness : integralCompactnessSpec := by
  intro N m U hm hN ho v ν hi hv hb hc
  have := ho.locallyCompactSpace
  obtain ⟨j,ρ,hj,hρ,ht,_⟩ := positiveRadonCompactness (fun i => (ν i).variation)
    (fun i => (ν i).variation_radon) hc
  have wb (f : ℕ → ℕ) (K : Set U) (hk : IsCompact K) :
      (⨆ i, (v (f i)).weight K) < ∞ :=
    lt_of_le_of_lt (iSup_le fun i => le_iSup (fun n => (v n).weight K) (f i)) (hb K hk)
  obtain ⟨k,V,hk,hw,hl,hd⟩ := Varifold.weakCompactness hm hN ho (v ∘ j) (wb j)
  let φ := j ∘ k
  have vc (K : Set U) (hK : IsCompact K) : (⨆ i, (ν (φ i)).variation K) < ∞ :=
    lt_of_le_of_lt (iSup_le fun i => le_iSup (fun n => (ν n).variation K) (φ i)) (hc K hK)
  obtain ⟨μ,hμ,hvl⟩ := hd (ν ∘ φ) (fun i => hv (φ i)) vc
  refine ⟨φ,V,μ,hj.comp hk,hw,?_,hμ,hl,hvl⟩
  exact IntegralCompactness.integralLimit hm (v ∘ φ) (fun i => hi (φ i)) hw (wb φ)
    (fun i => (ν (φ i)).variation) (fun i => ⟨_,hv (φ i),rfl⟩) vc ρ hρ
    (fun f => (ht f).comp hk.tendsto_atTop) ⟨μ,hμ⟩

end A056
