import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.InfiniteConeProjection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation

open MeasureTheory Filter Metric
open scoped Topology ENNReal InnerProductSpace
namespace A056

private theorem projected_null {n m : ℕ} (μ : Measure (E n)) [IsFiniteMeasure μ]
    {δ : ℝ} (hd : 0 < δ) (V : G n (n - m)) (p : E n → E m)
    (hp : Continuous p) (he : ∀ y x, dist (p y) (p x) = ‖perpProj V (y - x)‖)
    (S : Set (E n)) (hs : ∀ x ∈ S,
      limsup (fun s : ℝ => ⨆ r ∈ Set.Ioo (0 : ℝ) δ,
        μ (ball x r ∩ X x V s) / ENNReal.ofReal (r*s) ^ m)
        (𝓝[>] 0) = ∞) :
    euclideanVolume m (p '' S) = 0 := by
  let ν := ω m • μ.map p
  have : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ω_lt_top m) (measure_lt_top _ _)
  have bound (k : ℕ) : (k : ℝ≥0∞) * euclideanVolume m (p '' S) ≤ ν (p '' S) := by
    change ((k : ℝ≥0∞) • euclideanVolume m) (p '' S) ≤ _
    apply (Besicovitch.vitaliFamily (euclideanVolume m)).measure_le_of_frequently_le ν
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
    rintro _ ⟨x,hx,rfl⟩
    apply frequently_iff.mpr
    intro U hU
    obtain ⟨ε,hε,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (Besicovitch.tendsto_filterAt (euclideanVolume m) (p x) hU)
    change 0 < ε at hε
    have hf := frequently_lt_of_lt_limsup (h := (ENNReal.natCast_lt_top k).trans_eq
      (hs x hx).symm)
    obtain ⟨s,⟨hs0,hse⟩,hbig⟩ := frequently_iff.mp hf (Ioo_mem_nhdsGT (div_pos hε hd))
    obtain ⟨r,hr⟩ := lt_iSup_iff.mp hbig
    obtain ⟨hr',hr⟩ := lt_iSup_iff.mp hr
    have hrs := mul_pos hr'.1 hs0
    have hlt : r*s < ε := (mul_lt_mul_of_pos_right hr'.2 hs0).trans
      (by rw [mul_comm]; exact (lt_div_iff₀ hd).mp hse)
    refine ⟨closedBall (p x) (r*s), hsmall (show r*s ∈ Set.Ioo 0 ε from ⟨hrs,hlt⟩), ?_⟩
    have hmass := (ENNReal.lt_div_iff_mul_lt (Or.inr (ENNReal.natCast_ne_top k))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mp hr
    dsimp only [ν]
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      ← lebesgueVolume_apply, lebesgueVolume_closedBall _ hrs.le,
      Measure.map_apply hp.measurable measurableSet_closedBall, mul_left_comm]
    refine mul_le_mul_right (hmass.le.trans (measure_mono ?_)) _
    intro y hy
    change p y ∈ closedBall _ _
    rw [mem_closedBall, he]
    have hy' := mem_ball.mp hy.1
    rw [dist_eq_norm] at hy'
    exact (hy.2.2.trans (by rw [mul_comm r]; exact mul_lt_mul_of_pos_left hy' hs0)).le
  by_contra h
  have hb := iSup_le bound
  rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul h] at hb
  exact (measure_lt_top ν _).not_ge hb

theorem infiniteConeProjection {n m : ℕ} (_hm : 0 < m) (hmn : m < n)
    {A : Set (E n)} (_hA : IsCompact A) (hfin : H m A < ∞)
    {δ : ℝ} (hd : 0 < δ) (V : G n (n - m)) :
    H m (perpProj V '' {x : E n |
      limsup (fun s : ℝ => ⨆ r ∈ Set.Ioo (0 : ℝ) δ,
        (H m).restrict A (ball x r ∩ X x V s) / ENNReal.ofReal (r*s) ^ m)
        (𝓝[>] 0) = ∞}) = 0 := by
  let Q := (planeSubspace V)ᗮ
  have hQ : Module.finrank ℝ Q = m := by
    have h := (planeSubspace V).finrank_add_finrank_orthogonal
    rw [show Module.finrank ℝ (planeSubspace V) = n - m from V.property.2,
      finrank_euclideanSpace_fin] at h
    unfold Q
    omega
  let e : Q ≃ₗᵢ[ℝ] E m := ((stdOrthonormalBasis ℝ Q).reindex (finCongr hQ)).repr
  let f := (Q.subtypeₗᵢ.comp e.symm.toLinearIsometry).toAffineIsometry
  let p : E n → E m := fun x => e (Q.orthogonalProjectionOnto x)
  have hp : Continuous p := e.continuous.comp Q.orthogonalProjectionOnto.continuous
  have hcomp : (⇑(perpProj V)) = f ∘ p := by
    funext x
    rw [plane_perp_projection, Submodule.starProjection_apply]
    change (Q.orthogonalProjectionOnto x : E n) =
      (e.symm (e (Q.orthogonalProjectionOnto x)) : E n)
    rw [e.symm_apply_apply]
  have he (y x : E n) : dist (p y) (p x) = ‖perpProj V (y - x)‖ := by
    rw [map_sub, ← dist_eq_norm, hcomp, Function.comp_apply, Function.comp_apply,
      f.isometry.dist_eq]
  have : IsFiniteMeasure ((H m).restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [hcomp, Set.image_comp, H_affineIsometry_image, lebesgueVolume_apply]
  exact projected_null _ hd V p hp he _ (fun _ hx => hx)

end A056
