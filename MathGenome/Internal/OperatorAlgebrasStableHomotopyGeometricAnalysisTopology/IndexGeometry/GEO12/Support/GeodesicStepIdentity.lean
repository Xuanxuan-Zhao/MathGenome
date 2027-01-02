import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GeodesicStepIdentity
import Mathlib.Tactic.Ring

open MeasureTheory IndexGeometry.GEO12.SupportDistribution

namespace IndexGeometry.GEO12.GeodesicStepIdentity

private theorem productIntegral {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f h : X → ℝ} (hf : Integrable f ν)
    (hh : Integrable h ν) (hfh : Integrable (fun x => f x * h x) ν) (a b s : ℝ) :
    (∫ x, (s⁻¹ * (f x - a)) * (s⁻¹ * (h x - b)) ∂ν) =
      (s⁻¹)^2 * ((∫ x, f x * h x ∂ν) - a * (∫ x, h x ∂ν) -
        b * (∫ x, f x ∂ν) + a * b) := by
  have e (x : X) : (s⁻¹ * (f x - a)) * (s⁻¹ * (h x - b)) =
      (s⁻¹)^2 * (f x * h x - a * h x - b * f x + a * b) := by ring
  simp_rw [e]
  rw [integral_const_mul, integral_add ((hfh.sub' (hh.const_mul a)).sub' (hf.const_mul b))
    (integrable_const _), integral_sub (hfh.sub' (hh.const_mul a)) (hf.const_mul b),
    integral_sub hfh (hh.const_mul a), integral_const_mul, integral_const_mul]
  simp

private theorem centralIntegral {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f h : X → ℝ} (hf : Integrable f ν)
    (hh : Integrable h ν) (a r : ℝ) :
    (∫ x, (f x + h x - 2 * a) / r^2 ∂ν) =
      ((∫ x, f x ∂ν) + (∫ x, h x ∂ν) - 2 * a) / r^2 := by
  rw [integral_div, integral_sub (show Integrable (fun x => f x + h x) ν from hf.add hh) (integrable_const _), integral_add hf hh]
  simp

theorem finiteStep :
  ∀ {m n : ℕ} (g : MetricField m n) (P : Flow m n) (u φ : Domain m n → ℝ)
    (K : Set (Domain m n)) (r : ℝ) (μ : Domain m n → Measure (V n))
    (V₀ : Domain m n → V n → V n),
  MeasurableSet K → r ≠ 0 →
  (∀ z ∈ K, IsProbabilityMeasure (μ z)) →
  (∀ z ∈ K, ∀ F, angular g z F = ∫ x, F (V₀ z x) ∂μ z) →
  IntegrableOn (fun z => u z * φ z * density g z) K →
  (∀ s : ℝ, s = r ∨ s = -r →
    (∀ z ∈ K,
      Integrable (fun x => u (z.1,(P z (V₀ z x) s).1)) (μ z) ∧
      Integrable (fun x => φ (z.1,(P z (V₀ z x) s).1)) (μ z) ∧
      Integrable (fun x => (u * φ) (z.1,(P z (V₀ z x) s).1)) (μ z)) ∧
    IntegrableOn (fun z => avg g P s (u * φ) z * density g z) K ∧
    IntegrableOn (fun z => u z * avg g P s φ z * density g z) K ∧
    IntegrableOn (fun z => φ z * avg g P s u z * density g z) K ∧
    (∫ z in K, avg g P s (u * φ) z * density g z) =
      (∫ z in K, u z * φ z * density g z) ∧
    (∫ z in K, u z * avg g P s φ z * density g z) =
      (∫ z in K, φ z * avg g P s u z * density g z)) →
  let J := fun s : ℝ => ∫ z in K, (n : ℝ) * angular g z (fun v =>
    (s⁻¹ * (u (z.1,(P z v s).1) - u z)) *
    (s⁻¹ * (φ (z.1,(P z v s).1) - φ z))) * density g z
  (∫ z in K, (n : ℝ) * angular g z (fun v =>
    (u (z.1,(P z v r).1) + u (z.1,(P z v (-r)).1) - 2 * u z) / r^2) *
    (φ z * density g z)) = -(J r + J (-r)) / 2 := by
  intro m n g P u φ K r μ V₀ hK _hr hp ha hc hs J
  let C := fun z => u z * φ z * density g z
  let B := fun s z => φ z * avg g P s u z * density g z
  have energy (s : ℝ) (h : s = r ∨ s = -r) :
      J s = (n : ℝ) * (s⁻¹)^2 *
        (2 * (∫ z in K, C z) - 2 * (∫ z in K, B s z)) := by
    obtain ⟨hf,hd,he,hb,hdc,heb⟩ := hs s h
    let D := fun z => avg g P s (u * φ) z * density g z
    let E := fun z => u z * avg g P s φ z * density g z
    change Integrable D (volume.restrict K) at hd
    change Integrable E (volume.restrict K) at he
    change Integrable (B s) (volume.restrict K) at hb
    change Integrable C (volume.restrict K) at hc
    change (∫ z in K, D z) = ∫ z in K, C z at hdc
    change (∫ z in K, E z) = ∫ z in K, B s z at heb
    calc
      J s = ∫ z in K, (n : ℝ) * (s⁻¹)^2 * (D z - E z - B s z + C z) := by
        apply setIntegral_congr_fun hK
        intro z hz
        let := hp z hz
        obtain ⟨hu,hφ,huφ⟩ := hf z hz
        dsimp only [D,E,B,C,avg]
        simp only [ha z hz, Pi.mul_apply]
        rw [productIntegral hu hφ huφ]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_add ((hd.sub' he).sub' hb) hc,
          integral_sub (hd.sub' he) hb, integral_sub hd he, hdc, heb]
        ring
  have hplus := hs r (.inl rfl)
  have hminus := hs (-r) (.inr rfl)
  have hb : Integrable (fun z => B r z + B (-r) z) (volume.restrict K) :=
    Integrable.add hplus.2.2.2.1 hminus.2.2.2.1
  change Integrable C (volume.restrict K) at hc
  refine Eq.trans (b := ∫ z in K, (n : ℝ) / r^2 *
      (B r z + B (-r) z - 2 * C z)) ?_ ?_
  · apply setIntegral_congr_fun hK
    intro z hz
    let := hp z hz
    dsimp only [B,C,avg]
    simp only [ha z hz]
    rw [centralIntegral (hplus.1 z hz).1 (hminus.1 z hz).1]
    ring
  · have hpB : Integrable (B r) (volume.restrict K) := hplus.2.2.2.1
    have hmB : Integrable (B (-r)) (volume.restrict K) := hminus.2.2.2.1
    rw [integral_const_mul, integral_sub hb (hc.const_mul 2), integral_add hpB hmB,
      integral_const_mul, energy r (.inl rfl), energy (-r) (.inr rfl), inv_neg]
    simp only [div_eq_mul_inv, inv_pow]
    ring

end IndexGeometry.GEO12.GeodesicStepIdentity
