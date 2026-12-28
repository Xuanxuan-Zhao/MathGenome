import Mathlib.MeasureTheory.Function.L2Space
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassScaling
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MassEnergy
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
open FourVolumeAnalysis.AN17.MassEnergy.Spec
open scoped ENNReal
namespace FourVolumeAnalysis.AN17.MassScaling

variable {d : ℕ} {r : ℝ}

private theorem topMeasure (d : ℕ) :
    domainMeasure (⊤ : Opens (Domain d)) = volume :=
  Measure.restrict_univ

private def A (r : ℝ) (y x : Domain d) := r • (x - y)

private theorem qmp (hr : 0 < r) (y : Domain d) :
    QuasiMeasurePreserving (A r y) volume volume := by
  unfold A
  simpa only [A, Function.comp_def, sub_eq_add_neg] using
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Domain d)) hr.ne').comp
      (measurePreserving_add_right volume (-y)).quasiMeasurePreserving

private theorem changeVar (hr : 0 < r) (y : Domain d) (f : Domain d → ℝ) :
    (∫ x, f (A r y x)) = (r ^ d)⁻¹ * ∫ x, f x := by
  unfold A
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun x => f (r • x)) (-y),
    Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le)]
  simp [Domain, P102.U4.Space]

private abbrev Field (d : ℕ) (E : Type) [NormedAddCommGroup E] :=
  Lp E Exponent.two.ennreal (domainMeasure (⊤ : Opens (Domain d)))

private theorem pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : 0 < r) (y : Domain d) (c : ℝ) (f : Field d E) :
    ∃ g : Field d E, ∀ᵐ x ∂volume, g x = c • f (A r y x) := by
  have hf := Lp.memLp f
  simp only [topMeasure] at hf
  have h : MemLp (⇑f) Exponent.two.ennreal
      (Measure.map (fun x : Domain d => r • x) volume) := by
    rw [Measure.map_addHaar_smul volume hr.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hg : MemLp (fun x => c • f (A r y x)) Exponent.two.ennreal
      (domainMeasure (⊤ : Opens (Domain d))) := by
    simp only [topMeasure]
    simp_rw [A, sub_eq_add_neg]
    exact ((h.comp_of_map (measurable_const_smul r).aemeasurable).comp_measurePreserving
      (measurePreserving_add_right volume (-y))).const_smul c
  refine ⟨hg.toLp _, ?_⟩
  have hh := hg.coeFn_toLp
  simp only [topMeasure] at hh
  exact hh

private theorem squareAux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 2) {μ : Measure (Domain d)} (f : Lp E p μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  subst p
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem square {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Field d E) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [squareAux (by norm_num [Exponent.two, Exponent.ennreal]) f]
  simp only [topMeasure]

private abbrev Test (d : ℕ) := P102.U4.TestSpace ℝ (⊤ : Opens (Domain d))
private abbrev D (j : Fin d) := P102.U4.testPartialWord (𝕜 := ℝ)
  (⊤ : Opens (Domain d)) [j]

private theorem pairing {ι : Type} [Fintype ι] (i : ι)
    (f : Field d (EuclideanSpace ℝ ι)) (φ : Test d) :
    P102.U4.lpTestPairing ⊤ Exponent.two.ennreal φ (coordinateLp ⊤ Exponent.two i f) =
      ∫ x, f x i * φ x := by
  rw [P102.U4.lpTestPairing_eq_integral]
  simp only [Opens.coe_top, Measure.restrict_univ]
  have h := coordinateLp_ae ⊤ Exponent.two i f
  simp only [topMeasure] at h
  exact integral_congr_ae (h.mono fun x hx => congrArg (· * φ x) hx)

private theorem weak (z : GraphAmbient (⊤ : Opens (Domain d)) 1 Exponent.two) :
    z ∈ weakDerivativeGraph ⊤ 1 Exponent.two ↔
    ∀ (i : Fin 1) (j : Fin d) (φ : Test d),
      (∫ x, graphGradient ⊤ 1 Exponent.two z x (i,j) * φ x) +
      (∫ x, graphValue ⊤ 1 Exponent.two z x i * D j φ x) = 0 := by
  simp only [weakDerivativeGraph, Submodule.mem_iInf, LinearMap.mem_ker,
    derivativeEquation, ContinuousLinearMap.coe_coe, add_apply,
    ContinuousLinearMap.comp_apply, pairing, D]

private theorem inverseTest (hr : 0 < r) (y : Domain d) (φ : Test d) (j : Fin d) :
    ∃ ψ : Test d, ∀ x, ψ (A r y x) = φ x ∧ r * D j ψ (A r y x) = D j φ x := by
  let B : Domain d → Domain d := fun z => r⁻¹ • z + y
  have hc : HasCompactSupport (φ ∘ B) :=
    φ.hasCompactSupport.comp_homeomorph
      ((Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit).trans
        (Homeomorph.addRight y))
  let ψ : Test d := ⟨φ ∘ B, φ.contDiff.comp (by unfold B; fun_prop), hc, Set.subset_univ _⟩
  refine ⟨ψ, fun x => ?_⟩
  have hx : B (A r y x) = x := by simp [B, A, inv_smul_smul₀ hr.ne']
  refine ⟨congrArg φ hx, ?_⟩
  have hB : HasFDerivAt B (r⁻¹ • ContinuousLinearMap.id ℝ (Domain d)) (A r y x) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (A r y x)).const_smul r⁻¹).add_const y
  have hφ := (φ.contDiff.differentiable (by simp) (B (A r y x))).hasFDerivAt
  have hψ := (hφ.comp (A r y x) hB).fderiv
  have he (f : Test d) : ⇑(D j f) =
      fun z => fderiv ℝ f z (P102.U4.coordinateVector d j) :=
    P102.U4.testPartialWord_coe ⊤ [j] f
  rw [he, he]
  change r * fderiv ℝ (φ ∘ B) (A r y x) _ = _
  rw [hψ, hx]
  simp [mul_inv_cancel_left₀ hr.ne']

private theorem transport (hr : 0 < r) (y : Domain d) (c : ℝ) (f g : Domain d → ℝ)
    (h : ∀ᵐ x ∂volume, g x = c * f (A r y x)) :
    (∫ x, g x) = c * ((r ^ d)⁻¹ * ∫ x, f x) := by
  rw [← changeVar hr y f, ← integral_const_mul]
  exact integral_congr_ae h

private abbrev V (u : Space d) := value ⊤ 1 Exponent.two u
private abbrev G (u : Space d) := gradient ⊤ 1 Exponent.two u

private theorem transform (hr : 0 < r) (y : Domain d) (c : ℝ) (u : Space d) :
    ∃ v : Space d, (∀ᵐ x ∂volume, V v x = c • V u (A r y x)) ∧
      (∀ᵐ x ∂volume, G v x = (c * r) • G u (A r y x)) := by
  obtain ⟨f, hf⟩ := pull hr y c (V u)
  obtain ⟨g, hg⟩ := pull hr y (c*r) (G u)
  refine ⟨⟨WithLp.toLp _ (f,g), (weak _).mpr ?_⟩, hf, hg⟩
  intro i j φ
  obtain ⟨ψ, hψ⟩ := inverseTest hr y φ j
  change (∫ x, g x (i,j) * φ x) + (∫ x, f x i * D j φ x) = 0
  have h₁ := transport hr y (c*r) (fun z => G u z (i,j) * ψ z)
    (fun x => g x (i,j) * φ x) (by
      filter_upwards [hg] with x hx
      rw [hx, (hψ x).1]
      simp [mul_assoc])
  have h₂ := transport hr y (c*r) (fun z => V u z i * D j ψ z)
    (fun x => f x i * D j φ x) (by
      filter_upwards [hf] with x hx
      rw [hx, ← (hψ x).2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring)
  have hu : (∫ z, G u z (i,j) * ψ z) + (∫ z, V u z i * D j ψ z) = 0 :=
    (weak _).mp u.property i j ψ
  rw [h₁, h₂, ← mul_add, ← mul_add, hu, mul_zero, mul_zero]

private theorem squareScale {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hr : 0 < r) (y : Domain d) (c : ℝ) (f g : Field d E)
    (h : ∀ᵐ x ∂volume, g x = c • f (A r y x)) :
    ‖g‖ ^ 2 = c ^ 2 * ((r ^ d)⁻¹ * ‖f‖ ^ 2) := by
  rw [square, square]
  apply transport hr y
  filter_upwards [h] with x hx
  rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem powerScale (hr : 0 < r) (y : Domain d) (u v : Space d)
    (h : ∀ᵐ x ∂volume, V v x = r ^ ((d : ℝ) / 2) • V u (A r y x)) (p : ℝ) :
    (∫ x, ‖V v x‖ ^ p) =
      r ^ ((d : ℝ) * (p - 2) / 2) * ∫ x, ‖V u x‖ ^ p := by
  have hc : 0 < r ^ ((d : ℝ) / 2) := by positivity
  have he : r ^ ((d : ℝ) * (p - 2) / 2) = (r ^ ((d : ℝ) / 2)) ^ p * (r ^ d)⁻¹ := by
    rw [show (d : ℝ) * (p - 2) / 2 = d / 2 * p - d by ring,
      Real.rpow_sub hr, Real.rpow_mul hr.le, Real.rpow_natCast, div_eq_mul_inv]
  rw [he, mul_assoc]
  apply transport hr y
  filter_upwards [h] with x hx
  rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _)]

private theorem undo {s c b : ℝ} {y z : Domain d} (hs : 0 < s)
    (hb : b * c = 1) (ha : ∀ x, A r y (A s z x) = x)
    {T U : Space d → Space d}
    (ht : ∀ u, ∀ᵐ x ∂volume, V (T u) x = c • V u (A r y x))
    (hu : ∀ u, ∀ᵐ x ∂volume, V (U u) x = b • V u (A s z x)) :
    Function.LeftInverse U T := by
  intro u
  apply value_injective ⊤ Exponent.two
  apply Lp.ext
  simp only [topMeasure]
  filter_upwards [hu (T u), (qmp hs z).ae (ht u)] with x hx hx'
  change V (U (T u)) x = V u x
  change V (T u) (A s z x) = _ at hx'
  rw [hx, hx', smul_smul, hb, one_smul, ha]

theorem scaling : Spec.Scaling := by
  intro d inst r hr y
  let c := r ^ ((d : ℝ) / 2)
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c ^ 2 = r ^ d := by
    unfold c
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  let z := -(r • y)
  choose T ht hg using transform hr y c
  choose U hu _ using transform (inv_pos.mpr hr) z c⁻¹
  have h₁ : Function.LeftInverse U T := by
    refine undo (inv_pos.mpr hr) (inv_mul_cancel₀ hc.ne') ?_ ht hu
    intro x
    simp [A, z, smul_sub, smul_inv_smul₀ hr.ne']
  have h₂ : Function.LeftInverse T U := by
    refine undo hr (mul_inv_cancel₀ hc.ne') ?_ hu ht
    intro x
    simp [A, z, smul_sub, inv_smul_smul₀ hr.ne']
  refine ⟨⟨T, U, h₁, h₂⟩, fun u => ⟨ht u, hg u, ?_, ?_, powerScale hr y u (T u) (ht u)⟩⟩
  · change ‖V (T u)‖ ^ 2 = ‖V u‖ ^ 2
    rw [squareScale hr y c _ _ (ht u), hc2, mul_inv_cancel_left₀ (pow_ne_zero d hr.ne')]
  · change ‖G (T u)‖ ^ 2 = r ^ 2 * ‖G u‖ ^ 2
    rw [squareScale hr y (c*r) _ _ (hg u), mul_pow, hc2, mul_comm (r ^ d),
      mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero d hr.ne')]

theorem translation : Spec.Translation := by
  intro d inst y
  obtain ⟨T, h⟩ := scaling 1 one_pos y
  refine ⟨T, fun u => ?_⟩
  obtain ⟨hv, hg, hm, hs, hp⟩ := h u
  simp only [Real.one_rpow, one_smul, one_mul, one_pow] at hv hg hs hp
  refine ⟨hv, hg, hm, hs, hp, fun p _ => ?_⟩
  unfold EnergyValue
  rw [hs, hp p]

end FourVolumeAnalysis.AN17.MassScaling
