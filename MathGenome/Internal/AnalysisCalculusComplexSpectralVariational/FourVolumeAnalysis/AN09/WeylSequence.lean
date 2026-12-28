import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WeylSequence
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmLocal

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure Filter
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem selectUnit (V : Submodule ℂ H) (hV : ¬ FiniteDimensional ℂ V)
    (n : ℕ) (p : Fin n → H) :
    ∃ x : H, x ∈ V ∧ ‖x‖ = 1 ∧ ∀ i, ⟪p i, x⟫_ℂ = 0 := by
  let L : V →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi fun i => (innerSL ℂ (p i)).toLinearMap.comp V.subtype
  have hk : L.ker ≠ ⊥ := fun h => hV (FiniteDimensional.of_injective L
    (LinearMap.ker_eq_bot.mp h))
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hn' : (x : H) ≠ 0 := fun he => hn (Subtype.ext he)
  refine ⟨((‖(x : H)‖ : ℂ)⁻¹) • (x : H), V.smul_mem _ x.property,
    norm_smul_inv_norm (𝕜 := ℂ) hn', fun i => ?_⟩
  have hz : ⟪p i, (x : H)⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hx) i
  rw [inner_smul_right, hz, mul_zero]

private def successive (step : ∀ n : ℕ, (Fin n → H) → H) (n : ℕ) : H :=
  step n (fun i => successive step i.val)
termination_by n
decreasing_by exact i.isLt

private theorem selectOrthonormal (V : ℕ → Submodule ℂ H)
    (hV : ∀ n, ¬ FiniteDimensional ℂ (V n)) :
    ∃ x : ℕ → H, (∀ n, x n ∈ V n) ∧ Orthonormal ℂ x := by
  choose step hs using fun n => selectUnit (V n) (hV n) n
  let x := successive step
  have h (n : ℕ) : x n ∈ V n ∧ ‖x n‖ = 1 ∧ ∀ i : Fin n, ⟪x i, x n⟫_ℂ = 0 := by
    have he : x n = step n (fun i => x i) := by
      unfold x
      rw [successive]
    rw [he]
    exact hs n _
  refine ⟨x, fun n => (h n).1, fun n => (h n).2.1, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact (h j).2.2 ⟨i, hl⟩
  · exact inner_eq_zero_symm.mp ((h i).2.2 ⟨j, hl⟩)

private theorem weakNull {x : ℕ → H} (hx : Orthonormal ℂ x) (y : H) :
    Tendsto (fun n => ⟪y, x n⟫_ℂ) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, norm_inner_symm (x _) y]
    using (hx.inner_products_summable y).tendsto_atTop_zero.sqrt

variable [CompleteSpace H]

private theorem finiteImage (T : H →L[ℂ] H) [FiniteDimensional ℂ T.range]
    (x : ℕ → H) (hx : ∀ y, Tendsto (fun n => ⟪y, x n⟫_ℂ) atTop (nhds 0)) :
    Tendsto (fun n => T (x n)) atTop (nhds 0) := by
  let b := stdOrthonormalBasis ℂ T.range
  let v (n : ℕ) : T.range := ⟨T (x n), x n, rfl⟩
  have ht : Tendsto v atTop (nhds 0) := by
    have hi (i) : Tendsto (fun n => b.repr (v n) i • b i) atTop (nhds (0 : T.range)) := by
      have hh := hx (T.adjoint (b i))
      simp only [ContinuousLinearMap.adjoint_inner_left] at hh
      simp only [OrthonormalBasis.repr_apply_apply]
      change Tendsto (fun n => ⟪b i, v n⟫_ℂ) atTop (nhds 0) at hh
      simpa only [zero_smul] using hh.smul_const (b i)
    simpa only [b.sum_repr, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => hi i))
  exact (continuous_subtype_val.tendsto _).comp ht

open SpectralRepresentation BorelNormSpectrum
variable {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)

private theorem interval_iff (a r t : ℝ) :
    t ∈ Set.Ioo (a-r) (a+r) ↔ ‖(t : ℂ) - a‖ < r := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, Set.mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem localizedUnit (a r : ℝ) (hr : 0 < r) (x : H)
    (hx : x ∈ (E (Set.Ioo (a-r) (a+r))).range) (hn : ‖x‖ = 1) :
    ∃ y : (measurableIntegral C Complex.ofReal).domain, (y : H) = x ∧
      ‖measurableIntegral C Complex.ofReal y - (a : ℂ) • x‖ ≤ r := by
  classical
  let B := Set.Ioo (a-r) (a+r)
  have hB : MeasurableSet B := measurableSet_Ioo
  have hp : E B x = x := by
    obtain ⟨w, rfl⟩ := hx
    change (E B * E B) w = E B w
    rw [E.inter B B hB hB, Set.inter_self]
  have hb (t : ℝ) (ht : t ∈ B) : ‖(t : ℂ)‖ ≤ ‖(a : ℂ)‖ + r := by
    linarith [norm_sub_norm_le (t : ℂ) (a : ℂ), (interval_iff a r t).mp ht]
  let g := B.indicator (fun t : ℝ => (t : ℂ) - a)
  have hgb (t : ℝ) : ‖g t‖ ≤ r := by
    by_cases ht : t ∈ B
    · simpa [g, ht] using ((interval_iff a r t).mp ht).le
    · simp [g, ht, hr.le]
  have hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g :=
    ⟨(Complex.measurable_ofReal.sub measurable_const).indicator hB, r, hgb⟩
  have he : B.indicator Complex.ofReal = (a : ℂ) • B.indicator (fun _ => 1) + g := by
    funext t
    by_cases ht : t ∈ B <;> simp [g, ht]
  have h1 := bounded_indicator B hB (bounded_const 1)
  have hh := localized_graph C Complex.measurable_ofReal hB hb x
  rw [hp, he, C.add _ _ (h1.smul (a : ℂ)) hg, C.smul _ _ h1,
    SpectralRepresentation.integral_indicator_one C B hB] at hh
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).mp hh
  refine ⟨y, hy, ?_⟩
  change measurableIntegral C Complex.ofReal y = (a : ℂ) • E B x + C.integral g x at hy'
  rw [hy', hp, add_sub_cancel_left]
  exact ((C.integral g).le_opNorm x).trans (by rw [hn, mul_one]; exact C.bound g r hg hr.le hgb)

/-- The reciprocal multiplier off the open interval recovers the complementary
component of any domain vector from its residual. -/
private theorem recoverComplement (a r : ℝ) (hr : 0 < r) :
    ∃ T : H →L[ℂ] H, ∀ x : (measurableIntegral C Complex.ofReal).domain,
      E (Set.Ioo (a-r) (a+r)) x +
        T (measurableIntegral C Complex.ofReal x - (a : ℂ) • (x : H)) = (x : H) := by
  classical
  let B := Set.Ioo (a-r) (a+r)
  have hB : MeasurableSet B := measurableSet_Ioo
  let g := Bᶜ.indicator (fun t : ℝ => ((t : ℂ) - a)⁻¹)
  let k := Bᶜ.indicator (fun _ => (1 : ℂ))
  have hd (t : ℝ) (ht : t ∉ B) : r ≤ ‖(t : ℂ) - a‖ :=
    le_of_not_gt fun h => ht ((interval_iff a r t).mpr h)
  have hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g := by
    refine ⟨(Complex.measurable_ofReal.sub measurable_const).inv.indicator hB.compl, r⁻¹, ?_⟩
    intro t
    by_cases ht : t ∈ B
    · simp [g, ht, hr.le]
    · simpa [g, ht, norm_inv] using inv_anti₀ hr (hd t ht)
  have hk : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable k :=
    bounded_indicator _ hB.compl (bounded_const 1)
  have he : Complex.ofReal * g = (a : ℂ) • g + k := by
    funext t
    by_cases ht : t ∈ B
    · simp [g, k, ht]
    · have hne : (t : ℂ) - a ≠ 0 := norm_pos_iff.mp (hr.trans_le (hd t ht))
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        g, k, Set.indicator_of_mem (Set.mem_compl ht)]
      field_simp
      ring
  have hp : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (Complex.ofReal * g) := by
    rw [he]
    exact (hg.smul (a : ℂ)).add hk
  have hi : C.integral k = 1 - E B := by
    have h : k = (fun _ => (1 : ℂ)) - B.indicator (fun _ => 1) := by
      funext t
      by_cases ht : t ∈ B <;> simp [k, ht]
    rw [h, C.sub _ _ (bounded_const 1) (bounded_indicator _ hB (bounded_const 1)),
      C.one, SpectralRepresentation.integral_indicator_one C _ hB]
  refine ⟨C.integral g, fun x => ?_⟩
  rw [map_sub, map_smul, bounded_product_commutes C Complex.measurable_ofReal hg hp x,
    he, C.add _ _ (hg.smul (a : ℂ)) hk, C.smul _ _ hg, hi]
  change E B x + ((a : ℂ) • C.integral g x + ((x : H) - E B x) -
    (a : ℂ) • C.integral g x) = _
  abel

theorem weylSequence : WeylSequenceSpec.criterion.{u} := by
  intro H _ _ _ A hA
  have ha : A.adjoint = A := hA.2.symm
  have hc : A.IsClosed := ha ▸ (LinearPMap.adjoint_isClosed (T := A) hA.1)
  constructor
  · obtain ⟨⟨F, D, hD, _⟩, _⟩ := selfadjoint_spectral H A hA.1 hc ha
    exact ⟨F, ((realizationLaws F).2 D |>.2.2 Complex.ofReal
      Complex.measurable_ofReal).symm.trans hD⟩
  intro E he a
  obtain ⟨⟨D⟩, hD⟩ := realizationLaws E
  have hd := ((hD D).2.2 Complex.ofReal Complex.measurable_ofReal).trans he
  rw [← hd]
  constructor
  · intro hinf
    let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
    have hr (n : ℕ) : 0 < r n := by unfold r; positivity
    obtain ⟨x, hx, ho⟩ := selectOrthonormal
      (fun n => (E (Set.Ioo (a-r n) (a+r n))).range) (fun n => hinf _ (hr n))
    choose y hy hb using fun n => localizedUnit D a (r n) (hr n) (x n) (hx n) (ho.1 n)
    refine ⟨y, fun n => (congrArg norm (hy n)).trans (ho.1 n), ?_, ?_⟩
    · intro z
      simp_rw [hy]
      exact weakNull ho z
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [hy n]; exact hb n)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · rintro ⟨x, hn, hw, ht⟩ r hr hf
    obtain ⟨T, hT⟩ := recoverComplement D a r hr
    have hp := finiteImage (E (Set.Ioo (a-r) (a+r))) (fun n => (x n : H)) hw
    have hz : Tendsto (fun n => (x n : H)) atTop (nhds 0) := by
      have h := hp.add ((T.continuous.tendsto _).comp ht)
      rw [map_zero, add_zero] at h
      exact h.congr (fun n => hT (x n))
    have h := hz.norm
    simp only [hn, norm_zero] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end FourVolumeAnalysis.AN09
