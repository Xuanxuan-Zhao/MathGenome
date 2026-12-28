import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.SemigroupGap
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.DiagonalPvm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_09
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.PointSpectralMapping
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.Semigroups ExpandedFA.Semigroups.Stone
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem ExpandedFA.SpectralMeasure
open Filter Topology
namespace FourVolumeAnalysis.AN09
open SemigroupGapSpec PVMSpec

private lemma reciprocal (n : ℕ+) : 0 < 1 / (n.val : ℝ) ∧ 1 / (n.val : ℝ) ≤ 1 := by
  have h : (1 : ℝ) ≤ n.val := by exact_mod_cast n.pos
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h |>.trans (by norm_num)⟩

private lemma growth (n : ℕ+) : (n.val : ℝ) ≤ ‖q n‖ := by
  rw [q, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  nlinarith [Real.pi_gt_three, (reciprocal n).2, Nat.cast_nonneg (α := ℝ) n.val]

private lemma phase (n : ℕ+) :
    Complex.exp (Complex.I * q n) =
      Complex.exp (((Real.pi - 1 / (n.val : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [show Complex.I * q n = n.val * (2 * Real.pi * Complex.I) +
      ((Real.pi - 1 / (n.val : ℝ) : ℝ) : ℂ) * Complex.I by
        unfold q
        push_cast
        ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma omitted (n : ℕ+) : Complex.exp (Complex.I * q n) ≠ -1 := by
  rw [phase]
  intro h
  have hi := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.one_im, neg_zero] at hi
  obtain ⟨ha,hb⟩ := reciprocal n
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three])
    (by linarith) : 0 < Real.sin (Real.pi - 1 / (n.val : ℝ))).ne' hi

private lemma approach :
    Tendsto (fun n => Complex.exp (Complex.I * q n)) atTop (𝓝 (-1)) := by
  have h : Tendsto (fun n : ℕ+ => 1 / (n.val : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop
  simp_rw [phase]
  simpa only [Function.comp_def, sub_zero, Complex.exp_pi_mul_I] using
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := Real.pi)).sub h)).mul_const Complex.I).cexp

private lemma unit_norm (n : ℕ+) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num), norm_one]

private lemma approximate (T : SeqHilbert →L[ℂ] SeqHilbert)
    (h : Tendsto (fun n => ‖T (e n) + e n‖) atTop (𝓝 0)) :
    (-1 : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have he (n : ℕ+) : (u : SeqHilbert →L[ℂ] SeqHilbert) (e n) = -(T (e n) + e n) := by
    rw [hu, map_neg, map_one]
    simp [sub_eq_add_neg, add_comm]
  have ht : Tendsto (fun n => (u : SeqHilbert →L[ℂ] SeqHilbert) (e n)) atTop (𝓝 0) := by
    simp_rw [he]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr h).neg
  have hi := ((u⁻¹ : (SeqHilbert →L[ℂ] SeqHilbert)ˣ) :
    SeqHilbert →L[ℂ] SeqHilbert).continuous.tendsto 0
  have hn := (hi.comp ht).norm
  simp only [Function.comp_def, ← mul_apply_eq_comp, Units.inv_mul,
    one_apply_eq_self, unit_norm, map_zero, norm_zero] at hn
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn)

private lemma image_coord (E : ProjectionValuedMeasure ℕ+ SeqHilbert) (f : ℕ+ → ℂ) :
    pvmIntegralValue (pvmImage E f (measurable_of_countable f)) id = pvmIntegralValue E f :=
  ((pvmImageLaws E f (measurable_of_countable f)).2.2.1 id measurable_id).1

private lemma diagonal_spectrum (E : ProjectionValuedMeasure ℕ+ SeqHilbert)
    (hm : ∀ B x n, E B x n = B.indicator (⇑x) n)
    (f : ℕ+ → ℂ) (hf : ∀ n, (n.val : ℝ) ≤ ‖f n‖) :
    operatorSpectrum (pvmIntegralValue E f) = Set.range f := by
  let G := pvmImage E f (measurable_of_countable f)
  have hg : pvmIntegralValue G id = pvmIntegralValue E f := image_coord E f
  have hn := (coordinateIntegralNormal G).1
  rw [hg] at hn
  have hr := normalSpectralRepresentation _ hn
  have hu := hr.2.2.1 G hg
  rw [← hr.2.2.2.1]
  ext z
  constructor
  · intro hz
    by_contra h
    obtain ⟨k,hk⟩ := exists_nat_gt ‖z‖
    let B := PNat.val ⁻¹' Set.Iic k
    have hb : B.Finite := (Set.finite_Iic k).preimage PNat.coe_injective.injOn
    let V := {w : ℂ | ‖w‖ < k} ∩ (f '' B)ᶜ
    have hv : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter
      (hb.image f).isClosed.isOpen_compl
    have hzv : z ∈ V := ⟨hk, fun ⟨n,_,he⟩ => h ⟨n,he⟩⟩
    apply hz V hv hzv
    rw [hu V hv.measurableSet]
    change E (f ⁻¹' V) = 0
    have hem : f ⁻¹' V = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro n hn'
      have hlt : (n.val : ℝ) < k := (hf n).trans_lt hn'.1
      exact hn'.2 ⟨n, show n.val ≤ k by exact_mod_cast hlt.le, rfl⟩
    rw [hem, E.map_empty]
  · rintro ⟨n,rfl⟩ V hv hvn he
    rw [hu V hv.measurableSet] at he
    change E (f ⁻¹' V) = 0 at he
    have hh := hm (f ⁻¹' V) (e n) n
    rw [he, Set.indicator_of_mem (show n ∈ f ⁻¹' V from hvn)] at hh
    simp [e, lp.single_apply] at hh

private lemma orbit_limit (T : C0Semigroup ℂ SeqHilbert)
    (Q : Operator ℂ SeqHilbert SeqHilbert)
    (hd : ∀ x : SeqHilbert, x ∈ Q.domain ↔ Summable (fun n => ‖q n‖ ^ 2 * ‖x n‖ ^ 2))
    (ha : ∀ (x : Q.domain) (n : ℕ+), Q x n = q n * x.val n)
    (hg : generator T = Complex.I • Q) :
    Tendsto (fun n => ‖T.operators 1 (e n) + e n‖) atTop (𝓝 0) := by
  have ho (n : ℕ+) : T.operators 1 (e n) = Complex.exp (Complex.I * q n) • e n := by
    have hd' : e n ∈ Q.domain := by
      apply (hd _).mpr
      apply summable_of_ne_finset_zero (s := {n})
      intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [e, lp.single_apply, hi]
    have he : Q ⟨e n, hd'⟩ = q n • e n := by
      apply lp.ext
      funext i
      rw [ha]
      by_cases h : i = n
      · subst i
        simp
      simp [e, lp.single_apply, h]
    have hx : ∃ x : (generator T).domain,
        x.val = e n ∧ generator T x = (Complex.I * q n) • x.val := by
      rw [hg]
      refine ⟨⟨e n,hd'⟩, rfl, ?_⟩
      rw [LinearPMap.smul_apply, mul_smul]
      exact congrArg (Complex.I • ·) he
    obtain ⟨x,hx,hax⟩ := hx
    simpa [hx] using PointSpectralMapping.eigenvector_orbit T (Complex.I * q n) x hax 1
  have hh (n : ℕ+) : ‖T.operators 1 (e n) + e n‖ = ‖Complex.exp (Complex.I * q n) + 1‖ := by
    rw [ho, ← show (Complex.exp (Complex.I * q n) + 1) • e n =
      Complex.exp (Complex.I * q n) • e n + e n by rw [add_smul, one_smul],
      norm_smul, unit_norm, mul_one]
  simp_rw [hh]
  simpa using (approach.add_const 1).norm

theorem semigroupGap : SemigroupGapSpec.gap := by
  obtain ⟨E,hm,_,hd⟩ := diagonalPvm
  let Q := pvmIntegralValue E q
  let G := pvmImage E q (measurable_of_countable q)
  have hg : pvmIntegralValue G id = Q := image_coord E q
  have hreal : G {z | z.im ≠ 0} = 0 := by
    change E (q ⁻¹' {z | z.im ≠ 0}) = 0
    have hem : q ⁻¹' {z | z.im ≠ 0} = ∅ := by
      ext n
      simp [q]
    rw [hem, E.map_empty]
  obtain ⟨hn,hs⟩ := coordinateIntegralNormal G
  specialize hs hreal
  rw [hg] at hn hs
  have hspec : operatorSpectrum Q = Set.range q := diagonal_spectrum E hm q growth
  obtain ⟨U,hu,_,ha⟩ := stoneConverse Q hs
  let f := fun n => Complex.I * q n
  have hf (n : ℕ+) : ‖f n‖ = ‖q n‖ := by simp [f]
  have heq : Complex.I • Q = pvmIntegralValue E f := by
    apply LinearPMap.ext
    · change Q.domain = _
      ext x
      rw [(hd q).1, (hd f).1]
      simp_rw [hf]
    intro x hx hy
    rw [LinearPMap.smul_apply]
    apply lp.ext
    funext n
    change Complex.I * (Q ⟨x,hx⟩ n) = _
    rw [(hd q).2, (hd f).2]
    exact (mul_assoc _ _ _).symm
  have hA : operatorSpectrum (C0SemigroupSpec.generatorValue U.positive) = Set.range f := by
    rw [ha, heq]
    exact diagonal_spectrum E hm f fun n => (growth n).trans_eq (hf n).symm
  have ht := orbit_limit U.positive Q (hd q).1 (hd q).2 ha
  refine ⟨Q,U,hs,(hd q).1,(hd q).2,
    ⟨hn, (normalSpectralRepresentation Q hn).2.2.2.1.trans hspec⟩,
    hspec,hu,ha,hA,unit_norm,ht,approximate _ ht,?_⟩
  rw [hA]
  rintro ⟨_,⟨n,rfl⟩,h⟩
  exact omitted n h

end FourVolumeAnalysis.AN09
