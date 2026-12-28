import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.DiagonalPvm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_02
import Mathlib.Analysis.PSeries

open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded OperatorDomainsSpec
namespace FourVolumeAnalysis.AN09
open PVMSpec (SeqHilbert pvmIntegralValue)

private theorem reciprocal_mem :
    Memℓp (fun n : ℕ+ => 1 / ((n : ℕ) : ℂ)) 2 := by
  apply (memℓp_gen_iff (by norm_num)).mpr
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (show Function.Injective (fun n : ℕ+ => (n : ℕ)) from fun _ _ e => Subtype.ext e)
  simpa [Function.comp_def, norm_div, inv_pow] using h

theorem strictDomains : PVMSpec.strictDomains := by
  obtain ⟨E, hE, _, diag⟩ := diagonalPvm
  refine ⟨E, hE, ?_⟩
  intro f g T S R I
  have full (a : ℕ+ → ℂ) (ha : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M) :
      (T a).domain = ⊤ := by
    change (pvmIntegral E a).domain = ⊤
    rw [pvmIntegral_bounded E a ⟨measurable_of_countable _, ha⟩]
    rfl
  have hz : T 0 = 0 := by
    refine LinearPMap.ext (full 0 ⟨0, by simp⟩) ?_
    intro x hx _
    apply lp.ext
    funext n
    change T 0 ⟨x,hx⟩ n = (0 : SeqHilbert) n
    simpa using (diag 0).2 ⟨x,hx⟩ n
  have hi : T 1 = I := by
    refine LinearPMap.ext (full 1 ⟨1, by simp⟩) ?_
    intro x hx _
    apply lp.ext
    funext n
    change T 1 ⟨x,hx⟩ n = x n
    simpa using (diag 1).2 ⟨x,hx⟩ n
  have hb : ∃ M : ℝ, ∀ n, ‖g n‖ ≤ M := by
    refine ⟨1, fun n => ?_⟩
    simp only [g, f, norm_div, norm_one, Complex.norm_natCast]
    exact div_le_self zero_le_one (by exact_mod_cast n.property)
  have hfg : f * g = 1 := by
    funext n
    have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
    simp [g, f, hn]
  have hd : (T (-f)).domain = (T f).domain := by
    apply SetLike.ext
    intro x
    change x ∈ (pvmIntegralValue E (-f)).domain ↔ x ∈ (pvmIntegralValue E f).domain
    rw [(diag (-f)).1, (diag f).1]
    simp
  have bad : ∃ x : SeqHilbert, (∀ n, x n = g n) ∧ x ∉ (T f).domain := by
    let x : SeqHilbert := ⟨g, reciprocal_mem⟩
    refine ⟨x, fun _ => rfl, fun hx => ?_⟩
    have hs : Summable (fun _ : ℕ+ => (1 : ℝ)) := by
      refine ((diag f).1 x |>.mp hx).congr fun n => ?_
      change ‖f n‖ ^ 2 * ‖g n‖ ^ 2 = 1
      rw [← mul_pow, ← norm_mul, show f n * g n = 1 from congrFun hfg n]
      simp
    simp [summable_const_iff] at hs
  obtain ⟨x, hx, hbad⟩ := bad
  have hf := measurable_of_countable f
  have hg := measurable_of_countable g
  obtain ⟨ds, ls, cs, es, _⟩ := sumsProducts E f (-f) hf hf.neg
  obtain ⟨_, _, _, _, _, dr, lr, cr, er, _⟩ := sumsProducts E g f hg hf
  have ep := (sumsProducts E f g hf hg).2.2.2.2.2.2.2.2.2.2 hb
  change pvmIntegralValue E 0 = 0 at hz
  change pvmIntegralValue E 1 = I at hi
  rw [add_neg_cancel, hz] at ls es
  rw [mul_comm g f, hfg, hi] at dr lr er
  rw [hfg, hi] at ep
  have sd : S.domain = (T f).domain := by
    change (T f).domain ⊓ (T (-f)).domain = _
    rw [hd, inf_idem]
  have rd : R.domain = (T f).domain := dr.trans (inf_top_eq _)
  have xs : x ∉ S.domain := sd.symm ▸ hbad
  have xr : x ∉ R.domain := rd.symm ▸ hbad
  refine ⟨?_, (diag f).2, hd, full g hb, ⟨x, hx, hbad, xs, xr⟩, sd,
    lt_of_le_not_ge ls (fun h => xs (h.1 Submodule.mem_top)),
    cs, es, ep, rd, lt_of_le_not_ge lr (fun h => xr (h.1 Submodule.mem_top)),
    cr, er⟩
  intro y
  simpa only [f, Complex.norm_natCast] using (diag f).1 y

end FourVolumeAnalysis.AN09
