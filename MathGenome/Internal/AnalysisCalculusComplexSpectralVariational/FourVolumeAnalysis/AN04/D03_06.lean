import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ExceptionalGrowth

open Set Filter MeasureTheory D12Complex D12Complex.LocalQuotientsArithmetic
namespace FourVolumeAnalysis.Nevanlinna
open private unitBound from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_05

private lemma shift_data (F : Map) (hF : NonconstantMap F) (a : ℂ) :
    NonzeroMap (meromorphicSub F (fun _ => sphereFinite a)) ∧
    derivative (meromorphicSub F (fun _ => sphereFinite a)) = derivative F := by
  let g := fun z => scalarFinitePart F z - a
  have hg : Meromorphic g := fun z =>
    (scalar_meromorphicAt univ F hF.1 z trivial).sub analyticAt_const.meromorphicAt
  have he : meromorphicSub F (fun _ => sphereFinite a) = fill g := by
    simp only [meromorphicSub, Expected.meromorphicSub, D12Complex.LocalQuotientsArithmetic.sub,
      Pi.sub_def, scalarFinitePart, finiteCoordinate_sphereFinite, g]
  rw [he]
  constructor
  · refine ⟨scalarMeromorphicOn_fill univ isOpen_univ g hg.meromorphicOn, ?_⟩
    by_contra! h
    have hc (z : ℂ) : F z = sphereFinite a := by
      rw [scalar_eq_fill univ F hF.1 (mem_univ z), ← fill_const a z]
      refine fill_congr _ _ _ ?_
      filter_upwards [finitePart_fill_germ (hg z)] with w hw
      have hw' : (0 : ℂ) = scalarFinitePart F w - a := by
        change finiteCoordinate (fill g w) = scalarFinitePart F w - a at hw
        rw [h w, finiteCoordinate_sphereFinite] at hw
        exact hw
      exact sub_eq_zero.mp hw'.symm
    obtain ⟨z,w,hn⟩ := hF.2
    exact hn ((hc z).trans (hc w).symm)
  · funext z
    unfold derivative Expected.derivative
    refine fill_congr _ _ _ ?_
    filter_upwards [(finitePart_fill_germ (hg z)).nhdsNE_deriv] with w hw
    exact hw.trans (deriv_sub_const (f := scalarFinitePart F) a)

open Real

private lemma log_bound {x u b : ℝ} (hx : 1 ≤ x) (hu : 1 ≤ u) (hb : 0 ≤ b)
    (h : x ≤ 2 * u + b) : log x ≤ log (2+b) + log u := by
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by linarith) (by nlinarith)

private lemma absorb {C D x y t : ℝ} (hC : 0 < C) (hx : 0 ≤ x) (hy : 1 ≤ y)
    (h : t ≤ D + C * (2*x + y)) :
    t ≤ (|D| + 2*C) * (x+y) := by
  have hd := (le_abs_self D).trans
    (le_mul_of_one_le_right (abs_nonneg D) (show 1 ≤ x+y by linarith))
  nlinarith [mul_nonneg hC.le (show 0 ≤ y by linarith)]

theorem exceptionalLogDerivative : Expected.exceptionalLogDerivative := by
  intro F hF
  let U := fun r => 1 + characteristic F r
  have hu : ∀ r ∈ Ici (1 : ℝ), 1 ≤ U r := fun _ hr => unitBound F hr
  obtain ⟨hc, hm⟩ := firstMainRegularity F hF
  let E := {r : ℝ | 1 ≤ r ∧ 2 * U r < U (r + 1 / U r)}
  obtain ⟨hmeas, hvol⟩ := AN04.exceptionalGrowth U
    (continuousOn_const.add hc) (fun _ hx _ hy h => add_le_add_right (hm hx hy h) _) hu
  let G : ℂ → Map := fun a => meromorphicSub F (fun _ => sphereFinite a)
  obtain ⟨C,hC,H⟩ := twoRadiusLogDerivative
  choose B hB using fun a => H (G a) (shift_data F hF a).1
  let b := fun a : ℂ => posLog ‖a‖ + log 2
  let D := fun a => B a + C * (log (2 + b a) + log 2)
  refine ⟨fun a => |D a| + 2*C, fun _ => ⟨E ∪ Icc 1 (exp 1),
    union_subset (fun _ h => h.1) Icc_subset_Ici_self,
    hmeas.union measurableSet_Icc,
    measure_union_lt_top (hvol.trans_lt (by norm_num)) measure_Icc_lt_top, ?_⟩⟩
  intro a _
  refine ⟨by positivity, ?_⟩
  intro r hr hout
  have hy : 1 ≤ log r := by
    have h : exp 1 ≤ r := le_of_not_ge fun h => hout (.inr ⟨hr,h⟩)
    simpa using log_le_log (exp_pos 1) h
  have hur := hu r hr
  have hp : 0 < U r := by linarith
  let s := r + 1 / U r
  have hrs : r < s := lt_add_of_pos_right _ (by positivity)
  have hs := hr.trans hrs.le
  have hg : U s ≤ 2 * U r := le_of_not_gt fun h => hout (.inl ⟨hr,h⟩)
  have hb : 0 ≤ b a := add_nonneg posLog_nonneg (log_nonneg (by norm_num))
  have ht : characteristic (G a) s - characteristic F s ≤ b a :=
    (le_abs_self _).trans (Reciprocity.shift F hF a s hs)
  have hl := log_bound (unitBound (G a) hs) hur hb (by unfold U at hg ⊢; linarith)
  have hls : log s ≤ log 2 + log r := by
    rw [← log_mul (by norm_num) (by linarith)]
    apply log_le_log (by linarith)
    unfold s
    linarith [one_div_le_one_div_of_le zero_lt_one hur]
  have he : posLog (1 / (s-r)) = log (U r) := by
    unfold s
    rw [add_sub_cancel_left, one_div_one_div, posLog_eq_log (hur.trans (le_abs_self _))]
  have ht' := hB a r s hr hrs
  have hd : derivative (G a) = derivative F := (shift_data F hF a).2
  rw [hd, he] at ht'
  change |proximity (meromorphicDiv (derivative F) (G a)) r| ≤
    (|D a| + 2*C) * (log (U r) + log r)
  have hn : 0 ≤ proximity (meromorphicDiv (derivative F) (G a)) r := by
    unfold proximity Expected.proximity
    exact circleAverage_nonneg_of_nonneg fun _ _ => posLog_nonneg
  rw [abs_of_nonneg hn]
  apply absorb hC (log_nonneg hur) hy
  apply ht'.trans
  unfold D
  linarith [mul_le_mul_of_nonneg_left hl hC.le, mul_le_mul_of_nonneg_left hls hC.le]

end FourVolumeAnalysis.Nevanlinna
