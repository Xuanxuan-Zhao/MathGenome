import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EnergyII
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.EnergyRow

private def primII (_ y : ℂ) := -(y⁻¹ ^ 2) / 2

private lemma linearII (x y : ℂ) (hy : y ≠ 0) : II.L x y = -(y⁻¹ ^ 2) := by
  have hn : II.n x = fun t => t⁻¹ := by funext t; simp [n]
  simp [L, m, equation, hn, A, B, (hasDerivAt_inv hy).deriv, inv_pow]

private lemma primitiveII (p : Parameters) (x y : ℂ) (hy : y ≠ 0) :
    II.PrimitiveAt p primII x y := by
  have hc : HasDerivAt (II.c p x) _ y :=
    (((hasDerivAt_pow 4 y).neg.sub ((hasDerivAt_pow 2 y).const_mul x)).sub
      (hasDerivAt_const_mul (2*p.α)))
  unfold PrimitiveAt D
  rw [hc.deriv, linearII x y hy]
  simp only [n, B, equation, m, C, deriv_const]
  convert (((hasDerivAt_inv hy).pow 2).neg.div_const 2) using 1
  · rfl
  · norm_num
    field_simp
    ring

private lemma forcingII (p : Parameters) (x y : ℂ) (hy : y ≠ 0) :
    II.J p primII x y = -p.α * y⁻¹ + y⁻¹ ^ 4 / 2 := by
  have hc : HasDerivAt (fun t => II.c p t y) _ x :=
    ((hasDerivAt_mul_const (y^2)).const_sub (-(y^4))).sub_const (2*p.α*y)
  unfold J R
  rw [hc.deriv, linearII x y hy]
  simp only [primII, deriv_const, n, equation, C, c]
  field_simp
  ring

private lemma fromChartII (f : ℂ → ℂ → ℂ) (g : ℂ × ℂ → ℂ)
    (hg : ∀ a, AnalyticAt ℂ g a)
    (he : ∀ x y : ℂ, y ≠ 0 → g (x, y⁻¹) = f x y) : Spec.extendsII f := by
  refine ⟨?_, g, hg, he⟩
  intro x y hy
  have hs : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2) (x,y) := analyticAt_snd
  have h : AnalyticAt ℂ (fun z : ℂ × ℂ => (z.1, z.2⁻¹)) (x,y) :=
    analyticAt_fst.prod (hs.inv hy)
  apply ((hg _).comp h).congr
  filter_upwards [hs.continuousAt.eventually_ne hy] with z hz
  exact he z.1 z.2 hz

theorem energyII : Spec.energyII := by
  constructor
  · intro x y
    simp only [equation, A, mul_zero, zero_mul]
    exact hasDerivAt_const y (1 : ℂ)
  intro p
  have hs (a : ℂ × ℂ) : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2) a := analyticAt_snd
  refine ⟨primII, primitiveII p, ?_, ?_, ?_⟩
  · exact fromChartII _ (fun z => -(z.2 ^ 2) / 2)
      (fun a => ((hs a).pow 2).neg.div_const) (fun _ _ _ => rfl)
  · exact fromChartII _ (fun z => -(z.2 ^ 2))
      (fun a => ((hs a).pow 2).neg) (fun x y hy => (linearII x y hy).symm)
  · exact fromChartII _ (fun z => -p.α * z.2 + z.2 ^ 4 / 2)
      (fun a => ((analyticAt_const (v := -p.α)).mul (hs a)).add ((hs a).pow 4).div_const)
      (fun x y hy => (forcingII p x y hy).symm)

end JointExpansions.AN14.Painleve.EnergyRow
