import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PerturbedSupports
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.FenchelMax

universe u v
namespace FourVolumeAnalysis.AN17
open VariationalNotes.Ch04.Specs (marginalFunction perturbationDualValue perturbationDualObjective)
open VariationalNotes.Ch04 (fenchelPerturbation_convex fenchelPerturbation_local_bound
  marginalFunction_representation marginal_convex_finite fenchelPerturbation_dualObjective
  perturbation_attainment)

theorem perturbedSupports : Specs.perturbedSupports.{u,v} := by
  intro X Y _ _ _ _ _ _ A f g hf hfc hg hgc x₀ hx hgx hcont p hp Φ D
  have hpr : Proper Φ := by
    refine ⟨(x₀, 0), ?_⟩
    simpa only [Φ, add_zero, WithTop.add_lt_top] using
      (show f x₀ < ⊤ ∧ g (A x₀) < ⊤ from ⟨hx, hgx⟩)
  have hc : IsConvex Φ := fenchelPerturbation_convex A f g hfc hgc
  have hzero : marginal Φ 0 = (p : EReal) := by
    simpa only [marginal, Φ, add_zero] using hp
  obtain ⟨r, M, hr, hM⟩ := fenchelPerturbation_local_bound A f g x₀ hx hgx hcont
  obtain ⟨hbot, ⟨U, hU, K, hfin, hLip⟩, _⟩ :=
    local_value_support Φ hpr hc p r M hzero hr hM
  -- Restrict the codomain only now that every fiber has value above minus infinity.
  have rep := marginalFunction_representation Φ hbot
  have hv0 : marginalFunction Φ 0 = (p : WithTop ℝ) :=
    WithBot.coe_injective ((rep 0).trans hzero)
  have hsup : (⨆ q, D q) = (p : EReal) :=
    (fenchelMaxBanach A f g hf hfc hg hgc ⟨x₀, hx, hgx, hcont⟩ p hp).2
  refine ⟨hpr, hc, hzero, ⟨r, M, hr, hM⟩, hbot, rep, hv0,
    ⟨0, hv0.symm ▸ WithTop.coe_lt_top p⟩, ?_, ?_, hsup, ?_⟩
  · apply (VariationalNotes.ConvexAnalysis.convex_iff_twoPoint _).mpr
    intro y z s t hy hz a b ha hb hab
    apply WithBot.coe_le_coe.mp
    change toEReal (marginalFunction Φ _) ≤ ((a * s + b * t : ℝ) : EReal)
    rw [rep]
    exact marginal_convex_finite Φ hc y z s t
      ((rep y).symm.trans (congrArg toEReal hy))
      ((rep z).symm.trans (congrArg toEReal hz)) a b ha hb hab
  · have eq (y : Y) (hy : y ∈ U) :
        marginalFunction Φ y = ((marginal Φ y).toReal : WithTop ℝ) :=
      WithBot.coe_injective ((rep y).trans (hfin y hy))
    refine ⟨U, hU, ?_, hLip.continuousOn.congr ?_⟩
    · intro y hy
      rw [eq y hy]
      exact WithTop.coe_lt_top _
    · intro y hy
      simp only [eq y hy, WithTop.untopD_coe]
  · have obj : perturbationDualObjective Φ = D :=
      funext (fenchelPerturbation_dualObjective A f g hf hg)
    have hd : perturbationDualValue Φ = (p : EReal) := by
      unfold perturbationDualValue
      rw [obj]
      exact hsup
    intro q
    obtain ⟨hatt, hs⟩ := perturbation_attainment Φ p hbot hzero q
    rw [obj, hd, and_iff_left rfl] at hatt
    exact ⟨hatt, hatt.trans hs⟩

end FourVolumeAnalysis.AN17
