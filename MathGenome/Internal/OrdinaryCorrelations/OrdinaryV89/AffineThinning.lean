import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineThinning
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBadGate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMixGate

open Filter
open scoped Topology

namespace OrdinaryV89.AffineThinning

open AffineCentreSpec AffineGroupsSpec

theorem samplingLaws : AffineThinningSpec.samplingLawsStatement := by
  intro η hη hηsmall
  obtain ⟨Λ, hΛ, hbad⟩ := AffineBadGate.badGate η hη hηsmall
  refine ⟨Λ, hΛ, ?_⟩
  intro lam hlam massConstant hmassConstant Ω mΩ model r hr readings partitions hgroups
  have hlampos : 0 < lam := (by norm_num : (0 : ℝ) < 10).trans (hΛ.trans_le hlam)
  refine ⟨?_, AffineMixGate.mixGate model lam hlampos r hr readings partitions hgroups,
    AffineMixGate.mixGateComplex model lam hlampos r hr readings partitions hgroups⟩
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hbad lam hlam massConstant hmassConstant r readings hr ε hε
  have hclose : ∀ᶠ Y in atTop,
      ∀ i, |reciprocalSum ((partitions Y).groups i) - beta lam r| < δ :=
    eventually_all.mpr fun i => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hgroups i) δ hδ
  filter_upwards [hbound, hclose] with Y hY hcloseY
  intro T₀ hT₀
  exact hY T₀ hT₀ (partitions Y) hcloseY

end OrdinaryV89.AffineThinning
