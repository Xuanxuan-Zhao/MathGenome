import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P106.U132.LocalSupport
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.DifferentiabilityMonotonicity

open VariationalNotes.ConvexAnalysis
universe u

/-- R057-P1-06-132. The derivative supports the extended value globally
and is the only continuous linear functional supporting it at zero. -/
theorem NotesR057.P106.U132.localSupport :
    NotesR057.P106.U132.Specs.localSupport.{u} := by
  intro Y _ _ v f D hc hlocal hd
  have hD := derivative_mem_subdifferential hc hlocal hd
  constructor
  · intro z
    simpa only [sub_zero] using
      (mem_subdifferential_iff hlocal.self_of_nhds D).mp hD z
  · apply Set.ext
    intro y
    rw [Set.mem_singleton_iff]
    exact ⟨subgradient_eq_of_hasFDerivAt hlocal hd, fun hy => hy.symm ▸ hD⟩
