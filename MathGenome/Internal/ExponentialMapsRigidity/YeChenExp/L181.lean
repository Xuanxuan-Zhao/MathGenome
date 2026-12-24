import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L181
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LNondiscrete
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LReturnComponent
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LTimeGroup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LComponentData

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMaximal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LNondiscrete
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturnComponent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LTimeGroup
open Filter Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp

/-- Combine the geometric and group conclusions on the same maximal return component. -/
theorem returnDomain_component_conditional
    (maximalReturn : LMaximal.maximalReturn_type)
    (maximalReturnComponent : LReturnComponent.maximalReturnComponent_type)
    (returnGroup_nondiscrete : LNondiscrete.returnGroup_nondiscrete_type)
    (signedReturnTimes_group : LTimeGroup.signedReturnTimes_group_type)
    (positiveReturnLimit_ne_one : LTimeGroup.positiveReturnLimit_ne_one_type) :
    Specs.YeChenExp.L181.returnDomain_component_type := by
  intro c μ Γ U r D a hreg hΓ hr ha hD haD hlower
  obtain ⟨d, hcand, _, hshort, hwidth, hcompact, hdisj⟩ :=
    maximalReturn hreg hr ha hD haD hlower
  let A := returnComponent c U r d a
  let G := returnGroup c U r A
  have haOrig : a ∈ returnComponent c U r D a := mem_connectedComponentIn haD
  have had : a ∈ identityConvergenceSet c U r d := by
    obtain ⟨ρ, hρ, hsub⟩ :=
      Metric.mem_nhds_iff.mp ((returnComponent_isDomain haD).2.1.mem_nhds haOrig)
    exact mem_sUnion_of_mem (Metric.mem_ball_self hρ)
      ⟨a, ρ, hρ, rfl, hcand.2.2.mono hsub⟩
  have hrecover : LRecoverWidth.RecoveryReturn c U r d a :=
    ⟨hcand.1, had, hshort, hcompact⟩
  have hA := returnComponent_isDomain had
  obtain ⟨_, _, hcomponent⟩ := maximalReturnComponent 0 hreg hΓ hr ha hrecover hdisj
  have hnondiscrete : ¬ DiscreteTopology G :=
    returnGroup_nondiscrete hreg hΓ hr ha hrecover hdisj
  obtain ⟨_, hcomm, hrealizes⟩ := signedReturnTimes_group hreg hr hA.2.1 hA.1
  have hnoid (t : SignedTime U) : ¬ PositiveReturnLimit c U r A t 1 :=
    fun h => positiveReturnLimit_ne_one hreg hr hA.2.1 hA.1 h rfl
  have hsimply := returnComponent_simplyConnected had
  have homits := returnComponent_omits_zero hreg.1.1 hr hcand.1 had
  have hdata : LComponentData c μ U r d a := by
    refine ⟨hreg, hr, ha, hcand.1, had, hwidth, hcomponent, hsimply, homits, ?_,
      hnondiscrete, hcomm, ?_, hnoid⟩
    · intro K hK _ hKA
      obtain ⟨ε, hε, hb⟩ := hcompact K hK hKA
      exact ⟨ε, hε, hb.mono fun n hn z hz j hj => hn j hj z hz⟩
    · intro H hH
      exact hrealizes (H : Specs.YeChenExp.LAut.Aut A) H.property
        (fun h => hH (Subtype.ext h))
  exact ⟨d, hcand.1, hcand.2.1, had, hwidth, hcomponent, hsimply, homits,
    hcompact, hnondiscrete, hcomm, hrealizes, hnoid, hdata⟩

end YeChenExp

theorem _root_.«YeChenExp».«returnDomain_component» : _root_.«Specs».«YeChenExp».«L181».«returnDomain_component_type» :=
  @_root_.«YeChenExp».«returnDomain_component_conditional» (@_root_.«YeChenExp».«maximalReturn») (@_root_.«YeChenExp».«maximalReturnComponent») (@_root_.«YeChenExp».«returnGroup_nondiscrete») (@_root_.«YeChenExp».«signedReturnTimes_group») (@_root_.«YeChenExp».«positiveReturnLimit_ne_one»)
