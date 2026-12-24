import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.MainRigidity
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClForward
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClInduced
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSign
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Converse

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClForward
namespace YeChenII

theorem main_rigidity_conditional (forward : ClForwardSpec.cl_forward_type) :
    MainRigiditySpec.main_rigidity_type := by
  intro d hd f
  refine ⟨?_, ?_, ?_⟩
  · intro hNotFlexible
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    apply Subtype.ext
    by_contra hNonzero
    exact hNotFlexible (forward hd f v.val ((mem_juliaFieldSubspace hd f v).mp hv) hNonzero)
  · intro hFlexible
    obtain ⟨p⟩ := hFlexible
    exact ⟨(flexiblePresentation_juliaFields hd p).1,
      flexibleLattes_juliaField_finrank hd ⟨p⟩⟩
  · intro p
    exact ⟨flatSign_induced_degree p.lattice p.projection p.signQuotient p.m p.m_ge_two
        p.beta p.beta_two_torsion f p.semiconj,
      flatSign_degree p.lattice p.projection p.signQuotient,
      (flexiblePresentation_juliaFields hd p).2⟩

end YeChenII

theorem _root_.«YeChenII».«main_rigidity» : _root_.«YeChenII».«MainRigiditySpec».«main_rigidity_type» :=
  @_root_.«YeChenII».«main_rigidity_conditional» (@_root_.«YeChenII».«cl_forward»)
