import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.NormalDefs

namespace YeChenII

universe u

def NormalOn_conditional : NormalSpec.NormalOn_type.{u} :=
  NormalSpec.NormalOn.{u}

theorem normalOn_mono_conditional : NormalSpec.normalOn_mono_type.{u} := by
  intro X _ U V family hNormal hOpen hVU
  refine ⟨hOpen, ?_⟩
  intro f hf
  obtain ⟨subseq, g, hSubseq, hContinuous, _, hUniform⟩ := hNormal.2 f hf
  refine ⟨subseq, g, hSubseq, hContinuous.mono hVU, ?_, ?_⟩
  · intro K _ hKV
    exact Filter.Eventually.of_forall fun _ => hKV
  · intro K hCompact hKV ε hε
    exact hUniform K hCompact (hKV.trans hVU) ε hε

end YeChenII

universe v8_closure_af61c5b4731e9a4d_u0
def _root_.«YeChenII».«NormalOn» : _root_.«YeChenII».«NormalSpec».«NormalOn_type».{v8_closure_af61c5b4731e9a4d_u0} :=
  @_root_.«YeChenII».«NormalOn_conditional».{v8_closure_af61c5b4731e9a4d_u0}
theorem _root_.«YeChenII».«NormalOn».«mono» : _root_.«YeChenII».«NormalSpec».«normalOn_mono_type».{v8_closure_af61c5b4731e9a4d_u0} :=
  @_root_.«YeChenII».«normalOn_mono_conditional».{v8_closure_af61c5b4731e9a4d_u0}
