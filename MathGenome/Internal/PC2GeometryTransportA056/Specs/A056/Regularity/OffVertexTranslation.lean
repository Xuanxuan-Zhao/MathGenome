import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TangentConeData

namespace A056.OffVertexTranslationSpec

/-- The radial translation property holds for every cone, in particular
for the unit boundary varifold of a global perimeter minimizer. -/
def offVertexTranslation : Prop :=
  ∀ {N m : ℕ} (C T : Varifold (Set.univ : Set (E N)) m) (y : E N),
    C.IsCone → C.IsTangentVarifold y T → ∀ t : ℝ,
    T.val.map (fun z => ((⟨z.1.val + t • y, Set.mem_univ _⟩ :
      (Set.univ : Set (E N))), z.2)) = T.val

end A056.OffVertexTranslationSpec
