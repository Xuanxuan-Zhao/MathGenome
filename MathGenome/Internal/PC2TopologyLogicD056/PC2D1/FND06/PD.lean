import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PD

namespace PC2D1.FND06.PD
open FND05.SequenceTrees (Baire body)
open GameRules
universe u v w z

namespace Realization
abbrev integerGame := PC2D1.FND06.integerGame
abbrev PD := PC2D1.FND06.PD
abbrev interpreted := @PC2D1.FND06.PD.interpreted.{u,v,w,z}
end Realization

theorem interpreted_iff :
    interpreted (Projective.sigma (X := Baire)) Projective.pi
      (Strategy (integerGame ∅)) (fun S x => x ∈ body S) (fun x A => x ∈ A) ↔ PD := by
  constructor
  · intro h A hA
    obtain ⟨P, S, hs, hw⟩ := h A hA
    refine ⟨P, S, hs, ?_⟩
    cases P <;> exact hw
  · intro h A hA
    obtain ⟨P, S, hs, hw⟩ := h A hA
    refine ⟨P, S, hs, ?_⟩
    cases P <;> exact hw

end PC2D1.FND06.PD
