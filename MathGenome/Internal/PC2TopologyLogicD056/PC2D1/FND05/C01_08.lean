import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.AvoidFinite
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Matching
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_07

namespace PC2D1.FND05.C01_08

private theorem notInjective {ψ : ℕ → ℕ → Part ℕ} (hψ : Acceptable ψ) :
    ¬ Function.Injective ψ := by
  obtain ⟨i, hne, heq⟩ := C01_07.successor hψ
  exact fun hinj => hne (hinj heq)

theorem rogers : Spec.rogers := by
  intro θ ψ hθ hψ
  obtain ⟨f, cf, hf, ef⟩ := AvoidFinite.injection hθ hψ
  obtain ⟨g, cg, hg, eg⟩ := AvoidFinite.injection hψ hθ
  obtain ⟨p, cp, ci, _, labels⟩ := Matching.computableMatching f g cf cg hf hg
  -- The labels are entire partial functions, including their domains.
  have eq := labels (ℕ → Part ℕ) θ ψ (fun i => (ef i).symm) (fun j => (eg j).symm)
  exact ⟨⟨p, cp, ci, eq⟩, notInjective hθ, notInjective hψ, fun u hu =>
    ⟨AvoidFinite.infiniteIndices hθ u hu, AvoidFinite.infiniteIndices hψ u hu⟩⟩

end PC2D1.FND05.C01_08
