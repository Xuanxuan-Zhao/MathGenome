import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Proper

namespace JointFoundations.FND02.Forcing

universe w

/-- The dense-open test for a master condition, with arguments P, R, N, q. -/
abbrev master {M : Type w} := @Core.Forcing.master M

/-- Countable N elementary in Hθ and containing the forcing presentation. -/
abbrev properModel {M : Type w} (E : M → M → Prop) [Nonempty M] :=
  Core.Forcing.properModel E

/-- Master extensions exist at every sufficiently large regular level. -/
abbrev proper {M : Type w} (E : M → M → Prop) [Nonempty M] :=
  Core.Forcing.proper E

end JointFoundations.FND02.Forcing
