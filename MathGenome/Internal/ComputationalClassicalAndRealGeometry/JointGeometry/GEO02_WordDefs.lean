import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_WordDefs

/-! The shared commutative word interface for GEO-02, D03. -/

namespace JointGeometry

universe u

/-- A commutative word is a finitely supported vector of letter multiplicities. -/
abbrev Word (σ : Type u) := Specs.JointGeometry.WordDefs.Word σ

namespace Word

variable {σ : Type u}

abbrev length (w : Word σ) : ℕ :=
  Specs.JointGeometry.WordDefs.length w

abbrev Step (rules : List (Word σ × Word σ)) (u v : Word σ) : Prop :=
  Specs.JointGeometry.WordDefs.Step rules u v

abbrev Path (rules : List (Word σ × Word σ)) (u v : Word σ) (vertices : List (Word σ)) : Prop :=
  Specs.JointGeometry.WordDefs.Path rules u v vertices

abbrev Joined (rules : List (Word σ × Word σ)) (u v : Word σ) : Prop :=
  Specs.JointGeometry.WordDefs.Joined rules u v

noncomputable abbrev monomial (w : Word σ) : MvPolynomial σ ℚ :=
  Specs.JointGeometry.WordDefs.monomial w

noncomputable abbrev binomial (r : Word σ × Word σ) : MvPolynomial σ ℚ :=
  Specs.JointGeometry.WordDefs.binomial r

noncomputable abbrev ruleIdeal (rules : List (Word σ × Word σ)) : Ideal (MvPolynomial σ ℚ) :=
  Specs.JointGeometry.WordDefs.ruleIdeal rules

end Word

end JointGeometry
