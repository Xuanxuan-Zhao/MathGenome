import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Hierarchy

namespace PC2D1.FND05.Hierarchy
open PC2D1.FND04 Arithmetic

namespace Impl
abbrev search := @PC2D1.FND05.Hierarchy.search
abbrev alternating := @PC2D1.FND05.Hierarchy.alternating
abbrev sigma := @PC2D1.FND05.Hierarchy.sigma
abbrev pi := @PC2D1.FND05.Hierarchy.pi
abbrev delta := @PC2D1.FND05.Hierarchy.delta
abbrev unary := @PC2D1.FND05.Hierarchy.unary
abbrev Bounded := @PC2D1.FND05.Hierarchy.Bounded
abbrev hasPrefix := @PC2D1.FND05.Hierarchy.hasPrefix
abbrev expansion := @PC2D1.FND05.Hierarchy.expansion
abbrev defines := @PC2D1.FND05.Hierarchy.defines
abbrev arithmetic := @PC2D1.FND05.Hierarchy.arithmetic
abbrev arithSigma := @PC2D1.FND05.Hierarchy.arithSigma
abbrev arithPi := @PC2D1.FND05.Hierarchy.arithPi
abbrev arithDelta := @PC2D1.FND05.Hierarchy.arithDelta
end Impl

theorem bounded_of_delta0 {a : Fm [1]} (h : Delta0 a) : Bounded a := by
  induction h with
  | equal s t => exact .equal s t
  | cmp b s t => exact .cmp b s t
  | neg _ ih => exact .neg ih
  | imp _ _ ih ik => exact .imp ih ik
  | all b x t hx _ ih => exact .all b x t hx ih
  | ex b x t hx _ ih => exact .ex b x t hx ih
  | alpha _ hab ih => exact .alpha ih hab

theorem realize_oracle (X : Set ℕ) (t : Tm [1]) (ρ : ℕ → ℕ) :
    letI := expansion X
    (Arithmetic.X t).toFOL.Realize ρ ↔ t.realize ρ ∈ X := by
  rfl

theorem unary_iff (b : Bool) (n : ℕ) (X A : Set ℕ) :
    alternating b n X (unary A) ↔
      0 < n ∧ ∃ D, Oracle.turingLE D X ∧ ∀ x, x ∈ A ↔ search D n b [x] := by
  constructor
  · rintro ⟨hn, D, hd, h⟩
    exact ⟨hn, D, hd, fun x => h (fun _ => x)⟩
  · rintro ⟨hn, D, hd, h⟩
    exact ⟨hn, D, hd, fun x => h (x 0)⟩

end PC2D1.FND05.Hierarchy
