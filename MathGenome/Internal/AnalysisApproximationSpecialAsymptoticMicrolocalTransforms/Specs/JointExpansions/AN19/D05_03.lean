import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FilteredResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RelativePoincare

noncomputable section
universe u
namespace JointExpansions.AN19.SpencerSpec
open TopologicalSpace FourVolumes.AN05 OperatorSpec Filtered Relative

/-- The polynomial symbol algebra is presented intrinsically by the order
graded ring. D05-01 identifies each degree on chart opens by its image,
kernel, restriction and multiplication laws. The ordered cone uses the
newest index first. Exactness of the augmented complex is stalkwise. -/
def koszulType : Prop :=
  SymbolSpec.gradedSymbols.{u} ∧
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A) (x : X),
    ∃ B : Order (St O x), (∀ k a, a ∈ B.F k ↔ localOrder O x k a) ∧
    ∀ (U : Opens X) (h : x ∈ U) (s : Ops ↥(operators O U)),
      (∀ p ∈ s, p.2 ∈ filtration O U p.1) →
      (∀ p ∈ s, ∀ q ∈ s, Commute p.2 q.2) →
      let t : Ops (St O x) := s.map fun p => (p.1, (operatorPresheaf O).germ U x h p.2)
      Koszul.regular (syms B t) →
      resolution B t ∧
      Function.Surjective (leftIdeal t).mkQ ∧
      LinearMap.ker (leftIdeal t).mkQ = LinearMap.range (chain B t).first.f ∧
      (∀ n, Module.Finite (St O x) ((chain B t).pos n).M) ∧
      (∀ n, t.length ≤ n → Subsingleton ((chain B t).pos n).M)

/-- Center the relative coordinates at zero and allow any open parameter set. -/
def poincareType : Prop :=
  ∀ {p m : ℕ} (P : Set (Space p)), IsOpen P → ∀ r : Fin m → ℝ,
    let U := P ×ˢ {w : Space m | ∀ i, ‖w i‖ < r i}
    (∀ {k : ℕ} (a : Form p m k), Holo U a →
      Holo U (d a) ∧ Set.EqOn (d (d a)) 0 U) ∧
    (∀ {k : ℕ} (a : Form p m (k+1)), Holo U a → Set.EqOn (d a) 0 U →
      ∃ b : Form p m k, Holo U b ∧ Set.EqOn (d b) a U) ∧
    (∀ a : Form p m 0, Holo U a →
      (Set.EqOn (d a) 0 U ↔ ∀ x ∈ U, a x = a (x.1,0)))

end JointExpansions.AN19.SpencerSpec
