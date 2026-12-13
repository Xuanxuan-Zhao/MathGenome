import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPointScalars

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPointAction
open Analytification Differential AnalyticD
set_option backward.isDefEq.respectTransparency false

def existsActionType : Prop :=
  ∀ {X : Space} [Fact (good X)] {n : ℕ} {B : AnalyticFunctor} {H : Functions (An X)},
    SmoothVariety X → SmoothOfRelativeDimension n X.hom → Holomorphic X B H →
    ∀ (p : Points X) (M : LeftModule X),
    IsClosed ({underlying p} : Set X.left) → Function.Injective (underlying (X := X)) →
    (∀ U : X.left.Opens, underlying p ∉ U → Subsingleton (Sections M U)) →
    (∀ {U V : X.left.Opens} (j : V ≤ U), underlying p ∈ V → Function.Bijective (rest M j)) →
    (∃ v : Sections M ⊤, ∀ W : X.left.Opens, ∀ hw : underlying p ∈ W,
      (∀ f : Γ(X.left,W), ¬ IsUnit (X.left.presheaf.germ W _ hw f) →
        f • rest M (show W ≤ ⊤ from le_top) v = 0) ∧
      (∀ s : Sections M W, ∃ V, ∃ j : V ≤ W, underlying p ∈ V ∧ ∃ P : Op X V,
        P ∈ operators X V ∧ rest M j s = M.act P (rest M le_top v))) →
    (∀ m : ℕ, ∀ c : (B.O X).ring p, ∃ a, c - (B.O X).reg p a ∈
      (Ideal.map ((B.O X).reg p) (IsLocalRing.maximalIdeal (AlgStalk p))) ^ m) →
    (∀ c : (B.O X).ring p, (B.O X).ev p c = 0 →
      c ∈ Ideal.map ((B.O X).reg p) (IsLocalRing.maximalIdeal (AlgStalk p))) →
    ∃ N : DModule H, Analytifies n M N

end GeoVolumeTwo.DopPointAction
