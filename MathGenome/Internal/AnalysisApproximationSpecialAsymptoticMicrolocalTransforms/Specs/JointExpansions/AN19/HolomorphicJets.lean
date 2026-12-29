import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorSheaf
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GermBridge

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology
universe u
namespace JointExpansions.AN19.JetSpec
open AnalyticSpec OperatorSpec
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n m : ℕ} (e : coordinateChart A n) {U : Opens X}

abbrev Indices (n p : ℕ) := ↥(GermSpec.below n (p+1))
abbrev Coefficients (n p : ℕ) (U : Opens X) := Indices n p → Scalars O.ring U

/-- The formula acts on every local input. A local chart representative
may be chosen independently at each evaluation point. -/
def Normal {p : ℕ} (P : Fields O U) (a : Coefficients O n p U) : Prop :=
  ∀ {V : Opens X} (i : V ⟶ U) (s : Scalars O.ring V), ∃ t : Scalars O.ring V,
    (∀ x : V, P (i x) (TopCat.Presheaf.germ O.ring.obj V x.val x.property s) =
      TopCat.Presheaf.germ O.ring.obj V x.val x.property t) ∧
    ∀ (x : V) (g : Cn n → ℂ),
      (∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ V, O.eval V s ⟨y,hy⟩ = g (e.val y)) →
      O.eval V t x = ∑ α : Indices n p, O.eval U (a α) (i x) * mixedDeriv α.val g (e.val x.val)

def topValue {p : ℕ} (a : Coefficients O n p U) (x : U) (ζ : Cn n) : ℂ :=
  ∑ α : Indices n p, if ∑ j, α.val j = p then O.eval U (a α) x * multiPow ζ α.val else 0

def normalForm : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A n) (U : Opens X), U ≤ chartDomain e →
    ∀ (p : ℕ) (P : filtration O U p), ∃! a : Coefficients O n p U, Normal O e P.val.val a

def realization : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A n) (U : Opens X), U ≤ chartDomain e →
    ∀ (p : ℕ) (a : Coefficients O n p U), ∃! P : filtration O U p, Normal O e P.val.val a

def transformation : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n m : ℕ} (e : coordinateChart A n) (d : coordinateChart A m) (U : Opens X)
    (h : U ≤ chartDomain e ⊓ chartDomain d) (p : ℕ) (P : filtration O U p)
    (a : Coefficients O n p U) (b : Coefficients O m p U),
    Normal O e P.val.val a → Normal O d P.val.val b →
    ∀ (x : U) (ζ : Cn m),
      topValue O a x (cotangentChange e d ⟨x.val,h x.property⟩ ζ) = topValue O b x ζ

end JointExpansions.AN19.JetSpec
