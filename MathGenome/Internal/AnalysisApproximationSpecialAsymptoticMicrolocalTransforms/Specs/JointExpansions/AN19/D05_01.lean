import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HolomorphicJets

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.SymbolSpec
open JetSpec AnalyticSpec OperatorSpec
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n : ℕ} (e : coordinateChart A n) {U : Opens X}

open Classical in
def symbol (p : ℕ) (P : operators O U) : U → Cn n → ℂ :=
  if h : ∃ a : Coefficients O n p U, Normal O e P.val a then topValue O h.choose else 0

open Classical in
def baseDiff (f : U → Cn n → ℂ) (x : U) (ζ : Cn n) (j : Fin n) : ℂ :=
  coordinateDeriv j (fun z => if h : e.val.symm z ∈ U then f ⟨_,h⟩ ζ else 0) (e.val x.val)

def poisson (f g : U → Cn n → ℂ) (x : U) (ζ : Cn n) :=
  ∑ j, (coordinateDeriv j (f x) ζ * baseDiff e g x ζ j -
    coordinateDeriv j (g x) ζ * baseDiff e f x ζ j)

/-- On the chart basis the degree p symmetric power in the tangent frame
is represented by the sums of degree p monomials with holomorphic coefficients.
The exact sequence, naturality, transition and product laws present the
graded sheaf isomorphism degree by degree before sheafification. -/
def gradedSymbols : Prop :=
  transformation.{u} ∧
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A n) (U : Opens X), U ≤ chartDomain e →
    (∀ (p : ℕ),
      (Set.range (fun P : filtration O U p => symbol O e p P.val) =
        Set.range (fun a : Coefficients O n p U => topValue O a)) ∧
      (∀ P : filtration O U p, symbol O e p P.val = 0 ↔ P.val ∈ filtration O U (p-1 : ℤ)) ∧
      (∀ P Q : filtration O U p, symbol O e p (P.val + Q.val) =
        symbol O e p P.val + symbol O e p Q.val) ∧
      (∀ (V : Opens X) (i : V ⟶ U) (P : filtration O U p) (x : V),
        symbol O e p (restrictOp O i P.val) x = symbol O e p P.val (i x)) ∧
      (∀ (q : ℕ) (P : filtration O U p) (Q : filtration O U q),
        symbol O e (p+q) (P.val * Q.val) = symbol O e p P.val * symbol O e q Q.val)) ∧
    (∀ j : Fin n, ∃ P : filtration O U 1, ∃ a : Coefficients O n 1 U,
      Normal O e P.val.val a ∧ (∀ α, a α = if α.val = Pi.single j 1 then 1 else 0) ∧
      ∀ x ζ, symbol O e 1 P.val x ζ = ζ j) ∧
    (∀ s : Scalars O.ring U, ∃ P : filtration O U 0,
      (∀ x : U, P.val.val x = AddMonoid.End.mulLeft
        (TopCat.Presheaf.germ O.ring.obj U x.val x.property s)) ∧
      ∀ x ζ, symbol O e 0 P.val x ζ = O.eval U s x)

def orderDrop : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    (U : Opens X) (p q : ℕ) (P : filtration O U p) (Q : filtration O U q),
    P.val * Q.val - Q.val * P.val ∈ filtration O U ((p : ℤ)+q-1) ∧
    (p+q = 0 → P.val * Q.val - Q.val * P.val = 0)

def bracket : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A n) (U : Opens X), U ≤ chartDomain e →
    ∀ (p q : ℕ) (P : filtration O U p) (Q : filtration O U q),
      symbol O e (p+q-1) (P.val * Q.val - Q.val * P.val) =
        poisson e (symbol O e p P.val) (symbol O e q Q.val)

end JointExpansions.AN19.SymbolSpec
