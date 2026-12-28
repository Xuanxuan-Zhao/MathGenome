import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

-- The index n denotes dimension n+1 throughout the positive-degree constructions.
abbrev collapseBoundary (n : ℕ) : (∂Δ[n+1] : SSet.{u}) ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from _

abbrev SimplexSphere (n : ℕ) : SSet.{u} :=
  pushout (BoundaryInclusion (n+1)) (collapseBoundary n)

abbrev sphereProjection (n : ℕ) : Δ[n+1] ⟶ SimplexSphere.{u} n :=
  pushout.inl _ _

abbrev spherePoint (n : ℕ) : Δ[0] ⟶ SimplexSphere.{u} n :=
  pushout.inr _ _

variable {K L : SSet.{u}} (v : K _⦋0⦌)

/-- Fiber of evaluation at the collapsed boundary. Restriction to the
point times the parameter simplex must be the constant family at v. -/
def EvaluationFiber (n : ℕ) : (SimplicialExponential (SimplexSphere n) K).Subcomplex where
  obj m := {f | spherePoint n ▷ SSet.stdSimplex.obj m.unop ≫ f = SSet.const v}
  map {a b} g := by
    intro f hf
    change spherePoint n ▷ _ ≫ f = SSet.const v at hf
    exact congrArg (fun h => Δ[0] ◁ SSet.stdSimplex.map g.unop ≫ h) hf

abbrev BasedClasses (v : K _⦋0⦌) (j : ℕ) : Type u := match j with
  | .zero => VertexComponents K
  | .succ n => VertexComponents (EvaluationFiber v n).toSSet

def basedPoint (j : ℕ) : BasedClasses v j := match j with
  | .zero => SSet.π₀.mk v
  | .succ n => SSet.π₀.mk (X := (EvaluationFiber v n).toSSet) ⟨SSet.const v, rfl⟩

def fiberPostcompose {w : L _⦋0⦌} (f : K ⟶ L) (h : f.app _ v = w) (n : ℕ) :
    (EvaluationFiber v n).toSSet ⟶ (EvaluationFiber w n).toSSet where
  app m := TypeCat.ofHom fun x => ⟨x.val ≫ f, by
    change spherePoint n ▷ _ ≫ x.val ≫ f = SSet.const w
    rw [← Category.assoc, show spherePoint n ▷ _ ≫ x.val = SSet.const v from x.property,
      SSet.const_comp, h]⟩
  naturality _ _ _ := rfl

def basedMap {w : L _⦋0⦌} (f : K ⟶ L) (h : f.app _ v = w) (j : ℕ) :
    BasedClasses v j → BasedClasses w j := match j with
  | .zero => SSet.mapπ₀ f
  | .succ n => SSet.mapπ₀ (fiberPostcompose v f h n)

abbrev BasedRepresentative (n : ℕ) :=
  {a : Δ[n+1] ⟶ K // BoundaryInclusion (n+1) ≫ a = SSet.const v}

def descendRepresentative {n : ℕ} (a : BasedRepresentative v n) : SimplexSphere n ⟶ K :=
  pushout.desc (g := collapseBoundary n) a.val (SSet.const v) (by rw [SSet.comp_const]; exact a.property)

def representativeVertex {n : ℕ} (a : BasedRepresentative v n) :
    (EvaluationFiber v n).toSSet _⦋0⦌ :=
  ⟨fst _ _ ≫ descendRepresentative v a, by
    change spherePoint n ▷ Δ[0] ≫ fst _ _ ≫ descendRepresentative v a = SSet.const v
    rw [← Category.assoc, whiskerRight_fst, Category.assoc]
    unfold spherePoint descendRepresentative
    rw [pushout.inr_desc, SSet.comp_const]⟩

def basedClass {n : ℕ} (a : BasedRepresentative v n) : BasedClasses v (n+1) :=
  SSet.π₀.mk (X := (EvaluationFiber v n).toSSet) (representativeVertex v a)

def postRepresentative {w : L _⦋0⦌} (f : K ⟶ L) (h : f.app _ v = w)
    {n : ℕ} (a : BasedRepresentative v n) : BasedRepresentative w n :=
  ⟨a.val ≫ f, by rw [← Category.assoc, a.property, SSet.const_comp, h]⟩

set_option linter.unusedVariables false

def collapseBoundaryType := ∀ n : ℕ, (∂Δ[n+1] : SSet.{u}) ⟶ Δ[0]
def SimplexSphereType := ℕ → SSet.{u}
def sphereProjectionType := ∀ n : ℕ, Δ[n+1] ⟶ SimplexSphere.{u} n
def spherePointType := ∀ n : ℕ, Δ[0] ⟶ SimplexSphere.{u} n
def EvaluationFiberType := ∀ {K : SSet.{u}} (v : K _⦋0⦌) (n : ℕ),
  (SimplicialExponential (SimplexSphere n) K).Subcomplex
def BasedClassesType := ∀ {K : SSet.{u}} (v : K _⦋0⦌), ℕ → Type u
def basedPointType := ∀ {K : SSet.{u}} (v : K _⦋0⦌) (j : ℕ), BasedClasses v j
def fiberPostcomposeType := ∀ {K L : SSet.{u}} (v : K _⦋0⦌) {w : L _⦋0⦌}
  (f : K ⟶ L) (h : f.app _ v = w) (n : ℕ),
  (EvaluationFiber v n).toSSet ⟶ (EvaluationFiber w n).toSSet
def basedMapType := ∀ {K L : SSet.{u}} (v : K _⦋0⦌) {w : L _⦋0⦌}
  (f : K ⟶ L) (h : f.app _ v = w) (j : ℕ), BasedClasses v j → BasedClasses w j
def BasedRepresentativeType := ∀ {K : SSet.{u}} (v : K _⦋0⦌), ℕ → Type u
def descendRepresentativeType := ∀ {K : SSet.{u}} (v : K _⦋0⦌) {n : ℕ},
  BasedRepresentative v n → (SimplexSphere n ⟶ K)
def representativeVertexType := ∀ {K : SSet.{u}} (v : K _⦋0⦌) {n : ℕ},
  BasedRepresentative v n → (EvaluationFiber v n).toSSet _⦋0⦌
def basedClassType := ∀ {K : SSet.{u}} (v : K _⦋0⦌) {n : ℕ},
  BasedRepresentative v n → BasedClasses v (n+1)
def postRepresentativeType := ∀ {K L : SSet.{u}} (v : K _⦋0⦌) {w : L _⦋0⦌}
  (f : K ⟶ L) (h : f.app _ v = w) {n : ℕ}, BasedRepresentative v n → BasedRepresentative w n

-- These identifications hold even before imposing the Kan condition.
def basedClass_surjectiveType : Prop := ∀ {K : SSet.{u}} (v : K _⦋0⦌) (n : ℕ),
  Function.Surjective (basedClass v (n := n))
def basedClass_eq_iffType : Prop := ∀ {K : SSet.{u}} (v : K _⦋0⦌) {n : ℕ}
  (a b : BasedRepresentative v n), basedClass v a = basedClass v b ↔
  Relation.EqvGen (fun x y : BasedRepresentative v n =>
    ElementaryHomotopyRel ∂Δ[n+1] x.val y.val) a b
def basedClass_constType : Prop := ∀ {K : SSet.{u}} (v : K _⦋0⦌) (n : ℕ),
  basedClass v (n := n) ⟨SSet.const v, rfl⟩ = basedPoint v (n+1)
def basedMap_pointType : Prop := ∀ {K L : SSet.{u}} (v : K _⦋0⦌) {w : L _⦋0⦌}
  (f : K ⟶ L) (h : f.app _ v = w) (j : ℕ), basedMap v f h j (basedPoint v j) = basedPoint w j
def basedMap_classType : Prop := ∀ {K L : SSet.{u}} (v : K _⦋0⦌) {w : L _⦋0⦌}
  (f : K ⟶ L) (h : f.app _ v = w) {n : ℕ} (a : BasedRepresentative v n),
  basedMap v f h (n+1) (basedClass v a) = basedClass w (postRepresentative v f h a)

end Specs.JointFoundations.FND08
