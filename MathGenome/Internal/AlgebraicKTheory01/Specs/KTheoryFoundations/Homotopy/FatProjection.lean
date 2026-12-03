import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-! The free completion of the faces of a simplicial set and its comparison map. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.Topology

open TopologyModelSpec

def singularEvaluationModel {X : SSet.{u}} {Y : TopCat.{u}}
    (a : X ⟶ TopCat.toSSet.obj Y) : realization.obj X ⟶ Y :=
  realization.map a ≫ sSetTopAdj.counit.app Y

namespace FatRealization

/-- A simplex of the free degeneracy completion of the faces of `X`. Its
label is an arbitrary simplex of `X`, including an old degenerate simplex. -/
structure Simplex (X : SSet.{u}) (n : SimplexCategory) where
  target : SimplexCategory
  projection : n ⟶ target
  epi_projection : Epi projection
  label : X.obj (op target)

private theorem simplex_ext {X : SSet.{u}} {n : SimplexCategory} {x y : Simplex X n}
    (h : x.target = y.target) (hp : x.projection ≫ eqToHom h = y.projection)
    (ha : X.map (eqToHom h.symm).op x.label = y.label) : x = y := by
  cases x
  cases y
  dsimp at h
  cases h
  simp at hp ha
  cases hp
  cases ha
  rfl

/-- To restrict a completed simplex, first factor the composite operator as
a surjection followed by an injection and restrict its label along the injection. -/
def restrict {X : SSet.{u}} {m n : SimplexCategory} (f : m ⟶ n)
    (x : Simplex X n) : Simplex X m :=
  let g := f ≫ x.projection
  ⟨image g, factorThruImage g, inferInstance, X.map (image.ι g).op x.label⟩

private theorem restrict_factorization {X : SSet.{u}} {m n j : SimplexCategory}
    (f : m ⟶ n) (x : Simplex X n) (e : m ⟶ j) [Epi e] (i : j ⟶ x.target) [Mono i]
    (h : e ≫ i = f ≫ x.projection) :
    restrict f x = ⟨j, e, inferInstance, X.map i.op x.label⟩ := by
  let g := f ≫ x.projection
  have hj : image g = j := SimplexCategory.image_eq h
  let e' : m ⟶ image g := e ≫ eqToHom hj.symm
  let i' : image g ⟶ x.target := eqToHom hj ≫ i
  have he' : Epi e' := inferInstanceAs (Epi (e ≫ eqToHom hj.symm))
  have hi' : Mono i' := inferInstanceAs (Mono (eqToHom hj ≫ i))
  have h' : e' ≫ i' = g := by simpa [e', i', Category.assoc] using h
  have h₁ := SimplexCategory.factorThruImage_eq h'
  have h₂ := SimplexCategory.image_ι_eq h'
  apply simplex_ext hj
  · change factorThruImage g ≫ eqToHom hj = e
    simp [h₁, e']
  · change X.map (eqToHom hj.symm).op (X.map (image.ι g).op x.label) =
      X.map i.op x.label
    rw [← Functor.map_comp_apply, ← op_comp, h₂]
    simp [i']

/-- The simplicial set whose ordinary realization uses only the face
identifications of the original simplicial set. -/
abbrev completionModel (X : SSet.{u}) : SSet.{u} where
  obj n := Simplex X n.unop
  map f := ↾fun x => restrict f.unop x
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    let : Epi x.projection := x.epi_projection
    change restrict (𝟙 n.unop) x = x
    obtain ⟨j, e, he, a⟩ := x
    let x' : Simplex X n.unop := ⟨j, e, he, a⟩
    have h := restrict_factorization (𝟙 n.unop) x' e (𝟙 j) (by simp [x'])
    simpa [x'] using h
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change restrict (g.unop ≫ f.unop) x = restrict g.unop (restrict f.unop x)
    let v := f.unop ≫ x.projection
    let w := g.unop ≫ factorThruImage v
    have h : factorThruImage w ≫ (image.ι w ≫ image.ι v) =
        (g.unop ≫ f.unop) ≫ x.projection := by
      rw [← Category.assoc (factorThruImage w), image.fac]
      simp [w, v, Category.assoc]
    rw [restrict_factorization _ _ _ _ h]
    change (⟨image w, factorThruImage w, inferInstance,
      X.map (image.ι w ≫ image.ι v).op x.label⟩ : Simplex X _) =
      ⟨image w, factorThruImage w, inferInstance,
        X.map (image.ι w).op (X.map (image.ι v).op x.label)⟩
    rw [op_comp, Functor.map_comp_apply]

/-- Forget the additional degeneracy information. -/
def projectionModel (X : SSet.{u}) : completionModel X ⟶ X where
  app n := ↾fun x => X.map x.projection.op x.label
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    change X.map (factorThruImage (f.unop ≫ x.projection)).op
        (X.map (image.ι (f.unop ≫ x.projection)).op x.label) =
      X.map f (X.map x.projection.op x.label)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, image.fac, op_comp]
    rfl

/-- Its original simplices are represented by the identity projections. -/
def ofSimplexModel {X : SSet.{u}} {n : SimplexCategory} (a : X.obj (op n)) :
    Simplex X n :=
  ⟨n, 𝟙 n, inferInstance, a⟩

theorem restrict_ofSimplex {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) [Mono f] (a : X.obj (op n)) :
    (completionModel X).map f.op (ofSimplexModel a) = ofSimplexModel (X.map f.op a) := by
  change restrict f (ofSimplexModel a) = ofSimplexModel (X.map f.op a)
  let i : m ⟶ (ofSimplexModel a).target := f
  let : Mono i := inferInstanceAs (Mono f)
  exact restrict_factorization f (ofSimplexModel a) (𝟙 m) i (by simp [ofSimplexModel, i])


/-- The completion preserves the action on the original simplex labels. -/
def map {X Y : SSet.{u}} (f : X ⟶ Y) : completionModel X ⟶ completionModel Y where
  app _ := ↾fun x => ⟨x.target, x.projection, x.epi_projection, f.app _ x.label⟩
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro x
    let h := g.unop ≫ x.projection
    change (⟨image h, factorThruImage h, inferInstance,
      f.app _ (X.map (image.ι h).op x.label)⟩ : Simplex Y _) =
      ⟨image h, factorThruImage h, inferInstance,
        Y.map (image.ι h).op (f.app _ x.label)⟩
    rw [NatTrans.naturality_apply]

/-- Free degeneracy completion after forgetting the old degeneracy operators. -/
def functor : SSet.{u} ⥤ SSet.{u} where
  obj := completionModel
  map := map
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection from the fat model to the original simplicial set is natural. -/
def projectionNatTransModel : functor.{u} ⟶ 𝟭 (SSet.{u}) where
  app := projectionModel
  naturality X Y f := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro x
    change Y.map x.projection.op (f.app _ x.label) =
      f.app _ (X.map x.projection.op x.label)
    rw [NatTrans.naturality_apply]

/-- Compatible simplex charts define a simplicial map to the singular set. -/
def singularChartMapModel {S : SSet.{u}} {Z : TopCat.{u}}
    (D : ∀ {n : SimplexCategory}, S.obj (op n) → C((StdSimplex ℝ (Fin (n.len + 1))), Z))
    (hD : ∀ {m n : SimplexCategory} (f : m ⟶ n) x t,
      D (S.map f.op x) t = D x (t.map f)) :
    S ⟶ TopCat.toSSet.obj Z where
  app n := ↾fun x => (Z.toSSetObjEquiv n).symm (D x)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    change (Z.toSSetObjEquiv n).symm (D (S.map f x)) =
      (TopCat.toSSet.obj Z).map f (Z.toSSetObjEquiv m |>.symm (D x))
    have he := TopCat.toSSetObjEquiv_symm_naturality f.unop (D x)
    apply Eq.trans _ he.symm
    apply congrArg (Z.toSSetObjEquiv n).symm
    exact ContinuousMap.ext (hD f.unop x)


end FatRealization

namespace FatProjectionSpec

open FatRealization P202.Topology.DiskBoundaryFilling

abbrev completionType := SSet.{u} → SSet.{u}
abbrev completionValue : completionType.{u} := completionModel

abbrev projectionType := (X : SSet.{u}) → completionModel X ⟶ X
abbrev projectionValue : projectionType.{u} := projectionModel

abbrev ofSimplexType :=
  ∀ {X : SSet.{u}} {n : SimplexCategory}, X.obj (op n) → Simplex X n
abbrev ofSimplexValue : ofSimplexType.{u} := @ofSimplexModel

abbrev projectionNatTransType := functor.{u} ⟶ 𝟭 (SSet.{u})
abbrev projectionNatTransValue : projectionNatTransType.{u} := projectionNatTransModel

abbrev singularEvaluationType :=
  ∀ {X : SSet.{u}} {Y : TopCat.{u}}, (X ⟶ TopCat.toSSet.obj Y) → (realization.obj X ⟶ Y)
abbrev singularEvaluationValue : singularEvaluationType.{u} := @singularEvaluationModel

abbrev singularChartMapType :=
  ∀ {S : SSet.{u}} {Z : TopCat.{u}}
    (D : ∀ {n : SimplexCategory}, S.obj (op n) → C(StdSimplex ℝ (Fin (n.len + 1)), Z)),
    (∀ {m n : SimplexCategory} (f : m ⟶ n) x t, D (S.map f.op x) t = D x (t.map f)) →
    (S ⟶ TopCat.toSSet.obj Z)
abbrev singularChartMapValue : singularChartMapType.{u} := @singularChartMapModel

def ofSimplexNondegenerate : Prop :=
  ∀ {X : SSet.{u}} {n : ℕ} (a : X _⦋n⦌),
    (ofSimplexModel a : (completionModel X) _⦋n⦌) ∈ (completionModel X).nonDegenerate n

def existsOfSimplexOfNondegenerate : Prop :=
  ∀ {X : SSet.{u}} {n : ℕ} (a : (completionModel X).nonDegenerate n),
    ∃ b : X _⦋n⦌, ofSimplexModel b = a.val

def restrictNondegenerate : Prop :=
  ∀ {X : SSet.{u}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f]
    (a : (completionModel X).nonDegenerate n),
    (completionModel X).map f.op a.val ∈ (completionModel X).nonDegenerate m

def singularCounitSimplexMap : Prop :=
  ∀ (Y : TopCat.{u}) {n : SimplexCategory} (a : (TopCat.toSSet.obj Y).obj (op n)),
    simplexMap a ≫ sSetTopAdj.counit.app Y = a.down

def singularChartMapEvaluation : Prop :=
  ∀ {S : SSet.{u}} {Z : TopCat.{u}}
    (D : ∀ {n : SimplexCategory}, S.obj (op n) → C(StdSimplex ℝ (Fin (n.len + 1)), Z))
    (hD : ∀ {m n : SimplexCategory} (f : m ⟶ n) x t, D (S.map f.op x) t = D x (t.map f))
    {n : SimplexCategory} (x : S.obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))),
    singularEvaluationModel (singularChartMapModel D hD) (simplexMap x (ULift.up t)) = D x t

def sphereHomotopyLift : Prop :=
  ∀ (X : SSet.{u}) [X.Finite] (n : ℕ) (b : C(UnitSphere (n + 2), realization.obj X)),
    ∃ bFat : C(UnitSphere (n + 2), realization.obj (completionModel X)),
      b.Homotopic ((realization.map (projectionModel X)).hom.comp bFat)

end FatProjectionSpec

end KTheoryFoundations.Topology
