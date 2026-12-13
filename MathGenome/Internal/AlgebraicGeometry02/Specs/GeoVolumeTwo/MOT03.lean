import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointed
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDetection

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial AlgebraicGeometry
noncomputable section
universe u
namespace GeoVolumeTwo.MOT03
open Mot MotSite MotGerms Mot.Motivic Mot.Relations SSet.HomotopyCategory

variable {k : Type u} [Field k]

/-- The diagram sending a marked neighborhood to evaluation at its domain. -/
def evaluations {X : Site k} (x : (obj X).left) :
    (nerve (Neighborhood x)).op ⟶ Mapping (P k) Spaces.{u} :=
  SSet.opFunctor.map (nerveMap (forgetN x)) ≫
    curry ((β_ _ _).hom ≫ uncurry (𝟙 (P k)))

/-- The full neighborhood category is essentially small. Require the colimit
to compute the germ at every presheaf, with its functorial action on maps. -/
def IsGerm {X : Site k} (x : (obj X).left) (G : P k ⟶ Spaces.{u}) : Prop :=
  ∃ c : Vertex (cocones (evaluations x)), apex _ c = Named G ∧
    ∀ z : Vertex (P k), ∃ d,
      MappingPointwise.imageCocone (MappingCore.evaluate _ z) _ c d ∧ IsColimit _ d

def Nisnevich (M : Model k) : Prop :=
  ∃ G : ∀ X : Site k, (obj X).left → (P k ⟶ Spaces.{u}),
    (∀ X x, IsGerm (X := X) x (G X x)) ∧
    (∀ a : Arrow (P k), Inverts {a} M.nis.L ↔ ∀ X x, Inverts {a} (G X x)) ∧
    ∃ η : P k ⟶ Mapping Δ[1] (P k),
      η ≫ evalAt _ 1 0 = 𝟙 _ ∧ η ≫ evalAt _ 1 1 = M.nis.L ≫ M.nis.R ∧
      ∀ z, (∀ y, Local (maps M.empty ∪ maps M.squares) y →
        Orthogonal (component η z) y) ∧ ∀ X x, Inverts {component η z} (G X x)

abbrev base (k : Type u) [Field k] := Spec (CommRingCat.of k)

/-- Use coordinates on P¹ in which the omitted rational point is infinity.
The open immersion into affine space has exactly the complement of zero as image. -/
structure Coordinates (k : Type u) [Field k] where
  T : Site k
  X : Site k
  U : Site k
  W : Site k
  point : IsIso (obj T).hom
  proj : obj X ≅ projectiveSpace (base k) 1
  infinity : T ⟶ X
  chart : U ⟶ X
  openChart : IsOpenImmersion (MotSite.arrow chart)
  chartRange : Set.range (MotSite.arrow chart) = (Set.range (MotSite.arrow infinity))ᶜ
  affine : (obj U).left ≅ 𝔸(PUnit.{u+1}; base k)
  over : affine.hom ≫ (𝔸(PUnit.{u+1}; base k) ↘ base k) = (obj U).hom
  puncture : W ⟶ U
  openPuncture : IsOpenImmersion (MotSite.arrow puncture)
  punctureRange : Set.range (MotSite.arrow puncture ≫ affine.hom) =
    (Set.range (AffineSpace.homOfVector (𝟙 (base k)) (fun _ : PUnit.{u+1} => 0)))ᶜ

abbrev represented (M : Model k) := M.j ≫ localization M
abbrev image (M : Model k) (X : Site k) : Vertex (H M) := (represented M).app _ (nerveEquiv.symm X)

/-- Compute the pointed quotient as the pushout U ← W → * with its
canonical point. Both sections are specified as actual edges. -/
def Cofiber (M : Model k) (D : Coordinates k) : Prop :=
  let t := image M D.T
  Mot.Pointed.Terminal t ∧
  ∃ (p q : Vertex (Mot.Pointed.Under t)) (f : Span ⟶ H M) (c : Vertex (cocones f)),
    p.val.1 = image M D.X ∧
    component (Mot.Pointed.sectionMap t) p =
      (represented M).app _ (nerve.edgeMk D.infinity).edge ∧
    SSet.yonedaEquiv (branch 2 (by decide) ≫ f) =
      (represented M).app _ (nerve.edgeMk D.puncture).edge ∧
    (H M).δ 0 (SSet.yonedaEquiv (branch 1 (by decide) ≫ f)) = t ∧
    IsColimit f c ∧ q.val.1 = apex f c ∧
    component (Mot.Pointed.sectionMap t) q =
      component (legs f c) ((branch 1 (by decide)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) ∧
    Nonempty (mk p ≅ mk q)

def Expected.construction : Prop :=
  ∀ (k : Type u) [Field k], ∃ M : Model k, Nonempty (Mot.Pointed.Construction M) ∧
    Presentable.{u+1,u} (H M) ∧ Nisnevich M ∧ ∃ D : Coordinates k, Cofiber M D

end GeoVolumeTwo.MOT03
