import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Theories

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.RealizationOverlapSpec
open TheoriesSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
universe u

def descend : Prop :=
  ∀ (P : Presentation.{u}) {A B C U V D : Sp.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}
    (hi : letI := P.model; SmashSpec.cofiber i q)
    (hl : letI := P.model; SmashSpec.cofiber l r)
    (a : A ⟶ U) (b : B ⟶ V) (w : i ≫ b = a ≫ l),
    ∃ d : C ⟶ D, q ≫ d = b ≫ r

def weak : Prop :=
  ∀ (P : Presentation.{u}) {A B C U V D : Sp.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}
    (hi : letI := P.model; SmashSpec.cofiber i q)
    (hl : letI := P.model; SmashSpec.cofiber l r)
    (a : A ⟶ U) (b : B ⟶ V) (w : i ≫ b = a ≫ l)
    (d : C ⟶ D) (hd : q ≫ d = b ≫ r) (ha : orthWeak a) (hb : orthWeak b),
    orthWeak d

def lift : Prop :=
  ∀ (P : Presentation.{u}) {A B C U V D : Sp.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}
    (hi : letI := P.model; SmashSpec.cofiber i q)
    (hl : letI := P.model; SmashSpec.cofiber l r)
    {T S : Sp.{u}} (j : T ⟶ S) (u : U ⟶ T) (v : V ⟶ S)
    (hu : letI := P.model; trivialFibrations Sp u)
    (hv : letI := P.model; trivialFibrations Sp v)
    (e : l ≫ v = u ≫ j)
    (h : A ⟶ T) (k : B ⟶ S) (w : i ≫ k = h ≫ j),
    ∃ (a : A ⟶ U) (b : B ⟶ V), i ≫ b = a ≫ l ∧ a ≫ u = h ∧ b ≫ v = k

def agree : Prop :=
  ∀ (P : Presentation.{u}) {A B C U V D : Sp.{u}}
    {i : A ⟶ B} {q : B ⟶ C} {l : U ⟶ V} {r : V ⟶ D}
    (hi : letI := P.model; SmashSpec.cofiber i q)
    (hl : letI := P.model; SmashSpec.cofiber l r)
    {T S : Sp.{u}} (j : T ⟶ S) (u : U ⟶ T) (v : V ⟶ S)
    (hu : letI := P.model; trivialFibrations Sp u)
    (hv : letI := P.model; trivialFibrations Sp v)
    (e : l ≫ v = u ≫ j)
    (a : A ⟶ U) (b : B ⟶ V) (w : i ≫ b = a ≫ l)
    (a' : A ⟶ U) (b' : B ⟶ V) (w' : i ≫ b' = a' ≫ l)
    (ea : a ≫ u = a' ≫ u) (eb : b ≫ v = b' ≫ v)
    (d d' : C ⟶ D) (hd : q ≫ d = b ≫ r) (hd' : q ≫ d' = b' ≫ r),
    orthQ.map d = orthQ.map d'

end IndexGeometry.TOP05.RealizationOverlapSpec
