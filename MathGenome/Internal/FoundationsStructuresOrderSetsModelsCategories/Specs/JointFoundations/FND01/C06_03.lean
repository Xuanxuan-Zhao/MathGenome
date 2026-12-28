import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.MatrixCoordinates

namespace Specs.JointFoundations.FND01.C06_03

universe u v w z i j h i' j'

def finiteCoordinates : Prop :=
  MatrixCoordinates.coordinates.{u,v,i} ∧
  MatrixCoordinates.matrixBijection.{u,v,w,i,j} ∧
  MatrixCoordinates.matrixColumn.{u,v,w,i,j} ∧
  MatrixCoordinates.matrixEvaluation.{u,v,w,i,j} ∧
  MatrixCoordinates.matrixComposition.{u,v,w,z,i,j,h}

def relabel : Prop :=
  ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {J : Type j} [Finite J] {J' : Type j'} [Finite J']
    (b : Module.Basis J K V) (b' : Module.Basis J' K V)
    (ρ : J' ≃ J), (∀ k, b' k = b (ρ k)) →
    ∀ (x : V) (k : J'), b'.equivFun x k = b.equivFun x (ρ k)

def changeBases : Prop :=
  ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]
    {J : Type j} [Finite J] {J' : Type j'} [Finite J']
    {I : Type i} [Finite I] {I' : Type i'} [Finite I']
    (b : Module.Basis J K V) (b' : Module.Basis J' K V)
    (c : Module.Basis I K W) (c' : Module.Basis I' K W) (T : V →ₗ[K] W),
    let A := c.equivFun.toLinearMap.comp (T.comp b.equivFun.symm.toLinearMap)
    let P := b'.equivFun.symm.trans b.equivFun
    let Q := c.equivFun.symm.trans c'.equivFun
    c'.equivFun.toLinearMap.comp (T.comp b'.equivFun.symm.toLinearMap) =
      Q.toLinearMap.comp (A.comp P.toLinearMap)

def conjugation : Prop :=
  ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {J : Type j} [Finite J] {J' : Type j'} [Finite J']
    (b : Module.Basis J K V) (b' : Module.Basis J' K V) (T : V →ₗ[K] V),
    let A := b.equivFun.toLinearMap.comp (T.comp b.equivFun.symm.toLinearMap)
    let Q := b.equivFun.symm.trans b'.equivFun
    b'.equivFun.toLinearMap.comp (T.comp b'.equivFun.symm.toLinearMap) =
      Q.toLinearMap.comp (A.comp Q.symm.toLinearMap)

end Specs.JointFoundations.FND01.C06_03
