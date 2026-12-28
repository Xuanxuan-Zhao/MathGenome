import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Specs.JointFoundations.FND01.MatrixCoordinates

universe u v w z i j h

def coordinates : Prop :=
  ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {I : Type i} [Fintype I] (b : Module.Basis I K V),
    Function.Bijective (b.equivFun : V → I → K) ∧
      ∀ x : I → K, b.equivFun.symm x = ∑ k, x k • b k

def matrixBijection : Prop :=
  ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {I : Type i} [Fintype I] (b : Module.Basis I K V)
    {W : Type w} [AddCommGroup W] [Module K W]
    {J : Type j} [Fintype J] (c : Module.Basis J K W) [DecidableEq I],
    Function.Bijective (LinearMap.toMatrix b c : (V →ₗ[K] W) → Matrix J I K)

def matrixColumn : Prop :=
  ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {I : Type i} [Fintype I] (b : Module.Basis I K V)
    {W : Type w} [AddCommGroup W] [Module K W]
    {J : Type j} [Fintype J] (c : Module.Basis J K W) [DecidableEq I] (T : V →ₗ[K] W) (k : I) (r : J),
    LinearMap.toMatrix b c T r k = c.equivFun (T (b k)) r

def matrixEvaluation : Prop :=
  ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {I : Type i} [Fintype I] (b : Module.Basis I K V)
    {W : Type w} [AddCommGroup W] [Module K W]
    {J : Type j} [Fintype J] (c : Module.Basis J K W) [DecidableEq I] (T : V →ₗ[K] W) (x : V) (r : J),
    c.equivFun (T x) r = ∑ k, LinearMap.toMatrix b c T r k * b.equivFun x k

def matrixComposition : Prop :=
  ∀ {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {I : Type i} [Fintype I] (b : Module.Basis I K V)
    {W : Type w} [AddCommGroup W] [Module K W]
    {J : Type j} [Fintype J] (c : Module.Basis J K W) [DecidableEq I]
    {Z : Type z} [AddCommGroup Z] [Module K Z]
    {H : Type h} [Fintype H] (d : Module.Basis H K Z) [DecidableEq J]
    (T : V →ₗ[K] W) (U : W →ₗ[K] Z),
    LinearMap.toMatrix b d (U.comp T) = LinearMap.toMatrix c d U * LinearMap.toMatrix b c T

end Specs.JointFoundations.FND01.MatrixCoordinates
