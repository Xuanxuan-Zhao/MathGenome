import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SmoothTangentFamilies

/-- The tangent map of a smooth map is smooth on the total spaces. -/
def contMDiff_tangentMapType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    {f : M → N},
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ContMDiff (𝓘(ℝ, E).tangent) (𝓘(ℝ, F).tangent) ∞
      (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f)

/-- Taking tangent maps preserves composition of smooth maps. -/
def tangentMap_compType : Prop :=
  ∀ {E F G M N Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [ChartedSpace E M] [ChartedSpace F N] [ChartedSpace G Q]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] [IsManifold 𝓘(ℝ, G) ∞ Q]
    {f : M → N} {g : N → Q},
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g →
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, G) (g ∘ f) =
      tangentMap 𝓘(ℝ, F) 𝓘(ℝ, G) g ∘ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f

/-- The canonical product identification is given by the tangent maps of the
projections, and is smooth in both directions. -/
def tangentBundleProdType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N],
    let I := 𝓘(ℝ, E)
    let J := 𝓘(ℝ, F)
    let e := equivTangentBundleProd I M J N
    (⇑e = fun v => (tangentMap (I.prod J) I Prod.fst v,
      tangentMap (I.prod J) J Prod.snd v)) ∧
    ContMDiff (I.prod J).tangent (I.tangent.prod J.tangent) ∞ e ∧
    ContMDiff (I.tangent.prod J.tangent) (I.prod J).tangent ∞ e.symm

/-- Differentiating a smooth family in the manifold variable gives a smooth
map to the target tangent bundle, covering the original family. -/
def contMDiff_tangentMapFamilyType : Prop :=
  ∀ {A E F P M N : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace A P] [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, A) ∞ P] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    {f : P × M → N},
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ f →
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, F).tangent ∞
      (fun q : P × TangentBundle 𝓘(ℝ, E) M =>
        (⟨f (q.1, q.2.proj),
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun x => f (q.1, x)) q.2.proj q.2.2⟩ :
          TangentBundle 𝓘(ℝ, F) N))

end Specs.GeoEleven.SmoothTangentFamilies
