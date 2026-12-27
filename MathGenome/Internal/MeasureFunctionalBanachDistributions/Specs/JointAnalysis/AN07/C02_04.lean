import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.QuotientSeminorm
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

namespace JointAnalysis.AN07.C02_04Spec

universe u v w

def Restriction : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {ι : Type w} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (M : Submodule 𝕜 E) (p : ι → Seminorm 𝕜 E),
    WithSeminorms p → WithSeminorms (fun i => (p i).comp M.subtype)

def QuotientFamily : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {ι : Type w} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (M : Submodule 𝕜 E) (p : ι → Seminorm 𝕜 E),
    WithSeminorms p → WithSeminorms
      (fun s : Finset ι => QuotientSeminormSpec.quotientValue M (s.sup p))

def Projection : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] (M : Submodule 𝕜 E),
    IsLinearMap 𝕜 M.mkQ ∧ Continuous M.mkQ ∧ IsOpenMap M.mkQ

def Outgoing : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {Y : Type w} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [TopologicalSpace Y]
    (M : Submodule 𝕜 E) (f : E ⧸ M → Y), Continuous f ↔ Continuous (f ∘ M.mkQ)

def Hausdorff : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] (M : Submodule 𝕜 E),
    T2Space (E ⧸ M) ↔ IsClosed (M : Set E)

end JointAnalysis.AN07.C02_04Spec
