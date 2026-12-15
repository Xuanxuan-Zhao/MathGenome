import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse

namespace Specs.Geo05

universe u v w

def IsCoarseEmbedding.comp : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {f : X → Y} {g : Y → Z}, IsCoarseEmbedding g → IsCoarseEmbedding f →
    IsCoarseEmbedding (g ∘ f)

def IsCoarseEquivalence.comp : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {f : X → Y} {g : Y → Z}, IsCoarseEquivalence g → IsCoarseEquivalence f →
    IsCoarseEquivalence (g ∘ f)

def IsQuasiIsometricEmbedding.comp : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {f : X → Y} {g : Y → Z}, IsQuasiIsometricEmbedding g → IsQuasiIsometricEmbedding f →
    IsQuasiIsometricEmbedding (g ∘ f)

def IsQuasiIsometry.comp : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {f : X → Y} {g : Y → Z}, IsQuasiIsometry g → IsQuasiIsometry f →
    IsQuasiIsometry (g ∘ f)

def IsQuasiIsometricEmbedding.isCoarseEmbedding : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y}, IsQuasiIsometricEmbedding f → IsCoarseEmbedding f

end Specs.Geo05
