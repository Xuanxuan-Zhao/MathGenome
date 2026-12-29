import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegral

open MeasureTheory
noncomputable section
namespace A056.OT

/- In AN-20 these measurable spaces are Borel on nonempty complete separable
metric spaces. The product measurable space is then Borel by productBorel.
The formulas are total, with IsCost specifying the domain in Definition 1.1.1.
This also lets later results use them with integrable lower bounds. -/
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def IsCost (c : X × Y → EReal) : Prop :=
  Measurable c ∧ ∃ a : ℝ, ∀ z, (a : EReal) ≤ c z

def couplings (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : Set (ProbabilityMeasure (X × Y)) :=
  {π | π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

def graphLaw (μ : ProbabilityMeasure X) (T : X → Y) (_hT : Measurable T) : ProbabilityMeasure (X × Y) :=
  μ.map (fun x => (x, T x))

def IsTransportMap (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (T : X → Y) : Prop :=
  Measurable T ∧ μ.map T = ν

def planCost (c : X × Y → EReal) (π : ProbabilityMeasure (X × Y)) : EReal :=
  A056.OT.integral (π : Measure (X × Y)) c

def mapCost (c : X × Y → EReal) (μ : ProbabilityMeasure X) (T : X → Y) : EReal :=
  A056.OT.integral (μ : Measure X) (fun x => c (x, T x))

def kantorovich (c : X × Y → EReal) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : EReal :=
  ⨅ π ∈ couplings μ ν, planCost c π

def monge (c : X × Y → EReal) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : EReal :=
  ⨅ T : X → Y, ⨅ _ : IsTransportMap μ ν T, mapCost c μ T

def IsOptimalPlan (c : X × Y → EReal) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (π : ProbabilityMeasure (X × Y)) : Prop :=
  π ∈ couplings μ ν ∧ planCost c π = kantorovich c μ ν

def IsOptimalMap (c : X × Y → EReal) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (T : X → Y) : Prop :=
  IsTransportMap μ ν T ∧ mapCost c μ T = monge c μ ν

namespace Spec

def isCostType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_c : X × Y → EReal), Prop

def transportPlansType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_μ : ProbabilityMeasure X) (_ν : ProbabilityMeasure Y), Set (ProbabilityMeasure (X × Y))

def graphPlanType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_μ : ProbabilityMeasure X) (T : X → Y) (_hT : Measurable T), ProbabilityMeasure (X × Y)

def isTransportMapType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_μ : ProbabilityMeasure X) (_ν : ProbabilityMeasure Y) (_T : X → Y), Prop

def transportCostType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_c : X × Y → EReal) (_π : ProbabilityMeasure (X × Y)), EReal

def transportMapCostType := ∀ {X Y : Type*} [MeasurableSpace X]
    (_c : X × Y → EReal) (_μ : ProbabilityMeasure X) (_T : X → Y), EReal

def kantorovichValueType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_c : X × Y → EReal) (_μ : ProbabilityMeasure X) (_ν : ProbabilityMeasure Y), EReal

def mongeValueType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_c : X × Y → EReal) (_μ : ProbabilityMeasure X) (_ν : ProbabilityMeasure Y), EReal

def isOptimalPlanType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_c : X × Y → EReal) (_μ : ProbabilityMeasure X) (_ν : ProbabilityMeasure Y) (_π : ProbabilityMeasure (X × Y)), Prop

def isOptimalMapType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (_c : X × Y → EReal) (_μ : ProbabilityMeasure X) (_ν : ProbabilityMeasure Y) (_T : X → Y), Prop

end Spec
end A056.OT
