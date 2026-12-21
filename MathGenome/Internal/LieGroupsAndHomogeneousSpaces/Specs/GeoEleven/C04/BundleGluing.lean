import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.BundleCharts
import Mathlib.Topology.Constructions.SumProd

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Specs.GeoEleven.BundleGluing

universe u v w uB uF

variable {B : Type u} {F : Type v} {ι : Type w} [TopologicalSpace B]
  {U : ι → Opens B}

/-- The map indexed by i,j takes coordinates in chart j to coordinates in chart i. -/
structure Cocycle (U : ι → Opens B) (F : Type v) where
  change : ∀ i j, ((U i : Set B) ∩ U j : Set B) → F → F
  identity : ∀ i (b : U i) f, change i i ⟨b, b.property, b.property⟩ f = f
  comp : ∀ i j k {b : B} (hi : b ∈ U i) (hj : b ∈ U j) (hk : b ∈ U k) f,
    change i j ⟨b, hi, hj⟩ (change j k ⟨b, hj, hk⟩ f) = change i k ⟨b, hi, hk⟩ f

abbrev LocalProducts (U : ι → Opens B) (F : Type v) := Σ i, U i × F

/-- The cocycle law makes a single change of chart an equivalence relation. -/
def gluingSetoid (D : Cocycle U F) : Setoid (LocalProducts U F) where
  r x y := ∃ h : x.2.1.val ∈ U y.1,
    x.2.1.val = y.2.1.val ∧ D.change y.1 x.1 ⟨x.2.1, h, x.2.1.property⟩ x.2.2 = y.2.2
  iseqv := by
    constructor
    · rintro ⟨i, b, f⟩
      exact ⟨b.property, rfl, D.identity i b f⟩
    · rintro ⟨i, ⟨b, hi⟩, f⟩ ⟨j, ⟨_, hj⟩, g⟩ ⟨_, rfl, h⟩
      refine ⟨hi, rfl, ?_⟩
      change D.change i j ⟨b, hi, hj⟩ g = f
      change D.change j i ⟨b, hj, hi⟩ f = g at h
      rw [← h, D.comp i j i hi hj hi, D.identity i ⟨b, hi⟩ f]
    · rintro ⟨i, ⟨b, hi⟩, f⟩ ⟨j, ⟨_, hj⟩, g⟩ ⟨k, ⟨_, hk⟩, l⟩
        ⟨_, rfl, h⟩ ⟨_, rfl, h'⟩
      refine ⟨hk, rfl, ?_⟩
      change D.change k i ⟨b, hk, hi⟩ f = l
      change D.change j i ⟨b, hj, hi⟩ f = g at h
      change D.change k j ⟨b, hk, hj⟩ g = l at h'
      rw [← D.comp k j i hk hj hi, h, h']

/-- The topology on this quotient is the quotient of the sigma topology
of the local products. -/
abbrev TotalSpace (D : Cocycle U F) := Quotient (gluingSetoid D)

def includeProduct (D : Cocycle U F) (i : ι) (x : U i × F) : TotalSpace D :=
  Quotient.mk _ ⟨i, x⟩

def projection (D : Cocycle U F) : TotalSpace D → B :=
  Quotient.lift (fun x : LocalProducts U F => x.2.1.val) (fun _ _ h => h.choose_spec.1)

/-- Totalized identity off the overlap for smoothness on the overlap. -/
noncomputable def transition (D : Cocycle U F) (i j : ι) (p : B × F) : B × F :=
  open Classical in
  if h : p.1 ∈ (U i : Set B) ∩ U j then (p.1, D.change i j ⟨p.1, h⟩ p.2) else p

def quotientProductChartsType : Prop :=
  ∀ {B : Type u} {F : Type v} {ι : Type w} [TopologicalSpace B] [TopologicalSpace F]
    {U : ι → Opens B} (D : Cocycle U F) (_cover : ∀ b : B, ∃ i, b ∈ U i),
    (∀ i j, ContinuousOn (transition D i j) (Prod.fst ⁻¹' ((U i : Set B) ∩ U j))) →
    Continuous (projection D) ∧
    (∀ i, IsOpen (projection D ⁻¹' (U i : Set B)) ∧
      ∃ e : U i × F ≃ₜ (projection D ⁻¹' (U i : Set B)),
        ∀ x, (e x).val = includeProduct D i x) ∧
    (∀ i j (b : ((U i : Set B) ∩ U j : Set B)) f,
      includeProduct D j (⟨b, b.property.2⟩, f) =
        includeProduct D i (⟨b, b.property.1⟩, D.change i j b f)) ∧
    (T2Space B → T2Space F → T2Space (TotalSpace D)) ∧
    (SecondCountableTopology B → SecondCountableTopology F →
      SecondCountableTopology (TotalSpace D))

/-- Smooth gluing in the ordinary product model. Surjectivity follows for
nonempty fibers. Empty fibers still give the indicated full product charts. -/
def smoothGluingType : Prop :=
  ∀ {B : Type u} {F : Type v} {ι : Type w} [TopologicalSpace B] [TopologicalSpace F]
    {U : ι → Opens B} {EB : Type uB} {EF : Type uF}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [ChartedSpace EB B] [ChartedSpace EF F] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EF]
    [T2Space B] [T2Space F] [SecondCountableTopology B] [SecondCountableTopology F]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EF) ∞ F]
    (D : Cocycle U F) (_cover : ∀ b : B, ∃ i, b ∈ U i),
    (∀ i j, ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) ∞
      (transition D i j) (Prod.fst ⁻¹' ((U i : Set B) ∩ U j))) →
    T2Space (TotalSpace D) ∧ SecondCountableTopology (TotalSpace D) ∧
    ∃ C : ChartedSpace (EB × EF) (TotalSpace D),
      letI := C
      IsManifold 𝓘(ℝ, EB × EF) ∞ (TotalSpace D) ∧
      ContMDiff 𝓘(ℝ, EB × EF) 𝓘(ℝ, EB) ∞ (projection D) ∧
      (Nonempty F → BundleCharts.SmoothFiberBundleValue (EB := EB) (EF := EF) (EP := EB × EF) (projection D) F) ∧
      ∃ c : ι → BundleCharts.BundleChart (EB := EB) (EF := EF) (EP := EB × EF) (projection D) F,
        (∀ i, (c i).baseSet = U i) ∧
        (∀ i (x : U i × F), (c i).chart.symm (x.1.val, x.2) = includeProduct D i x) ∧
        (∀ i j p, p.1 ∈ (U i : Set B) ∩ U j →
          (c i).chart ((c j).chart.symm p) = transition D i j p)

end Specs.GeoEleven.BundleGluing
