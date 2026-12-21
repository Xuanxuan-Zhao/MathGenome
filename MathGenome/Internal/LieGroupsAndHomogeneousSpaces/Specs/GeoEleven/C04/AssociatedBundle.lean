import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.SectionChanges
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.BundleGluing

open Set Topology TopologicalSpace MulOpposite
open scoped Manifold ContDiff

namespace Specs.GeoEleven.AssociatedBundle

open Specs.GeoEleven.BundleCharts

section Quotient

variable {H P F : Type*} [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F]

/-- The diagonal orbit relation for a right principal action and a left fiber action. -/
def orbitSetoid (H : Type*) {P F : Type*} [Group H] [MulAction Hᵐᵒᵖ P]
    [MulAction H F] : Setoid (P × F) where
  r x y := ∃ h : H, op h • x.1 = y.1 ∧ h⁻¹ • x.2 = y.2
  iseqv := by
    constructor
    · intro x
      exact ⟨1, by simp, by simp⟩
    · rintro x y ⟨h, hp, hf⟩
      exact ⟨h⁻¹, by rw [← hp, op_smul_op_smul]; simp,
        by rw [← hf, ← mul_smul]; simp⟩
    · rintro x y z ⟨h, hp, hf⟩ ⟨k, hq, hg⟩
      exact ⟨h * k, by rw [← hq, ← hp, op_smul_op_smul],
        by rw [← hg, ← hf, mul_inv_rev, mul_smul]⟩

/-- The topology is the standard quotient topology of the product. -/
abbrev Total (H P F : Type*) [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F] :=
  Quotient (orbitSetoid H (P := P) (F := F))

def mk (p : P) (f : F) : Total H P F := Quotient.mk _ (p, f)

set_option linter.checkUnivs false in
def mkType := type_of% @mk
abbrev mkValue : mkType := @mk

/-- Projection to the base descends because the right action is over the base. -/
def base {B : Type*} (π : P → B) (hover : RightActionOverValue H π) :
    Total H P F → B :=
  Quotient.lift (fun x : P × F => π x.1) (by
    rintro x y ⟨h, hp, _⟩
    rw [← hp, hover])

set_option linter.checkUnivs false in
def baseType := type_of% @base
abbrev baseValue : baseType := @base

end Quotient

section Smooth

variable {EB EP EH EF : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {B P H F : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace H] [ChartedSpace EH H]
  [TopologicalSpace F] [ChartedSpace EF F]
  [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F]

/-- The unit-coordinate section of a principal chart. -/
def unitSection {π : P → B} (c : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)
    (b : B) : P := c.chart.symm (b, 1)

/-- Smooth twisted maps on the principal bundle. -/
def EquivariantMaps : Type _ :=
  {u : P → F // ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EF) ∞ u ∧
    ∀ p (h : H), u (op h • p) = h⁻¹ • u p}

/-- The associated bundle, its charts, and the correspondence of smooth sections.
An arbitrary covering family of principal charts may be used. -/
def associatedBundleStatement : Prop :=
  ∀ [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EP]
    [FiniteDimensional ℝ EH] [FiniteDimensional ℝ EF]
    [T2Space B] [T2Space P] [T2Space H] [T2Space F]
    [SecondCountableTopology B] [SecondCountableTopology P]
    [SecondCountableTopology H] [SecondCountableTopology F]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
    [LieGroup 𝓘(ℝ, EH) ∞ H] [IsManifold 𝓘(ℝ, EF) ∞ F]
    [ContMDiffSMul 𝓘(ℝ, EH) 𝓘(ℝ, EF) ∞ H F]
    (π : P → B) (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π)
    {ι : Type*} (c : ι → PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π),
    (∀ b : B, ∃ i, b ∈ (c i).baseSet) →
    let Q := Total H P F
    let β : Q → B := base π hp.2.2.2.1
    T2Space Q ∧ SecondCountableTopology Q ∧
    ∃ C : ChartedSpace (EB × EF) Q,
      letI := C
      IsManifold 𝓘(ℝ, EB × EF) ∞ Q ∧
      ContMDiff 𝓘(ℝ, EB × EF) 𝓘(ℝ, EB) ∞ β ∧
      (Nonempty F → SmoothFiberBundleValue (EB := EB) (EP := EB × EF) (EF := EF) β F) ∧
      ContMDiff (𝓘(ℝ, EP).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EB × EF) ∞
        (fun x : P × F => mk (H := H) x.1 x.2) ∧
      (∀ q : Q, ∃ W : Opens Q, q ∈ W ∧ ∃ l : W → P × F,
        ContMDiff 𝓘(ℝ, EB × EF) (𝓘(ℝ, EP).prod 𝓘(ℝ, EF)) ∞ l ∧
        ∀ x : W, mk (H := H) (l x).1 (l x).2 = x.val) ∧
      ∃ d : ι → BundleChart (EB := EB) (EP := EB × EF) (EF := EF) β F,
        (∀ i, (d i).baseSet = (c i).baseSet) ∧
        (∀ i (p : P) (f : F), π p ∈ (c i).baseSet →
          (d i).chart (mk (H := H) p f) = (π p, ((c i).chart p).2 • f)) ∧
        (∀ i (b : B) (f : F), b ∈ (c i).baseSet →
          (d i).chart.symm (b, f) = mk (H := H) (unitSection (c i) b) f) ∧
        (∀ i j (b : B) (f : F), b ∈ (c i).baseSet → b ∈ (c j).baseSet →
          (d i).chart ((d j).chart.symm (b, f)) =
            (b, ((c i).chart (unitSection (c j) b)).2 • f)) ∧
        ∃ e : EquivariantMaps (EP := EP) (EF := EF) (H := H) (P := P) (F := F) ≃
            {s : B → Q // SmoothBundleSectionValue (EB := EB) (EP := EB × EF) β s},
          ∀ u p, (e u).val (π p) = mk (H := H) p (u.val p)

end Smooth

section Linear

variable {B P H V 𝕜 : Type*} [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H V]
  [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [IsScalarTower ℝ 𝕜 V] [FiniteDimensional 𝕜 V]

/-- A linear left action gives a module in each associated fiber. Every choice of
principal frame gives a linear parametrization, in particular the smooth charts above. -/
def associatedFiberModuleStatement : Prop :=
  ∀ (π : P → B) (hover : RightActionOverValue H π),
    (∀ b : B, ∃ p, π p = b) →
    (∀ p q : P, π p = π q → ∃! h : H, op h • p = q) →
    (∀ h : H, ∃ L : V ≃ₗ[𝕜] V, ∀ v : V, L v = h • v) →
    ∀ b : B,
      let E := {x : Total H P V // base π hover x = b}
      ∃ A : AddCommGroup E,
        letI := A
        ∃ S : Module 𝕜 E,
          letI := S
          ∀ (p : P) (hp : π p = b), ∃ L : V ≃ₗ[𝕜] E,
            ∀ v, L v = ⟨mk (H := H) p v, hp⟩

end Linear

section SmoothLinear

variable {EB EP EH B P H V 𝕜 : Type*}
  [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [IsScalarTower ℝ 𝕜 V]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace H] [ChartedSpace EH H]
  [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H V]

/-- A smooth linear action gives a vector bundle on the same quotient. The
linear trivializations are expressed directly on the fibers of its projection. -/
def associatedVectorBundleStatement : Prop :=
  ∀ [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EH]
    [FiniteDimensional ℝ V] [FiniteDimensional 𝕜 V]
    [T2Space B] [T2Space P] [T2Space H]
    [SecondCountableTopology B] [SecondCountableTopology P] [SecondCountableTopology H]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
    [LieGroup 𝓘(ℝ, EH) ∞ H] [ContMDiffSMul 𝓘(ℝ, EH) 𝓘(ℝ, V) ∞ H V]
    (π : P → B) (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π)
    {ι : Type*} (c : ι → PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π),
    (∀ b : B, ∃ i, b ∈ (c i).baseSet) →
    (∀ h : H, ∃ L : V ≃ₗ[𝕜] V, ∀ v : V, L v = h • v) →
    let Q := Total H P V
    let β : Q → B := base π hp.2.2.2.1
    let E (b : B) := {q : Q // β q = b}
    ∃ C : ChartedSpace (EB × V) Q,
      letI := C
      IsManifold 𝓘(ℝ, EB × V) ∞ Q ∧
      ContMDiff 𝓘(ℝ, EB × V) 𝓘(ℝ, EB) ∞ β ∧
      ∃ A : ∀ b, AddCommGroup (E b),
        letI := A
        ∃ M : ∀ b, Module 𝕜 (E b),
          letI := M
          ∃ d : ι → BundleChart (EB := EB) (EP := EB × V) (EF := V) β V,
            (∀ i, (d i).baseSet = (c i).baseSet) ∧
            (∀ i (b : B) (_hb : b ∈ (c i).baseSet), ∃ L : E b ≃ₗ[𝕜] V,
              (∀ q, ((d i).chart q.val).2 = L q) ∧
              (∀ v, (L.symm v).val = mk (H := H) (unitSection (c i) b) v)) ∧
            ∀ i j (b : B), b ∈ (c i).baseSet → b ∈ (c j).baseSet →
              ∃ L : V ≃ₗ[𝕜] V,
                ∀ v, (d i).chart ((d j).chart.symm (b, v)) = (b, L v)

end SmoothLinear

def associatedBundleType.{uI} : Prop :=
  ∀ {EB EP EH EF : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    {B P H F : Type*}
    [TopologicalSpace B] [ChartedSpace EB B]
    [TopologicalSpace P] [ChartedSpace EP P]
    [TopologicalSpace H] [ChartedSpace EH H]
    [TopologicalSpace F] [ChartedSpace EF F]
    [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F],
    associatedBundleStatement.{_, _, _, _, _, _, _, _, uI} (EB := EB) (EP := EP) (EH := EH) (EF := EF)
      (B := B) (P := P) (H := H) (F := F)

def associatedFiberModuleType : Prop :=
  ∀ {B P H V 𝕜 : Type*} [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H V]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V],
    associatedFiberModuleStatement (B := B) (P := P) (H := H) (V := V) (𝕜 := 𝕜)

def associatedVectorBundleType.{uI} : Prop :=
  ∀ {EB EP EH B P H V 𝕜 : Type*}
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [TopologicalSpace B] [ChartedSpace EB B]
    [TopologicalSpace P] [ChartedSpace EP P]
    [TopologicalSpace H] [ChartedSpace EH H]
    [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H V],
    associatedVectorBundleStatement.{_, _, _, _, _, _, _, _, uI} (EB := EB) (EP := EP) (EH := EH)
      (B := B) (P := P) (H := H) (V := V) (𝕜 := 𝕜)

end Specs.GeoEleven.AssociatedBundle
