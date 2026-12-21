import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.AssociatedBundle
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.CosetPrincipal

open Function Set Topology MulOpposite
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

namespace Specs.GeoEleven.EquivariantBundles

open Specs.GeoEleven.BundleCharts
open Specs.GeoEleven.AssociatedBundle

abbrev Fiber {B T : Type*} (p : T → B) (b : B) := {x : T // p x = b}

def LinearOver {B T T' 𝕜 : Type*} [Semiring 𝕜]
    (p : T → B) (p' : T' → B)
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    [∀ b, AddCommGroup (Fiber p' b)] [∀ b, Module 𝕜 (Fiber p' b)]
    (a : B → B) (f : T → T') : Prop :=
  ∀ b, ∃ L : Fiber p b →ₗ[𝕜] Fiber p' (a b), ∀ x : Fiber p b, (L x).val = f x.val

def LinearEquivOver {B T T' 𝕜 : Type*} [Semiring 𝕜]
    (p : T → B) (p' : T' → B)
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    [∀ b, AddCommGroup (Fiber p' b)] [∀ b, Module 𝕜 (Fiber p' b)]
    (a : B → B) (f : T → T') : Prop :=
  ∀ b, ∃ L : Fiber p b ≃ₗ[𝕜] Fiber p' (a b), ∀ x : Fiber p b, (L x).val = f x.val

variable {G : Type*} [Group G] (H : Subgroup G)

abbrev proj : G → G ⧸ H := QuotientGroup.mk
abbrev origin : G ⧸ H := proj H 1

theorem subgroup_fixed (h : H) : (h : G) • origin H = origin H := by
  change proj H ((h : G) * 1) = proj H 1
  simpa using QuotientGroup.mk_mul_of_mem (1 : G) h.property

theorem proj_smul (g a : G) : proj H (g * a) = g • proj H a := rfl

abbrev originAction {T : Type*} [MulAction G T] (p : T → G ⧸ H)
    (over : ∀ (g : G) x, p (g • x) = g • p x) : MulAction H (Fiber p (origin H)) where
  smul h x := ⟨(h : G) • x.val, by rw [over, x.property, subgroup_fixed]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul h k x := Subtype.ext (mul_smul (h : G) (k : G) x.val)

section Geometry

variable {EG EH EB ET V 𝕜 : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    [TopologicalSpace G] [ChartedSpace EG G] [ChartedSpace EH H]
    [ChartedSpace EB (G ⧸ H)] {T : Type*} [TopologicalSpace T] [ChartedSpace ET T]
    [MulAction G T]
    (p : T → G ⧸ H) [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]

/-- Linear bundle charts on a total space presented by its projection. -/
structure LinearChart extends BundleChart (EB := EB) (EP := ET) (EF := V) p V where
  coord : ∀ b ∈ baseSet, ∃ L : Fiber p b ≃ₗ[𝕜] V, ∀ x : Fiber p b, (chart x.val).2 = L x

/-- A smooth equivariant vector bundle, with the base action given by left translation. -/
structure IsEquivariantBundle : Prop where
  finite : FiniteDimensional 𝕜 V
  finiteReal : FiniteDimensional ℝ V
  smooth_proj : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EB) ∞ p
  charts : ∀ b, ∃ c : LinearChart (EB := EB) (ET := ET) (V := V) (𝕜 := 𝕜) H p, b ∈ c.baseSet
  smooth_action : ContMDiffSMul 𝓘(ℝ, EG) 𝓘(ℝ, ET) ∞ G T
  over : ∀ (g : G) x, p (g • x) = g • p x
  linear : ∀ g : G, LinearEquivOver (𝕜 := 𝕜) p p (g • ·) (g • ·)

variable [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EH] [FiniteDimensional ℝ EB]
    [T2Space G] [SecondCountableTopology G] [T2Space (G ⧸ H)]
    [SecondCountableTopology (G ⧸ H)]
    [LieGroup 𝓘(ℝ, EG) ∞ G] [LieGroup 𝓘(ℝ, EH) ∞ H]
    [IsManifold 𝓘(ℝ, EB) ∞ (G ⧸ H)]

local notation "IG" => 𝓘(ℝ, EG)
local notation "IH" => 𝓘(ℝ, EH)
local notation "IB" => 𝓘(ℝ, EB)
local notation "IV" => 𝓘(ℝ, V)
local notation "IT" => 𝓘(ℝ, ET)
local notation "IQ" => 𝓘(ℝ, EB × V)

abbrev Principal := letI := CosetPrincipal.rightMulAction H
  SmoothPrincipalBundleValue (EB := EB) (EP := EG) (EH := EH) H (proj H)

/-- Induction on a specified smooth coset quotient. In particular this applies to
the closed-subgroup structure given by the coset principal bundle theorem. -/
def induceType : Prop :=
  ∀ {EG EH EB G V 𝕜 : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G] (H : Subgroup G)
    [ChartedSpace EH H] [LieGroup 𝓘(ℝ, EH) ∞ H]
    [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    [ChartedSpace EB (G ⧸ H)] [IsManifold 𝓘(ℝ, EB) ∞ (G ⧸ H)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] [FiniteDimensional 𝕜 V]
    [MulAction H V] [ContMDiffSMul 𝓘(ℝ, EH) 𝓘(ℝ, V) ∞ H V],
    (∀ h : H, ∃ L : V ≃ₗ[𝕜] V, ∀ v, L v = h • v) →
    ∀ (hp : Principal (EG := EG) (EH := EH) (EB := EB) H),
    letI := CosetPrincipal.rightMulAction H
    let Q := Total H G V
    let β : Q → G ⧸ H := base (proj H) hp.2.2.2.1
    ∃ C : ChartedSpace (EB × V) Q,
      letI := C
      IsManifold 𝓘(ℝ, EB × V) ∞ Q ∧ T2Space Q ∧ SecondCountableTopology Q ∧
      ∃ act : MulAction G Q,
        letI := act
        ∃ A : ∀ b, AddCommGroup (Fiber β b),
          letI := A
          ∃ M : ∀ b, Module 𝕜 (Fiber β b),
            letI := M
            IsEquivariantBundle (EB := EB) (ET := EB × V) (EG := EG) (V := V) (𝕜 := 𝕜) H β ∧
            (∀ (a g : G) (v : V), a • mk (H := H) g v = mk (H := H) (a * g) v) ∧
            ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, V)) 𝓘(ℝ, EB × V) ∞ (fun x : G × V => mk (H := H) x.1 x.2) ∧
            (∀ q : Q, ∃ W : Opens Q, q ∈ W ∧ ∃ l : W → G × V,
              ContMDiff 𝓘(ℝ, EB × V) (𝓘(ℝ, EG).prod 𝓘(ℝ, V)) ∞ l ∧ ∀ x : W, mk (H := H) (l x).1 (l x).2 = x.val) ∧
            (∀ g : G, ∃ L : V ≃ₗ[𝕜] Fiber β (proj H g), ∀ v, (L v).val = mk (H := H) g v) ∧
            ∃ L : V ≃ₗ[𝕜] Fiber β (origin H), (∀ v, (L v).val = mk (H := H) 1 v) ∧
              ∀ (h : H) v, (L (h • v)).val = (h : G) • (L v).val

/-- Reconstruction from the actual base fiber, expressed in any linear chart at the origin. -/
def Reconstruct (hp : Principal (EG := EG) (EH := EH) (EB := EB) H)
    (c : LinearChart (EB := EB) (ET := ET) (V := V) (𝕜 := 𝕜) H p) (ho : origin H ∈ c.baseSet)
    (e : Fiber p (origin H) ≃ₗ[𝕜] V)
    (he : ∀ x : Fiber p (origin H), (c.chart x.val).2 = e x) : Prop :=
  letI := CosetPrincipal.rightMulAction H
  ∃ act : MulAction H V,
    letI := act
    ContMDiffSMul IH IV ∞ H V ∧
    (∀ (h : H) v, h • v = (c.chart ((h : G) • (e.symm v).val)).2) ∧
    let Q := Total H G V
    let β : Q → G ⧸ H := base (proj H) hp.2.2.2.1
    ∃ C : ChartedSpace (EB × V) Q,
      letI := C
      IsManifold IQ ∞ Q ∧
      ∃ actQ : MulAction G Q,
        letI := actQ
        ∃ A : ∀ b, AddCommGroup (Fiber β b),
          letI := A
          ∃ M : ∀ b, Module 𝕜 (Fiber β b),
            letI := M
            IsEquivariantBundle (EB := EB) (ET := EB × V) (EG := EG) (V := V) (𝕜 := 𝕜) H β ∧
            (∀ (a g : G) (v : V), a • mk (H := H) g v = mk (H := H) (a * g) v) ∧
            ∃ F : Q ≃ₘ⟮IQ, IT⟯ T,
              LinearEquivOver (𝕜 := 𝕜) β p id F ∧
              (∀ (g : G) q, F (g • q) = g • F q) ∧
              (∀ g v, F (mk (H := H) g v) = g • (e.symm v).val) ∧
              ∀ (w : T) (g : G), proj H g = p w →
                F.symm w = mk (H := H) g (c.chart (g⁻¹ • w)).2

/-- The comparison of smooth equivariant morphisms with intertwiners on the origin fiber. -/
def MorphismCorrespondence {ET' V' T' : Type*}
    [NormedAddCommGroup ET'] [NormedSpace ℝ ET']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedSpace 𝕜 V'] [IsScalarTower ℝ 𝕜 V']
    [TopologicalSpace T'] [ChartedSpace ET' T'] [MulAction G T']
    (p' : T' → G ⧸ H) [∀ b, AddCommGroup (Fiber p' b)] [∀ b, Module 𝕜 (Fiber p' b)]
    (hp : Principal (EG := EG) (EH := EH) (EB := EB) H)
    (b : IsEquivariantBundle (EB := EB) (ET := ET) (EG := EG) (V := V) (𝕜 := 𝕜) H p)
    (b' : IsEquivariantBundle (EB := EB) (ET := ET') (EG := EG) (V := V') (𝕜 := 𝕜) H p') : Prop :=
  letI := originAction H p b.over
  letI := originAction H p' b'.over
  let Maps := {f : T → T' // ContMDiff IT 𝓘(ℝ, ET') ∞ f ∧
    LinearOver (𝕜 := 𝕜) p p' id f ∧ ∀ (g : G) x, f (g • x) = g • f x}
  let Inter := {L : Fiber p (origin H) →ₗ[𝕜] Fiber p' (origin H) //
    ∀ (h : H) x, L (h • x) = h • L x}
  ∃ R : Maps ≃ Inter, ∀ f x, ((R f).val x).val = f.val x.val

end Geometry

def reconstructType : Prop :=
  ∀ {EG EH EB G V ET T 𝕜 : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G] (H : Subgroup G)
    [ChartedSpace EH H] [LieGroup 𝓘(ℝ, EH) ∞ H]
    [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    [ChartedSpace EB (G ⧸ H)] [IsManifold 𝓘(ℝ, EB) ∞ (G ⧸ H)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET]
    [TopologicalSpace T] [ChartedSpace ET T] [MulAction G T]
    (p : T → G ⧸ H) [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    (hp : Principal (EG := EG) (EH := EH) (EB := EB) H)
    (b : IsEquivariantBundle (EG := EG) (EB := EB) (ET := ET) (V := V) (𝕜 := 𝕜) H p),
    ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EG) ∞ (H.subtype : H → G) →
    ∀ (c : LinearChart (EB := EB) (ET := ET) (V := V) (𝕜 := 𝕜) H p)
      (ho : origin H ∈ c.baseSet) (e : Fiber p (origin H) ≃ₗ[𝕜] V)
      (he : ∀ x : Fiber p (origin H), (c.chart x.val).2 = e x),
    Reconstruct (EG := EG) (EH := EH) H p hp c ho e he

def morphismCorrespondenceType : Prop :=
  ∀ {EG EH EB G V ET T 𝕜 : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G] (H : Subgroup G)
    [ChartedSpace EH H] [LieGroup 𝓘(ℝ, EH) ∞ H]
    [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
    [ChartedSpace EB (G ⧸ H)] [IsManifold 𝓘(ℝ, EB) ∞ (G ⧸ H)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET]
    [TopologicalSpace T] [ChartedSpace ET T] [MulAction G T]
    (p : T → G ⧸ H) [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    (hp : Principal (EG := EG) (EH := EH) (EB := EB) H)
    (b : IsEquivariantBundle (EG := EG) (EB := EB) (ET := ET) (V := V) (𝕜 := 𝕜) H p)
    {ET' V' T' : Type*}
    [NormedAddCommGroup ET'] [NormedSpace ℝ ET']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedSpace 𝕜 V'] [IsScalarTower ℝ 𝕜 V']
    [TopologicalSpace T'] [ChartedSpace ET' T'] [MulAction G T']
    (p' : T' → G ⧸ H) [∀ b, AddCommGroup (Fiber p' b)] [∀ b, Module 𝕜 (Fiber p' b)]
    (b' : IsEquivariantBundle (EG := EG) (EB := EB) (ET := ET') (V := V') (𝕜 := 𝕜) H p'),
    MorphismCorrespondence (EH := EH) H p p' hp b b'

def closedCosetDataType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ (A B : Submodule ℝ E) (cH : ChartedSpace A H) (cQ : ChartedSpace B (G ⧸ H)),
      letI := cH
      letI := cQ
      LieGroup 𝓘(ℝ, A) ∞ H ∧ IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧
      ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (H.subtype : H → G) ∧
      Principal (EG := E) (EH := A) (EB := B) H

/-- Restriction to a fiber sends identity and composition to the corresponding
linear operations. The pointwise equations also characterize the restrictions uniquely. -/
def restrictionOperationsType : Prop :=
  ∀ {B X Y Z 𝕜 : Type*} [Semiring 𝕜]
    {p : X → B} {q : Y → B} {r : Z → B} {o : B}
    [AddCommGroup (Fiber p o)] [Module 𝕜 (Fiber p o)]
    [AddCommGroup (Fiber q o)] [Module 𝕜 (Fiber q o)]
    [AddCommGroup (Fiber r o)] [Module 𝕜 (Fiber r o)],
    (∀ L : Fiber p o →ₗ[𝕜] Fiber p o,
      (∀ x, (L x).val = id x.val) ↔ L = LinearMap.id) ∧
    ∀ (f : X → Y) (g : Y → Z)
      (L : Fiber p o →ₗ[𝕜] Fiber q o) (M : Fiber q o →ₗ[𝕜] Fiber r o),
      (∀ x, (L x).val = f x.val) → (∀ y, (M y).val = g y.val) →
      ∀ N : Fiber p o →ₗ[𝕜] Fiber r o,
        (∀ x, (N x).val = (g ∘ f) x.val) ↔ N = M.comp L

end Specs.GeoEleven.EquivariantBundles
