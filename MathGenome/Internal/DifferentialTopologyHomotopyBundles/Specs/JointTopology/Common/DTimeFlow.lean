import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Evolution

/-! Absolute times. Ω is the open time-state domain, which may be arbitrarily
thin around included endpoints. On an interval J we use only the restriction
of the field, including for the support condition. The state may include
parameters. In adapted product charts the linear map L below is the
projection onto the parameter coordinates. -/
namespace JointTopology.TimeFlow
open SmoothManifolds AtlasData ModelData TangentBundleData EvolutionData Set
universe u v

def evolutionType : Prop :=
  Specs.SmoothManifolds.Ch06.Evolution.evolution_existsType.{u} ∧
  Specs.SmoothManifolds.Ch06.Evolution.maximal_uniqueType.{u}

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
  {Ω : Set (ℝ × M)}

def Solves (X : SmoothTimeDependentField B Ω) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  ContinuousOn γ J ∧ ∀ t ∈ J, ∃ h : (t, γ t) ∈ Ω,
    ∀ e : ModelChart n .euclidean M, ∀ he : e ∈ S.smoothStructure.val,
      ∀ ht : γ t ∈ e.source,
        HasDerivWithinAt (fun r => (e (γ r)).val)
          (B.fiberCoordinates.equiv e he (γ t) ht (X.val ⟨(t,γ t),h⟩)) J t

/-- Local parameter coordinates need only distinguish different parameters.
This includes arbitrary products and local bundle coordinates. -/
def Frozen {P : Type v} (π : M → P) (X : SmoothTimeDependentField B Ω)
    (J : Set ℝ) : Prop :=
  ∀ x : M, ∃ e : ModelChart n .euclidean M, ∃ he : e ∈ S.smoothStructure.val,
    x ∈ e.source ∧ ∃ k : ℕ, ∃ L : Euclidean n →L[ℝ] Euclidean k,
      (∀ y ∈ e.source, L (e y).val = L (e x).val → π y = π x) ∧
      ∀ z : Ω, z.val.1 ∈ J → ∀ h : z.val.2 ∈ e.source,
        L (B.fiberCoordinates.equiv e he z.val.2 h (X.val z)) = 0

def uniquenessType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {Ω : Set (ℝ × M)}, IsOpen Ω → ∀ (X : SmoothTimeDependentField B Ω)
    (J : Set ℝ), OrdConnected J → ∀ γ η, Solves X J γ → Solves X J η →
    ∀ s ∈ J, γ s = η s → EqOn γ η J

def parametersType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {Ω : Set (ℝ × M)} (X : SmoothTimeDependentField B Ω)
    {P : Type v} (π : M → P) (J : Set ℝ), OrdConnected J → Frozen π X J →
    ∀ γ, Solves X J γ → ∀ s ∈ J, ∀ t ∈ J, π (γ t) = π (γ s)

def continuationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {Ω : Set (ℝ × M)}, IsOpen Ω → ∀ (X : SmoothTimeDependentField B Ω)
    (F : EvolutionFamily Ω), IsMaximalFamily X F →
    ∀ (z : Ω) (J : Set ℝ), OrdConnected J → z.val.1 ∈ J →
    ∀ K : Set (ℝ × M), IsCompact K → K ⊆ Ω →
    (∀ t ∈ J ∩ (F.interval z).carrier, (t,F.curve z t) ∈ K) →
    J ⊆ (F.interval z).carrier

def supportType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {Ω : Set (ℝ × M)}, IsOpen Ω → ∀ (X : SmoothTimeDependentField B Ω)
    (F : EvolutionFamily Ω), IsMaximalFamily X F →
    ∀ (z : Ω) (J : Set ℝ), OrdConnected J → z.val.1 ∈ J →
    ((∀ t ∈ J, ∃ h : (t,z.val.2) ∈ Ω, X.val ⟨(t,z.val.2),h⟩ = 0) →
      J ⊆ (F.interval z).carrier ∧ ∀ t ∈ J, F.curve z t = z.val.2) ∧
    (IsCompact J → ∀ K : Set M, IsCompact K → J ×ˢ K ⊆ Ω →
      (∀ t ∈ J, ∀ x ∉ K, ∃ h : (t,x) ∈ Ω, X.val ⟨(t,x),h⟩ = 0) →
      J ⊆ (F.interval z).carrier)

/-- Any solution on an interval with arbitrary endpoint conventions
is the restriction of the smooth maximal evolution. -/
def restrictionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {Ω : Set (ℝ × M)}, IsOpen Ω → ∀ (X : SmoothTimeDependentField B Ω)
    (F : EvolutionFamily Ω), IsMaximalFamily X F →
    ∀ (z : Ω) (J : Set ℝ), OrdConnected J → z.val.1 ∈ J →
    ∀ γ, Solves X J γ → γ z.val.1 = z.val.2 →
      J ⊆ (F.interval z).carrier ∧ EqOn (F.curve z) γ J

/-- A local smooth extension Y around an included endpoint provides a
jointly smooth solution germ there. Every solution of X staying in that
patch agrees with the germ on its whole interval, independently of the
chosen extension. Neither the original domain nor the interval must be open. -/
def localExtensionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {A U : Set (ℝ × M)} (X : SmoothTimeDependentField B A)
    (Y : SmoothTimeDependentField B U), IsOpen U →
    (∀ q : ℝ × M, ∀ ha : q ∈ A, ∀ hu : q ∈ U, X.val ⟨q,ha⟩ = Y.val ⟨q,hu⟩) →
    ∃ F : EvolutionFamily U, IsMaximalFamily Y F ∧ IsOpen (evolutionDomain F) ∧
      (∀ q ∈ evolutionDomain F, EvolutionSmoothAt S F q) ∧
      ∀ (z : U) (J : Set ℝ), OrdConnected J → z.val.1 ∈ J →
        ((∀ t ∈ J, (t,F.curve z t) ∈ A) → J ⊆ (F.interval z).carrier →
          Solves X J (F.curve z)) ∧
        (∀ γ, Solves X J γ → γ z.val.1 = z.val.2 → (∀ t ∈ J, (t,γ t) ∈ U) →
          J ⊆ (F.interval z).carrier ∧ EqOn (F.curve z) γ J)

/-- Compactness of the spatial support is needed only in the fiber of
the parameter of the initial state. The reversed evolution stays there too. -/
def fiberSupportType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {Ω : Set (ℝ × M)}, IsOpen Ω → ∀ (X : SmoothTimeDependentField B Ω)
    (F : EvolutionFamily Ω), IsMaximalFamily X F →
    ∀ {P : Type v} (π : M → P) (J : Set ℝ), OrdConnected J → IsCompact J →
    Frozen π X J → ∀ (z : Ω), z.val.1 ∈ J →
    ∀ K : Set M, IsCompact K → J ×ˢ K ⊆ Ω →
      (∀ t ∈ J, ∀ x ∉ K, π x = π z.val.2 →
        ∃ h : (t,x) ∈ Ω, X.val ⟨(t,x),h⟩ = 0) →
    ∀ t ∈ J, t ∈ (F.interval z).carrier ∧ π (F.curve z t) = π z.val.2 ∧
      F.curve z t ∈ timeDomain F t z.val.1 ∧
      evolution F (z.val.1,t,F.curve z t) = z.val.2

/-- Extend near any compact part of the original domain, preserving all
original zero values. A singleton gives an endpoint patch. Taking C to
be J × K for uniform support K gives agreement on the entire cylinder
J × M, including when the original domain is exactly that cylinder. -/
def compactExtensionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {A : Set (ℝ × M)} (X : SmoothTimeDependentField B A)
    (C : Set (ℝ × M)), IsCompact C → C ⊆ A →
    ∃ Y : SmoothTimeDependentField B Set.univ, ∃ U : Set (ℝ × M),
      IsOpen U ∧ C ⊆ U ∧ ∀ z : A, z.val ∈ U ∨ X.val z = 0 →
        X.val z = Y.val ⟨z.val,Set.mem_univ _⟩

def closedSupportType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {J : Set ℝ}, OrdConnected J → IsCompact J →
    ∀ X : SmoothTimeDependentField B (J ×ˢ Set.univ),
    ∀ K : Set M, IsCompact K → (∀ z : J ×ˢ (Set.univ : Set M), z.val.2 ∉ K → X.val z = 0) →
    ∃ Y : SmoothTimeDependentField B Set.univ, (∀ z, X.val z = Y.val ⟨z.val,mem_univ _⟩) ∧
    ∃ F : EvolutionFamily (Set.univ : Set (ℝ × M)), IsMaximalFamily Y F ∧
      IsOpen (evolutionDomain F) ∧ (∀ q ∈ evolutionDomain F, EvolutionSmoothAt S F q) ∧
      HasTimeDiffeomorphs S F ∧ ∀ s ∈ J, ∀ x : M,
        let z : (Set.univ : Set (ℝ × M)) := ⟨(s,x),mem_univ _⟩
        J ⊆ (F.interval z).carrier ∧ Solves X J (F.curve z) ∧
        (x ∉ K → ∀ t ∈ J, F.curve z t = x) ∧
        ∀ γ, Solves X J γ → γ s = x → EqOn (F.curve z) γ J

end JointTopology.TimeFlow
