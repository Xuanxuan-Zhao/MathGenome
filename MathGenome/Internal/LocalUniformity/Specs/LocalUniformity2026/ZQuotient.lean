import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeries
import Mathlib.Topology.Algebra.Group.Quotient

namespace LocalUniformity.Eisenstein.ZQuotientSpec

open Topology
open Hyperbolic ZSeriesSpec
open KubSpec (Group level upperShear)

noncomputable section

abbrev Upper := ↥upper

/-- The orbit quotient, with the topology coinduced from upper half-space. -/
def OrbitRelation (H : Subgroup Group) (p q : Upper) : Prop :=
  ∃ h : Group, h ∈ H ∧ integralAction h p.val = q.val

abbrev OrbitSpace (H : Subgroup Group) := Quot (OrbitRelation H)

abbrev project (H : Subgroup Group) : Upper → OrbitSpace H := Quot.mk _

def high (T : ℝ) : Set Upper := {p | T < p.val 2}

def HighPoint (T : ℝ) := {p : Upper // p ∈ high T}

def cuspRegion (H : Subgroup Group) (g : Group) (T : ℝ) : Set (OrbitSpace H) :=
  {x | ∃ p : Upper, p ∈ high T ∧
    ∃ q : Upper, q.val = integralAction g p.val ∧ project H q = x}

def heightReductionStatement : Prop :=
  ∀ p ∈ upper, ∃ g : Group,
    let q := integralAction g p
    q ∈ upper ∧ (∀ a : Group, integralAction a p 2 ≤ q 2) ∧
    normSquared (horizontal q) ≤ 1 / 3 ∧ 2 / 3 ≤ q 2 ^ 2

def FreeAction (H : Subgroup Group) : Prop :=
  ∀ h ∈ H, ∀ p : Upper, integralAction h p.val = p.val → h = 1

def ProperAction (H : Subgroup Group) : Prop :=
  ∀ K L : Set Upper, IsCompact K → IsCompact L →
    Set.Finite {h : Group | h ∈ H ∧
      ∃ p ∈ K, ∃ q ∈ L, integralAction h p.val = q.val}

/-- The orbit projection gives charts with values in open subsets of the ambient
real coordinates. At each overlap, the coordinate change is locally a smooth
hyperbolic isometry supplied by an element of the subgroup. -/
def QuotientCharts (H : Subgroup Group) : Prop :=
  T2Space (OrbitSpace H) ∧ SecondCountableTopology (OrbitSpace H) ∧
  (∀ p : Upper, ∃ U : Set Upper, IsOpen U ∧ p ∈ U ∧
    IsOpenEmbedding (fun q : U => project H q.val)) ∧
  (∀ p q : Upper, project H p = project H q →
    ∃ h ∈ H, integralAction h p.val = q.val ∧
      ContDiffOn ℝ ⊤ (integralAction h) upper ∧
      ∀ x ∈ upper, ∀ u v : Coordinates,
        metric (integralAction h x) (fderiv ℝ (integralAction h) x u)
          (fderiv ℝ (integralAction h) x v) = metric x u v)

/-- In an overlap of two lifted quotient charts, the transition agrees locally
with the action of a single group element, preserving the hyperbolic metric. -/
def quotientChartOverlapStatement : Prop :=
  ∀ {H : Subgroup Group}, QuotientCharts H →
    ∀ {U V : Set Upper}, IsOpen U → IsOpen V →
    IsOpenEmbedding (fun v : V => project H v.val) →
    ∀ {p q : Upper}, p ∈ U → q ∈ V → project H p = project H q →
    ∃ (h : Group) (W : Set Upper),
      h ∈ H ∧ IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ⊤ (integralAction h) upper ∧
      ∀ x ∈ W, ∃ y : V,
        project H y.val = project H x ∧
        y.val.val = integralAction h x.val ∧
        (∀ y' : V, project H y'.val = project H x → y' = y) ∧
        ∀ u v : Coordinates,
          metric y.val.val (fderiv ℝ (integralAction h) x.val u)
            (fderiv ℝ (integralAction h) x.val v) = metric x.val u v

def LatticeAt (H : Subgroup Group) (m : Integer) (g : Group)
    (Λ : AddSubgroup ℂ) : Prop :=
  DiscreteTopology Λ ∧ CompactSpace (ℂ ⧸ Λ) ∧
  (∀ z : ℂ, z ∈ Λ ↔
    ∃ t : Integer, embedding t = z ∧ g * upperShear t * g⁻¹ ∈ H) ∧
  ∀ t : Integer, m ∣ t → embedding t ∈ Λ

def CuspCoordinates (H : Subgroup Group) (g : Group) (T : ℝ)
    (Λ : AddSubgroup ℂ) : Prop :=
  ∃ e : (ℂ ⧸ Λ) × Set.Ioi T ≃ₜ ↥(cuspRegion H g T),
    ∀ (p : Upper) (hp : p ∈ high T) (q : Upper),
      q.val = integralAction g p.val →
      (e ((QuotientAddGroup.mk (horizontal p.val) : ℂ ⧸ Λ),
          ⟨p.val 2, hp⟩)).val = project H q

/-- Translates of the high horoball, with one representative per cusp. -/
def CompactCoreAndEnds (H : Subgroup Group) (m : Integer) : Prop :=
  ∀ T : ℝ, 2 ≤ T →
    ∃ (n : ℕ) (g : Fin n → Group) (Λ : Fin n → AddSubgroup ℂ),
      (∀ i, LatticeAt H m (g i) (Λ i) ∧ IsOpen (cuspRegion H (g i) T) ∧
        CuspCoordinates H (g i) T (Λ i)) ∧
      Pairwise (fun i j => Disjoint (cuspRegion H (g i) T) (cuspRegion H (g j) T)) ∧
      IsCompact (⋃ i, cuspRegion H (g i) T)ᶜ

def HighIdentifications (H : Subgroup Group) : Prop :=
  ∀ (g h : Group), h ∈ H → ∀ (p q : Upper), p ∈ high 2 → q ∈ high 2 →
    integralAction (g⁻¹ * h * g) p.val = q.val →
    ∃ t : Integer, g⁻¹ * h * g = upperShear t ∧ q.val = translate t p.val

def Geometry (H : Subgroup Group) (m : Integer) : Prop :=
  FreeAction H ∧ ProperAction H ∧ QuotientCharts H ∧
  HighIdentifications H ∧ CompactCoreAndEnds H m

/-- Apply to every subgroup arising from the indicated common kernel construction. -/
def kernelQuotientStatement (m : Integer) : Prop :=
  ∀ (ρ : Group →* Equiv.Perm (ResidueRows m × CubeRoot)) (H : Subgroup Group),
    MonomialFormula m ρ → Finite (ResidueRows m) →
    H = ρ.ker ⊓ (reducedGroup m).ker → H.Normal → H.FiniteIndex →
    (∀ t : Integer, m ∣ t → ∀ g : Group, g * upperShear t * g⁻¹ ∈ H) →
    Geometry H m

def commonQuotientStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime),
    ∃ (ρ : Group →* Equiv.Perm (ResidueRows (level * π.val) × CubeRoot))
      (H : Subgroup Group),
      MonomialFormula (level * π.val) ρ ∧ Finite (ResidueRows (level * π.val)) ∧
      H = ρ.ker ⊓ (reducedGroup (level * π.val)).ker ∧ H.Normal ∧ H.FiniteIndex ∧
      (∀ t : Integer, level * π.val ∣ t → ∀ g : Group, g * upperShear t * g⁻¹ ∈ H) ∧
      (∀ f ∈ ({E ν, U ν π, V ν π} : Set Series), ∀ g ∈ H, ∀ (s : ℂ), 2 < s.re →
        ∀ p ∈ upper, f (integralAction g p) s = f p s) ∧
      Geometry H (level * π.val)

def baseQuotientStatement : Prop :=
  ∀ ν : Character,
    ∃ (ρ : Group →* Equiv.Perm (ResidueRows level × CubeRoot)) (H : Subgroup Group),
      MonomialFormula level ρ ∧ Finite (ResidueRows level) ∧
      H = ρ.ker ⊓ (reducedGroup level).ker ∧ H.Normal ∧ H.FiniteIndex ∧
      (∀ t : Integer, level ∣ t → ∀ g : Group, g * upperShear t * g⁻¹ ∈ H) ∧
      (∀ f ∈ ({E ν} : Set Series), ∀ g ∈ H, ∀ (s : ℂ), 2 < s.re →
        ∀ p ∈ upper, f (integralAction g p) s = f p s) ∧
      Geometry H level

def baseKernelQuotientStatement : Prop := kernelQuotientStatement level

def commonKernelQuotientStatement : Prop :=
  ∀ π : PrimaryPrime, kernelQuotientStatement (level * π.val)

end
end LocalUniformity.Eisenstein.ZQuotientSpec
