import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.IsLocalHomeomorph

noncomputable section

open Filter MeasureTheory Topology
open scoped Topology

namespace YeChenII.ClFlatSpec

/-- A discrete subgroup of the complex plane spanning it over the reals. -/
structure LatticeData where
  carrier : Submodule ℤ ℂ
  discrete : DiscreteTopology carrier
  full : letI := discrete; IsZLattice ℝ carrier

attribute [instance] LatticeData.discrete

abbrev FullLattice_type := Type

abbrev FullLattice : FullLattice_type := LatticeData

instance (Λ : FullLattice) : IsZLattice ℝ Λ.carrier := Λ.full

abbrev FlatTorus_type := FullLattice → Type

/-- The additive quotient, with the quotient topology. -/
abbrev FlatTorus : FlatTorus_type := fun Λ => ℂ ⧸ Λ.carrier.toAddSubgroup

abbrev flatProjection_type := (Λ : FullLattice) → ℂ →+ FlatTorus Λ

def flatProjection : flatProjection_type := fun Λ =>
  QuotientAddGroup.mk' Λ.carrier.toAddSubgroup

abbrev IsFlatChart_type :=
  (Λ : FullLattice) → OpenPartialHomeomorph (FlatTorus Λ) ℂ → Prop

/-- The inverse of a translation chart agrees with the quotient projection on its target. -/
def IsFlatChart : IsFlatChart_type := fun Λ e =>
  Set.EqOn e.symm (flatProjection Λ) e.target

abbrev FlatSphereHolomorphicOn_type :=
  (Λ : FullLattice) → Set (FlatTorus Λ) → (FlatTorus Λ → DiskSpec.S) → Prop

/-- Test holomorphy after lifting the source to the complex plane. -/
def FlatSphereHolomorphicOn : FlatSphereHolomorphicOn_type := fun Λ U f =>
  DiskSpec.PlaneSphereHolomorphicOn (flatProjection Λ ⁻¹' U) (f ∘ flatProjection Λ)

abbrev FlatHolomorphicOn_type :=
  (Λ Μ : FullLattice) → Set (FlatTorus Λ) → (FlatTorus Λ → FlatTorus Μ) → Prop

/-- In translation coordinates a flat-torus map is a complex analytic local lift. -/
def FlatHolomorphicOn : FlatHolomorphicOn_type := fun Λ Μ U f =>
  IsOpen U ∧ ∀ z : ℂ, flatProjection Λ z ∈ U →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      (flatProjection Μ ∘ g) =ᶠ[𝓝 z] (f ∘ flatProjection Λ)

abbrev HasFlatSphereMultiplicity_type :=
  (Λ : FullLattice) → (FlatTorus Λ → DiskSpec.S) → FlatTorus Λ → ℕ → Prop

/-- The multiplicity in a plane lift of the source and an available target sphere chart. -/
def HasFlatSphereMultiplicity : HasFlatSphereMultiplicity_type := fun Λ f u n =>
  0 < n ∧ ∃ z : ℂ, flatProjection Λ z = u ∧
    ContinuousAt (f ∘ flatProjection Λ) z ∧
    ∃ c : D12Complex.SphereCoordinate, f u ∈ (D12Complex.sphereCoordinate c).source ∧
      let g := D12Complex.sphereCoordinate c ∘ f ∘ flatProjection Λ
      AnalyticAt ℂ g z ∧ analyticOrderAt (fun w => g w - g z) z = n

abbrev HasFlatMultiplicity_type :=
  (Λ Μ : FullLattice) → (FlatTorus Λ → FlatTorus Μ) → FlatTorus Λ → ℕ → Prop

/-- The multiplicity in source and target translation coordinates. -/
def HasFlatMultiplicity : HasFlatMultiplicity_type := fun Λ Μ f u n =>
  0 < n ∧ ∃ z : ℂ, flatProjection Λ z = u ∧
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      (flatProjection Μ ∘ g) =ᶠ[𝓝 z] (f ∘ flatProjection Λ) ∧
      analyticOrderAt (fun w => g w - g z) z = n

abbrev flatTorsion_type := (Λ : FullLattice) → ℕ → Set (FlatTorus Λ)

/-- The kernel of multiplication by n, including the zero class. -/
def flatTorsion : flatTorsion_type := fun Λ n => {u : FlatTorus Λ | n • u = 0}

abbrev FlatCoefficient_type := FullLattice → Type

/-- A complex Beltrami coefficient in translation coordinates. On overlaps the
coordinate change has derivative one, so the coefficient is a function of the torus point. -/
abbrev FlatCoefficient : FlatCoefficient_type := fun Λ => FlatTorus Λ → ℂ

abbrev flatCoefficientIn_type :=
  (Λ : FullLattice) → FlatCoefficient Λ → OpenPartialHomeomorph (FlatTorus Λ) ℂ → ℂ → ℂ

/-- The coefficient in a translation chart, evaluated on the chart's target. -/
def flatCoefficientIn : flatCoefficientIn_type := fun _ h e => h ∘ e.symm

private def planeCoordinates (b : Module.Basis (Fin 2) ℝ ℂ) :
    ℂ →+ UnitAddTorus (Fin 2) where
  toFun z i := (b.equivFun z i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' z w := by ext i; simp

private theorem planeCoordinates_surjective (b : Module.Basis (Fin 2) ℝ ℂ) :
    Function.Surjective (planeCoordinates b) := by
  intro x
  have h : ∀ i, ∃ y : ℝ, (y : UnitAddCircle) = x i :=
    fun i => QuotientAddGroup.mk_surjective (x i)
  choose y hy using h
  refine ⟨b.equivFun.symm y, ?_⟩
  ext i
  change ((b.equivFun (b.equivFun.symm y) i : ℝ) : UnitAddCircle) = x i
  rw [LinearEquiv.apply_symm_apply]
  exact hy i

private theorem planeCoordinates_ker (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier) :
    Λ.carrier.toAddSubgroup = (planeCoordinates b).ker := by
  ext z
  change z ∈ Λ.carrier ↔ planeCoordinates b z = 0
  rw [← hb, b.mem_span_iff_repr_mem ℤ]
  simp only [planeCoordinates, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff, Pi.zero_apply,
    AddCircle.coe_eq_zero_iff, zsmul_one, Module.Basis.equivFun_apply]
  rfl

abbrev flatBasisEquiv_type :=
  (Λ : FullLattice) → (b : Module.Basis (Fin 2) ℝ ℂ) →
    Submodule.span ℤ (Set.range b) = Λ.carrier → FlatTorus Λ ≃ₜ+ UnitAddTorus (Fin 2)

/-- Real lattice coordinates reduced modulo one in each entry. -/
def flatBasisEquiv : flatBasisEquiv_type := fun Λ b hb => by
  let e := QuotientAddGroup.liftEquiv Λ.carrier.toAddSubgroup
    (planeCoordinates_surjective b) (planeCoordinates_ker Λ b hb)
  have hopen : IsOpenMap ((fun x : Fin 2 → ℝ => fun i => (x i : UnitAddCircle))) :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have he : IsOpenMap e :=
    QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap_iff.mpr
      (show IsOpenMap (planeCoordinates b) from hopen.comp b.equivFunL.toHomeomorph.isOpenMap)
  have hcont : Continuous e :=
    (QuotientAddGroup.isQuotientMap_mk Λ.carrier.toAddSubgroup).continuous_iff.mpr
      (show Continuous (planeCoordinates b) from
        (continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)).comp
          b.equivFunL.continuous)
  exact e.toContinuousAddEquiv fun s =>
    ⟨fun hs => Set.image_preimage_eq s e.surjective ▸ he _ hs, fun hs => hs.preimage hcont⟩

abbrev flatArea_type :=
  (Λ : FullLattice) → (b : Module.Basis (Fin 2) ℝ ℂ) →
    Submodule.span ℤ (Set.range b) = Λ.carrier → Measure (FlatTorus Λ)

/-- Transport the additive Haar probability measure from the real coordinate torus. -/
def flatArea : flatArea_type := fun Λ b hb =>
  Measure.map (flatBasisEquiv Λ b hb).symm (Measure.addHaarMeasure ⊤)

abbrev flatBasisEquiv_projection_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier) (z : ℂ) (i : Fin 2),
    flatBasisEquiv Λ b hb (flatProjection Λ z) i = (b.equivFun z i : UnitAddCircle)

abbrev flatArea_univ_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier), flatArea Λ b hb Set.univ = 1

abbrev exists_flatChart_type : Prop :=
  ∀ (Λ : FullLattice) (z : ℂ),
    ∃ e : OpenPartialHomeomorph (FlatTorus Λ) ℂ, IsFlatChart Λ e ∧ z ∈ e.target

end YeChenII.ClFlatSpec
