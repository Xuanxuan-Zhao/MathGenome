import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ComplexLieBaseChange

open scoped TensorProduct ContDiff Manifold
open Specs.GeoEleven.AutomorphismLie
open LieAlgebrasAndRepresentations.RealForms

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false

noncomputable section

namespace Specs.GeoEleven.D01.RestrictedCompactForm

open CartanData
open C05.Complexification (space)
open C05.ComplexLieBaseChange

universe u v

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

/-- The real-linear Lie map underlying the Cartan-twisted conjugation. -/
def twistedMap (d : Data L) : space L →ₗ⁅ℝ⁆ space L :=
  let f := map d.theta.toLieHom
  { toLinearMap := (f.toLinearMap.restrictScalars ℝ).comp
      (C05.Complexification.conjugation L).toLinearMap
    map_lie' := by
      intro x y
      exact (congrArg f ((C05.Complexification.conjugation L).map_lie x y)).trans
        (f.map_lie _ _) }

/-- The compact real subalgebra in the given complexification. -/
def formValue (d : Data L) : LieSubalgebra ℝ (space L) where
  carrier := {z | twistedMap d z = z}
  add_mem' := by intro x y hx hy; change twistedMap d x = x at hx
                 change twistedMap d y = y at hy
                 change twistedMap d (x + y) = x + y
                 rw [map_add, hx, hy]
  zero_mem' := map_zero (twistedMap d)
  smul_mem' := by intro r x hx; change twistedMap d x = x at hx
                  change twistedMap d (r • x) = r • x
                  rw [map_smul, hx]
  lie_mem' := by intro x y hx hy; change twistedMap d x = x at hx
                 change twistedMap d y = y at hy
                 change twistedMap d ⁅x, y⁆ = ⁅x, y⁆
                 rw [(twistedMap d).map_lie, hx, hy]

instance formFinite [FiniteDimensional ℝ L] (d : Data L) :
    FiniteDimensional ℝ (formValue d) :=
  Module.Finite.of_injective (formValue d).toSubmodule.subtype Subtype.val_injective

abbrev formType := ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L],
  Data L → LieSubalgebra ℝ (space L)

def memFormType : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (d : Data L) (z : space L),
    z ∈ formValue d ↔ ∃ x : kValue L d, ∃ y : pValue L d,
      z = (1 : ℂ) ⊗ₜ[ℝ] (x : L) + Complex.I ⊗ₜ[ℝ] (y : L)

/-- The two displayed summands of the compact form have unique coordinates. -/
def coordinatesInjectiveType : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (d : Data L),
    Function.Injective (fun xy : kValue L d × pValue L d =>
      (1 : ℂ) ⊗ₜ[ℝ] (xy.1 : L) + Complex.I ⊗ₜ[ℝ] (xy.2 : L))

def realFormType : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (d : Data L),
    IsRealForm (formValue d)

def negativeKillingType : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L),
    (∀ x : formValue d, x ≠ 0 → killingForm ℝ (formValue d) x x < 0) ∧
      LieAlgebra.radical ℝ (formValue d) = ⊥

/-- The differential of the inclusion is the adjoint representation of the form. -/
def HasAdjointLieAlgebra (M : Type u) [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ M] (H : Subgroup (End M)ˣ) : Prop :=
  ∃ A : Submodule ℝ (End M), ∃ c : ChartedSpace A H,
    letI := c
    ∃ (m : IsManifold 𝓘(ℝ, A) ∞ H) (g : LieGroup 𝓘(ℝ, A) ∞ H),
      letI := m
      letI := g
      letI := TangentLie.tangentLieRingValue (E := A) (G := H)
      letI := TangentLie.tangentLieAlgebraValue (E := A) (G := H)
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, End M) (H.subtype : H → (End M)ˣ) ∧
      ∃ e : GroupLieAlgebra 𝓘(ℝ, A) H ≃ₗ⁅ℝ⁆ M,
        ∀ v, AdjointPolar.adEnd (e v) =
          mfderiv 𝓘(ℝ, A) 𝓘(ℝ, End M) (fun h : H => (h.val : End M)) 1 v

def compactGroupType : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L),
    let M := ↥(formValue d)
    let U := identityComponentValue M
    IsCompact (U : Set (End M)ˣ) ∧ ConnectedSpace U ∧ HasAdjointLieAlgebra M U

/-- The ambient action of an automorphism unit, as a Lie homomorphism. -/
def lieOfUnit [FiniteDimensional ℝ L] (b : automorphismsValue L) : L →ₗ⁅ℝ⁆ L :=
  { b.val.val.toLinearMap with map_lie' := fun {x y} => b.prop x y }

def restrictionType : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
      ∀ a : G →* automorphismsValue L,
        (∀ g (x : L), (a g).val.val x =
          (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) →
        let K := (AdjointPolar.compactSubgroupValue d).comap ((automorphismsValue L).subtype.comp a)
        ∃ r : K →* identityComponentValue (formValue d),
          Continuous r ∧ ∀ (k : K) (x : formValue d),
            ((r k).val.val x : space L) = map (lieOfUnit (a k.val)) (x : space L)

end Specs.GeoEleven.D01.RestrictedCompactForm
