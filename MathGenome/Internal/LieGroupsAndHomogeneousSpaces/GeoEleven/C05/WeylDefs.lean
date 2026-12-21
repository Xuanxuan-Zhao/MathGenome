import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusDefs
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Topology.Algebra.Group.Quotient

open scoped ContDiff Manifold
open Topology Manifold

namespace GeoEleven

variable {G : Type*} [Group G]

/-- The quotient of the normalizer by the copy of the torus in it. -/
abbrev WeylGroup (T : Subgroup G) :=
  (Subgroup.normalizer (T : Set G)) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))

/-- The representative-to-class homomorphism. -/
def weylGroupMk (T : Subgroup G) :
    Subgroup.normalizer (T : Set G) →* WeylGroup T :=
  QuotientGroup.mk' _

variable [TopologicalSpace G] {T : Subgroup G}

/-- Every element of the torus acts trivially by conjugation on the torus. -/
theorem normalizer_conj_trivial (T : Subgroup G) (hT : IsTorus T) :
    T.subgroupOf (Subgroup.normalizer (T : Set G)) ≤ T.normalizerMonoidHom.ker := by
  intro g hg
  change T.normalizerMonoidHom g = 1
  ext t
  change (g : G) * (t : G) * (g : G)⁻¹ = (t : G)
  have h := congrArg Subtype.val (hT.2.2 (⟨g, hg⟩ : T) t)
  change (g : G) * (t : G) = (t : G) * (g : G) at h
  rw [h, mul_assoc, mul_inv_cancel, mul_one]

/-- The Weyl group acts on the torus by group automorphisms. -/
def weylTorusAction (hT : IsTorus T) : WeylGroup T →* MulAut T :=
  QuotientGroup.lift _ T.normalizerMonoidHom (normalizer_conj_trivial T hT)

@[simp]
theorem weylTorusAction_mk (hT : IsTorus T) (g : Subgroup.normalizer (T : Set G)) (t : T) :
    ((weylTorusAction hT (weylGroupMk T g) t : T) : G) =
      (g : G) * (t : G) * (g : G)⁻¹ :=
  rfl

/-- The orbit quotient of the torus by the Weyl action. -/
abbrev WeylOrbitQuotient (hT : IsTorus T) :=
  letI : MulAction (WeylGroup T) T := MulAction.compHom T (weylTorusAction hT)
  MulAction.orbitRel.Quotient (WeylGroup T) T

/-- The quotient of the ambient group by conjugacy. -/
abbrev ConjugacyQuotient (G : Type*) [Group G] :=
  MulAction.orbitRel.Quotient (ConjAct G) G

def weylOrbitProjection (hT : IsTorus T) : T → WeylOrbitQuotient hT :=
  letI : MulAction (WeylGroup T) T := MulAction.compHom T (weylTorusAction hT)
  Quotient.mk (MulAction.orbitRel (WeylGroup T) T)

def conjugacyProjection {G : Type*} [Group G] : G → ConjugacyQuotient G :=
  Quotient.mk (MulAction.orbitRel (ConjAct G) G)

theorem weylOrbitProjection_isQuotientMap (hT : IsTorus T) :
    IsQuotientMap (weylOrbitProjection hT) :=
  isQuotientMap_quotient_mk'

theorem conjugacyProjection_isQuotientMap : IsQuotientMap (conjugacyProjection (G := G)) :=
  isQuotientMap_quotient_mk'

section Tangent

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F T]
local notation "LieT" => TangentSpace 𝓘(ℝ, F) (1 : T)

/-- The infinitesimal Weyl action is the differential of the torus automorphism at one. -/
noncomputable def weylLieDifferential (hT : IsTorus T) (w : WeylGroup T) :
    LieT →L[ℝ] LieT :=
  groupHomDifferential (weylTorusAction hT w).toMonoidHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Each descended automorphism is smooth for the embedded torus structure. -/
theorem weylTorusAction_smooth
    (hι : IsImmersion 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (T.subtype : T → G))
    (hT : IsTorus T) (w : WeylGroup T) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (weylTorusAction hT w : T → T) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  change ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (weylTorusAction hT (weylGroupMk T g) : T → T)
  have hcomp : (T.subtype : T → G) ∘ (weylTorusAction hT (weylGroupMk T g) : T → T) =
      ((· * (g : G)⁻¹) ∘ ((g : G) * ·)) ∘ (T.subtype : T → G) := by
    funext t
    exact weylTorusAction_mk hT g t
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞
      ((T.subtype : T → G) ∘ (weylTorusAction hT (weylGroupMk T g) : T → T)) := by
    rw [hcomp]
    exact (contMDiff_mul_right.comp contMDiff_mul_left).comp hι.contMDiff
  exact (ContMDiff.iff_comp_isImmersion hι).2
    ⟨continuous_induced_rng.2 hs.continuous, hs⟩

private theorem groupHomDifferential_eq_mfderiv (f : T →* T) :
    groupHomDifferential f = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (f : T → T) (1 : T) := by
  unfold groupHomDifferential
  generalize mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (f : T → T) (1 : T) = D
  have cast_eq (y : T) (hy : y = 1)
      (D : LieT →L[ℝ] TangentSpace 𝓘(ℝ, F) y) :
      Eq.rec (motive := fun z _ => LieT →L[ℝ] TangentSpace 𝓘(ℝ, F) z) D hy = D := by
    subst y
    rfl
  exact cast_eq _ f.map_one D

/-- The chain rule turns the differentials at the identity into a linear action. -/
theorem weylLieDifferential_action
    (hι : IsImmersion 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (T.subtype : T → G)) (hT : IsTorus T) :
    weylLieDifferential (F := F) hT 1 = ContinuousLinearMap.id ℝ _ ∧
      ∀ w z : WeylGroup T,
        weylLieDifferential (F := F) hT (w * z) =
          (weylLieDifferential (F := F) hT w).comp (weylLieDifferential (F := F) hT z) := by
  constructor
  · rw [weylLieDifferential, map_one, groupHomDifferential_eq_mfderiv]
    exact mfderiv_id
  · intro w z
    simp only [weylLieDifferential, groupHomDifferential_eq_mfderiv, map_mul]
    let f : T → T := weylTorusAction hT z
    let g : T → T := weylTorusAction hT w
    have hf : f 1 = 1 := map_one (weylTorusAction hT z)
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (g ∘ f) 1 =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) g 1).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f 1)
    have h := mfderiv_comp_of_eq (x := (1 : T)) (y := (1 : T)) (f := f) (g := g)
      ((weylTorusAction_smooth hι hT w).mdifferentiableAt (by simp))
      ((weylTorusAction_smooth hι hT z).mdifferentiableAt (by simp))
      hf
    rw [hf] at h
    exact h

end Tangent
end GeoEleven
