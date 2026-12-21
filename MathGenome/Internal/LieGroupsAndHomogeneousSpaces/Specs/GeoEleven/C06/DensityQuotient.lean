import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityDefs
import Mathlib.LinearAlgebra.Prod

open Module
open Specs.GeoEleven.DensityDefs

namespace Specs.GeoEleven.DensityQuotient

/-- A short exact sequence (0 \to U \to V \to E \to 0) of real vector spaces. -/
structure ShortExactSequence (U V E : Type*)
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] where
  inclusion : U →ₗ[ℝ] V
  projection : V →ₗ[ℝ] E
  injective : Function.Injective inclusion
  surjective : Function.Surjective projection
  exactness : LinearMap.range inclusion = LinearMap.ker projection

variable {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E]

namespace ShortExactSequence

variable (S : ShortExactSequence U V E)

theorem projection_inclusion (x : U) : S.projection (S.inclusion x) = 0 := by
  have h : S.inclusion x ∈ LinearMap.range S.inclusion := ⟨x, rfl⟩
  rwa [S.exactness, LinearMap.mem_ker] at h

/-- The splitting associated to a right inverse of the quotient map, with quotient
coordinates first. -/
noncomputable def splitEquiv (s : E →ₗ[ℝ] V) (hs : Function.RightInverse s S.projection) :
    (E × U) ≃ₗ[ℝ] V := by
  let f := s.coprod S.inclusion
  have hf (x : E × U) : S.projection (f x) = x.1 := by
    simp [f, LinearMap.coprod_apply, hs x.1, S.projection_inclusion]
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨x, u⟩ ⟨y, v⟩ h
    have hxy : x = y := (hf (x, u)).symm.trans ((congrArg S.projection h).trans (hf (y, v)))
    subst y
    have huv : u = v := S.injective (add_left_cancel h)
    subst v
    rfl
  · intro v
    have hk : v - s (S.projection v) ∈ LinearMap.ker S.projection := by
      rw [LinearMap.mem_ker, map_sub, hs (S.projection v), sub_self]
    rw [← S.exactness] at hk
    obtain ⟨u, hu⟩ := hk
    exact ⟨(S.projection v, u), by
      change s (S.projection v) + S.inclusion u = v
      rw [hu, add_sub_cancel]⟩

@[simp]
theorem splitEquiv_apply (s : E →ₗ[ℝ] V) (hs : Function.RightInverse s S.projection)
    (x : E × U) : S.splitEquiv s hs x = s x.1 + S.inclusion x.2 := rfl

/-- A concatenated frame consisting of lifts of the quotient basis followed by
the images of the subspace basis. -/
def IsAdapted {ι κ : Type} (b : Basis ι ℝ E) (c : Basis κ ℝ U)
    (a : Basis (ι ⊕ κ) ℝ V) : Prop :=
  (∀ i, S.projection (a (Sum.inl i)) = b i) ∧
    ∀ j, a (Sum.inr j) = S.inclusion (c j)

/-- The frame identity characterizing the quotient density. -/
def IsQuotientDensity (u : DensityValue U) (v : DensityValue V) (w : DensityValue E) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι ℝ E) (c : Basis κ ℝ U)
    (a : Basis (ι ⊕ κ) ℝ V), S.IsAdapted b c a → v.val a = w.val b * u.val c

variable {U' V' E' : Type*}
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup E'] [Module ℝ E']

/-- The two squares for a map of short exact sequences. -/
def Commutes (T : ShortExactSequence U' V' E')
    (fU : U →ₗ[ℝ] U') (fV : V →ₗ[ℝ] V') (fE : E →ₗ[ℝ] E') : Prop :=
  (∀ x, fV (S.inclusion x) = T.inclusion (fU x)) ∧
    ∀ x, T.projection (fV x) = fE (S.projection x)

noncomputable def sectionMap : E →ₗ[ℝ] V :=
  (S.projection.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr S.surjective)).choose

theorem sectionMap_rightInverse : Function.RightInverse S.sectionMap S.projection :=
  DFunLike.congr_fun (S.projection.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr S.surjective)).choose_spec

/-- Use a chosen splitting and a fixed kernel frame to calculate the quotient
coefficient. The specifications below assert independence of these choices. -/
noncomputable def quotientValues [FiniteDimensional ℝ U] (u : DensityValue U)
    (v : DensityValue V) : FrameValues E :=
  fun b =>
    let c := Module.finBasis ℝ U
    v.val ((b.prod c).map (S.splitEquiv S.sectionMap S.sectionMap_rightInverse)) / u.val c

end ShortExactSequence

def ShortExactSequenceValue := @ShortExactSequence
def ShortExactSequenceType := type_of% (@ShortExactSequenceValue)
def quotientValuesType := type_of% (@ShortExactSequence.quotientValues)

def exists_adaptedType : Prop :=
  ∀ {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    (S : ShortExactSequence U V E) {ι κ : Type} (b : Basis ι ℝ E) (c : Basis κ ℝ U)
    (lift : ι → V), (∀ i, S.projection (lift i) = b i) →
    ∃ a : Basis (ι ⊕ κ) ℝ V, S.IsAdapted b c a ∧ ∀ i, a (Sum.inl i) = lift i

def quotientValues_isDensityType : Prop :=
  ∀ {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ U] (S : ShortExactSequence U V E)
    (u : DensityValue U) (v : DensityValue V), IsPositiveValue u →
      IsDensity (S.quotientValues u v)

def quotientValues_applyType : Prop :=
  ∀ {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ U] (S : ShortExactSequence U V E)
    (u : DensityValue U) (v : DensityValue V), IsPositiveValue u →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι ℝ E) (c : Basis κ ℝ U)
      (a : Basis (ι ⊕ κ) ℝ V), S.IsAdapted b c a →
        v.val a = S.quotientValues u v b * u.val c

def existsUnique_quotientDensityType : Prop :=
  ∀ {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (S : ShortExactSequence U V E) (u : DensityValue U) (v : DensityValue V),
    IsPositiveValue u → IsPositiveValue v →
      ∃! w : DensityValue E, IsPositiveValue w ∧ S.IsQuotientDensity u v w

def pullback_quotientDensityType : Prop :=
  ∀ {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    {U' V' E' : Type*}
    [AddCommGroup U'] [Module ℝ U'] [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup E'] [Module ℝ E']
    (S : ShortExactSequence U V E) (T : ShortExactSequence U' V' E')
    (fU : U ≃ₗ[ℝ] U') (fV : V ≃ₗ[ℝ] V') (fE : E ≃ₗ[ℝ] E'),
    S.Commutes T fU.toLinearMap fV.toLinearMap fE.toLinearMap →
    ∀ (u : DensityValue U') (v : DensityValue V') (w : DensityValue E'),
      T.IsQuotientDensity u v w →
      S.IsQuotientDensity (pullbackValue fU u) (pullbackValue fV v) (pullbackValue fE w)

def abs_det_eq_mulType : Prop :=
  ∀ {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (S : ShortExactSequence U V E) (fU : U →ₗ[ℝ] U) (fV : V →ₗ[ℝ] V) (fE : E →ₗ[ℝ] E),
    S.Commutes S fU fV fE → |fV.det| = |fU.det| * |fE.det|

end Specs.GeoEleven.DensityQuotient
