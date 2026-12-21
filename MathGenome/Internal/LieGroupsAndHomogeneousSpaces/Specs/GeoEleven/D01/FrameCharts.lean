import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryFrames
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open scoped Manifold ContDiff Bundle Topology
open Bundle Set TopologicalSpace

noncomputable section

namespace Specs.GeoEleven.FrameCharts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
abbrev FrameHom (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  TotalSpace (E →L[ℝ] E) (fun x : M => Bundle.Trivial M E x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)

def frameSet (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : Set (FrameHom E M) :=
  {v | v.2.IsInvertible}

abbrev frameModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E)

variable [FiniteDimensional ℝ E]

abbrev frameSet_isOpenType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    IsOpen (frameSet E M)

abbrev frameOpen (h : IsOpen (frameSet E M)) : Opens (FrameHom E M) :=
  ⟨frameSet E M, h⟩

abbrev frameEquivType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M],
    ∃ e : IsometryFrames.linearFrameBundleValue (M := M) 𝓘(ℝ, E) ≃ frameSet E M,
      ∀ v, (e v).val = ⟨v.1, v.2.toContinuousLinearMap⟩

abbrev frameGeometryType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] (h : IsOpen (frameSet E M)),
    IsManifold (frameModel E) ∞ (frameOpen h) ∧
      T2Space (frameOpen h) ∧ SecondCountableTopology (frameOpen h) ∧
      FiniteDimensional ℝ (E × (E →L[ℝ] E))

abbrev frameProjection_smoothType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : IsOpen (frameSet E M)),
    ContMDiff (frameModel E) 𝓘(ℝ, E) ∞ (fun v : frameOpen h => v.val.1) ∧
    ContMDiff (frameModel E) (frameModel E) ∞ (Subtype.val : frameOpen h → FrameHom E M) ∧
    ∀ a : E, ContMDiff (frameModel E) (𝓘(ℝ, E).tangent) ∞
      (fun v : frameOpen h => (⟨v.val.1, v.val.2 a⟩ : TangentBundle 𝓘(ℝ, E) M))

variable {A P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace P] [ChartedSpace A P]

/-- Domain of the lifted family, consisting of frames over points in its open domain. -/
def familyDomain (h : IsOpen (frameSet E M)) (U : Opens (P × M)) :
    Opens (P × frameOpen h) :=
  ⟨(fun q : P × frameOpen h => (q.1, q.2.val.1)) ⁻¹' U,
    U.isOpen.preimage (continuous_fst.prodMk
      ((FiberBundle.continuous_proj (F := E →L[ℝ] E) (E := _)).comp
        (continuous_subtype_val.comp continuous_snd)))⟩

/-- Push a frame at a point where the derivative is invertible. -/
def pushFrame (h : IsOpen (frameSet E M)) (f : M → M) (v : frameOpen h)
    (hi : (mfderiv I I f v.val.1).IsInvertible) : frameOpen h :=
  ⟨⟨f v.val.1, (mfderiv I I f v.val.1).comp v.val.2⟩,
    hi.comp v.property⟩

/-- The spatial derivative composed with the given frame. -/
noncomputable def familyLift (h : IsOpen (frameSet E M)) (U : Opens (P × M))
    (f : P × M → M)
    (hf : ∀ q ∈ U, (mfderiv I I (fun x => f (q.1, x)) q.2).IsInvertible) :
    familyDomain h U → frameOpen h :=
  fun q => pushFrame h (fun x => f (q.val.1, x)) q.val.2
    (hf (q.val.1, q.val.2.val.1) q.property)

/-- An open domain may depend jointly on the parameter and the spatial variable. -/
abbrev familyLift_smoothType : Prop := ∀ {A P E M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace P] [ChartedSpace A P] [IsManifold 𝓘(ℝ, A) ∞ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : IsOpen (frameSet E M)) (U : Opens (P × M)) (f : P × M → M)
    (hi : ∀ q ∈ U, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => f (q.1, x)) q.2).IsInvertible),
    ContMDiffOn (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f U →
    ContMDiff (𝓘(ℝ, A).prod (frameModel E)) (frameModel E) ∞ (familyLift h U f hi)

abbrev pushFrame_compType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : IsOpen (frameSet E M)) (f g : M → M) (v : frameOpen h)
    (_hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f v.val.1)
    (_hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) g (f v.val.1))
    (hi : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v.val.1).IsInvertible)
    (hj : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g (f v.val.1)).IsInvertible)
    (hk : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g ∘ f) v.val.1).IsInvertible),
    pushFrame h (g ∘ f) v hk = pushFrame h g (pushFrame h f v hi) hj

abbrev pushFrame_local_inverseType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : IsOpen (frameSet E M)) (f g : M → M) (v : frameOpen h)
    (_hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f v.val.1)
    (_hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) g (f v.val.1))
    (_hgf : Filter.EventuallyEq (𝓝 v.val.1) (g ∘ f) id)
    (hi : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v.val.1).IsInvertible)
    (hj : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g (f v.val.1)).IsInvertible),
    pushFrame h g (pushFrame h f v hi) hj = v

abbrev diffeomorphLift_smoothType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : IsOpen (frameSet E M)) (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞)
    (hi : ∀ v : frameOpen h, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f v.val.1).IsInvertible),
    ContMDiff (frameModel E) (frameModel E) ∞ (fun v => pushFrame h f v (hi v)) ∧
    ∀ (e : IsometryFrames.linearFrameBundleValue (M := M) 𝓘(ℝ, E) ≃ frameOpen h),
      (∀ v, (e v).val = ⟨v.1, v.2.toContinuousLinearMap⟩) →
      ∀ v, e (IsometryFrames.diffeomorphFrameLiftValue f v) =
        pushFrame h f (e v) (hi (e v))

abbrev frameLift_idType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M],
    IsometryFrames.diffeomorphFrameLiftValue (Diffeomorph.refl 𝓘(ℝ, E) M ∞) = id

abbrev frameLift_compType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (f g : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞),
    IsometryFrames.diffeomorphFrameLiftValue (f.trans g) =
      IsometryFrames.diffeomorphFrameLiftValue g ∘ IsometryFrames.diffeomorphFrameLiftValue f

abbrev frameLift_inverseType : Prop := ∀ {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞),
    Function.LeftInverse (IsometryFrames.diffeomorphFrameLiftValue f.symm)
      (IsometryFrames.diffeomorphFrameLiftValue f) ∧
    Function.RightInverse (IsometryFrames.diffeomorphFrameLiftValue f.symm)
      (IsometryFrames.diffeomorphFrameLiftValue f)

end Specs.GeoEleven.FrameCharts
