import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletKernels

open MeasureTheory Filter Set Topology
noncomputable section
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.DirichletKernels.Galerkin

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {J : H →L[ℝ] L} {a b c : ℝ}
  {F G : ℝ → H →L[ℝ] ℝ} {z w : ℝ → H} {U W : ℝ → L}

/-- Continuous pivot-space representative with negative weak derivative F. -/
structure Trajectory (J : H →L[ℝ] L) (a b : ℝ) (z : ℝ → H)
    (F : ℝ → H →L[ℝ] ℝ) (U : ℝ → L) : Prop where
  state : MemLp z 2 (volume.restrict (Icc a b))
  dual : MemLp F 2 (volume.restrict (Icc a b))
  cont : ContinuousOn U (Icc a b)
  repr : U =ᵐ[volume.restrict (Icc a b)] fun t => J (z t)
  test : ∀ y, ∀ t ∈ Icc a b, inner ℝ (J y) (U t) =
    inner ℝ (J y) (U a) - ∫ r in a..t, F r y

end IndexGeometry.GEO12.DirichletKernels.Galerkin

namespace IndexGeometry.GEO12.DirichletKernels.SmoothData
open RicciFlow Geometry Galerkin
local instance energySpecMeasurableSpace (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {G H : RiemannianMetric M}

variable {D : Set M} {q : M}

def core (D : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {f | DirichletKernels.Test D f}
  zero_mem' := ⟨contMDiffOn_const,by simp [HasCompactSupport],by simp⟩
  add_mem' := fun {f k} hf hk => ⟨ContMDiffOn.add hf.1 hk.1,hf.2.1.add hk.2.1,
    (tsupport_add f k).trans (union_subset hf.2.2 hk.2.2)⟩
  smul_mem' := by
    intro a f hf
    have hs : tsupport (a • f) ⊆ tsupport f :=
      tsupport_smul_subset_right (fun _ => a) f
    exact ⟨(contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun x : ℝ => a*x)).contMDiff.comp_contMDiffOn hf.1,
      IsCompact.of_isClosed_subset hf.2.1 (isClosed_tsupport _) hs,hs.trans hf.2.2⟩

def form (V : Volume G) (u v : core D) :=
  ∫ x in D, G.g x (gradient G u.val x) (gradient G v.val x) + u.val x * v.val x ∂V.measure.μ

/-- The form completion, before selecting an eigenbasis. -/
structure EnergySpace (V : Volume G) (D : Set M) where
  E : Type
  [normed : NormedAddCommGroup E]
  [hilbert : InnerProductSpace ℝ E]
  [complete : CompleteSpace E]
  J : E →L[ℝ] Lp ℝ 2 (V.measure.μ.restrict D)
  lift : core D →ₗ[ℝ] E
  dense : DenseRange lift
  incl_ae : ∀ u, ⇑(J (lift u)) =ᵐ[V.measure.μ.restrict D] u.val
  metric : ∀ u v, inner ℝ (lift u) (lift v) = form V u v
  injective : Function.Injective J

attribute [instance] EnergySpace.normed EnergySpace.hilbert EnergySpace.complete

def forward (G : RiemannianMetric M) (W : Volume H) (u v : core D) :=
  ∫ x in D, -(laplacian G u.val x) * v.val x ∂W.measure.μ

def weight (G H : RiemannianMetric M) (x : M) :=
  volumeDensity G x (Pi.basisFun ℝ (Fin M.dim)) /
    volumeDensity H x (Pi.basisFun ℝ (Fin M.dim))

def GoodForm {g : ℝ → RiemannianMetric M} (V : ∀ t, Volume (g t))
    (a b : ℝ) (A : EnergySpace (V b) D) (B : ℝ → A.E →L[ℝ] A.E →L[ℝ] ℝ) : Prop :=
  ContinuousOn B (Icc a b) ∧
    ∀ t ∈ Icc a b, ∀ u v, B t (A.lift u) (A.lift v) = forward (g t) (V b) u v

def weakDataExistsType : Prop :=
  WeakEvolutionPrinciple →
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ f : core D, ∃ A : EnergySpace (V b) D, Dirichlet.Expansion A.J 1 ∧
      ∃ B, GoodForm V a b A B ∧
        ∃ z U, Trajectory A.J a b z (fun t => -(B t).flip (z t)) U ∧ U b = A.J (A.lift f) ∧
          ∀ s ∈ Icc a b, ∀ y : Lp ℝ 2 ((V b).measure.μ.restrict D),
            ∃ w W, Trajectory A.J s b w (fun t => B t (w t)) W ∧ W s = y ∧
              inner ℝ y (U s) = inner ℝ (W b) (A.J (A.lift f))

end IndexGeometry.GEO12.DirichletKernels.SmoothData
