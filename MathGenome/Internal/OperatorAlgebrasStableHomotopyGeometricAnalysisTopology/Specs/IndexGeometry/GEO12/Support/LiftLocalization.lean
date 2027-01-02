import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftBundleGeometry

noncomputable section
open scoped Manifold ContDiff
open Set JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftLocalization
open Psi LiftApproximation LiftBundleGeometry
variable {M N : Manifold} {D T : SmoothBundle M ℂ} {B R : SmoothBundle N ℂ}

/-- Smooth spatial multipliers in the frames on either side of the coordinate change.
The maps may vanish off the chosen patches. -/
structure Transport (D T : SmoothBundle M ℂ) (B R : SmoothBundle N ℂ) where
  e : M ≃ₜ N
  smooth : Smooth M N e
  inverse : Smooth N M e.symm
  left : ∀ x, R.fiber (e x) →ₗ[ℂ] T.fiber x
  right : ∀ x, D.fiber x →ₗ[ℂ] B.fiber (e x)
  leftSmooth : ∀ a b u j, ScalarOn M (T.patch a ∩ e ⁻¹' R.patch b)
    (fun x => T.coord a x (left x ((R.coord b (e x)).symm u)) j)
  rightSmooth : ∀ a b u j, ScalarOn M (D.patch a ∩ e ⁻¹' B.patch b)
    (fun x => B.coord b (e x) (right x ((D.coord a x).symm u)) j)
  before : D.sections →ₗ[ℂ] B.sections
  after : R.sections →ₗ[ℂ] T.sections
  input : ∀ s x, (before s).val (e x) = right x (s.val x)
  output : ∀ s x, (after s).val x = left x (s.val (e x))

namespace Transport
variable (F : Transport D T B R)
def act (P : Action B R) : Action D T := F.after.comp (P.comp F.before)
def sym (a : Symbol B R) : Symbol D T := fun x ξ =>
  (F.left x).comp ((a (F.e x)
    (ξ.comp (mfderiv M.model N.model F.e x).inverse.toLinearMap)).comp (F.right x))

def Compatible : Prop :=
  (∀ P a, PrincipalSymbol 1 P a → PrincipalSymbol 1 (F.act P) (F.sym a)) ∧
  (∀ P, Psi.Smoothing P → Psi.Smoothing (F.act P)) ∧
  ∀ {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
    {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s t : ℝ}
    (X : Sobolev.Scale.Model δ I s) (Y : Sobolev.Scale.Model δ O t),
    ∃ (γ : PositiveDensity N) (μ : Sobolev.DensityMeasure γ)
      (J : Sobolev.Partition B univ) (K : Sobolev.Partition R univ)
      (U : Sobolev.Scale.Model γ J s) (V : Sobolev.Scale.Model γ K t)
      (L : X.V →L[ℂ] U.V) (H : V.V →L[ℂ] Y.V),
      (∀ f x, Sobolev.Scale.Regular ν f.val (X.e.symm x).val →
        Sobolev.Scale.Regular μ (F.before f).val (U.e.symm (L x)).val) ∧
      (∀ f y, Sobolev.Scale.Regular μ f.val (V.e.symm y).val →
        Sobolev.Scale.Regular ν (F.after f).val (Y.e.symm (H y)).val)
end Transport

/-- Matrix coefficient including both spatial factors. -/
def EntrySymbol (r : Piece B R) (b : Sym N.dim) (σ : Symbol B R) :=
  let i := r.W.idx r.k
  (∀ x, r.C.base x ∉ (r.C.atlas.chart i).source → ∀ ξ, σ x ξ = 0) ∧
  ∀ x, r.C.base x ∈ (r.C.atlas.chart i).source → ∀ ξ v l,
    let z := r.C.atlas.chart i (r.C.base x)
    let w := WithLp.toLp 2 (fun j => ξ (chartBasis (r.C.center i) x j))
    R.coord (r.C.center i) x (σ x ξ v) l =
      if l = r.r then r.W.outCut r.k z * b (z,w) * r.η z *
        B.coord (r.C.center i) x v r.b else 0

def LeadingEntry (r : Piece B R) (σ : Symbol B R) (τ : ℝ → Symbol B R) :=
  (JointExpansions.AN19.Smoothing univ r.a ∧ σ = 0 ∧ τ = 0) ∨
  (r.j = r.W.idx r.k ∧ ∃ b, PrincipalHomogeneous univ 1 r.a b ∧
    EntrySymbol r (liftSymbol r.axes.toAxes (normalized b)) σ ∧
    ∀ ε ∈ Ioo (0:ℝ) 1, EntrySymbol r (liftTerm r.axes.toAxes ε (normalized b)) (τ ε))

structure Term (D T : SmoothBundle M ℂ) where
  N : Manifold
  closed : Closed N
  B : SmoothBundle N ℂ
  R : SmoothBundle N ℂ
  piece : Piece B R
  change : Transport D T B R
  compatible : change.Compatible
  limit : Symbol B R
  cut : ℝ → Symbol B R
  leading : LeadingEntry piece limit cut

abbrev Samples (D : SmoothBundle M ℂ) := M × (Fin M.dim → ℝ) × (Fin D.rank → ℂ)

def sample (a : M) (σ : Symbol D T) (p : Samples D) :=
  T.coord a p.1 (σ p.1 (dualCoord a p.1 p.2.1) ((D.coord a p.1).symm p.2.2))

/-- Compact samples include the cosphere with all vectors of frame norm at most one. -/
def FrameExpression (σ : Symbol D T) (τ : ℝ → Symbol D T) :=
  ∀ (a : M) (K : Set (Samples D)), IsCompact K → K ⊆ operatorPatch D T a ×ˢ univ →
    ∃ (n : ℕ) (L : Fin n → Evaluation K (Fin T.rank → ℂ)),
      (∀ x : K, sample a σ x.val = ∑ j, (L j).limit x) ∧
      ∀ ε ∈ Ioo (0:ℝ) 1, ∀ x : K, sample a (τ ε) x.val = ∑ j, (L j).approx ε x

def LocalExpansion (P : Action D T) (σ : Symbol D T) (rapid : Prop) :=
  ∃ (n : ℕ) (r : Fin n → Term D T),
    (rapid → ∀ i, JointExpansions.AN19.Smoothing univ (r i).piece.a) ∧
    (∀ A : ∀ i, Action (r i).B (r i).R,
      (∀ i, (r i).piece.Realizes (r i).piece.uncut (A i)) →
      P = ∑ i, (r i).change.act (A i)) ∧
    σ = ∑ i, (r i).change.sym (r i).limit ∧
    FrameExpression σ (fun ε => ∑ i, (r i).change.sym ((r i).cut ε))

namespace Spec
def expansionType := {M : Manifold} → {D T : SmoothBundle M ℂ} →
  Action D T → Symbol D T → Prop → Prop
def expansionValue : expansionType := @LocalExpansion
def localization : Prop :=
  LiftApproximation.Spec.productCharts → LiftApproximation.Spec.slices →
  LiftApproximation.Spec.diagonalEntry → LiftApproximation.Spec.separateEntries →
  LiftApproximation.Spec.smoothRectangle → LiftApproximation.Spec.partialActions →
  ∀ d : BundleData, ProductFrames d →
    (∃ H W h w, SliceLift d H W ∧ LiftedSymbol d h w ∧
      LocalExpansion H h False ∧ LocalExpansion W w False) ∧
    (∀ A : Action d.E d.E', Psi.Smoothing A →
      ∃ H : Action d.D.total d.H.total, LocalExpansion H 0 True ∧
        ∀ s, ∃ u : Fin d.P.n → d.H.total.sections,
          H s = ∑ i, u i ∧ ∀ i, HorizontalFormula d A s (u i) i) ∧
    (∀ B : Action d.V d.V', Psi.Smoothing B → Intertwines d.L d.R B →
      ∃ W : Action d.D.total d.W.total, LocalExpansion W 0 True ∧
        ∀ s q, VerticalFormula d B s (W s) q)
end Spec
end IndexGeometry.GEO12.LiftLocalization
