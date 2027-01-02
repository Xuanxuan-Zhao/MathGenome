import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftApproximation

noncomputable section
open JointExpansions.AN19 Set
namespace IndexGeometry.GEO12.LiftDiagonalKernel
open Psi LiftApproximation
variable {M : Manifold} {D T : SmoothBundle M ℂ}

/-- The chart formula uses the intrinsic covector in the preferred chart basis
and the source and target frames of this presentation. -/
def EntrySymbol (C : Presentation D T) (i : C.atlas.Index)
    (w : TestSpace (patch C.atlas i)) (c : Fin D.rank) (r : Fin T.rank)
    (b : Sym M.dim) (σ : Psi.Symbol D T) :=
  ∀ x (ξ : Cotangent M x), ξ ≠ 0 →
    (C.base x ∉ tsupport (BundleCalculus.liftCut C.atlas i w) → σ x ξ = 0) ∧
    (C.base x ∈ (C.atlas.chart i).source → ∀ v l,
      T.coord (C.center i) x (σ x ξ v) l =
        if l = r then w (C.atlas.chart i (C.base x)) *
          b (C.atlas.chart i (C.base x), WithLp.toLp 2 (fun j => ξ (chartBasis (C.center i) x j))) *
          D.coord (C.center i) x v c else 0)

def FactoredAction (C : Presentation D T) (i : C.atlas.Index)
    (w η : TestSpace (patch C.atlas i)) (c : Fin D.rank) (r : Fin T.rank)
    (d : Sym M.dim) (P : Action D T) :=
  ∀ f : D.sections,
    (∀ x, C.base x ∉ tsupport (BundleCalculus.liftCut C.atlas i w) → (P f).val x = 0) ∧
    ∃ u : TestSpace (patch C.atlas i),
      (∀ t, u t = η t * chartComponent C D i f c t) ∧
      ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas i,
        chartComponent C T i (P f) l z = if l = r then w z * Op d u z else 0

def Diagonal (d b : Sym M.dim) (C : Presentation D T) :=
  ∀ (W : BundleCalculus.Cutoffs C.atlas) (k : W.I) (c : Fin D.rank) (r : Fin T.rank)
    (P : Action D T), EntryAction d C W k (W.idx k) (W.inCut k) c r P →
    ∃ σ, PrincipalSymbol 1 P σ ∧ EntrySymbol C (W.idx k) (W.outCut k) c r b σ

def Spec.diagonalPrincipal : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ} {d b : Sym M.dim},
    PrincipalHomogeneous univ 1 d b → ∀ C : Presentation D T, Diagonal d b C

def Spec.factoredPrincipal : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ} {d b : Sym M.dim},
    PrincipalHomogeneous univ 1 d b → ∀ (C : Presentation D T) (i : C.atlas.Index)
    (w η : TestSpace (patch C.atlas i)) (c : Fin D.rank) (r : Fin T.rank)
    (P : Action D T), FactoredAction C i w η c r d P →
    ∃ σ, PrincipalSymbol 1 P σ ∧ EntrySymbol C i w c r (fun z => η z.1 * b z) σ

def Spec.retainedPrincipal : Prop :=
  LiftApproximation.Spec.principalLimit → ∀ {M : Manifold}, Closed M →
    ∀ {D T : SmoothBundle M ℂ} {p q} (A : Axes M.dim p q) {a b : Sym p},
    PrincipalHomogeneous univ 1 a b → ∀ ε : ℝ, 0 < ε → ∀ C : Presentation D T,
    Diagonal (retained A ε (liftSymbol A a)) (liftTerm A ε (normalized b)) C

def Spec.finitePrincipal : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ} {ι : Type} [Fintype ι]
    (P : ι → Action D T) (σ : ι → Psi.Symbol D T),
    (∀ j, PrincipalSymbol 1 (P j) (σ j) ∨ (Psi.Smoothing (P j) ∧ σ j = 0)) →
    PrincipalSymbol 1 (∑ j, P j) (∑ j, σ j)
end IndexGeometry.GEO12.LiftDiagonalKernel
