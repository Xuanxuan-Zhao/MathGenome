import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottTrace

noncomputable section
namespace IndexGeometry.GEO12.Support.BottProductData
open LiftBundleGeometry CompactProduct D01_03 Equivariant.Relative
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 2000000

variable {K : CompactGroup} {M : Manifold} {E F : SmoothBundle M ℂ}

def base (z : BaseAction K M) : MulAction K.G M where
  smul := z.act
  one_smul := z.one
  mul_smul := z.mul

theorem regular (z : BaseAction K M) :
    letI := base z
    ContMDiffSMul K.G.model M.model ∞ K.G M := by
  letI := base z
  exact ⟨z.smooth⟩

structure Full (E : SmoothBundle M ℂ) where
  op : DifferentialOperator E E 0
  identity : op.act = LinearMap.id
  symbol : ∀ x v, op.symbol x 0 v = v

def Full.bundle (D : Full E) : Psi.Summand M where
  B := E
  e := D.op
  point := by intro s x; rw [D.identity, D.symbol]; rfl
  idem := by intro x v; rw [D.symbol]

variable {z : BaseAction K M}

def Induced (a : LinearAction z E) (D : Full E) :
    letI := base z
    Equivariant.SummandAction (G := K.G) K.G.model D.bundle → Prop :=
  letI := base z
  fun c => ∀ g x (s : ∀ y, D.bundle.fiber y),
    (c.act g (z.act g x) (s _)).val = a.map g x (s x).val

def SmoothTrace (a : LinearAction z E) (b : LinearAction z F)
    (P : Psi.Action E F) (t : K.G → ℂ) : Prop :=
  ∀ (B : Psi.Action F E) (u : Representation ℂ K.G (LinearMap.ker P))
    (v : Representation ℂ K.G (LinearMap.ker B)),
    KernelAction (B := P) a u → CokerAction (G := K) (Translates b) P B v →
    ∀ g, LinearMap.trace ℂ _ (u g) - LinearMap.trace ℂ _ (v g) = t g

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The exterior action, vacuum, covariance and parity frames are in traceModel. -/
def Geometry (a : LinearAction z E) (b : LinearAction z F)
    (α : Psi.Symbol E F) (j : K.G →* (V ≃ₗᵢ[ℝ] V)) : Prop :=
  letI := base z
  letI := regular z
  ∃ (D : Full E) (T : Full F)
    (c : Equivariant.SummandAction (G := K.G) K.G.model D.bundle)
    (d : Equivariant.SummandAction (G := K.G) K.G.model T.bundle),
    Induced a D c ∧ Induced b T d ∧
    ∃ (r : ℕ) (e : OrthonormalBasis (Fin r) ℝ V)
      (U : Manifold) (_ : MulAction K.G U) (_ : ContMDiffSMul K.G.model U.model ∞ K.G U)
      (S R : Psi.Summand U) (u : Equivariant.SummandAction (G := K.G) K.G.model S)
      (v : Equivariant.SummandAction (G := K.G) K.G.model R) (p s : Seam u v),
      traceModel e (K := K) j p ∧ Path p s ∧
      ∃ i : D01_02.Inclusion U M, (∀ (g : K.G) x, i.f (g • x) = g • i.f x) ∧
      ∃ (q w : Seam c d) (N : CotNorm M),
        Nonempty (Extension i s q) ∧ Path q w ∧ w.K = Set.univ ∧
        (∀ g x ξ, N.size (z.act g x) (pushCov (z := z) g x ξ) = N.size x ξ) ∧
        ∀ x ξ, ξ ≠ 0 → ∀ v, (w.s 1 x ξ v).val =
          ((N.size x ξ : ℂ)⁻¹) • α x ξ v.val

def Factor (a : LinearAction z E) (b : LinearAction z F)
    (P : Psi.Action E F) (α : Psi.Symbol E F)
    (j : K.G →* (V ≃ₗᵢ[ℝ] V)) (t : K.G → ℂ) : Prop :=
  SmoothTrace a b P t ∧ Geometry a b α j

def Spec.productData : Prop :=
  ∀ {V₁ V₂ : Type}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    {K : CompactGroup}
    {j₁ : K.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : K.G →* (V₂ ≃ₗᵢ[ℝ] V₂)}
    {t₁ t₂ : K.G → ℂ},
    MatrixGroup K → 0 < Module.finrank ℝ V₁ → 0 < Module.finrank ℝ V₂ →
    SmoothOrth (K := K) j₁ → SmoothOrth (K := K) j₂ →
    BottTrace K j₁ t₁ → BottTrace K j₂ t₂ →
    ∃ (d : BundleData) (_ : Subsingleton d.K.G) (J : ProductAction d)
      (h : J.group = K), d.P.n = 1 ∧
      Factor J.e J.e' d.A d.α (h.symm ▸ j₁) (h.symm ▸ t₁) ∧
      Factor J.f J.f' d.B d.β (h.symm ▸ j₂) (h.symm ▸ t₂)

end IndexGeometry.GEO12.Support.BottProductData
