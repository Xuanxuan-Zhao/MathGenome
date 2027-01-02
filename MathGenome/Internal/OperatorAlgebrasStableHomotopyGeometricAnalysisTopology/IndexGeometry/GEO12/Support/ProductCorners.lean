import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductCorners
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CornerDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CornerMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CornerCoefficient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CornerTensorAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02

noncomputable section
namespace IndexGeometry.GEO12.ProductCorners
open CompactProduct LiftBundleGeometry Psi MeasureTheory LiftAveraging Set
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
variable {M : Manifold} {K : CompactGroup} {r : BaseAction K M}
  {D T : SmoothBundle M ℂ} {δ : PositiveDensity M}
  {μ : Sobolev.DensityMeasure δ} {h : D.Metric}
  {P : Action D T} {σ : Symbol D T}

/-- The shared compatibility predicate for the vertical adjoint data. -/
abbrev Results.Compatible {d : BundleData} (c : Corners d) : Prop :=
  ProductCorners.Compatible c

/-- Translating both sections preserves their global pairing. -/
theorem pair_translate {L : LinearAction r D} (hi : DensityInvariant r μ)
    (hh : MetricInvariant L h) (g : K.G) (s t : D.sections) :
    Sobolev.l2Pair μ h univ (translate L g s).val (translate L g t).val =
    Sobolev.l2Pair μ h univ s.val t.val := by
  let _ := borel M
  let e : M ≃ᵐ M :=
    { toFun := r.act g
      invFun := r.act g⁻¹
      left_inv := fun x => by rw [← r.mul, inv_mul_cancel, r.one]
      right_inv := fun x => by rw [← r.mul, mul_inv_cancel, r.one]
      measurable_toFun := (hi.2 g).measurable
      measurable_invFun := (hi.2 g⁻¹).measurable }
  simp only [Sobolev.l2Pair, Measure.restrict_univ]
  rw [← (hi.2 g).integral_comp e.measurableEmbedding]
  congr 1
  funext x
  rw [translates L g s x, translates L g t x, hh g x]

theorem pair_ext (hm : Closed M) (s t : D.sections)
    (he : ∀ v : D.sections, Sobolev.l2Pair μ h univ v.val s.val =
      Sobolev.l2Pair μ h univ v.val t.val) : s = t := by
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hm D
  obtain ⟨X⟩ := Sobolev.Scale.model_exists (d := δ) hm U 0
  obtain ⟨Y⟩ := Sobolev.Scale.model_exists (d := δ) hm U (-0)
  obtain ⟨p⟩ := C01_04.dualData hm μ h X Y
  apply sub_eq_zero.mp
  apply (C01_04.positivePair hm μ h U (s-t)).2
  rw [← p.pair, map_sub p.k, map_sub p.U, inner_sub_left, p.pair, p.pair, he, sub_self]

/-- Test against translates of all smooth sections to move equivariance across the adjoint. -/
theorem adjoint_intertwines (hm : Closed M) {L : LinearAction r D} {R : LinearAction r T}
    (hp : Intertwines L R P) (a : AdjointData P σ)
    (hi : DensityInvariant r a.μ) (hh : MetricInvariant L a.h)
    (hk : MetricInvariant R a.k) : Intertwines R L a.op := by
  apply (intertwines_iff R L a.op).mpr
  intro g s
  apply pair_ext (μ := a.μ) (h := a.h) hm
  intro v
  obtain ⟨u,hu⟩ := (sectionAction L g).surjective v
  change translate L g u = v at hu
  rw [← hu, ← a.adj, (intertwines_iff L R P).mp hp, pair_translate hi hk,
      pair_translate hi hh, a.adj]

theorem trivial_metric [Subsingleton K.G] (L : LinearAction r D) (h : D.Metric) :
    MetricInvariant L h := by
  intro g x v w
  rw [Subsingleton.elim g 1]
  have aux (y : M) (u t : D.fiber y) (e : y = x) (ev : HEq u v) (ew : HEq t w) :
      h.h y u t = h.h x v w := by
    subst y
    rw [eq_of_heq ev, eq_of_heq ew]
  exact aux _ _ _ (r.one x) (L.one x v) (L.one x w)

theorem trivial_density [Subsingleton K.G] (r : BaseAction K M)
    (μ : Sobolev.DensityMeasure δ) : DensityInvariant r μ := by
  let _ := borel M
  have he (g : K.G) : r.act g = id := by
    rw [Subsingleton.elim g 1]
    exact funext r.one
  constructor
  · intro g
    rw [he]
    intro x b c hbc
    have eq : b = c := by
      ext i
      simpa using hbc i
    rw [eq]
    rfl
  · intro g
    rw [he]
    exact MeasurePreserving.id _

theorem trivial_intertwines [Subsingleton K.G] (L : LinearAction r D)
    (R : LinearAction r T) (P : Action D T) : Intertwines L R P := by
  apply (intertwines_iff L R P).mpr
  intro g s
  rw [Subsingleton.elim g 1, translate_one, translate_one]

theorem ordinary_adjoint (ha : Adjoints) (hm : Closed M) (hp : PrincipalSymbol 1 P σ)
    (he : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ)) :
    Nonempty (AdjointData P σ) := by
  let _ := hm.1
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hm
  let δ := D01_02.Density.ofMetric g
  obtain ⟨μ⟩ := D01_02.Density.existsMeasure δ (Sobolev.Scale.openTarget hm)
    (fun ha hb => Sobolev.Scale.rho_change δ ha hb)
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hm D
  obtain ⟨V⟩ := Sobolev.Scale.partition_exists hm T
  obtain ⟨a,_⟩ := ha hm μ (D01_01.partitionMetric U) (D01_01.partitionMetric V) hp he
  exact ⟨a⟩

def InvariantGeometry : Prop :=
  ∀ {K : CompactGroup} {M : Manifold} {D T : SmoothBundle M ℂ}
    {r : BaseAction K M}, Closed M → ∀ (L : LinearAction r D) (R : LinearAction r T),
    ∃ (δ : PositiveDensity M) (μ : Sobolev.DensityMeasure δ) (h : D.Metric) (k : T.Metric),
      DensityInvariant r μ ∧ MetricInvariant L h ∧ MetricInvariant R k

theorem equivariant_adjoint (ha : Adjoints) (hg : InvariantGeometry)
    (hm : Closed M) (L : LinearAction r D) (R : LinearAction r T)
    (hp : PrincipalSymbol 1 P σ) (he : ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ))
    (hi : Intertwines L R P) :
    ∃ a : AdjointData P σ, Intertwines R L a.op ∧ DensityInvariant r a.μ ∧
      MetricInvariant L a.h ∧ MetricInvariant R a.k := by
  obtain ⟨δ,μ,h,k,hd,hh,hk⟩ := hg hm L R
  obtain ⟨a,rfl,e,rfl,rfl⟩ := ha hm μ h k hp he
  have em := eq_of_heq e
  subst μ
  exact ⟨a, adjoint_intertwines hm hi a hd hh hk, hd, hh, hk⟩

theorem compact_of_geometry (hg : InvariantGeometry)
    (hc : ∀ d : BundleData, Nonempty (Coeff d.Z d.E' d.R)) : Spec.compact := by
  intro ha d
  obtain ⟨a⟩ := ordinary_adjoint ha d.hX d.pa d.ea
  obtain ⟨b,hi,h⟩ := equivariant_adjoint ha hg d.hF d.L d.R d.pb d.eb d.equiv
  obtain ⟨C⟩ := hc d
  exact ⟨⟨C,a,b,hi⟩,h⟩

theorem external_of_geometry (hg : InvariantGeometry)
    (hc : ∀ (d : BundleData) [Subsingleton d.K.G] (J : ProductAction d),
      ∃ (C : Coeff d.Z d.E' d.R) (Z : LinearAction J.z C.total),
        TensorAction C J.i J.globalChart J.e' J.f' Z J.product) : Spec.external := by
  intro ha d _ J
  obtain ⟨a,ea,_⟩ := equivariant_adjoint ha hg d.hX J.e J.e' d.pa d.ea J.eqA
  obtain ⟨b,eb,_⟩ := equivariant_adjoint ha hg d.hF J.f J.f' d.pb d.eb J.eqB
  obtain ⟨C,Z,hZ⟩ := hc d J
  refine ⟨⟨C,a,b,trivial_intertwines d.R d.L _⟩,Z,?_,hZ,ea,eb⟩
  exact ⟨trivial_density d.r b.μ,trivial_metric d.L b.h,trivial_metric d.R b.k⟩

theorem assemble
    (density : ∀ {K : CompactGroup} {M : Manifold}, Closed M → ∀ r : BaseAction K M,
      ∃ (δ : PositiveDensity M) (μ : Sobolev.DensityMeasure δ), DensityInvariant r μ)
    (metric : ∀ {K : CompactGroup} {M : Manifold} {D : SmoothBundle M ℂ}
      {r : BaseAction K M}, Closed M → ∀ L : LinearAction r D, ∃ h, MetricInvariant L h)
    (coeff : ∀ d : BundleData, Nonempty (Coeff d.Z d.E' d.R))
    (tensor : ∀ (d : BundleData) [Subsingleton d.K.G] (J : ProductAction d)
      (C : Coeff d.Z d.E' d.R), ∃ Z : LinearAction J.z C.total,
        TensorAction C J.i J.globalChart J.e' J.f' Z J.product) :
    Spec.compact ∧ Spec.external := by
  have hg : InvariantGeometry := by
    intro K M D T r hm L R
    obtain ⟨δ,μ,hd⟩ := density hm r
    obtain ⟨h,hh⟩ := metric hm L
    obtain ⟨k,hk⟩ := metric hm R
    exact ⟨δ,μ,h,k,hd,hh,hk⟩
  refine ⟨compact_of_geometry hg coeff, external_of_geometry hg ?_⟩
  intro d _ J
  obtain ⟨C⟩ := coeff d
  obtain ⟨Z,hZ⟩ := tensor d J C
  exact ⟨C,Z,hZ⟩

private theorem constructions : Spec.compact ∧ Spec.external :=
  assemble CornerDensity.existsInvariant invariantMetric Support.cornerCoefficient
    CornerTensorAction.existsAction

/-- The structure group preserves the vertical geometry and commutes with the adjoint. -/
theorem compact : Spec.compact := constructions.1

/-- In the global product chart choose adjoints equivariant for the external group
and give the fourth coefficient the corresponding tensor action. -/
theorem external : Spec.external := constructions.2

end IndexGeometry.GEO12.ProductCorners
