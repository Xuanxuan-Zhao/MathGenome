import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamSquare
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Forms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC02_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Bochner
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.C0515
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.C02_05
open Geometry TensorCalculus Bochner Transport Transport.Native Atlas
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis metricTrace_orthonormal)
open P202.ConnectionData
open private self_pairing_locallyConstant from MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.C0515

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem bochnerIdentities : identities := ⟨weitzenbock, scalarBochner⟩

variable {M : Manifold} (g : RiemannianMetric M)

theorem energy (x : M) (A : Module.End ℝ (Tangent M x)) :
    let e := traceMetric g x fun u v => g.g x (A u) (A v)
    0 ≤ e ∧ (e = 0 → ∀ v, A v = 0) := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis (metric g) x
  let L := A.comp (tangentEquiv M x).symm.toLinearMap
  let B := (g.g x).compl₁₂ L L
  have h := (metricTrace_eq (pairing_eq g) x B).symm.trans
    (metricTrace_orthonormal (metric g) x b hb B)
  have he (u : Tangent M x) : L (tangentEquiv M x u) = A u := by simp [L]
  change traceMetric g x (fun u v =>
    g.g x (L (tangentEquiv M x u)) (L (tangentEquiv M x v))) =
    ∑ i, g.g x (L (b i)) (L (b i)) at h
  simp only [he] at h
  dsimp only
  rw [h]
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ g.g x (L (b i)) (L (b i)) := by
    by_cases hi : L (b i) = 0
    · simp [hi]
    exact (g.positive x _ hi).le
  refine ⟨Finset.sum_nonneg hn, fun hz v => ?_⟩
  have hl : L = 0 := by
    apply b.ext
    intro i
    change L (b i) = 0
    by_contra hi
    exact (g.positive x _ hi).ne' ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ _))
  rw [← he, hl, LinearMap.zero_apply]

def transportField {Y : TangentField M} (hY : VectorFieldOn M Set.univ Y) :
    Field M.presentation :=
  ⟨field Y, fun x => (smooth_genome isOpen_univ Y).mp hY x (Set.mem_univ _)⟩

theorem div_zero (hc : Closed M) {Y : TangentField M} (hY : VectorFieldOn M Set.univ Y)
    (hn : ∀ x, 0 ≤ divergence g Y x) : ∀ x, divergence g Y x = 0 := by
  let := hc.1
  let V := transportField hY
  have he : P202.ScalarData.divergence (connection g) V = divergence g Y :=
    funext (Support.Integration.divergenceComparison M g (metric g) (pairing_eq g)
      (connection g) V Y (fun x => pointDerivative_eq g isOpen_univ hY (Set.mem_univ x)))
  rw [← he] at hn ⊢
  have h := Geo0702.Divergence.integral_divergence_zero (metric g) (connection g)
    (isLeviCivita g) V (isClosed_closure.isCompact)
    (by
      have e : SmoothManifolds.BoundaryData.intrinsicBoundary M.presentation = ∅ :=
        (Support.Integration.boundary_eq M).trans hc.2
      rw [e, Set.compl_empty]
      exact Set.subset_univ _)
  exact Geo0702.Volume.eq_zero_of_integral_eq_zero (metric g) _
    (P202.Geometry.DivergenceGreen.divergence_continuous _ V) hn h.1 h.2

open P202.Geometry.ConnectionForms (section_ext section_zero_apply pointDerivative_global)

theorem norm_constant [ConnectedSpace M] {X : TangentField M} (h : VectorFieldOn M Set.univ X)
    (hp : ∀ x v, leviCivita g X x v = 0) (p q : M) :
    g.g p (X p) (X p) = g.g q (X q) (X q) := by
  let V := transportField h
  have hV (Z : Field M.presentation) : (connection g).cov Z V = 0 := by
    apply section_ext
    intro x
    rw [section_zero_apply, ← pointDerivative_global (TB M) (connection g) V x Z]
    obtain ⟨v,hv⟩ := (tangentEquiv M x).surjective (Z.val x)
    change P202.ConnectionData.pointDerivative (connection g) (field X) x (Z.val x) = 0
    rw [← hv, pointDerivative_eq g isOpen_univ h (Set.mem_univ _), hp, map_zero]
  have he := (self_pairing_locallyConstant (metric g) (connection g)
    (isLeviCivita g) V hV).apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ p) (Set.mem_univ q)
  rw [← pairing_eq g p, ← pairing_eq g q]
  exact he

theorem harmonicParallel : parallelism := by
  intro N hc hconn h hr α ha
  let X := raised h α
  have hx : VectorFieldOn N Set.univ X := raised_smooth h isOpen_univ ha.1
  let f := fun y => h.g y (X y) (X y)
  have hf : ScalarOn N Set.univ f := h.smooth _ isOpen_univ _ _ hx hx
  let E := fun x => traceMetric h x fun u v =>
    h.g x (leviCivita h X x u) (leviCivita h X x v)
  have hb (x : N) : laplacian h f x / 2 = E x + ricci h x (X x) (X x) := by
    have hw := weitzenbock N h α ha.1 x (X x)
    rw [ha.2] at hw
    unfold roughOne deltaTwo at hw
    change traceMetric h x (first h (gradient h f) x) / 2 = _
    have e := trace_double (x := x) h
      (fun u v => h.g x (leviCivita h X x u) (leviCivita h X x v))
      (fun u v => derivTwo h (first h X) x u v (X x))
    rw [show first h (gradient h f) x = _ from funext fun u => funext fun v =>
      norm_second h hx u v, e]
    unfold E X
    linear_combination hw
  have he (x : N) : 0 ≤ E x ∧ (E x = 0 → ∀ v, leviCivita h X x v = 0) :=
    energy h x (leviLinear h (diff_of_smooth isOpen_univ (Set.mem_univ x) hx))
  have hz : ∀ x, laplacian h f x = 0 := by
    apply div_zero h hc (raised_smooth h isOpen_univ (df_smooth hf))
    intro x
    change 0 ≤ laplacian h f x
    linarith only [hb x, (he x).1, hr x (X x)]
  have hp : Parallel h α := fun x => (he x).2 (by
    linarith only [hb x, hz x, (he x).1, hr x (X x)])
  refine ⟨hp, ?_⟩
  rintro ⟨p,hpos⟩
  have hv : X p = 0 := by
    by_contra hn
    linarith only [hb p, hz p, (he p).1, hpos _ hn]
  funext q
  have hq : X q = 0 := by
    have eq := norm_constant h hx hp p q
    rw [hv, map_zero] at eq
    by_contra hn
    exact (h.positive q _ hn).ne eq
  apply LinearMap.ext
  intro v
  change α q v = 0
  rw [← metricDual N h q (α q) v]
  change h.g q v (X q) = 0
  rw [hq, map_zero]

/-- Subtracting the differential of a Poisson solution preserves closedness and kills δ. -/
theorem harmonicCorrection {α : OneForm M} (ha : CovectorFieldOn M Set.univ α)
    (hcl : ∀ x u v, exterior α x u v = 0) {f : M → ℝ} (hf : ScalarOn M Set.univ f)
    (hs : laplacian g f = divergence g (raised g α)) :
    Harmonic g (α - df f) := by
  have hb : CovectorFieldOn M Set.univ (α - df f) := by
    intro V ho hv X hx
    exact (ha V ho hv X hx).sub (df_smooth hf V ho hv X hx)
  have hX := raised_smooth g isOpen_univ ha
  have hY := raised_smooth g isOpen_univ (df_smooth hf)
  have hsub : raised g (α - df f) = raised g α - raised g (df f) :=
    funext fun x => sharp_sub g x _ _
  have hfirst (x : M) (u v : Tangent M x) :
      first g (raised g (α - df f)) x u v =
        first g (raised g α) x u v - first g (gradient g f) x u v := by
    have he := nabla_sub_right g (diff_extend u)
      (diff_of_smooth isOpen_univ (Set.mem_univ x) hX)
      (diff_of_smooth isOpen_univ (Set.mem_univ x) hY)
    simp only [nabla, extend_self] at he
    unfold first
    rw [hsub, he, map_sub, LinearMap.sub_apply]
    rfl
  have hδ : deltaOne g (α - df f) = fun _ => 0 := by
    funext x
    unfold deltaOne
    rw [show first g (raised g (α - df f)) x = _ from
      funext fun u => funext (hfirst x u), trace_sub]
    change -(divergence g (raised g α) x - laplacian g f x) = 0
    rw [hs, sub_self, neg_zero]
  have hd : exterior (α - df f) = fun _ _ _ => 0 := by
    funext x u v
    rw [exterior_eq g hb, hfirst, hfirst, hessian_symm g hf u v,
      sub_sub_sub_cancel_right, ← exterior_eq g ha, hcl]
  refine ⟨hb, ?_⟩
  intro x v
  unfold hodgeOne deltaTwo
  rw [hδ, hd]
  simp [traceMetric, derivTwo, d, mfderiv_const]

theorem exact_of_divergence_solution (hc : Closed M) (hconn : ConnectedSpace M)
    (hr : NonnegativeRicci g) (hp : PositiveSomewhere g)
    (solve : ∀ X : TangentField M, VectorFieldOn M Set.univ X →
      ∃ f : M → ℝ, ScalarOn M Set.univ f ∧ laplacian g f = divergence g X) :
    H1Zero M := by
  intro α ha hcl
  obtain ⟨f,hf,hs⟩ := solve _ (raised_smooth g isOpen_univ ha)
  have hz := (harmonicParallel hc hconn g hr _ (harmonicCorrection g ha hcl hf hs)).2 hp
  refine ⟨f,hf,?_⟩
  rw [sub_eq_zero.mp hz]
  exact fun _ _ => rfl

open Psi Sobolev.Scale C01_04

private lemma graphZero {D : SmoothBundle M ℂ} {ρ : PositiveDensity M}
    {ν : Sobolev.DensityMeasure ρ} {B : Sobolev.Partition D Set.univ}
    {m t : ℝ} (ht : t = (0 + m) - m)
    {X : Sobolev.Scale.Model ρ B (0+m)} {Y : Sobolev.Scale.Model ρ B t}
    {P : Action D D} {L : X.V →L[ℂ] Y.V} (ext : ExtendsAction ν X Y P L) (x : X.V) :
    DistributionGraph ν B B m P (X.e.symm x).val (Y.e.symm (L x)).val := by
  subst t
  exact ⟨0+m,X,Y,L,x,ext,rfl,rfl⟩

/-- Fredholm alternative on smooth sections, with no fixed choice of Sobolev models. -/
theorem smoothSolvability (hc : Closed M) {D : SmoothBundle M ℂ} {ρ : PositiveDensity M}
    (ν : Sobolev.DensityMeasure ρ) (h : D.Metric) {m : ℝ} {P : Action D D}
    (hp : Elliptic m P) (f : D.sections)
    (hf : ∀ v, Null ν h P v → Sobolev.l2Pair ν h Set.univ f.val v.val = 0) :
    ∃ u, P u = f := by
  obtain ⟨B⟩ := partition_exists hc D
  obtain ⟨X⟩ := model_exists (d := ρ) hc B (0+m)
  obtain ⟨Y⟩ := model_exists (d := ρ) hc B 0
  obtain ⟨Z⟩ := model_exists (d := ρ) hc B (-0)
  obtain ⟨_,reg,K,hK,_,_,⟨n,b,hb⟩,data⟩ := elliptic hc hp ν h h B B
  obtain ⟨i,j,k,U,L,hi,hj,_,pair,ext,_,_,_,⟨e,he⟩,_⟩ := data 0 X Y Z
  have hm : j f ∈ L.range := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply e.injective
    rw [map_zero]
    change e (L.range.mkQ (j f)) = 0
    rw [he n b hb]
    apply Finset.sum_eq_zero
    intro a _
    rw [pair, hf _ ((hK _).mp (b a).property), zero_smul]
  obtain ⟨x,hx⟩ := hm
  change L x = j f at hx
  have hg := graphZero (by ring) ext x
  rw [hx] at hg
  obtain ⟨v,hv,hs⟩ := (regularity M hc ℂ D ρ ν B).1 f
  rw [regular_unique ((hj.2.2 f _).mpr rfl) hv] at hg
  have hall (l : ℕ) : (X.e.symm x).val ∈ Sobolev.H B (l : ℝ) := by
    obtain ⟨_,_,estimate⟩ := reg (l - m)
    simpa only [sub_add_cancel] using (estimate _ _ hg (hs _)).1
  obtain ⟨u,hu⟩ := ((regularity M hc ℂ D ρ ν B).2.1 _).mp hall
  exact ⟨u, hj.1 (((hj.2.2 _ _).mp (ext u x hu)).trans hx)⟩

theorem divergence_smooth {X : TangentField M} (hx : VectorFieldOn M Set.univ X) :
    ScalarOn M Set.univ (divergence g X) := by
  apply contraction_smooth g (firstLinear g hx) isOpen_univ
  intro V hv hs Y Z hy hz
  exact g.smooth V hv _ _ (nabla_smooth g hv hy (hx.mono hs)) hz

theorem laplacian_smooth {f : M → ℝ} (hf : ScalarOn M Set.univ f) :
    ScalarOn M Set.univ (laplacian g f) :=
  divergence_smooth g (raised_smooth g isOpen_univ (df_smooth hf))

open MeasureTheory
local instance (N : Manifold) : MeasurableSpace N := borel N
local instance (N : Manifold) : BorelSpace N := ⟨rfl⟩
abbrev vol := Geo0702.Volume.measure (metric g)

theorem product_integral (hc : Closed M) {X : TangentField M}
    (hx : VectorFieldOn M Set.univ X) {f : M → ℝ} (hf : ScalarOn M Set.univ f) :
    let A := fun x => d f x (X x) + f x * divergence g X x
    Integrable A (vol g) ∧ (∫ x, A x ∂vol g) = 0 := by
  let := hc.1
  let F : SmoothManifolds.TangentData.GlobalSmooth M.presentation :=
    ⟨f, (SmoothManifolds.mem_globalSmoothAlgebra_iff M.presentation _).mpr
      fun x => (Support.AtlasComparison.scalars M Set.univ isOpen_univ _).mp hf x (Set.mem_univ x)⟩
  let V := transportField hx
  let W := mulSection F V
  have e : SmoothManifolds.BoundaryData.intrinsicBoundary M.presentation = ∅ :=
    (Support.Integration.boundary_eq M).trans hc.2
  have h := Geo0702.Divergence.integral_divergence_zero (metric g) (connection g)
    (isLeviCivita g) W isClosed_closure.isCompact
    (by rw [e, Set.compl_empty]; exact Set.subset_univ _)
  have hdiv : P202.ScalarData.divergence (connection g) W =
      fun x => d f x (X x) + f x * divergence g X x := by
    funext x
    unfold W
    rw [P202.Geometry.DivergenceGreen.divergence_product_apply,
      Support.Integration.divergenceComparison M g (metric g) (pairing_eq g)
        (connection g) V X (fun y => pointDerivative_eq g isOpen_univ hx (Set.mem_univ y))]
    exact congrArg (· + f x * divergence g X x) (Support.Integration.derivative M f hf x (X x))
  rw [hdiv] at h
  exact h

theorem smooth_integrable (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M Set.univ f) :
    Integrable f (vol g) := by
  let := hc.1
  let : IsFiniteMeasureOnCompacts (vol g) :=
    ⟨fun K hK => (Geo0702.Volume.measure_regular (metric g)).2.1 K hK⟩
  exact (continuousOn_univ.mp hf.continuousOn).integrable_of_hasCompactSupport
    (isClosed_closure.isCompact)

theorem annihilate_divergence (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M Set.univ f)
    (hz : (∫ x, f x * laplacian g f x ∂vol g) = 0)
    {X : TangentField M} (hx : VectorFieldOn M Set.univ X) :
    (∫ x, f x * divergence g X x ∂vol g) = 0 := by
  let Y := gradient g f
  have hy : VectorFieldOn M Set.univ Y := raised_smooth g isOpen_univ (df_smooth hf)
  let E := fun x => g.g x (Y x) (Y x)
  have he : ScalarOn M Set.univ E := g.smooth _ isOpen_univ _ _ hy hy
  have hi := smooth_integrable g hc he
  have hE : (∫ x, E x ∂vol g) = 0 := by
    have eq := (product_integral g hc hy hf).2
    have hd (x : M) : d f x (Y x) = E x := (metricDual M g x (df f x) (Y x)).symm
    simp only [hd] at eq
    change (∫ x, E x + f x * laplacian g f x ∂vol g) = 0 at eq
    rw [integral_add hi (smooth_integrable g hc (f := fun x => f x * laplacian g f x) (hf.mul (laplacian_smooth g hf))), hz, add_zero] at eq
    exact eq
  have hn (x : M) : 0 ≤ E x := by
    by_cases h : Y x = 0
    · simp [E,h]
    exact (g.positive x _ h).le
  have he0 := Geo0702.Volume.eq_zero_of_integral_eq_zero (metric g) E
    (continuousOn_univ.mp he.continuousOn) hn hi hE
  have hd (x : M) : d f x (X x) = 0 := by
    have h : Y x = 0 := by
      by_contra hn'
      exact (g.positive x _ hn').ne' (he0 x)
    change df f x (X x) = 0
    rw [← metricDual M g x (df f x) (X x)]
    change g.g x (X x) (Y x) = 0
    rw [h,map_zero]
  simpa only [hd,zero_add] using (product_integral g hc hx hf).2

open Forms
open scoped _root_.Manifold ContDiff
open scoped ComplexConjugate

abbrev Line (N : Manifold) := (scalarLine N).sections
def val (s : Line M) : M → ℂ := s.val

theorem lineSmooth {U : Set M} {f : M → ℂ} (hf : (scalarLine M).SectionOn U f) :
    ScalarOn M U f := by
  intro x hx
  simpa only [Set.inter_univ] using (show ContMDiffWithinAt M.model _ _ f (U ∩ Set.univ) x from hf x (0 : Fin 1) x ⟨hx, Set.mem_univ _⟩)

def realSection {f : M → ℝ} (hf : ScalarOn M Set.univ f) : Line M :=
  ⟨fun x => (f x : ℂ), fun _ _ =>
    (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hf).mono Set.inter_subset_left⟩

def lineMetric (N : Manifold) : (scalarLine N).Metric where
  h _ u v := (@id ℂ u) * conj (@id ℂ v)
  add _ u v w := add_mul (@id ℂ u) (@id ℂ v) (conj (@id ℂ w))
  linear _ a v w := mul_assoc a (@id ℂ v) _
  hermitian _ v w := by
    have he (a b : ℂ) : b * conj a = conj (a * conj b) := by simp [mul_comm]
    exact he v w
  positive x v hv := by
    change 0 < ((@id ℂ v) * conj (@id ℂ v)).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hv
  smooth U _ s t hs ht := ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
    (lineSmooth (M := N) (f := fun x => @id ℂ (s x)) hs)).clm_apply
    (Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (lineSmooth (M := N) (f := fun x => @id ℂ (t x)) ht))

theorem reSmooth (s : Line M) : ScalarOn M Set.univ (fun x => (val s x).re) :=
  Complex.reCLM.contMDiff.comp_contMDiffOn (lineSmooth s.property)
theorem imSmooth (s : Line M) : ScalarOn M Set.univ (fun x => (val s x).im) :=
  Complex.imCLM.contMDiff.comp_contMDiffOn (lineSmooth s.property)

theorem pairing_zero_iff (hc : Closed M) {ρ : PositiveDensity M}
    (ν : Sobolev.DensityMeasure ρ) (hν : ν.μ = vol g) {f : M → ℝ}
    (hf : ScalarOn M Set.univ f) (s : Line M) :
    Sobolev.l2Pair ν (lineMetric M) Set.univ (realSection hf).val s.val = 0 ↔
    (∫ x, (val s x).re * f x ∂vol g) = 0 ∧
    (∫ x, (val s x).im * f x ∂vol g) = 0 := by
  unfold Sobolev.l2Pair
  rw [setIntegral_univ, hν]
  let F : M → ℂ := fun x => (f x : ℂ) * conj (val s x)
  have hi : Integrable F (vol g) := by
    let := hc.1
    let : IsFiniteMeasureOnCompacts (vol g) :=
      ⟨fun K hK => (Geo0702.Volume.measure_regular (metric g)).2.1 K hK⟩
    have hF : ScalarOn M Set.univ F :=
      (lineMetric M).smooth _ isOpen_univ _ _ (realSection hf).property s.property
    exact (continuousOn_univ.mp hF.continuousOn).integrable_of_hasCompactSupport
      isClosed_closure.isCompact
  change (∫ x, F x ∂vol g) = 0 ↔ _
  have er : (∫ x, (F x).re ∂vol g) = (∫ x, F x ∂vol g).re := integral_re hi
  have ei : (∫ x, (F x).im ∂vol g) = (∫ x, F x ∂vol g).im := integral_im hi
  rw [Complex.ext_iff, ← er, ← ei]
  simp [F, Complex.mul_re, Complex.mul_im, mul_comm, integral_neg]


theorem solve_from_elliptic (hc : Closed M) {ρ : PositiveDensity M}
    (ν : Sobolev.DensityMeasure ρ) (hν : ν.μ = vol g)
    (P : Action (scalarLine M) (scalarLine M)) (hP : Elliptic 2 P)
    (hreal : ∀ {f : M → ℝ} (hf : ScalarOn M Set.univ f),
      P (realSection hf) = realSection (laplacian_smooth g hf))
    (hre : ∀ u x, (val (P u) x).re = laplacian g (fun y => (val u y).re) x)
    (X : TangentField M) (hx : VectorFieldOn M Set.univ X) :
    ∃ f : M → ℝ, ScalarOn M Set.univ f ∧ laplacian g f = divergence g X := by
  let b := realSection (divergence_smooth g hx)
  have ho (v : Line M) (hv : Null ν (lineMetric M) P v) :
      Sobolev.l2Pair ν (lineMetric M) Set.univ b.val v.val = 0 := by
    have test {f : M → ℝ} (hf : ScalarOn M Set.univ f) :=
      (pairing_zero_iff g hc ν hν (laplacian_smooth g hf) v).mp
        (by rw [← hreal hf]; exact hv _)
    exact (pairing_zero_iff g hc ν hν (divergence_smooth g hx) v).mpr
      ⟨annihilate_divergence g hc (reSmooth v) (test (reSmooth v)).1 hx,
       annihilate_divergence g hc (imSmooth v) (test (imSmooth v)).2 hx⟩
  obtain ⟨u,hu⟩ := smoothSolvability hc ν (lineMetric M) hP b ho
  refine ⟨_,reSmooth u,?_⟩
  funext x
  rw [← hre,hu]
  rfl

def density : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.mpr (gramPositive g x b).det_pos
  change x b c := by
    have h : (b.toMatrix c).transpose * gram g x b * b.toMatrix c = gram g x c := by
      have eq (z : Frame M x) : LinearMap.BilinForm.toMatrix z (g.g x) = gram g x z := by
        ext i j
        exact LinearMap.BilinForm.toMatrix_apply z (g.g x) i j
      rw [← eq, ← eq, LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    unfold volumeDensity
    rw [← h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show (b.toMatrix c).det * (gram g x b).det * (b.toMatrix c).det =
        (b.toMatrix c).det ^ 2 * (gram g x b).det by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  smooth U ho b hb := by
    intro x hx
    have hd := smooth_det (x := x) (fun y => gram g y (b y)) (fun i j =>
      (g.smooth U ho _ _ (hb i) (hb j)).contMDiffAt (ho.mem_nhds hx))
    exact ((Real.contDiffAt_sqrt (n := ∞) (gramPositive g x (b x)).det_pos.ne').contMDiffAt.comp
      x hd).contMDiffWithinAt

theorem frame_eq_adapted (a x : M) (hx : x ∈ (Sobolev.chart a).source) (i : Fin M.dim) :
    chartFrame a x i = adaptedBasis a x i := by
  have ht : x ∈ (tangentTriv a).baseSet := by rw [tangentBase]; exact hx
  have hc : x ∈ (chart M a).source := by simpa [Sobolev.chart] using hx
  unfold chartFrame Geometry.extend
  apply (isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mpr
  rw [coord_basis, ← TangentBundle.continuousLinearMapAt_trivializationAt hc]
  unfold adaptedBasis
  rw [dite_eq_left ht]
  erw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht]
  change _ = (tangentTriv a).continuousLinearEquivAt ℝ x ht
    (((tangentTriv a).continuousLinearEquivAt ℝ x ht).symm (stdBasis M i))
  exact (ContinuousLinearEquiv.apply_symm_apply _ _).symm

open private chartEmbedding chartWeight measure_chart_local from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
open SmoothManifolds (isClosed_modelSet)
open scoped ENNReal

theorem volume_chart (a : M) :
    Measure.map (Sobolev.chart a) ((vol g).restrict (Sobolev.chart a).source) =
    (volume.restrict (Sobolev.chart a).target).withDensity
      (fun y => ENNReal.ofReal (Sobolev.rho (density g) a ((Sobolev.chart a).symm y))) := by
  let c := chart M a
  let e := Sobolev.chart a
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hm := M.compatible (chart_mem_atlas _ a)
  have emb : MeasurableEmbedding (chartEmbedding c) :=
    (MeasurableEmbedding.subtype_coe (isClosed_modelSet M.dim M.kind).measurableSet).comp
      ((MeasurableEmbedding.subtype_coe c.open_target.measurableSet).comp
        c.toHomeomorphSourceTarget.measurableEmbedding)
  have hs : e.source = c.source := extChartAt_source _ _
  have he (p : c.source) : chartEmbedding c p = e p.val :=
    (Support.AtlasComparison.extValue M a p.val).symm
  have ht : Set.range (chartEmbedding c) = e.target := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      rw [he]
      exact e.map_source (hs.symm ▸ p.property)
    · intro hy
      exact ⟨⟨e.symm y,hs ▸ e.map_target hy⟩,(he _).trans (e.right_inv hy)⟩
  let w := fun y => ENNReal.ofReal (Sobolev.rho (density g) a (e.symm y))
  have hw (p : c.source) :
      w (chartEmbedding c p) = ENNReal.ofReal (chartWeight (metric g) K c hm p) := by
    have hp : p.val ∈ e.source := hs.symm ▸ p.property
    unfold w
    rw [he, e.left_inv hp, rho_adapted _ _ hp]
    change ENNReal.ofReal (Real.sqrt (gram g p.val (adaptedBasis a p.val)).det) = _
    unfold chartWeight
    rw [(P202.Geometry.RiemannianVolume.density_coordinates (metric g) K c hm p).1]
    unfold P202.VolumeData.gramMatrix gram c
    have hpair := pairing_eq g
    unfold Transport.Matches at hpair
    simp only [Support.Integration.frameCoords, hpair, frame_eq_adapted a p.val hp]
  let : (vol g).Regular := (Geo0702.Volume.measure_regular (metric g)).1
  have hm' := measure_chart_local (metric g) (vol g)
    (Geo0702.Volume.measure_regular (metric g)).2.2 K c hm
  ext S hS
  change ((vol g).restrict e.source).map e S = ((volume.restrict e.target).withDensity w) S
  rw [Measure.map_apply_of_aemeasurable
    ((continuousOn_extChartAt (I := M.model) a).aemeasurable (isOpen_extChartAt_source a).measurableSet) hS, hs,
    ← map_comap_subtype_coe c.open_source.measurableSet,
    (MeasurableEmbedding.subtype_coe c.open_source.measurableSet).map_apply, hm',
    withDensity_apply _ (by
      rw [show Subtype.val ⁻¹' (e ⁻¹' S) = chartEmbedding c ⁻¹' S by ext p; simp only [Set.mem_preimage,he]]
      exact emb.measurable hS),
    withDensity_apply _ hS, ← ht, ← emb.map_comap, emb.restrict_map, emb.lintegral_map]
  have ep : (Subtype.val : c.source → M) ⁻¹' (e ⁻¹' S) = chartEmbedding c ⁻¹' S := by
    ext p
    simp only [Set.mem_preimage,he]
  rw [ep]
  simp only [hw]


open DeRhamSquare SymbolRules
open scoped Topology
variable {a x : M} {U : Set M}

theorem partDir (hc : Closed M) (hx : x ∈ chartDomain a) {f : M → ℂ}
    (hf : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ f x) (i : Fin M.dim) :
    part a i f x = dir (coordField a i) f x := by
  let e := Sobolev.chart a
  have he : (f ∘ e.symm) ∘ e =ᶠ[𝓝 x] f := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
    exact congrArg f (e.left_inv hy)
  have hd := (inChart hc hx hf).differentiableAt (by simp)
  have hh := mfderiv_comp x hd.mdifferentiableAt ((chartSmooth hx).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hh
  refine Eq.trans ?_ (DFunLike.congr_fun hh (coordField a i x)).symm
  have h : components a x (coordField a i x) = Pi.single i 1 := by
    ext j
    change coframe a j x (coordField a i x) = _
    rw [coframe_basis hx]
    simp [Pi.single_apply, eq_comm]
  exact congrArg (fderiv ℝ (f ∘ e.symm) (e x)) h.symm

theorem dirExpr (hc : Closed M) (ho : IsOpen U) (ha : U ⊆ chartDomain a)
    {X : TangentField M} (hX : VectorFieldOn M U X)
    {k : ℕ} {p : Line M → M → ℂ} (hp : Expr (scalarLine M) a U k p) :
    Expr (scalarLine M) a U (k+1) (fun s => dir X (p s)) := by
  have hs : U ⊆ chartDomain a ∩ (scalarLine M).patch a := fun _ h => ⟨ha h,Set.mem_univ _⟩
  have hcoef (i : Fin M.dim) (y : M) (hy : y ∈ U) :
      ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun z => (coframe a i z (X z) : ℂ)) y :=
    Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
      ((coframe_smooth i U ho ha X hX).contMDiffAt (ho.mem_nhds hy))
  refine (Expr.sum Finset.univ fun i _ => (hp.diff hc ho hs ha i).mul (hcoef i)).congr ?_
  intro s y hy
  simp only [partDir hc (ha hy) (hp.smoothAt hc ho hs s hy), dir]
  conv_rhs => rw [← coframe_span (ha hy) (X y)]
  simp only [map_sum, map_smul, Complex.real_smul]

def complexLap (s : Line M) (y : M) : ℂ :=
  ⟨laplacian g (fun z => (val s z).re) y, laplacian g (fun z => (val s z).im) y⟩

theorem lapLocal {f : M → ℝ} (hf : ScalarOn M Set.univ f) (hx : x ∈ chartDomain a) :
    laplacian g f x = ∑ i,
      (d (fun y => d f y (raised g (coframe a i) y)) x (coordField a i x) -
        d f x (nabla g (coordField a i) (raised g (coframe a i)) x)) := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  have h := raised_smooth g isOpen_univ (df_smooth hf)
  let A := leviLinear g (diff_of_smooth isOpen_univ (Set.mem_univ x) h)
  refine (trace_chart g hx A).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [← metricDual M g x (coframe a i x)]
  exact covectorD_eval g ho hx (α := df f)
    (fun B hb _ => df_smooth hf B hb (Set.subset_univ _))
    (extend_smooth a (basis a i)) (raised_smooth g ho (coframe_smooth i))

def lapTerm (a : M) (i : Fin M.dim) (s : Line M) (y : M) : ℂ :=
  let Y := raised g (coframe a i)
  dir (coordField a i) (dir Y (val s)) y - dir (nabla g (coordField a i) Y) (val s) y

theorem componentLap (hx : x ∈ chartDomain a) (s : Line M) (L : ℂ →L[ℝ] ℝ) :
    L (∑ i, lapTerm g a i s x) = laplacian g (L ∘ val s) x := by
  have hf : ScalarOn M Set.univ (val s) := lineSmooth s.property
  have ho := isOpen_extChartAt_source (I := M.model) a
  rw [map_sum, lapLocal g (L.contMDiff.comp_contMDiffOn hf) hx]
  apply Finset.sum_congr rfl
  intro i _
  let Y := raised g (coframe a i)
  have hy : VectorFieldOn M (chartDomain a) Y := raised_smooth g ho (coframe_smooth i)
  have post (Z : TangentField M) (y : M) :
      L (dir Z (val s) y) = d (L ∘ val s) y (Z y) :=
    dir_post L (hf.contMDiffAt (by simp)) _
  have ep : L ∘ dir Y (val s) = fun y => d (L ∘ val s) y (Y y) :=
    funext (post Y)
  change L (dir (coordField a i) (dir Y (val s)) x -
    dir (nabla g (coordField a i) Y) (val s) x) = _
  rw [map_sub, post]
  have h := dir_post L ((dir_smooth ho (hf.mono (Set.subset_univ _)) hy).contMDiffAt
    (ho.mem_nhds hx)) (coordField a i x)
  rw [ep] at h
  exact congrArg (· - d (L ∘ val s) x (nabla g (coordField a i) Y x)) h

theorem lapExpr (hc : Closed M) (a : M) :
    Expr (scalarLine M) a (chartDomain a) 2 (complexLap g) := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  have hv : Expr (scalarLine M) a (chartDomain a) 0 val :=
    Expr.coordinates (E := scalarLine M) (a := a) (Set.Subset.refl _) (0 : Fin 1)
  have ht (i : Fin M.dim) : Expr (scalarLine M) a (chartDomain a) 2 (lapTerm g a i) := by
    have hX : VectorFieldOn M (chartDomain a) (coordField a i) := extend_smooth a _
    have hY := raised_smooth g ho (coframe_smooth (x := a) i)
    have h1 := dirExpr hc ho (Set.Subset.refl _) hX (dirExpr hc ho (Set.Subset.refl _) hY hv)
    have h2 := (dirExpr hc ho (Set.Subset.refl _) (nabla_smooth g ho hX hY) hv).mono
      (by decide : 0+1 ≤ 2)
    refine (h1.add (h2.mul (fun _ _ => contMDiffAt_const (c := (-1 : ℂ))))).congr ?_
    intro s y _
    simp only [lapTerm,neg_one_mul,sub_eq_add_neg]
  refine (Expr.sum Finset.univ (fun i _ => ht i)).congr ?_
  intro s y hy
  exact Complex.ext (componentLap g hy s Complex.reCLM) (componentLap g hy s Complex.imCLM)

def lapSection (hc : Closed M) (s : Line M) : Line M :=
  ⟨complexLap g s, by
    intro a i x hx
    have h := mem_extChartAt_source (I := M.model) x
    exact ((lapExpr g hc x).smoothAt hc (isOpen_extChartAt_source x)
      (fun _ hy => ⟨hy,Set.mem_univ _⟩) s h).contMDiffWithinAt⟩

def lapAction (hc : Closed M) : Action (scalarLine M) (scalarLine M) where
  toFun := lapSection g hc
  map_add' s t := by
    apply Subtype.ext
    funext x
    have h := mem_extChartAt_source (I := M.model) x
    exact ((lapExpr g hc x).linear hc h ⟨h,Set.mem_univ _⟩ s t 1).1
  map_smul' c s := by
    apply Subtype.ext
    funext x
    have h := mem_extChartAt_source (I := M.model) x
    exact ((lapExpr g hc x).linear hc h ⟨h,Set.mem_univ _⟩ s s c).2

theorem lapReal (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M Set.univ f) :
    lapAction g hc (realSection hf) = realSection (laplacian_smooth g hf) := by
  apply Subtype.ext
  funext x
  change complexLap g (realSection hf) x = (laplacian g f x : ℂ)
  apply Complex.ext
  · rfl
  · change laplacian g (fun _ => 0) x = 0
    rw [lapLocal g (f := fun _ => 0) contMDiffOn_const (mem_extChartAt_source x)]
    have hzero (y : M) (v : Tangent M y) : d (fun _ => 0) y v = 0 := by simp [d, mfderiv_const]
    simp only [hzero, sub_zero, Finset.sum_const_zero]

theorem square_at_zero {f : M → ℝ} (hf : ScalarOn M Set.univ f) (hz : f x = 0) :
    laplacian g (fun y => f y * f y) x =
      2 * df f x (sharp g x (df f x)) := by
  let F := fun y => f y * f y
  have hF : ScalarOn M Set.univ F := hf.mul hf
  have h (y : M) : DiffScalar y f := diff_scalar_on isOpen_univ (Set.mem_univ y) hf
  have he (u v : Tangent M x) : first g (gradient g F) x u v =
      2 * df f x u * df f x v := by
    have ho := isOpen_extChartAt_source (I := M.model) x
    have hx := mem_extChartAt_source (I := M.model) x
    have eq := covectorD_eval g ho hx (α := df F)
      (fun B hb _ => df_smooth hF B hb (Set.subset_univ _))
      (extend_smooth x u) (extend_smooth x v)
    simp only [covectorD, dualD, nabla, extend_self] at eq
    refine eq.trans ?_
    change d (fun y => d F y (Geometry.extend x v y)) x u -
      d F x (leviCivita g (Geometry.extend x v) x u) = 2 * d f x u * d f x v
    let H := fun y => d f y (Geometry.extend x v y)
    have hh : DiffScalar x H := diff_scalar_on ho hx
      (directional_smooth ho (hf.mono (Set.subset_univ _)) (extend_smooth x v))
    have hm : DiffScalar x (fun y => f y * H y) := (h x).mul hh
    have e : (fun y => d F y (Geometry.extend x v y)) =
        fun y => f y * H y + f y * H y := funext fun y => d_mul (h y) (h y) _
    rw [e, d_add hm hm, d_mul (h x) hh, show H x = d f x v by unfold H; rw [extend_self]]
    unfold F
    rw [d_mul (h x) (h x), hz]
    ring
  change traceMetric g x (first g (gradient g F) x) = _
  simp only [traceMetric,he,sharp,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lapOperator (hc : Closed M) :
    ∃ P : DifferentialOperator (scalarLine M) (scalarLine M) 2, P.act = lapAction g hc := by
  choose c hc' he using fun a => (lapExpr g hc a).coefficients
  refine ⟨{act := lapAction g hc
           coeff := fun a y k w _ j => c a y k w j
           smooth := ?_
           formula := ?_},rfl⟩
  · intro a k _ w i j y hy
    exact (hc' a k w j y hy.1.1).contMDiffWithinAt
  · intro a y hy s i
    exact he a s y hy.1.1

theorem phasePart (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M Set.univ f)
    (x : M) (i : Fin M.dim) :
    complexify ℂ (part x i (val (realSection hf)) x) = (df f x (chartBasis x x i) : ℂ) := by
  have hx := mem_extChartAt_source (I := M.model) x
  have hf2 : ScalarOn M Set.univ (val (realSection hf)) := lineSmooth (realSection hf).property
  rw [partDir hc hx (hf2.contMDiffAt (by simp))]
  have he : chartBasis x x i = coordField x i x := by
    have ht : x ∈ (tangentTriv x).baseSet := by rw [tangentBase]; exact hx
    rw [← show chartFrame x x i = coordField x i x from rfl,frame_eq_adapted x x hx]
    unfold adaptedBasis chartBasis
    erw [dite_eq_left ht]
  rw [he]
  change complexify ℂ (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (Complex.ofRealCLM ∘ f) x
    (coordField x i x))) = _
  rw [mfderiv_comp x Complex.ofRealCLM.differentiableAt.mdifferentiableAt
    ((hf.contMDiffAt (by simp)).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  change complexify ℂ (df f x (coordField x i x) : ℂ) = _
  simp [complexify]


private theorem rankOne (A : Matrix (Fin 1) (Fin 1) ℂ) (v : Fin 1 → ℂ)
    (h : A.mulVec v 0 ≠ 0) : Function.Bijective (Matrix.toLin' A) := by
  have hn : A 0 0 ≠ 0 := by
    intro hz
    apply h
    simp [Matrix.mulVec,dotProduct,hz]
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective, and_self]
  intro b c e
  funext i
  have eq := congrFun e 0
  change A.mulVec b 0 = A.mulVec c 0 at eq
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_one] at eq
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ hn eq

/-- A squared test function detects the scalar symbol in each nonzero direction. -/
theorem lapElliptic (hc : Closed M) : Elliptic 2 (lapAction g hc) := by
  obtain ⟨P,hP⟩ := lapOperator g hc
  refine ⟨P.symbol,?_,?_⟩
  · rw [← hP]
    simpa using LocalCalculus.differential hc P
  intro y ξ hξ
  obtain ⟨f,hf,hz,hd,_⟩ := FormSymbols.realTest hc ξ
  have hdf : df f y = ξ := LinearMap.ext hd
  have hn : sharp g y ξ ≠ 0 := by
    intro h
    apply hξ
    apply LinearMap.ext
    intro v
    rw [← metricDual M g y ξ v, h, map_zero, LinearMap.zero_apply]
  have hpos : 0 < ξ (sharp g y ξ) := by
    rw [← metricDual M g y ξ (sharp g y ξ)]
    exact g.positive y _ hn
  have hF : ScalarOn M Set.univ (fun z => f z * f z) := hf.mul hf
  let e := Sobolev.chart y
  have hy : y ∈ chartDomain y := mem_extChartAt_source y
  have hw : y ∈ operatorPatch (scalarLine M) (scalarLine M) y :=
    ⟨⟨hy, Set.mem_univ _⟩,Set.mem_univ _⟩
  let t := val (realSection hf) ∘ e.symm
  have ht : ContDiffAt ℝ ∞ t (e y) :=
    inChart hc hy ((lineSmooth (realSection hf).property).contMDiffAt (by simp))
  have hty : t (e y) = 0 := by
    change (f (e.symm (e y)) : ℂ) = 0
    rw [e.left_inv hy,hz,Complex.ofReal_zero]
  have eq := testSymbol P y y hw (realSection hF) t (fun _ _ => 1) ht
    (fun _ => contDiffAt_const) hty (by
      intro j
      filter_upwards with z
      change (↑(f (e.symm z) * f (e.symm z)) : ℂ) = (f (e.symm z) : ℂ)^2 * 1
      rw [Complex.ofReal_mul,pow_two,mul_one])
    (fun i => ξ (chartBasis y y i)) (by
      intro i
      rw [← hdf]
      exact phasePart hc hf y i) (0 : Fin 1)
  rw [centered, hP, lapReal] at eq
  refine ((scalarLine M).coord y y).symm.bijective.comp
    ((rankOne (P.symbolMatrix y ξ) (fun _ => complexify ℂ 1) ?_).comp ((scalarLine M).coord y y).bijective)
  intro hzero
  change Complex.I ^ 2 * complexify ℂ (laplacian g (fun z => f z * f z) y : ℂ) =
    (Nat.factorial 2 : ℂ) * (P.symbolMatrix y ξ).mulVec (fun _ => complexify ℂ 1) (0 : Fin 1) at eq
  erw [hzero] at eq
  rw [mul_zero,square_at_zero g hf hz,hdf] at eq
  have hp : (↑(2 * ξ (sharp g y ξ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) hpos).ne'
  exact (mul_ne_zero (pow_ne_zero 2 Complex.I_ne_zero) ((map_ne_zero (complexify ℂ)).mpr hp)) eq

theorem deRhamVanishing : vanishing := by
  intro N hc hconn h hr hp
  let ν : Sobolev.DensityMeasure (density h) := ⟨vol h,volume_chart h⟩
  exact exact_of_divergence_solution h hc hconn hr hp
    (solve_from_elliptic h hc ν rfl (lapAction h hc) (lapElliptic h hc)
      (lapReal h hc) (fun _ _ => rfl))

/-- Components of a closed one-form are closed in the native covector calculus. -/
theorem closedComponent {K : Type} [RCLike K] (α : ScalarForm M K 1)
    (ha : DeRham α 0) (L : K →L[ℝ] ℝ) (hz : H1Zero M) :
    ∃ f : M → ℝ, ScalarOn M Set.univ f ∧
      ∀ x (v : Tangent M x), L (α x (fun _ => v)) = d f x v := by
  let β : OneForm M := fun x => L.toLinearMap.comp
    ((AlternatingMap.ofSubsingleton ℝ (Tangent M x) K (0 : Fin 1)).symm (α x))
  have hβ : CovectorFieldOn M Set.univ β := by
    intro V ho _ X hx
    exact L.contMDiff.comp_contMDiffOn (ha.1 V ho (fun _ => X) (fun _ => hx))
  apply hz β hβ
  intro x u v
  let A (w : Tangent M x) (y : M) := α y (fun _ => Geometry.extend x w y)
  have hs (w : Tangent M x) : ContMDiffAt M.model 𝓘(ℝ,K) ∞ (A w) x :=
    (ha.1 _ (isOpen_extChartAt_source x) (fun _ => Geometry.extend x w)
      (fun _ => extend_smooth x w)).contMDiffAt (extChartAt_source_mem_nhds x)
  have he := ha.2.2 x ![u,v]
  rw [Fin.sum_univ_two] at he
  have h0 (i : Fin 1) : (![u,v] : Fin 2 → Tangent M x) ((0 : Fin 2).succAbove i) = v := by
    rw [Subsingleton.elim i 0]
    rfl
  have h1 (i : Fin 1) : (![u,v] : Fin 2 → Tangent M x) ((1 : Fin 2).succAbove i) = u := by
    rw [Subsingleton.elim i 0]
    rfl
  have e0 : (fun y => α y (fun j : Fin 1 => Geometry.extend x
      ((![u,v] : Fin 2 → Tangent M x) ((0 : Fin 2).succAbove j)) y)) = A v := by
    funext y
    apply congrArg (α y)
    funext j
    rw [h0]
  have e1 : (fun y => α y (fun j : Fin 1 => Geometry.extend x
      ((![u,v] : Fin 2 → Tangent M x) ((1 : Fin 2).succAbove j)) y)) = A u := by
    funext y
    apply congrArg (α y)
    funext j
    rw [h1]
  erw [e0,e1] at he
  change (0 : K) = (-1 : K)^0 * mvfderiv M.model (A v) x u +
    (-1 : K)^1 * mvfderiv M.model (A u) x v at he
  rw [pow_zero,pow_one,one_mul,neg_one_mul,← sub_eq_add_neg] at he
  change mvfderiv M.model (L ∘ A v) x u - mvfderiv M.model (L ∘ A u) x v = 0
  rw [← dir_post L (hs v),← dir_post L (hs u),← map_sub,← he,map_zero]

theorem graphExact {K : Type} [RCLike K] {α : ScalarForm M K 1} (ha : DeRham α 0)
    {f : M → K} (hf : ScalarOn M Set.univ f)
    (h : ∀ x (v : Tangent M x), α x (fun _ => v) = mvfderiv M.model f x v) :
    ∃ β : ScalarForm M K 0, DeRham β α := by
  refine ⟨fun x => AlternatingMap.constOfIsEmpty ℝ (Tangent M x) (Fin 0) (f x),
    fun U _ _ _ => hf.mono (Set.subset_univ U),ha.1,?_⟩
  intro x v
  rw [Fin.sum_univ_one]
  change α x v = (-1 : K)^0 * mvfderiv M.model f x (v 0)
  rw [pow_zero,one_mul,← h]
  exact congrArg (α x) (funext fun i => congrArg v (show i = 0 by omega))

theorem formsVanishing : formsExact := by
  intro N hc hconn h hr hp
  have hz := deRhamVanishing hc hconn h hr hp
  constructor
  · intro α ha
    obtain ⟨f,hf,he⟩ := closedComponent α ha (.id ℝ ℝ) hz
    exact graphExact ha hf he
  · intro α ha
    obtain ⟨f,hf,he⟩ := closedComponent α ha Complex.reCLM hz
    obtain ⟨k,hk,hi⟩ := closedComponent α ha Complex.imCLM hz
    let F := fun x => (f x : ℂ) + Complex.I * (k x : ℂ)
    have hF : ScalarOn N Set.univ F :=
      (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hf).add
        (ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ Complex.I))
          (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hk))
    apply graphExact ha hF
    intro x v
    have hd := hF.contMDiffAt (x := x) (by simp)
    have re : Complex.reCLM ∘ F = f := by funext y; simp [F]
    have im : Complex.imCLM ∘ F = k := by funext y; simp [F]
    apply Complex.ext
    · exact (he x v).trans (by rw [← re]; exact (dir_post Complex.reCLM hd v).symm)
    · exact (hi x v).trans (by rw [← im]; exact (dir_post Complex.imCLM hd v).symm)
end IndexGeometry.GEO12.C02_05
