import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceParallel
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceAdjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

private lemma scalar_detect (Ω : TopologicalSpace.Opens X) (f : X → ℝ)
    (h : ∀ b : X → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ (Ω : Set X) →
      vanishes Ω (fun x => b x • f x)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), f x = 0 := by
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · intro x hx
    obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
    let b : ContDiffBump x := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
    have hi := (h b b.contDiff b.hasCompactSupport (by rw [b.tsupport_eq]; exact hs)).1
    have sub : Metric.ball x b.rIn ⊆ (Ω : Set X) :=
      Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le).trans hs)
    refine ⟨Metric.ball x b.rIn, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x b.rIn_pos),
      (hi.mono_set sub).congr_fun ?_ Metric.isOpen_ball.measurableSet⟩
    intro y hy
    simp [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  · intro b hb hc hs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set X)) ?_]
    · exact (h b hb hc hs).2
    intro x hx
    have hz : b x = 0 := by
      by_contra hn
      exact hx (hs (subset_tsupport b hn))
    simp [hz]

variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : Presentation B p)

private lemma test_scalar (v : G.lie) (b : X → ℝ) (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ (Ω : Set X)) :
    GaugeSpaces.Test Ω G (fun x => b x • v.val) := by
  refine ⟨hc.smul_right (f' := fun _ : X => v.val),
    (tsupport_smul_subset_left b (fun _ : X => v.val)).trans hs,
    fun x => G.lie.smul_mem _ v.property, fun i j => ?_⟩
  exact hb.smul (contDiff_const (c := v.val i j))

private lemma weak_detect (g : RiemannianMetric M) (a b : Forms P) (z w : Data P)
    (hz : Adjoint P g a b z) (hw : Adjoint P g a b w) (i : Fin P.n) (v : G.lie) :
    ∀ᵐ x ∂μ, Real.sqrt (metric P g i x).det *
      G.inner (readData P z i x - readData P w i x) v.val = 0 := by
  apply scalar_detect Ω
  intro c hc hk hs
  have t := test_scalar v c hc hk hs
  obtain ⟨iz,ez⟩ := hz i _ t
  obtain ⟨iw,ew⟩ := hw i _ t
  have e := integral_sub iw iz
  rw [ew, ez, sub_self] at e
  suffices hh : ∀ (F H : X → ℝ), Integrable F μ → Integrable H μ →
      (∫ x, F x - H x ∂μ) = 0 →
      (∀ x, c x • (Real.sqrt (metric P g i x).det *
        G.inner (readData P z i x - readData P w i x) v.val) = F x - H x) →
      vanishes Ω (fun x => c x • (Real.sqrt (metric P g i x).det *
        G.inner (readData P z i x - readData P w i x) v.val)) by
    refine hh _ _ iw iz e ?_
    intro x
    simp only [map_sub, LinearMap.sub_apply, map_smul, smul_eq_mul]
    ring
  intro F H hF hH eq hfun
  rw [funext hfun]
  exact ⟨hF.sub hH, eq⟩

theorem adjoint_unique : adjointUniqueStatement := by
  intro M r G B p hp P g _ pos a b z w tz tw hz hw
  let e := Module.finBasis ℝ G.lie
  funext i s t
  apply Lp.ext
  have h := ae_all_iff.mpr (fun j => weak_detect P g a b z w hz hw i (e j))
  filter_upwards [h, tz.1 i, tw.1 i, ae_restrict_mem Ω.isOpen.measurableSet] with x he hx hy hΩ
  have hd := Real.sqrt_pos.2 (pos i ((P.patch i).large (Metric.ball_subset_closedBall hΩ))).det_pos
  let v := readData P z i x - readData P w i x
  have hv : v ∈ G.lie := G.lie.sub_mem hx hy
  have zero : (G.inner v).comp G.lie.subtype = 0 := by
    apply e.ext
    intro j
    exact (mul_eq_zero.mp (he j)).resolve_left hd.ne'
  have eq : readData P z i x = readData P w i x := by
    apply sub_eq_zero.mp
    by_contra hn
    exact (G.positive v hv hn).ne' (LinearMap.congr_fun zero ⟨v,hv⟩)
  exact congrArg (fun m : Mat r => m s t) eq

section Multipliers
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
private def LinearEntry (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : E → X → ℂ) : Prop :=
  ∃ T : E →L[ℝ] DomainLp ℂ Ω p, ∀ b, (T b : X → ℂ) =ᵐ[μ] f b

variable {f h : E → X → ℂ}
private lemma LinearEntry.add (u : LinearEntry p f) (v : LinearEntry p h) :
    LinearEntry p (fun b x => f b x + h b x) := by
  obtain ⟨S,hS⟩ := u
  obtain ⟨T,hT⟩ := v
  refine ⟨S+T, fun b => ?_⟩
  filter_upwards [Lp.coeFn_add (S b) (T b), hS b, hT b] with x e s t
  exact e.trans (congrArg₂ (· + ·) s t)

private lemma LinearEntry.sub (u : LinearEntry p f) (v : LinearEntry p h) :
    LinearEntry p (fun b x => f b x - h b x) := by
  obtain ⟨S,hS⟩ := u
  obtain ⟨T,hT⟩ := v
  refine ⟨S-T, fun b => ?_⟩
  filter_upwards [Lp.coeFn_sub (S b) (T b), hS b, hT b] with x e s t
  exact e.trans (congrArg₂ (· - ·) s t)

private lemma LinearEntry.sum {ι : Type} (s : Finset ι) (F : ι → E → X → ℂ)
    (hF : ∀ i, LinearEntry p (F i)) :
    LinearEntry p (fun b x => ∑ i ∈ s, F i b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0, fun _ => Lp.coeFn_zero ..⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add ih

private lemma LinearEntry.mul (u : LinearEntry p f) {c : X → ℂ}
    (hc : ContinuousOn c (Metric.closedBall 0 1)) :
    LinearEntry p (fun b x => c x * f b x) := by
  obtain ⟨T,hT⟩ := u
  obtain ⟨K,hK⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  have m : MemLp c ∞ μ := by
    refine memLp_top_of_bound ((hc.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      Ω.isOpen.measurableSet) K ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hK x (Metric.ball_subset_closedBall hx)
  let D := ContinuousLinearMap.mul ℝ ℂ
  refine ⟨(D.holderL μ ∞ p p (m.toLp c)).comp T, fun b => ?_⟩
  filter_upwards [D.coeFn_holder (r := p) (m.toLp c) (T b), m.coeFn_toLp, hT b] with x e s t
  exact e.trans (congrArg₂ (· * ·) s t)

private lemma jetEntry (i : Fin P.n) (j : I) (s t : Fin r) (α : SobolevIndex 4 1) :
    LinearEntry p (fun (b : Forms P) x => sobolevDerivative (b i j s t) α x) := by
  let J : P102.U4.Sobolev ℂ Ω 1 p →L[ℂ] DomainLp ℂ Ω p :=
    (PiLp.proj 1 _ α).comp (sobolevSubmodule ℂ Ω 1 p).subtypeL
  let Q : Forms P →ₗ[ℝ] P102.U4.Sobolev ℂ Ω 1 p :=
    { toFun := fun b => b i j s t
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hQ : Continuous Q := by
    change Continuous (fun b : Forms P => b i j s t)
    fun_prop
  exact ⟨(J.restrictScalars ℝ).comp ⟨Q,hQ⟩, fun _ => EventuallyEq.rfl⟩
end Multipliers

/-- Use the negative inverse metric for U and minus the density-normalized
derivative of the density times the inverse metric for V. -/
def divergenceExpression (U V : Fin P.n → I → I → X → ℝ)
    (A : Fin P.n → I → X → Mat r) (b : Forms P) (i : Fin P.n) (x : X) : Mat r :=
  ∑ j, ∑ k, (U i j k x • (partialAt (b i j) k x +
    (A i k x * value (b i j) x - value (b i j) x * A i k x)) +
      V i j k x • value (b i j) x)

theorem divergenceOperator (U V : Fin P.n → I → I → X → ℝ)
    (A : Fin P.n → I → X → Mat r)
    (hu : ∀ i j k, ContinuousOn (U i j k) (Metric.closedBall 0 1))
    (hv : ∀ i j k, ContinuousOn (V i j k) (Metric.closedBall 0 1))
    (ha : ∀ i k s t, ContinuousOn (fun x => A i k x s t) (Metric.closedBall 0 1)) :
    ∃ S : Forms P →L[ℝ] Data P, ∀ b i,
      readData P (S b) i =ᵐ[μ] divergenceExpression P U V A b i := by
  have h (i : Fin P.n) (s t : Fin r) :
      LinearEntry p (fun (b : Forms P) x => divergenceExpression P U V A b i x s t) := by
    have val (j : I) (l m : Fin r) :
        LinearEntry p (fun (b : Forms P) x => value (b i j) x l m) :=
      jetEntry P i j l m (zeroSobolevIndex 4 1)
    simp only [divergenceExpression, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.mul_apply, Complex.real_smul]
    refine LinearEntry.sum _ _ fun j => LinearEntry.sum _ _ fun k => ?_
    have der : LinearEntry p (fun (b : Forms P) x => partialAt (b i j) k x s t) :=
      jetEntry P i j s t (firstIndex k)
    have left := LinearEntry.sum Finset.univ _ fun l =>
      (val j l t).mul (ha i k s l)
    have right : LinearEntry p (fun (b : Forms P) x =>
        ∑ l, value (b i j) x s l * A i k x l t) := by
      refine LinearEntry.sum _ _ fun l => ?_
      simp_rw [mul_comm _ (A i k _ l t)]
      exact (val j s l).mul (ha i k l t)
    exact ((der.add (left.sub right)).mul
      (Complex.continuous_ofReal.comp_continuousOn (hu i j k))).add
        ((val j s t).mul (Complex.continuous_ofReal.comp_continuousOn (hv i j k)))
  unfold LinearEntry at h
  choose T hT using h
  refine ⟨ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun s =>
    ContinuousLinearMap.pi (T i s), fun b i => ?_⟩
  filter_upwards [ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => hT i s t b] with x hx
  exact Matrix.ext hx

private lemma det_regular {D : Set X} (m : X → Matrix I I ℝ)
    (hm : ∀ j k, ContDiffOn ℝ ∞ (fun x => m x j k) D) :
    ContDiffOn ℝ ∞ (fun x => (m x).det) D := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ => hm (σ j) j)

private lemma inverse_regular {D : Set X} (m : X → Matrix I I ℝ)
    (hm : ∀ j k, ContDiffOn ℝ ∞ (fun x => m x j k) D)
    (hp : ∀ x ∈ D, (m x).PosDef) (j k : I) :
    ContDiffOn ℝ ∞ (fun x => (m x)⁻¹ j k) D := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((det_regular m hm).inv fun x hx => (hp x hx).det_pos.ne').mul ?_
  apply det_regular
  intro l t
  by_cases h : l = k
  · subst l
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa [h] using hm l t

def principalWeight (g : RiemannianMetric M) (i : Fin P.n) (j k : I) (x : X) :=
  -((metric P g i x)⁻¹ j k)

def lowerWeight (g : RiemannianMetric M) (i : Fin P.n) (j k : I) (x : X) :=
  (Real.sqrt (metric P g i x).det)⁻¹ *
    fderiv ℝ (fun y => Real.sqrt (metric P g i y).det * principalWeight P g i j k y)
      x (coordinateVector 4 k)

theorem metricDivergence (g : RiemannianMetric M)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (A : Fin P.n → I → X → Mat r)
    (ha : ∀ i k s t, ContinuousOn (fun x => A i k x s t) (Metric.closedBall 0 1)) :
    ∃ S : Forms P →L[ℝ] Data P, ∀ b i,
      readData P (S b) i =ᵐ[μ] divergenceExpression P (principalWeight P g) (lowerWeight P g) A b i := by
  have hu (i j k) : ContDiffOn ℝ ∞ (principalWeight P g i j k) (P.patch i).D :=
    (inverse_regular _ (hm i) (fun _ hx => hp i hx) j k).neg
  refine divergenceOperator P _ _ A (fun i j k => (hu i j k).continuousOn.mono (P.patch i).large)
    ?_ ha
  intro i j k
  have hd := (det_regular _ (hm i)).sqrt (fun x hx => (hp i hx).det_pos.ne')
  have hf := (hd.mul (hu i j k)).fderiv_of_isOpen (P.patch i).openD (m := ∞) (by simp)
  exact (((hd.inv (fun x hx => (Real.sqrt_pos.mpr (hp i hx).det_pos).ne')).mul
    (hf.clm_apply (contDiffOn_const (c := coordinateVector 4 k)))).continuousOn.mono
      (P.patch i).large)

open private jetLie bracketLie smoothPart from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

private lemma perturbation_lie (a b : Forms P) (ha : Connections P.pieces a)
    (hb : Connections P.pieces (a+b)) (i : Fin P.n) (k : I) :
    ∀ᵐ x ∂μ, value (b i k) x ∈ G.lie := by
  have h : ∀ᵐ x ∂μ, value ((a+b) i k) x = value (a i k) x + value (b i k) x := by
    filter_upwards [ae_all_iff.mpr fun s => ae_all_iff.mpr fun t =>
      Lp.coeFn_add (sobolevUnderlying (a i k s t)) (sobolevUnderlying (b i k s t))] with x hx
    exact Matrix.ext hx
  filter_upwards [h, ha.1 i, hb.1 i] with x e u v
  simpa only [e,add_sub_cancel_left] using G.lie.sub_mem (v k) (u k)

def localAdjoint (g : RiemannianMetric M) (a b : Forms P) :=
  divergenceExpression P (principalWeight P g) (lowerWeight P g)
    (fun i k => value (a i k)) b

theorem localAdjoint_lie (g : RiemannianMetric M) (a b : Forms P)
    (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b)) (i : Fin P.n) :
    ∀ᵐ x ∂μ, localAdjoint P g a b i x ∈ G.lie := by
  have h := perturbation_lie P a b ha hb i
  have hd (j k : I) : ∀ᵐ x ∂μ, partialAt (b i j) k x ∈ G.lie :=
    jetLie (u := b i j) k (h j)
  filter_upwards [ae_all_iff.mpr h, ae_all_iff.mpr fun j => ae_all_iff.mpr (hd j),
    ha.1 i] with x hv he hu
  unfold localAdjoint divergenceExpression
  exact G.lie.sum_mem fun j _ => G.lie.sum_mem fun k _ =>
    G.lie.add_mem (G.lie.smul_mem _ (G.lie.add_mem (he j k) (bracketLie (hu k) (hv j))))
      (G.lie.smul_mem _ (hv j))

theorem localAdjoint_operator (g : RiemannianMetric M)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (A : ASD.Loc M r 1) (hA : PrincipalConnection B A)
    (a : Forms P) (ha : Background P A a) :
    ∃ S : Forms P →L[ℝ] Data P, ∀ b i,
      readData P (S b) i =ᵐ[μ] localAdjoint P g a b i := by
  let F := fun i => localCoefficient A (P.patch i)
  obtain ⟨S,hS⟩ := metricDivergence P g hm hp F (fun i k s t =>
    (smoothPart A (P.patch i) hA k s t).continuousOn.mono (P.patch i).large)
  refine ⟨S,fun b i => (hS b i).trans ?_⟩
  have he (k : I) : ∀ᵐ x ∂μ, value (a i k) x = F i k x := ha.2 i k
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [localAdjoint, divergenceExpression, hx]

private def matEntry (s t : Fin r) : Mat r →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => m s t
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

private lemma parallel_cutoff {f : X → Mat r} (hf : ContDiffOn ℝ ∞ f Ω)
    (hl : ∀ᵐ x ∂μ, f x ∈ G.lie)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ (Ω : Set X)) :
    GaugeSpaces.Test Ω G (fun x => c x • f x) := by
  have sm : ContDiff ℝ ∞ (fun x => c x • f x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ (Ω : Set X)
    · exact hc.contDiffAt.smul (hf.contDiffAt (Ω.isOpen.mem_nhds h))
    apply (contDiffAt_const (c := (0 : Mat r))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds
      (show x ∉ tsupport c from mt (@hs x) h)] with y hy
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport c from hy)]
  refine ⟨hk.smul_right (f' := f), (tsupport_smul_subset_left c f).trans hs,
    ?_, fun s t => (matEntry s t).contDiff.comp sm⟩
  obtain ⟨N,hN⟩ := G.lie.exists_isCompl
  let L := (G.lie.projection N hN).toContinuousLinearMap
  have eq : (L ∘ f) =ᵐ[μ] f := hl.mono fun _ h => Submodule.projection_apply_of_mem_left hN h
  have he := Measure.eqOn_open_of_ae_eq eq Ω.isOpen
    (L.continuous.comp_continuousOn hf.continuousOn) hf.continuousOn
  intro x
  by_cases h : x ∈ (Ω : Set X)
  · apply G.lie.smul_mem
    rw [← he h]
    exact Submodule.projection_apply_mem hN _
  · change c x • f x ∈ G.lie
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport c from mt (@hs x) h),zero_smul]
    exact G.lie.zero_mem

set_option backward.isDefEq.respectTransparency false in
theorem parallelTest {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hcM : Closed M)
    (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (A : ASD.Loc M r 1) (hA : ASD.AntiSelfDual B g o dim A)
    (hq : 2 < q) (h4 : q < 4) (P : Presentation B q)
    (a : Forms P) (ha : Background P A a) (u : Maps P) (hu : LogSection P u)
    (hpar : Parallel P a u) (i : Fin P.n)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ (Ω : Set X)) :
    ∃ φ, GaugeSpaces.Test Ω G φ ∧ ∀ᵐ x ∂μ, φ x = c x • value (u i) x ∧
      ∀ k, covTest (a i) φ k x =
        fderiv ℝ c x (coordinateVector 4 k) • value (u i) x := by
  obtain ⟨f,hf,ef,hder⟩ := parallelSmooth hcM B g o dim A hA q hq h4 P a ha u hpar i
  have hl : ∀ᵐ x ∂μ, f x ∈ G.lie := by
    filter_upwards [ef, hu.1 i] with x ex hx
    exact ex.symm ▸ hx
  refine ⟨_, parallel_cutoff hf hl c hc hk hs, ?_⟩
  filter_upwards [ef, ae_restrict_mem Ω.isOpen.measurableSet, ae_all_iff.mpr (ha.2 i)]
    with x ex hx hax
  rw [← ex]
  refine ⟨rfl, fun k => ?_⟩
  have df := (hf.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have dc := hc.differentiable (by simp) x
  have d : dTest (fun y => c y • f y) k x =
      c x • fderiv ℝ f x (coordinateVector 4 k) +
        fderiv ℝ c x (coordinateVector 4 k) • f x := by
    ext s t : 1
    have e := (matEntry s t).hasFDerivAt.comp x (dc.hasFDerivAt.smul df.hasFDerivAt)
    unfold dTest
    rw [← EuclideanSpace.basisFun_apply]
    exact congrArg (fun L : X →L[ℝ] ℂ => L (coordinateVector 4 k)) e.fderiv
  unfold covTest
  rw [d, hax k, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, add_right_comm, ← smul_add]
  change c x • (fderiv ℝ f x (coordinateVector 4 k) +
    (localCoefficient A (P.patch i) k x * f x - f x * localCoefficient A (P.patch i) k x)) + _ = _
  rw [hder x hx k, smul_zero, zero_add]
private lemma scalar_ibp (u : P102.U4.Sobolev ℂ Ω 1 p) (k : I)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ (Ω : Set X)) :
    (∫ x, c x • sobolevDerivative u (firstIndex k) x ∂μ) =
      -(∫ x, fderiv ℝ c x (coordinateVector 4 k) • sobolevUnderlying u x ∂μ) := by
  let φ : TestSpace ℂ Ω := TestFunction.postcompCLM Complex.ofRealCLM ⟨c,hc,hk,hs⟩
  have h := (mem_sobolevSubmodule_iff Ω 1 p u.val).mp u.property (firstIndex k) φ
  rw [lpTestPairing_eq_integral, lpTestPairing_eq_integral] at h
  simp only [firstIndex, Multiset.card_singleton, pow_one, neg_one_mul, Multiset.sort_singleton,
    testPartialWord_coe, partialWord] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    exact (Complex.real_smul ..).trans (mul_comm _ _)
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards with x
    have e : fderiv ℝ φ x (coordinateVector 4 k) =
        (fderiv ℝ c x (coordinateVector 4 k) : ℂ) :=
      congrArg (fun L : X →L[ℝ] ℂ => L (coordinateVector 4 k))
        (Complex.ofRealCLM.hasFDerivAt.comp x ((hc.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [e,Complex.real_smul,mul_comm]
    rfl

private lemma integrable_jet (u : Coeff Ω p r 1) (α : SobolevIndex 4 1)
    (c : X → ℝ) (hc : Continuous c) (hk : HasCompactSupport c) :
    Integrable (fun x s t => c x • sobolevDerivative (u s t) α x) μ := by
  refine integrable_pi_iff.mpr fun s => integrable_pi_iff.mpr fun t => ?_
  have h : MemLp c (ENNReal.conjExponent p) μ := hc.memLp_of_hasCompactSupport hk
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).memLp_of_bilin 1 h (Lp.memLp (sobolevDerivative (u s t) α)))

private lemma matrix_ibp (u : Coeff Ω p r 1) (k : I)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ (Ω : Set X)) (L : Mat r →L[ℝ] ℝ) :
    vanishes Ω (fun x => c x * L (partialAt u k x) +
      fderiv ℝ c x (coordinateVector 4 k) * L (value u x)) := by
  let d := fun x => fderiv ℝ c x (coordinateVector 4 k)
  have cd : Continuous d := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have kd : HasCompactSupport d := hk.fderiv_apply ℝ _
  let F := fun x s t => c x • partialAt u k x s t
  let H := fun x s t => d x • value u x s t
  have hF : Integrable F μ := integrable_jet u (firstIndex k) c hc.continuous hk
  have hH : Integrable H μ := integrable_jet u (zeroSobolevIndex 4 1) d cd kd
  have eq : (∫ x, F x ∂μ) = -(∫ x, H x ∂μ) := by
    funext s t
    let Q : Field r ℂ →L[ℝ] ℂ := (ContinuousLinearMap.proj t : (Fin r → ℂ) →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj s : Field r ℂ →L[ℝ] (Fin r → ℂ))
    change Q (∫ x, F x ∂μ) = Q (-(∫ x, H x ∂μ))
    rw [map_neg, ← Q.integral_comp_comm hF, ← Q.integral_comp_comm hH]
    exact scalar_ibp (u s t) k c hc hk hs
  let T : Field r ℂ ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  let R := L.comp T.toContinuousLinearMap
  have e : (fun x => c x * L (partialAt u k x) +
      fderiv ℝ c x (coordinateVector 4 k) * L (value u x)) = fun x => R (F x + H x) := by
    ext x
    change _ = L (c x • partialAt u k x + d x • value u x)
    simp [d]
  rw [e]
  refine ⟨R.integrable_comp (hF.add hH), ?_⟩
  change (∫ x, R ((F+H) x) ∂μ) = 0
  rw [R.integral_comp_comm (hF.add hH), integral_add' hF hH, eq, neg_add_cancel, map_zero]

private lemma vanishes_sum {ι : Type} [Fintype ι] (F : ι → X → ℝ)
    (h : ∀ j, vanishes Ω (F j)) : vanishes Ω (fun x => ∑ j, F j x) := by
  have hi (j : ι) (_ : j ∈ Finset.univ) := (h j).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun j _ => (h j).2

private lemma test_ibp (u : Coeff Ω p r 1) (k : I) (G : StructureGroup r)
    (φ : X → Mat r) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set X)) :
    vanishes Ω (fun x => G.inner (partialAt u k x) (φ x) +
      G.inner (value u x) (fderiv ℝ φ x (coordinateVector 4 k))) := by
  let e := Module.finBasis ℝ (Mat r)
  let c := fun i => (e.coord i).toContinuousLinearMap
  let F := fun i (x : X) => c i (φ x) * G.inner (partialAt u k x) (e i) +
    c i (fderiv ℝ φ x (coordinateVector 4 k)) * G.inner (value u x) (e i)
  have h (i) : vanishes Ω (F i) := by
    have sub : tsupport (c i ∘ φ) ⊆ tsupport φ :=
      closure_mono (fun x hx hn => hx (by simp [Function.comp_apply, show φ x = 0 from hn]))
    have hci : HasCompactSupport (c i ∘ φ) := hk.of_isClosed_subset (isClosed_tsupport _) sub
    have h := matrix_ibp u k (c i ∘ φ) ((c i).contDiff.comp hc) hci
      (sub.trans hs) (G.inner.flip (e i)).toContinuousLinearMap
    have eq (x) : fderiv ℝ (c i ∘ φ) x (coordinateVector 4 k) =
        c i (fderiv ℝ φ x (coordinateVector 4 k)) :=
      congrArg (fun T : X →L[ℝ] ℝ => T (coordinateVector 4 k))
        ((c i).hasFDerivAt.comp x ((hc.differentiable (by simp)) x).hasFDerivAt).fderiv
    simp_rw [eq] at h
    exact h
  have expand (v w : Mat r) : (∑ i, c i w * G.inner v (e i)) = G.inner v w := by
    change (∑ i, e.repr w i * G.inner v (e i)) = _
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg (G.inner v) (e.sum_repr w)
  have he : (fun x => ∑ i, F i x) = (fun x => G.inner (partialAt u k x) (φ x) +
      G.inner (value u x) (fderiv ℝ φ x (coordinateVector 4 k))) := by
    funext x
    simp only [F,Finset.sum_add_distrib,expand]
  rw [← he]
  exact vanishes_sum F h

set_option backward.isDefEq.respectTransparency false
open private negativeExp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
open NormedSpace in
private lemma skew_pair {a u v : Mat r} (ha : a ∈ G.lie) (hu : u ∈ G.lie) (hv : v ∈ G.lie) :
    G.inner u (a*v - v*a) = -G.inner (a*u - u*a) v := by
  let L : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner).toContinuousLinearMap
  let C (w : Mat r) (t : ℝ) := exp (t • a) * w * exp (t • (-a))
  have der (w : Mat r) : HasDerivAt (C w) (a*w - w*a) 0 := by
    have d (b : Mat r) : HasDerivAt (fun t : ℝ => exp (t • b)) b 0 := by
      simpa using hasDerivAt_exp_smul_const b (0:ℝ)
    have h := ((d a).mul_const w).mul (d (-a))
    simp only [zero_smul, exp_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at h
    exact h
  have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := L)
    (fun _ => der u) (fun _ => der v)
  have he : (fun t => L (C u t) (C v t)) = fun _ => G.inner u v := by
    funext t
    have ht := (lie_iff_exp G a).mp ha (-t)
    rw [neg_smul] at ht
    have eq := G.invariant _ ht _ hu _ hv
    rw [← negativeExp G ht, neg_neg] at eq
    simp only [C,smul_neg]
    exact eq
  erw [he] at h
  have hz := h.unique (hasDerivAt_const _ _)
  apply eq_neg_of_add_eq_zero_left
  simp only [C,zero_smul,exp_zero,one_mul,mul_one] at hz
  exact hz

private lemma dTest_eq (φ : X → Mat r) (hc : ContDiff ℝ ∞ φ) (k : I) (x : X) :
    dTest φ k x = fderiv ℝ φ x (coordinateVector 4 k) := by
  apply Matrix.ext
  intro s t
  unfold dTest
  rw [← EuclideanSpace.basisFun_apply]
  exact congrArg (fun T : X →L[ℝ] ℂ => T (coordinateVector 4 k))
    ((matEntry s t).hasFDerivAt.comp x ((hc.differentiable (by simp)) x).hasFDerivAt).fderiv

private lemma weighted_ibp (u : Coeff Ω p r 1) (k : I) (G : StructureGroup r)
    (φ : X → Mat r) (ht : GaugeSpaces.Test Ω G φ)
    (w : X → ℝ) (hw : ContDiffOn ℝ ∞ w Ω) :
    vanishes Ω (fun x => G.inner (partialAt u k x) (w x • φ x) +
      G.inner (value u x) (w x • dTest φ k x +
        fderiv ℝ w x (coordinateVector 4 k) • φ x)) := by
  let T : Field r ℂ ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hc : ContDiff ℝ ∞ φ :=
    T.contDiff.comp (f := fun x s t => φ x s t)
      (contDiff_pi.mpr fun s => contDiff_pi.mpr (ht.2.2.2 s))
  let ψ := fun x => w x • φ x
  have sub : tsupport ψ ⊆ tsupport φ := tsupport_smul_subset_right w φ
  have sm : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ (Ω : Set X)
    · exact (hw.contDiffAt (Ω.isOpen.mem_nhds h)).smul hc.contDiffAt
    apply (contDiffAt_const (c := (0 : Mat r))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds
      (show x ∉ tsupport ψ from fun hx => h (ht.2.1 (sub hx)))] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hi := test_ibp u k G ψ sm (ht.1.of_isClosed_subset (isClosed_tsupport _) sub)
    (sub.trans ht.2.1)
  have eq : (fun x => G.inner (partialAt u k x) (ψ x) +
      G.inner (value u x) (fderiv ℝ ψ x (coordinateVector 4 k))) =ᵐ[μ]
      (fun x => G.inner (partialAt u k x) (w x • φ x) +
      G.inner (value u x) (w x • dTest φ k x +
        fderiv ℝ w x (coordinateVector 4 k) • φ x)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    unfold ψ
    erw [fderiv_fun_smul ((hw.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp))
      (hc.differentiable (by simp) x),dTest_eq φ hc]
    rfl
  exact ⟨hi.1.congr eq,(integral_congr_ae eq.symm).trans hi.2⟩

private lemma vanishes_neg_congr {F H : X → ℝ} (h : vanishes Ω F)
    (eq : ∀ᵐ x ∂μ, H x = -(F x)) : vanishes Ω H := by
  refine ⟨h.1.neg.congr (show H =ᵐ[μ] -F from eq).symm, ?_⟩
  rw [integral_congr_ae eq, integral_neg, h.2, neg_zero]

theorem localAdjoint_weak (g : RiemannianMetric M)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (z : Data P) (hz : ∀ i, readData P z i =ᵐ[μ] localAdjoint P g a b i) :
    Adjoint P g a b z := by
  intro i φ ht
  let w := fun j k x => Real.sqrt (metric P g i x).det * principalWeight P g i j k x
  have hw (j k) : ContDiffOn ℝ ∞ (w j k) Ω := by
    have hd := (det_regular _ (hm i)).sqrt (fun x hx => (hp i hx).det_pos.ne')
    exact (hd.mul (inverse_regular _ (hm i) (fun _ hx => hp i hx) j k).neg).mono
      (Metric.ball_subset_closedBall.trans (P.patch i).large)
  have h := vanishes_sum _ fun j => vanishes_sum _ fun k =>
    weighted_ibp (b i j) k G φ ht (w j k) (hw j k)
  apply vanishes_neg_congr h
  filter_upwards [hz i, ha.1 i, ae_all_iff.mpr (perturbation_lie P a b ha hb i),
    ae_restrict_mem Ω.isOpen.measurableSet] with x ex hax hbx hx
  have hn := (Real.sqrt_pos.mpr (hp i ((P.patch i).large (Metric.ball_subset_closedBall hx))).det_pos).ne'
  simp only [ex,localAdjoint,divergenceExpression,map_sum,LinearMap.sum_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [covTest,map_add, LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    skew_pair (hax k) (hbx j) (ht.2.2.1 x), w, lowerWeight, principalWeight]
  field_simp
  ring

theorem adjoint_on_charts (g : RiemannianMetric M)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (A : ASD.Loc M r 1) (hA : PrincipalConnection B A) (a : Forms P) (ha : Background P A a)
    (C : Submodule ℝ (Forms P)) (hC : ∀ b, b ∈ C ↔ Connections P.pieces (a + b)) :
    ∃ S : C →L[ℝ] Data P, ∀ b : C, Adjoint P g a b.val (S b) ∧
      (∀ i, readData P (S b) i =ᵐ[μ] localAdjoint P g a b.val i) ∧
      (∀ i, ∀ᵐ x ∂μ, readData P (S b) i x ∈ G.lie) := by
  obtain ⟨T,hT⟩ := localAdjoint_operator P g hm hp A hA a ha
  refine ⟨T.comp C.subtypeL, fun b => ?_⟩
  have hb := (hC b.val).mp b.property
  refine ⟨localAdjoint_weak P g hm hp a b.val ha.1 hb _ (hT b.val),hT b.val,fun i => ?_⟩
  filter_upwards [hT b.val i,localAdjoint_lie P g a b.val ha.1 hb i] with x ex hx
  exact ex.symm ▸ hx

theorem parallel_local_integral {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hcM : Closed M)
    (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (A : ASD.Loc M r 1) (hA : ASD.AntiSelfDual B g o dim A)
    (hq : 2 < q) (h4 : q < 4) (P : Presentation B q)
    (a b : Forms P) (ha : Background P A a) (z : Data P) (hz : Adjoint P g a b z)
    (u : Maps P) (hu : LogSection P u) (hpar : Parallel P a u) (i : Fin P.n)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ (Ω : Set X)) :
    vanishes Ω (fun x => Real.sqrt (metric P g i x).det *
      ((∑ j, ∑ k, (metric P g i x)⁻¹ j k * (fderiv ℝ c x (coordinateVector 4 k) *
        G.inner (value (b i j) x) (value (u i) x))) -
        c x * G.inner (readData P z i x) (value (u i) x))) := by
  obtain ⟨φ,ht,e⟩ := parallelTest hcM g o dim A hA hq h4 P a ha u hu hpar i c hc hk hs
  have h := hz i φ ht
  suffices ∀ F H : X → ℝ, vanishes Ω F → F =ᵐ[μ] H → vanishes Ω H by
    refine this _ _ h ?_
    filter_upwards [e] with x hx
    simp only [hx.2,hx.1,map_smul,smul_eq_mul]
  intro F H hf he
  exact ⟨hf.1.congr he,(integral_congr_ae he.symm).trans hf.2⟩

private lemma value_add_ae (v w : Coeff Ω p r 1) :
    value (v+w) =ᵐ[μ] fun x => value v x + value w x := by
  filter_upwards [ae_all_iff.mpr fun s => ae_all_iff.mpr fun t =>
    Lp.coeFn_add (sobolevUnderlying (v s t)) (sobolevUnderlying (w s t))] with x hx
  exact Matrix.ext hx

theorem perturbation_overlap (a b : Forms P) (ha : Connections P.pieces a)
    (hb : Connections P.pieces (a+b)) (i j : Fin P.n) (d : Overlap Ω p G)
    (hd : d ∈ P.pieces i j) :
    ∀ᵐ x ∂volume.restrict (d.V : Set X), ∀ k,
      value (b j k) x = (value d.t x)ᴴ *
        d.pull (fun l => value (b i l)) k x * value d.t x := by
  have hv (l) := ae_all_iff.mpr fun k => value_add_ae (a l k) (b l k)
  filter_upwards [ha.2 i j d hd, hb.2 i j d hd,
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hv i)),
    ae_restrict_of_ae_restrict_of_subset d.subV (hv j)] with x hax hbx hi hj
  intro k
  have e := hbx k
  simp only [Pi.add_apply,Overlap.pull,hi,hj,smul_add,Finset.sum_add_distrib,
    Matrix.mul_add, Matrix.add_mul] at e
  have f := hax k
  unfold Overlap.pull at f
  rw [f] at e
  unfold Overlap.pull
  exact add_left_cancel (e.trans (by rw [add_right_comm]))

open private inside region_sub change_smooth changeMap dom_open change_maps change_left
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas

def jacobian (f : X → X) (x : X) : Matrix I I ℝ :=
  Matrix.of fun k l => fderiv ℝ f x (coordinateVector 4 l) k

private lemma metric_expand (g : RiemannianMetric M) (i : Fin P.n) (x v w : X) :
    (∑ k, ∑ l, v k * metric P g i x k l * w l) =
      g.g ((P.patch i).param x)
        (mfderiv 𝓘(ℝ,X) M.model (P.patch i).param x v)
        (mfderiv 𝓘(ℝ,X) M.model (P.patch i).param x w) := by
  let L := (mfderiv 𝓘(ℝ,X) M.model (P.patch i).param x).toLinearMap.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap
  have de (u : X) : L u = ∑ k, u k • L (coordinateVector 4 k) := by
    simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr,coordinateVector] using
      (congrArg L ((EuclideanSpace.basisFun I ℝ).sum_repr u)).symm
  change _ = g.g ((P.patch i).param x) (L v) (L w)
  rw [de v,de w]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change v l * metric P g i x l k * w k = w k * (v l * metric P g i x l k)
  ring

theorem overlap_metric (g : RiemannianMetric M) (i j : Fin P.n)
    {x : X} (hx : x ∈ domain (P.patch i) (P.patch j)) :
    let f := (P.patch i).coord ∘ (P.patch j).param
    metric P g j x = (jacobian f x)ᵀ * metric P g i (f x) * jacobian f x := by
  let a := P.patch i
  let b := P.patch j
  let f := changeMap a b
  have he : a.param ∘ f =ᶠ[𝓝 x] b.param := by
    filter_upwards [(dom_open a b).mem_nhds hx] with y hy
    exact a.right (region_sub a hy.2)
  have hy := inside a (change_maps a b hx).1
  have hc := ((change_smooth a b).contDiffAt ((dom_open a b).mem_nhds hx)).contMDiffAt
  have eq := he.mfderiv_eq (I := 𝓘(ℝ,X)) (I' := M.model)
  rw [mfderiv_comp x ((a.smooth.contMDiffAt (a.openD.mem_nhds hy)).mdifferentiableAt
    (by simp)) (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at eq
  apply Matrix.ext
  intro k l
  symm
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, jacobian, Matrix.of_apply, Finset.mul_sum,
    ← mul_assoc]
  rw [metric_expand]
  have e : a.param (f x) = b.param x := he.eq_of_nhds
  have hv := DFunLike.congr_fun eq (coordinateVector 4 k)
  have hw := DFunLike.congr_fun eq (coordinateVector 4 l)
  exact (congrArg₂ (fun u v => g.g (a.param (f x)) u v) hv hw).trans
    (congrArg (fun y => g.g y (mfderiv 𝓘(ℝ,X) M.model b.param x (coordinateVector 4 k))
      (mfderiv 𝓘(ℝ,X) M.model b.param x (coordinateVector 4 l))) e)

theorem overlap_density (g : RiemannianMetric M) (i j : Fin P.n)
    {x : X} (hx : x ∈ domain (P.patch i) (P.patch j)) :
    let f := (P.patch i).coord ∘ (P.patch j).param
    Real.sqrt (metric P g j x).det =
      |(fderiv ℝ f x).det| * Real.sqrt (metric P g i (f x)).det := by
  let f := (P.patch i).coord ∘ (P.patch j).param
  have e : jacobian f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun I ℝ).toBasis
        (EuclideanSpace.basisFun I ℝ).toBasis (fderiv ℝ f x).toLinearMap := by
    ext k l
    simp [jacobian,LinearMap.toMatrix_apply,coordinateVector]
  dsimp only
  rw [overlap_metric P g i j hx,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,e,LinearMap.det_toMatrix]

theorem overlap_integral (g : RiemannianMetric M) (i j : Fin P.n)
    {D : Set X} (hd : MeasurableSet D) (hs : D ⊆ domain (P.patch i) (P.patch j))
    (F : X → ℝ) :
    let f := (P.patch i).coord ∘ (P.patch j).param
    (∫ y in f '' D, Real.sqrt (metric P g i y).det * F y) =
      ∫ x in D, Real.sqrt (metric P g j x).det * F (f x) := by
  let f := (P.patch i).coord ∘ (P.patch j).param
  have hf : ∀ x ∈ D, HasFDerivWithinAt f (fderiv ℝ f x) D x := by
    intro x hx
    exact (((change_smooth (P.patch i) (P.patch j)).contDiffAt
      ((dom_open _ _).mem_nhds (hs hx))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  dsimp only
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hd hf
    ((change_left _ _).injOn.mono hs)]
  apply setIntegral_congr_fun hd
  intro x hx
  dsimp only [f]
  rw [overlap_density P g i j (hs hx),smul_eq_mul,mul_assoc]

theorem inverse_congruence {m n J : Matrix I I ℝ} (hn : n.PosDef)
    (he : n = Jᵀ * m * J) : J * n⁻¹ * Jᵀ = m⁻¹ := by
  have hd : IsUnit J.det := by
    have h := hn.det_pos.ne'
    rw [he,Matrix.det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have ht : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  rw [he, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ hd,
    Matrix.nonsing_inv_mul_cancel_right _ _ ht]

theorem contraction_change (G : StructureGroup r) {m n J : Matrix I I ℝ} (hn : n.PosDef)
    (he : n = Jᵀ * m * J) (v w : I → Mat r) :
    (∑ j, ∑ k, n⁻¹ j k * G.inner (∑ l, J l j • v l) (∑ t, J t k • w t)) =
    ∑ l, ∑ t, m⁻¹ l t * G.inner (v l) (w t) := by
  let F := fun (a b : I × I) =>
    n⁻¹ a.1 a.2 * (J b.1 a.1 * (J b.2 a.2 * G.inner (v b.1) (w b.2)))
  calc
    _ = ∑ a, ∑ b, F a b := by
      simp only [Fintype.sum_prod_type,F,map_sum,LinearMap.sum_apply,map_smul,
        LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
      ring
    _ = ∑ b, ∑ a, F a b := Finset.sum_comm
    _ = _ := by
      rw [← inverse_congruence hn he,Matrix.mul_assoc]
      simp only [Fintype.sum_prod_type,F, Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring


open Set
open private frames from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
open private transitionSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

private lemma extend_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D K : Set X} (ho : IsOpen D) (hk : IsCompact K) (hs : K ⊆ D)
    {f : X → E} (hf : ContDiffOn ℝ ∞ f D) (hz : ∀ x ∈ D, x ∉ K → f x = 0) :
    ∃ F : X → E, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ K ∧ EqOn F f D := by
  classical
  let F := D.indicator f
  have sub : tsupport F ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_contra hn
    exact hx (by
      by_cases h : x ∈ D
      · exact (indicator_of_mem h f).trans (hz x h hn)
      · exact indicator_of_notMem h f)
  refine ⟨F,contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _) sub,
    sub,fun _ hx => indicator_of_mem hx f⟩
  intro x
  by_cases h : x ∈ D
  · apply (hf.contDiffAt (ho.mem_nhds h)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds h] with y hy using indicator_of_mem hy f
  apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds
    (show x ∉ tsupport F from fun hx => h (hs (sub hx)))] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

private lemma smooth_test {φ : X → Mat r} (ht : GaugeSpaces.Test Ω G φ) :
    ContDiff ℝ ∞ φ := by
  let T : Field r ℂ ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact T.contDiff.comp (f := fun x s t => φ x s t)
    (contDiff_pi.mpr fun s => contDiff_pi.mpr (ht.2.2.2 s))

/-- Push a test through a change of frame, extending by zero outside the compact image. -/
private lemma push_test (a b : Patch B) {φ : X → Mat r}
    (ht : GaugeSpaces.Test Ω G φ) (hs : tsupport φ ⊆ domain a b) :
    ∃ ψ : X → Mat r, GaugeSpaces.Test Ω G ψ ∧
      tsupport ψ ⊆ (a.coord ∘ b.param) '' tsupport φ ∧
      ∀ x ∈ domain a b, ψ (a.coord (b.param x)) * transition a b x = transition a b x * φ x := by
  let f := a.coord ∘ b.param
  let h := b.coord ∘ a.param
  let T := transition a b ∘ h
  let F := fun y => T y * φ (h y) * (T y)ᴴ
  have st : ContDiffOn ℝ ∞ T (domain b a) :=
    (transitionSmooth a b).comp (change_smooth b a) (change_maps b a)
  have sc : ContDiffOn ℝ ∞ (fun y => (T y)ᴴ) (domain b a) := by
    let L : Mat r →L[ℝ] Mat r := LinearMap.toContinuousLinearMap
      { toFun := fun m => mᴴ
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    exact L.contDiff.comp_contDiffOn st
  have sf : ContDiffOn ℝ ∞ F (domain b a) :=
    (st.mul ((smooth_test ht).comp_contDiffOn (change_smooth b a))).mul sc
  have hk : IsCompact (f '' tsupport φ) :=
    ht.1.image_of_continuousOn ((change_smooth a b).continuousOn.mono hs)
  have sub : f '' tsupport φ ⊆ domain b a := fun _ ⟨_,hx,e⟩ => e ▸ change_maps a b (hs hx)
  obtain ⟨ψ,sψ,kψ,tψ,eψ⟩ := extend_smooth (dom_open b a) hk sub sf (by
    intro y hy hn
    have h0 : h y ∉ tsupport φ := fun hm => hn ⟨h y,hm,change_left b a hy⟩
    simp [F,image_eq_zero_of_notMem_tsupport h0])
  refine ⟨ψ,⟨kψ,fun _ hx => (sub (tψ hx)).1,?_,fun s t => (matEntry s t).contDiff.comp sψ⟩,
    tψ,?_⟩
  · intro y
    by_cases hy : y ∈ domain b a
    · rw [eψ hy]
      have ht' : T y ∈ G.carrier := B.group _ _ _ (frames a b (change_maps b a hy))
      simpa only [Matrix.conjTranspose_conjTranspose] using
        conjugate_mem G (G.inv _ ht') (ht.2.2.1 (h y))
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport ψ from fun e => hy (sub (tψ e)))]
    exact G.lie.zero_mem
  · intro x hx
    change ψ (f x) * _ = _
    rw [eψ (show f x ∈ domain b a from change_maps a b hx)]
    have e : h (f x) = x := change_left a b hx
    have hg : transition a b x ∈ G.carrier := B.group _ _ _ (frames a b hx)
    simp only [F,T,Function.comp_apply]
    change transition a b (h (f x)) * φ (h (f x)) * (transition a b (h (f x)))ᴴ * _ = _
    rw [e,mul_assoc _ _ (transition a b x),(G.unitary _ hg).1,mul_one]


private lemma cov_algebra {t dt A C φ ψ dφ dψ : Mat r}
    (ht : Unitary t) (he : ψ*t = t*φ)
    (hd : ψ*dt + dψ*t = t*dφ + dt*φ) (hc : C = tᴴ*A*t + tᴴ*dt) :
    dφ + (C*φ - φ*C) = tᴴ*(dψ + (A*ψ - ψ*A))*t := by
  have hC : t*C = A*t + dt := by
    rw [hc,mul_add,← mul_assoc,← mul_assoc,ht.2,one_mul,← mul_assoc,ht.2,one_mul]
  have e : t*(dφ + (C*φ - φ*C)) = (dψ + (A*ψ - ψ*A))*t := by
    rw [mul_add,mul_sub,← mul_assoc,← mul_assoc t φ,hC,← he,mul_assoc ψ,hC,
      add_mul,mul_add,add_mul,sub_mul,mul_assoc A,← he,← mul_assoc A,mul_assoc ψ A]
    rw [show t*dφ = ψ*dt + dψ*t - dt*φ from eq_sub_of_add_eq hd.symm]
    abel

  have k := congrArg (fun m => tᴴ*m) e
  simpa only [← mul_assoc,ht.1,one_mul] using k

private lemma test_lie (a : I → Coeff Ω p r 1) {φ : X → Mat r}
    (ht : GaugeSpaces.Test Ω G φ) {x : X} (ha : ∀ k, value (a k) x ∈ G.lie) (k : I) :
    covTest a φ k x ∈ G.lie := by
  obtain ⟨N,hN⟩ := G.lie.exists_isCompl
  let L := (G.lie.projection N hN).toContinuousLinearMap
  have h : L ∘ φ = φ := funext fun y =>
    Submodule.projection_apply_of_mem_left hN (ht.2.2.1 y)
  have e := (L.hasFDerivAt.comp x (((smooth_test ht).differentiable (by simp)) x).hasFDerivAt)
  rw [h] at e
  refine G.lie.add_mem ?_ (bracketLie (ha k) (ht.2.2.1 x))
  rw [dTest_eq φ (smooth_test ht),e.fderiv]
  exact Submodule.projection_apply_mem hN _

private lemma chain_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → X} {ψ : X → E} {x : X} (hf : DifferentiableAt ℝ f x)
    (hψ : DifferentiableAt ℝ ψ (f x)) (k : I) :
    fderiv ℝ (ψ ∘ f) x (coordinateVector 4 k) =
      ∑ l, jacobian f x l k • fderiv ℝ ψ (f x) (coordinateVector 4 l) := by
  rw [fderiv_comp x hψ hf,ContinuousLinearMap.comp_apply]
  simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr,coordinateVector,jacobian,Matrix.of_apply]
    using (congrArg (fderiv ℝ ψ (f x))
      ((EuclideanSpace.basisFun I ℝ).sum_repr (fderiv ℝ f x (coordinateVector 4 k)))).symm


/-- Differentiating the intertwining identity cancels the derivative of the transition. -/
private lemma cov_transform {a b : Patch B} (d : Overlap Ω p G) (hd : Represents a b d)
    (A C : I → Coeff Ω p r 1) (ha : d.compatible A C)
    {ψ φ : X → Mat r} (si : GaugeSpaces.Test Ω G ψ) (sj : GaugeSpaces.Test Ω G φ)
    (he : ∀ x ∈ domain a b, ψ (a.coord (b.param x)) * transition a b x = transition a b x * φ x) :
    ∀ᵐ x ∂volume.restrict (d.V : Set X), ∀ k, covTest C φ k x =
      (value d.t x)ᴴ * d.pull (covTest A ψ) k x * value d.t x := by
  let f := d.c.toFun
  let T := transition a b
  have hs : ContDiffOn ℝ ∞ f d.V := ((change_smooth a b).mono hd.1).congr hd.2.1
  filter_upwards [ha,hd.2.2,d.group,ae_restrict_mem d.V.isOpen.measurableSet] with x hx ht hg hV
  have df := (hs.contDiffAt (d.V.isOpen.mem_nhds hV)).differentiableAt (by simp)
  have dt : DifferentiableAt ℝ T x :=
    ((transitionSmooth a b).contDiffAt ((dom_open a b).mem_nhds (hd.1 hV))).differentiableAt (by simp)
  have dp := (smooth_test si).differentiable (by simp) (f x)
  have dq := (smooth_test sj).differentiable (by simp) x
  have eq : (fun y => (ψ ∘ f) y * T y) =ᶠ[𝓝 x] fun y => T y * φ y := by
    filter_upwards [d.V.isOpen.mem_nhds hV] with y hy
    dsimp only [Function.comp_apply,f]
    rw [hd.2.1 hy]
    exact he y (hd.1 hy)
  intro k
  have de : partialAt d.t k x = fderiv ℝ T x (coordinateVector 4 k) := by
    apply Matrix.ext
    intro s t
    refine (ht.2 k s t).trans ?_
    exact congrArg (fun L : X →L[ℝ] ℂ => L (coordinateVector 4 k))
      ((matEntry s t).hasFDerivAt.comp x dt.hasFDerivAt).fderiv
  have ep := eq.fderiv_eq (𝕜 := ℝ)
  erw [fderiv_fun_mul' (dp.comp x df) dt, fderiv_fun_mul' dt dq] at ep
  have der : ψ (f x) * partialAt d.t k x + d.pull (dTest ψ) k x * value d.t x =
      value d.t x * dTest φ k x + partialAt d.t k x * φ x := by
    have ed : d.pull (dTest ψ) k x = fderiv ℝ (ψ ∘ f) x (coordinateVector 4 k) := by
      rw [chain_sum df dp k]
      simp only [Overlap.pull, dTest_eq ψ (smooth_test si),jacobian,Matrix.of_apply,chartDerivative,f]
    rw [ed,ht.1,de,dTest_eq φ (smooth_test sj)]
    exact DFunLike.congr_fun ep (coordinateVector 4 k)
  have ev : ψ (f x) * value d.t x = value d.t x * φ x := by
    rw [ht.1]
    exact eq.eq_of_nhds
  have pull : d.pull (covTest A ψ) k x = d.pull (dTest ψ) k x +
      (d.pull (fun l => value (A l)) k x * ψ (f x) -
       ψ (f x) * d.pull (fun l => value (A l)) k x) := by
    simp only [Overlap.pull,covTest,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,f]
  rw [pull]
  exact cov_algebra (G.unitary _ hg) ev der (hx k)


private def pairingAt (g : RiemannianMetric M) (b : Forms P)
    (i : Fin P.n) (w : I → X → Mat r) (x : X) : ℝ :=
  ∑ j, ∑ k, (metric P g i x)⁻¹ j k * G.inner (value (b i j) x) (w k x)

private lemma pairing_transform (g : RiemannianMetric M)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (i j : Fin P.n) (d : Overlap Ω p G) (hd : d ∈ P.pieces i j)
    (w v : I → X → Mat r) (hw : ∀ᵐ x ∂μ, ∀ k, w k x ∈ G.lie)
    (hv : ∀ᵐ x ∂volume.restrict (d.V : Set X), ∀ k,
      v k x = (value d.t x)ᴴ * d.pull w k x * value d.t x) :
    ∀ᵐ x ∂volume.restrict (d.V : Set X),
      pairingAt P g b j v x = pairingAt P g b i w (d.c.toFun x) := by
  have rep := P.valid i j d hd
  have hl := ae_all_iff.mpr (perturbation_lie P a b ha hb i)
  filter_upwards [perturbation_overlap P a b ha hb i j d hd,hv,d.group,
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU hw),
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU hl),
    ae_restrict_mem d.V.isOpen.measurableSet] with x ex vx tx wx bx hx
  have ef : d.c.toFun =ᶠ[𝓝 x] (P.patch i).coord ∘ (P.patch j).param :=
    rep.2.1.eventuallyEq_of_mem (d.V.isOpen.mem_nhds hx)
  have me : metric P g j x = (jacobian d.c.toFun x)ᵀ *
      metric P g i (d.c.toFun x) * jacobian d.c.toFun x := by
    unfold jacobian
    rw [ef.eq_of_nhds,ef.fderiv_eq]
    exact overlap_metric P g i j (rep.1 hx)
  refine Eq.trans ?_ (contraction_change G (hp j (inside _ (d.subV hx))) me
    (fun k => value (b i k) (d.c.toFun x)) (fun k => w k (d.c.toFun x)))
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [ex k,vx l]
  apply congrArg (fun q => (metric P g j x)⁻¹ k l * q)
  exact G.invariant _ tx _ (G.lie.sum_mem fun s _ => G.lie.smul_mem _ (bx s))
    _ (G.lie.sum_mem fun t _ => G.lie.smul_mem _ (wx t))

private lemma transfer_density (g : RiemannianMetric M) (i j : Fin P.n)
    {D : Set X} (hd : MeasurableSet D) (hs : D ⊆ domain (P.patch i) (P.patch j))
    (F : X → ℝ) :
    let f := (P.patch i).coord ∘ (P.patch j).param
    IntegrableOn (fun y => Real.sqrt (metric P g i y).det * F y) (f '' D) ↔
      IntegrableOn (fun x => Real.sqrt (metric P g j x).det * F (f x)) D := by
  let f := (P.patch i).coord ∘ (P.patch j).param
  have hf : ∀ x ∈ D, HasFDerivWithinAt f (fderiv ℝ f x) D x := by
    intro x hx
    exact (((change_smooth (P.patch i) (P.patch j)).contDiffAt
      ((dom_open _ _).mem_nhds (hs hx))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  dsimp only
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hd hf
    ((change_left _ _).injOn.mono hs)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hd] with x hx
  dsimp only [f]
  rw [overlap_density P g i j (hs hx),smul_eq_mul,mul_assoc]


private def residual (g : RiemannianMetric M) (a b : Forms P) (z : Data P)
    (i : Fin P.n) (φ : X → Mat r) (x : X) :=
  pairingAt P g b i (covTest (a i) φ) x - G.inner (readData P z i x) (φ x)

private lemma restrict_weak (g : RiemannianMetric M) (a b : Forms P) (z : Data P)
    (hz : Adjoint P g a b z) (i : Fin P.n) {φ : X → Mat r}
    (ht : GaugeSpaces.Test Ω G φ) {D : Set X} (h1 : tsupport φ ⊆ D) (h2 : D ⊆ (Ω : Set X)) :
    (∫ x in D, Real.sqrt (metric P g i x).det * residual P g a b z i φ x) = 0 := by
  refine Eq.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    Ω.isOpen.measurableSet h2 ?_).symm (hz i φ ht).2
  intro x hx
  have hn : x ∉ tsupport φ := fun h => hx.2 (h1 h)
  have hd : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport (fderiv ℝ φ) from fun h => hn (tsupport_fderiv_subset ℝ h))
  simp [residual,pairingAt,covTest,dTest_eq φ (smooth_test ht),hd,
    image_eq_zero_of_notMem_tsupport hn]

private lemma overlap_detect (g : RiemannianMetric M)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (z : Data P) (hz : Adjoint P g a b z)
    (hl : ∀ i, ∀ᵐ x ∂μ, readData P z i x ∈ G.lie)
    (i j : Fin P.n) (d : Overlap Ω p G) (hd : d ∈ P.pieces i j) (v : G.lie) :
    ∀ᵐ x ∂volume.restrict (d.V : Set X), Real.sqrt (metric P g j x).det *
      G.inner ((value d.t x)ᴴ * readData P z i (d.c.toFun x) * value d.t x -
        readData P z j x) v.val = 0 := by
  apply scalar_detect d.V
  intro c hc hk hs
  let φ := fun x => c x • v.val
  have ht : GaugeSpaces.Test Ω G φ := test_scalar v c hc hk (hs.trans d.subV)
  have sub : tsupport φ ⊆ (d.V : Set X) :=
    (tsupport_smul_subset_left c (fun _ : X => v.val)).trans hs
  have rep := P.valid i j d hd
  let f := (P.patch i).coord ∘ (P.patch j).param
  obtain ⟨ψ,hψ,sψ,eψ⟩ := push_test _ _ ht (sub.trans rep.1)
  have him : f '' (d.V : Set X) ⊆ (Ω : Set X) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (change_maps _ _ (rep.1 hx)).1
  have hi := restrict_weak P g a b z hz i hψ (sψ.trans (image_mono sub)) him
  rw [overlap_integral P g i j d.V.isOpen.measurableSet rep.1] at hi
  have hj := restrict_weak P g a b z hz j ht sub d.subV
  have ii := (transfer_density P g i j d.V.isOpen.measurableSet rep.1
    (residual P g a b z i ψ)).mp ((hz i ψ hψ).1.mono_set him)
  have ij : IntegrableOn (fun x => Real.sqrt (metric P g j x).det *
      residual P g a b z j φ x) (d.V : Set X) := (hz j φ ht).1.mono_set d.subV
  have hv := cov_transform d rep _ _ (ha.2 i j d hd) hψ ht eψ
  have he := pairing_transform P g hp a b ha hb i j d hd _ _
    ((ha.1 i).mono fun _ h k => test_lie _ hψ h k) hv
  have diff := integral_sub ij ii
  rw [hj,hi,sub_self] at diff
  suffices ∀ (F H : X → ℝ), IntegrableOn F (d.V : Set X) → (∫ x in (d.V : Set X), F x) = 0 →
      F =ᵐ[volume.restrict (d.V : Set X)] H → vanishes d.V H by
    refine this _ _ (ij.sub ii) diff ?_
    filter_upwards [he,rep.2.2,d.group,ae_restrict_mem d.V.isOpen.measurableSet,
      d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hl i))] with x hx tx gx hV lx
    have ef : d.c.toFun x = f x := rep.2.1 hV
    have xt : (value d.t x)ᴴ * ψ (d.c.toFun x) * value d.t x = φ x := by
      rw [mul_assoc,ef,tx.1]
      have e : ψ (f x) * transition (P.patch i) (P.patch j) x =
          transition (P.patch i) (P.patch j) x * φ x := eψ _ (rep.1 hV)
      rw [e,← mul_assoc,(G.unitary _ (tx.1 ▸ gx)).1,one_mul]
    have eg := G.invariant _ gx _ lx _ (hψ.2.2.1 (d.c.toFun x))
    rw [xt] at eg
    change Real.sqrt _ * residual P g a b z j φ x -
      Real.sqrt _ * residual P g a b z i ψ (f x) = _
    unfold residual
    rw [← ef,hx,← eg]
    simp only [φ,map_sub,LinearMap.sub_apply,map_smul,smul_eq_mul]
    ring
  intro F H hF h0 e
  exact ⟨hF.congr e,(integral_congr_ae e.symm).trans h0⟩

/-- Scalar test functions times a Lie basis detect equality on an overlap. -/
theorem adjoint_overlap (g : RiemannianMetric M)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (z : Data P) (hz : Adjoint P g a b z)
    (hl : ∀ i, ∀ᵐ x ∂μ, readData P z i x ∈ G.lie)
    (i j : Fin P.n) (d : Overlap Ω p G) (hd : d ∈ P.pieces i j) :
    ∀ᵐ x ∂volume.restrict (d.V : Set X),
      readData P z i (d.c.toFun x) * value d.t x = value d.t x * readData P z j x := by
  let e := Module.finBasis ℝ G.lie
  have h := ae_all_iff.mpr (fun l => overlap_detect P g hp a b ha hb z hz hl i j d hd (e l))
  filter_upwards [h,d.group,ae_restrict_mem d.V.isOpen.measurableSet,
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hl i)),
    ae_restrict_of_ae_restrict_of_subset d.subV (hl j)] with x he ht hx hi hj
  let T := value d.t x
  let v := Tᴴ * readData P z i (d.c.toFun x) * T - readData P z j x
  have hv : v ∈ G.lie := G.lie.sub_mem (conjugate_mem G ht hi) hj
  have hn := (Real.sqrt_pos.mpr (hp j (inside _ (d.subV hx))).det_pos).ne'
  have zero : (G.inner v).comp G.lie.subtype = 0 := by
    apply e.ext
    intro l
    exact (mul_eq_zero.mp (he l)).resolve_left hn
  have eq : v = 0 := by
    by_contra hne
    exact (G.positive v hv hne).ne' (LinearMap.congr_fun zero ⟨v,hv⟩)
  have q := congrArg (fun m => T * m) (sub_eq_zero.mp eq)
  simpa only [← mul_assoc,T,(G.unitary _ ht).2,one_mul] using q


private def compatibleOutput (z : Data P) :=
  ∀ i j, ∀ d ∈ P.pieces i j, ∀ᵐ x ∂volume.restrict (d.V : Set X),
    readData P z i (d.c.toFun x) * value d.t x = value d.t x * readData P z j x

 
private def flux (g : RiemannianMetric M) (b : Forms P) (z : Data P) (u : Maps P)
    (i : Fin P.n) (c : X → ℝ) (x : X) :=
  (∑ j, ∑ k, (metric P g i x)⁻¹ j k * (fderiv ℝ c x (coordinateVector 4 k) *
    G.inner (value (b i j) x) (value (u i) x))) -
    c x * G.inner (readData P z i x) (value (u i) x)

private def localScalar (i : Fin P.n) (c : M → ℝ) := c ∘ (P.patch i).param

private lemma localScalar_smooth {c : M → ℝ} (hc : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ c)
    (i : Fin P.n) : ContDiffOn ℝ ∞ (localScalar P i c) Ω :=
  (hc.comp_contMDiffOn ((P.patch i).smooth.mono (inside _))).contDiffOn

private lemma flux_change (g : RiemannianMetric M)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (z : Data P) (hz : compatibleOutput P z)
    (hl : ∀ i, ∀ᵐ x ∂μ, readData P z i x ∈ G.lie)
    (u : Maps P) (hu : LogSection P u)
    {c : M → ℝ} (hc : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ c)
    (i j : Fin P.n) :
    ∀ᵐ x ∂volume.restrict (domain (P.patch i) (P.patch j)),
      flux P g b z u j (localScalar P j c) x =
      flux P g b z u i (localScalar P i c) ((P.patch i).coord ((P.patch j).param x)) := by
  let w := fun (l : Fin P.n) (k : I) (x : X) =>
    fderiv ℝ (localScalar P l c) x (coordinateVector 4 k) • value (u l) x
  have hw : ∀ᵐ x ∂μ, ∀ k, w i k x ∈ G.lie :=
    (hu.1 i).mono fun _ h _ => G.lie.smul_mem _ h
  apply ae_restrict_of_ae_restrict_of_subset
    (show domain (P.patch i) (P.patch j) ⊆ ⋃ d ∈ P.pieces i j, (d.V : Set X)
      from fun x hx => by
        obtain ⟨d,hd,hx⟩ := P.covers i j x hx
        exact mem_iUnion₂.mpr ⟨d,hd,hx⟩)
  apply (ae_restrict_biUnion_iff _ (P.countable i j) _).mpr
  intro d hd
  have rep := P.valid i j d hd
  have hv : ∀ᵐ x ∂volume.restrict (d.V : Set X), ∀ k,
      w j k x = (value d.t x)ᴴ * d.pull (w i) k x * value d.t x := by
    filter_upwards [hu.2 i j d hd,d.group,ae_restrict_mem d.V.isOpen.measurableSet]
      with x ex tx hx
    have ef : localScalar P j c =ᶠ[𝓝 x] localScalar P i c ∘ d.c.toFun := by
      filter_upwards [d.V.isOpen.mem_nhds hx] with y hy
      simp only [localScalar,Function.comp_apply,rep.2.1 hy,
        (P.patch i).right (region_sub _ (rep.1 hy).2)]
    have df : DifferentiableAt ℝ d.c.toFun x :=
      ((((change_smooth _ _).mono rep.1).congr rep.2.1).contDiffAt
        (d.V.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have ds := ((localScalar_smooth P hc i).contDiffAt
      (Ω.isOpen.mem_nhds (d.subU (d.c.mapsTo hx)))).differentiableAt (by simp)
    intro k
    have ec := chain_sum df ds k
    rw [← ef.fderiv_eq] at ec
    simp only [w,Overlap.pull,ec,jacobian,Matrix.of_apply,chartDerivative,smul_smul,
      Finset.sum_smul,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul]
    simp only [mul_assoc,ex]
    simp only [← mul_assoc,(G.unitary _ tx).1,one_mul,smul_eq_mul]
  have e := pairing_transform P g hp a b ha hb i j d hd (w i) (w j) hw hv
  filter_upwards [e,hu.2 i j d hd,hz i j d hd,d.group,
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hl i)),
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (hu.1 i)),
    ae_restrict_mem d.V.isOpen.measurableSet] with x ep eu ez tx lx ux hx
  have eg := G.invariant _ tx _ lx _ ux
  rw [mul_assoc,ez,← mul_assoc,(G.unitary _ tx).1,one_mul,
    mul_assoc,eu,← mul_assoc,(G.unitary _ tx).1,one_mul] at eg
  have ec : localScalar P i c (d.c.toFun x) = localScalar P j c x := by
    simp only [localScalar,Function.comp_apply,rep.2.1 hx,
      (P.patch i).right (region_sub _ (rep.1 hx).2)]
  have ex : d.c.toFun x = (P.patch i).coord ((P.patch j).param x) := rep.2.1 hx
  rw [← ex]
  unfold flux
  simp only [pairingAt,w,map_smul,smul_eq_mul] at ep
  rw [ep,ec,eg]


/-- The part of chart i on which j is the first chart covering the point. -/
private def pieceSet (i j : Fin P.n) :=
  {x ∈ domain (P.patch j) (P.patch i) | ∀ k < j,
    (P.patch i).param x ∉ (P.patch k).region}

private lemma piece_meas (i j : Fin P.n) : MeasurableSet (pieceSet P i j) := by
  have eq : pieceSet P i j = domain (P.patch j) (P.patch i) \
      ⋃ k < j, domain (P.patch k) (P.patch i) := by
    ext x
    simp only [pieceSet,mem_ofPred_eq,Set.mem_sdiff,mem_iUnion,not_exists]
    exact ⟨fun h => ⟨h.1,fun k hk ht => h.2 k hk ht.2⟩,
      fun h => ⟨h.1,fun k hk ht => h.2 k hk ⟨h.1.1,ht⟩⟩⟩
  rw [eq]
  exact (dom_open _ _).measurableSet.diff
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => (dom_open _ _).measurableSet)

private lemma piece_union (i : Fin P.n) : ⋃ j, pieceSet P i j = (Ω : Set X) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact hj.1.1
  intro hx
  let S := {j : Fin P.n | (P.patch i).param x ∈ (P.patch j).region}
  have hS : S.Nonempty := P.cover _
  obtain ⟨j,hj,hmin⟩ := Set.exists_min_image S id (Set.toFinite S) hS
  exact mem_iUnion.mpr ⟨j,⟨hx,hj⟩,fun k hk h => (not_le.mpr hk) (hmin k h)⟩

private lemma piece_self (i : Fin P.n) : pieceSet P i i =
    {x ∈ (Ω : Set X) | ∀ k < i, (P.patch i).param x ∉ (P.patch k).region} := by
  ext x
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,x,h.1,rfl⟩,h.2⟩⟩

private lemma piece_image (i j : Fin P.n) :
    ((P.patch i).coord ∘ (P.patch j).param) ''
      (pieceSet P j j ∩ domain (P.patch i) (P.patch j)) = pieceSet P i j := by
  let A := P.patch i
  let B' := P.patch j
  ext y
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    refine ⟨change_maps A B' h,fun k hk => ?_⟩
    rw [Function.comp_apply,A.right (region_sub A h.2)]
    exact hx.2 k hk
  intro hy
  have hh := change_maps B' A hy.1
  refine ⟨B'.coord (A.param y),⟨?_,hh⟩,change_left B' A hy.1⟩
  rw [piece_self]
  refine ⟨hh.1,fun k hk => ?_⟩
  change B'.param (B'.coord (A.param y)) ∉ _
  rw [B'.right (region_sub B' hy.1.2)]
  exact hy.2 k hk

private lemma sum_pieces (i : Fin P.n) (F : X → ℝ) (hi : IntegrableOn F Ω) :
    (∫ x in (Ω : Set X), F x) = ∑ j, ∫ x in pieceSet P i j, F x := by
  refine (congrArg (fun D : Set X => ∫ x in D, F x) (piece_union P i).symm).trans ?_
  refine integral_iUnion_fintype (piece_meas P i) ?_ fun j => hi.mono_set fun x hx => hx.1.1
  intro j k hjk
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rcases lt_or_gt_of_ne hjk with h|h
  · exact hy.2 j h hx.1.2
  · exact hx.2 k h hy.1.2

/-- Reexpress one chart integral on the chart selected by the first-cover convention. -/
private lemma move_piece (g : RiemannianMetric M) (i j : Fin P.n)
    (F H : X → ℝ)
    (hi : IntegrableOn (fun x => Real.sqrt (metric P g i x).det * F x) Ω)
    (he : ∀ᵐ x ∂volume.restrict (domain (P.patch i) (P.patch j)),
      H x = F ((P.patch i).coord ((P.patch j).param x)))
    (hz : ∀ x ∈ (Ω : Set X), (P.patch j).param x ∉ (P.patch i).region → H x = 0) :
    IntegrableOn (fun x => Real.sqrt (metric P g j x).det * H x) (pieceSet P j j) ∧
    (∫ x in pieceSet P i j, Real.sqrt (metric P g i x).det * F x) =
      ∫ x in pieceSet P j j, Real.sqrt (metric P g j x).det * H x := by
  let D := pieceSet P j j ∩ domain (P.patch i) (P.patch j)
  have hd : MeasurableSet D := (piece_meas P j j).inter (dom_open _ _).measurableSet
  have sub : D ⊆ domain (P.patch i) (P.patch j) := inter_subset_right
  have eq : (fun x => Real.sqrt (metric P g j x).det * H x) =ᵐ[volume.restrict D]
      (fun x => Real.sqrt (metric P g j x).det * F (((P.patch i).coord ∘ (P.patch j).param) x)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub he] with x hx
    rw [hx,Function.comp_apply]
  have zero : ∀ x ∈ pieceSet P j j \ D, Real.sqrt (metric P g j x).det * H x = 0 := by
    intro x hx
    have ho := hx.1.1.1
    rw [hz x ho (fun h => hx.2 ⟨hx.1,ho,h⟩),mul_zero]
  constructor
  · refine IntegrableOn.of_forall_sdiff_eq_zero ?_ (piece_meas P j j) zero
    refine (integrable_congr eq).mpr ((transfer_density P g i j hd sub F).mp ?_)
    rw [show ((P.patch i).coord ∘ (P.patch j).param) '' D = _ from piece_image P i j]
    exact hi.mono_set fun _ h => h.1.1
  · rw [← piece_image P i j,overlap_integral P g i j hd sub F]
    exact (integral_congr_ae eq.symm).trans
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (piece_meas P j j) inter_subset_left zero).symm


open private coord_mem from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
private lemma cutoff_exists (hcM : Closed M) (i : Fin P.n)
    {c : M → ℝ} (hc : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ c)
    (hs : tsupport c ⊆ (P.patch i).region) :
    ∃ w : X → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      tsupport w ⊆ (Ω : Set X) ∧ EqOn w (localScalar P i c) Ω := by
  let := hcM.1
  have hk := (isClosed_tsupport c).isCompact.image_of_continuousOn
    ((P.patch i).inverse.continuousOn.mono (hs.trans (region_sub _)))
  have sub : (P.patch i).coord '' tsupport c ⊆ (Ω : Set X) := by
    rintro _ ⟨y,hy,rfl⟩
    exact coord_mem _ (hs hy)
  obtain ⟨w,hw,kw,sw,eq⟩ := extend_smooth Ω.isOpen hk sub (localScalar_smooth P hc i) (by
    intro x hx hn
    change c ((P.patch i).param x) = 0
    exact image_eq_zero_of_notMem_tsupport (show (P.patch i).param x ∉ tsupport c from
      fun h => hn ⟨_,h,(P.patch i).left (inside _ hx)⟩))
  exact ⟨w,hw,kw,sw.trans sub,eq⟩

private lemma flux_zero (g : RiemannianMetric M) (b : Forms P) (z : Data P) (u : Maps P)
    (i j : Fin P.n) {c : M → ℝ} (hs : tsupport c ⊆ (P.patch i).region)
    (x : X) (hx : x ∈ (Ω : Set X)) (hn : (P.patch j).param x ∉ (P.patch i).region) :
    flux P g b z u j (localScalar P j c) x = 0 := by
  have eq : localScalar P j c =ᶠ[𝓝 x] fun _ => 0 := by
    have h := (P.patch j).smooth.continuousOn.continuousAt
      ((P.patch j).openD.mem_nhds (inside _ hx))
    filter_upwards [h ((isClosed_tsupport c).isOpen_compl.mem_nhds
      (show (P.patch j).param x ∉ tsupport c from fun h => hn (hs h)))] with y hy
    change c ((P.patch j).param y) = 0
    exact image_eq_zero_of_notMem_tsupport (show (P.patch j).param y ∉ tsupport c from hy)
  simp [flux,eq.eq_of_nhds,eq.fderiv_eq]

private lemma flux_sum (g : RiemannianMetric M) (b : Forms P) (z : Data P) (u : Maps P)
    (χ : SmoothPartitionOfUnity (Fin P.n) M.model M univ)
    (j : Fin P.n) (x : X) (hx : x ∈ (Ω : Set X)) :
    (∑ i, flux P g b z u j (localScalar P j (χ i)) x) =
      -G.inner (readData P z j x) (value (u j) x) := by
  let c := fun i => localScalar P j (χ i)
  have eq : (fun y => ∑ i, c i y) = fun _ => (1 : ℝ) := by
    funext y
    simpa only [c,localScalar,Function.comp_apply,finsum_eq_sum_of_fintype] using χ.sum_eq_one
      (show (P.patch j).param y ∈ univ from trivial)
  have hd (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (c i) x :=
    ((localScalar_smooth P (χ i).contMDiff j).contDiffAt
      (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have de (k : I) : ∑ i, fderiv ℝ (c i) x (coordinateVector 4 k) = 0 := by
    have h := fderiv_fun_sum hd
    rw [eq,fderiv_fun_const] at h
    simpa using
      (DFunLike.congr_fun h (coordinateVector 4 k)).symm
  unfold flux
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,show (∑ i, localScalar P j (χ i) x) = 1 from congrFun eq x,
    one_mul,Finset.sum_comm]
  suffices ∀ l : I, (∑ i, ∑ k, (metric P g j x)⁻¹ l k *
      (fderiv ℝ (c i) x (coordinateVector 4 k) *
      G.inner (value (b j l) x) (value (u j) x))) = 0 by
    rw [Finset.sum_eq_zero (fun l _ => this l),zero_sub]
  intro l
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum,← Finset.sum_mul,de,zero_mul,mul_zero]


private lemma partition_cancel (g : RiemannianMetric M) (b : Forms P) (z : Data P) (u : Maps P)
    (χ : SmoothPartitionOfUnity (Fin P.n) M.model M univ)
    (hχ : χ.IsSubordinate (fun i => (P.patch i).region))
    (hv : ∀ i, vanishes Ω (fun x => Real.sqrt (metric P g i x).det *
      flux P g b z u i (localScalar P i (χ i)) x))
    (he : ∀ i j, ∀ᵐ x ∂volume.restrict (domain (P.patch i) (P.patch j)),
      flux P g b z u j (localScalar P j (χ i)) x =
      flux P g b z u i (localScalar P i (χ i)) ((P.patch i).coord ((P.patch j).param x))) :
    (∑ j, ∫ x in pieceSet P j j,
      Real.sqrt (metric P g j x).det * G.inner (readData P z j x) (value (u j) x)) = 0 := by
  let H := fun i j x => Real.sqrt (metric P g j x).det *
    flux P g b z u j (localScalar P j (χ i)) x
  have move (i j) : IntegrableOn (H i j) (pieceSet P j j) ∧
      (∫ x in pieceSet P i j, H i i x) = ∫ x in pieceSet P j j, H i j x :=
    move_piece P g i j _ _ (hv i).1 (he i j) (flux_zero P g b z u i j (hχ i))
  have row (i) : (∑ j, ∫ x in pieceSet P j j, H i j x) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => (move i j).2.symm) ?_
    exact (sum_pieces P i (H i i) (hv i).1).symm.trans (hv i).2
  have col (j) : (∑ i, ∫ x in pieceSet P j j, H i j x) =
      -(∫ x in pieceSet P j j, Real.sqrt (metric P g j x).det *
        G.inner (readData P z j x) (value (u j) x)) := by
    rw [← integral_finsetSum _ (fun i _ => (move i j).1),← integral_neg]
    refine setIntegral_congr_fun (piece_meas P j j) ?_
    intro x hx
    simp only [H,← Finset.mul_sum,flux_sum P g b z u χ j x hx.1.1,mul_neg]
  have eq : (∑ j, ∑ i, ∫ x in pieceSet P j j, H i j x) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => row i
  simp_rw [col, Finset.sum_neg_distrib, neg_eq_zero] at eq
  exact eq

theorem adjoint_perp {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hcM : Closed M)
    (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (A : ASD.Loc M r 1) (hA : ASD.AntiSelfDual B g o dim A)
    (hq : 2 < q) (h4 : q < 4) (P : Presentation B q)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Background P A a) (hb : Connections P.pieces (a+b))
    (z : Data P) (hz : Adjoint P g a b z)
    (hl : ∀ i, ∀ᵐ x ∂μ, readData P z i x ∈ G.lie) :
    Perp P g a (readData P z) := by
  intro u hu hpar
  let := hcM.1
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun i => (P.patch i).region) P.opened (fun x _ => mem_iUnion.mpr (P.cover x))
  have ho : compatibleOutput P z := adjoint_overlap P g hp a b ha.1 hb z hz hl
  have hv (i) : vanishes Ω (fun x => Real.sqrt (metric P g i x).det *
      flux P g b z u i (localScalar P i (χ i)) x) := by
    obtain ⟨w,hw,kw,sw,ew⟩ := cutoff_exists P hcM i (χ i).contMDiff (hχ i)
    have h : vanishes Ω (fun x => Real.sqrt (metric P g i x).det * flux P g b z u i w x) :=
      parallel_local_integral hcM g o dim A hA hq h4 P a b ha z hz u hu hpar i w hw kw sw
    have eq : (fun x => Real.sqrt (metric P g i x).det * flux P g b z u i w x) =ᵐ[μ]
        (fun x => Real.sqrt (metric P g i x).det * flux P g b z u i (localScalar P i (χ i)) x) := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have e := ew.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)
      simp only [flux,e.eq_of_nhds,e.fderiv_eq]
    exact ⟨h.1.congr eq,(integral_congr_ae eq.symm).trans h.2⟩
  simpa only [piece_self] using partition_cancel P g b z u χ hχ hv
    (fun i j => flux_change P g hp a b ha.1 hb z ho hl u hu (χ i).contMDiff i j)

theorem adjoint_exists : adjointExistsStatement := by
  intro M hM r G B g o dim A hA q hq1 hq h4 P a ha hm hp C Y _ _ hC hY
  obtain ⟨S,hS⟩ := adjoint_on_charts P g hm hp A hA.1 a ha C hC
  have mem (b : C) : S b ∈ Y := by
    obtain ⟨hz,_,hl⟩ := hS b
    have hb := (hC b.val).mp b.property
    exact (hY _).mpr ⟨hl,adjoint_overlap P g hp a b.val ha.1 hb _ hz hl,
      adjoint_perp hM g o dim A hA hq h4 P hp a b.val ha hb _ hz hl⟩
  exact ⟨S.codRestrict Y mem,fun b => (hS b).1⟩

end IndexGeometry.GEO12.ASDSlice
