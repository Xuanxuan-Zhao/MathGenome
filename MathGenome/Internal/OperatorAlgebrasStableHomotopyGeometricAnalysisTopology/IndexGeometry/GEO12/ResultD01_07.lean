import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinCFormula
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_07
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Leading
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SupertraceDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_05
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParallelFrames
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.D01_07
open Geometry Spin Heat SupertraceDensity C05_05 MeasureTheory Filter Set
open scoped Topology
attribute [local instance] C05_05.meas
set_option maxHeartbeats 800000

private lemma norm_le_norm_add_dist (x y : ℂ) : ‖x‖ ≤ ‖y‖ + dist x y := by
  simpa [add_comm] using dist_triangle x y 0

private lemma integrate_limit {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {F : ℝ → X → ℂ} {f : X → ℂ} {z : ℂ}
    (hu : TendstoUniformly F f (𝓝[>] (0 : ℝ)))
    (hi : ∀ t, 0 < t → Integrable (F t) ν)
    (hz : ∀ t, 0 < t → z = ∫ x, F t x ∂ν) :
    Integrable f ν ∧ z = ∫ x, f x ∂ν := by
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have near := Metric.tendstoUniformly_iff.mp hu 1 one_pos
  obtain ⟨s,hs,h⟩ := (pos.and near).exists
  have hm : AEStronglyMeasurable f ν := by
    let U := fun t : ℝ => if 0 < t then F t else F s
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (f := U)
    · intro t
      unfold U
      split
      · exact (hi t ‹_›).aestronglyMeasurable
      · exact (hi s hs).aestronglyMeasurable
    · exact ae_of_all _ fun x => (hu.tendsto_at x).congr'
        (pos.mono fun t ht => by simp [U, ht])
  have hf : Integrable f ν := by
    apply ((hi s hs).norm.add (integrable_const (1 : ℝ))).mono' hm
    refine ae_of_all _ fun x => ?_
    exact (norm_le_norm_add_dist (f x) (F s x)).trans (add_le_add_right (h x).le _)
  refine ⟨hf, tendsto_nhds_unique (tendsto_const_nhds.congr' (pos.mono hz)) ?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ + 1)
    (pos.mono fun t ht => (hi t ht).aestronglyMeasurable) _ (hf.norm.add (integrable_const _))
    (ae_of_all _ (hu.tendsto_at))
  filter_upwards [near] with t ht
  exact ae_of_all _ fun x => (norm_le_norm_add_dist (F t x) (f x)).trans
    (add_le_add_right (by rw [dist_comm]; exact (ht x).le) _)

open Heat.Spectrum Heat.C03_01
open private basisDense multiplier from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_05

variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
  {C : CliffordModule g E} (G : Grading C) {m r : ℕ}

private def Realized (ρ : M → ℂ) (μ : Volume g) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (j : E.sections →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H) (K : Kernel E),
    Coordinates C μ j ∧ Spectral C j T K ∧
    TendstoUniformly (fun t p => supertrace G p (K t p p))
      ρ (𝓝[>] (0 : ℝ))

private lemma positive_dim (hd : M.dim = 2*m) (B : ∀ p, LocalSpin G m r p)
    (μ : Volume g) (hp : 1 ≤ M.dim) : Realized G (fun p => density (B p).Q (B p).s) μ := by
  classical
  let A := diracData C hp
  obtain ⟨P⟩ := Sobolev.Scale.partition_exists C.closed E
  obtain ⟨H,n,i,cH,⟨Q⟩⟩ := existsPresentation A μ
  obtain ⟨⟨a,ha⟩,hb⟩ := exists_basis A
  obtain ⟨ι,hι,b,e,φ,hdg,hr,hfin,hest⟩ := hb μ P Q
  obtain ⟨W⟩ := exists_resolution Q P
  have est := hest a ha
  obtain ⟨T,ht⟩ := dynamics b e est.1 (est.2.1 (M.dim+1) (by omega))
  let K := seriesKernel e A est
  have rep (f : E.sections) : Represents A μ f.val (Q.dist (W.j f)).val :=
    smoothRep f ((W.regular f _).mpr rfl)
  have hφ (l) : W.j (φ l) = b l := (W.regular _ _).mp (hr l).1.2.2
  have dj : DenseRange W.j := by
    apply (basisDense b).mono
    change (Submodule.span ℂ (Set.range b) : Set H) ⊆ (W.j.range : Set H)
    exact Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩; exact ⟨φ l,hφ l⟩)
  have hc : Coordinates C μ W.j :=
    ⟨W.inj,dj,fun f v => Q.inner _ _ _ _ (rep f) (rep v)⟩
  have heig (l) : dirac C (dirac C (φ l).val) = (e l : ℂ) • (φ l).val := by
    refine Eq.trans ?_ (hr l).2
    exact funext fun x => (diracData_L C hp _ isOpen_univ _ (φ l).property x (mem_univ x)).symm
  refine ⟨H,n,i,cH,W.j,T,K,hc,⟨ι,hι,b,e,φ,fun l => ⟨hφ l,heig l⟩,
    fun z => (hfin z).subset (fun l hl => le_of_eq hl),?_⟩,?_⟩
  · intro t ht'
    refine ⟨?_,multiplier b _ _ (ht.1 t ht'.le).2,?_⟩
    · simpa only [Complex.norm_of_nonneg (Real.exp_pos _).le] using
        (ht.2.2.2.2 t ht').2.1.summable.norm
    · intro x y v F
      simpa only [term,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,smul_eq_mul,
        mul_assoc] using! kernelWeak e A est ht' x y v F
  · have hk := Heat.C03_01.action b e W hdg (fun l => (hr l).1) ha est ht
    have he := evolution b e W hdg (fun l => (hr l).1) ha est ht
    obtain ⟨c,δ,_,hδ,hbnd⟩ := SupertraceDensity.uniform A C G rfl
      (diracData_L C hp) hd B μ Q T K hk he
    have lim : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Ioc_mem_nhdsGT hδ, lim (gt_mem_nhds hε)] with t ht hlt p
    rw [dist_comm,dist_eq_norm]
    exact (hbnd t ht p).trans_lt hlt

private lemma zero_volume (hd : M.dim = 0) [Finite M] (μ : Volume g) :
    μ.ν.μ = Measure.count := by
  classical
  have : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  have : BorelSpace M := ⟨rfl⟩
  apply Measure.ext_of_singleton
  intro x
  have hx : x ∈ (Sobolev.chart x).source := mem_extChartAt_source x
  have hs : (Sobolev.chart x).source = {x} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hx, fun y hy => (Sobolev.chart x).injOn hy hx (Subsingleton.elim _ _)⟩
  have ht : (Sobolev.chart x).target = univ := eq_univ_of_forall fun y =>
    (Subsingleton.elim (Sobolev.chart x x) y) ▸ (Sobolev.chart x).map_source hx
  have hv : volume (univ : Set (Sobolev.X M)) = 1 := by
    simpa using volume_pi_pi (fun _ : Fin M.dim => (univ : Set ℝ))
  have h := congrArg (fun ν : Measure (Sobolev.X M) => ν univ) (μ.ν.formula x)
  have hm : Measurable (Sobolev.chart x) := measurable_of_countable _
  simp only [Measure.map_apply hm MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,hs,ht,Measure.restrict_univ,
    Sobolev.rho,μ.value,volumeDensity,Matrix.det_isEmpty,LinearMap.det_eq_one_of_subsingleton] at h
  simpa [hv,Measure.count_singleton] using h

open private fiberCore from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParallelFrames

private lemma fiberUnitary (h : E.Metric) (x : M) :
    ∃ f : E.fiber x ≃ₗ[ℂ] (Fin E.rank → ℂ), ∀ v w,
      h.h x v w = ∑ i, f v i * star (f w i) := by
  let c := fiberCore h x
  let : NormedAddCommGroup (E.fiber x) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (E.fiber x) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (E.fiber x))
  have : FiniteDimensional ℂ (E.fiber x) := (E.coord x x).symm.finiteDimensional
  have hr : Module.finrank ℂ (E.fiber x) = E.rank := by
    rw [(E.coord x x).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  let b := (stdOrthonormalBasis ℂ (E.fiber x)).reindex (finCongr hr)
  refine ⟨b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _), fun v w => ?_⟩
  change inner ℂ w v = _
  rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

private lemma twistTrace {S W : SmoothBundle M ℂ} {o : Orientation M} {b : Bool}
    (P : FrameLift g o b) (hd : M.dim = 0) (f : SpinCoordinates S)
    {C : CliffordModule g S} (G : Grading C) (hc : Chirality P f G.gamma)
    (a : TensorFrame S W E) (x : M) :
    LinearMap.trace ℂ _ (twistedGamma G a x) =
      (o.sign x (P.e x x) : ℂ) * W.rank := by
  have : FiniteDimensional ℂ (S.fiber x) := (f x x).symm.finiteDimensional
  have : FiniteDimensional ℂ (W.fiber x) := (W.coord x x).symm.finiteDimensional
  have hG : G.gamma x = (o.sign x (P.e x x) : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply (f x x).injective
    rw [hc.2 x x (P.covers x),LinearMap.smul_apply,LinearMap.id_apply,map_smul]
    have hv : volumeMatrix M.dim = 1 := by rw [hd]; simp [volumeMatrix]
    rw [hv,Matrix.one_mulVec]
  change LinearMap.trace ℂ _ ((a x).conj (TensorProduct.map (G.gamma x) LinearMap.id)) = _
  rw [LinearMap.trace_conj',LinearMap.trace_tensorProduct',hG,map_smul,
    LinearMap.trace_id,LinearMap.trace_id,(f x x).finrank_eq,(W.coord x x).finrank_eq]
  simp [Spinor,Word,hd]


private lemma zero_dimensional (hd : M.dim = 0)
    (μ : Volume g) (hv : C05_02.Volume g μ.ν) :
    Realized G (fun x => supertrace G x 1) μ := by
  classical
  let : CompactSpace M := C.closed.1
  have : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  have : DiscreteTopology M := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let c := chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x
    have hx : x ∈ c.source := mem_chart_source _ _
    have eq : c.source = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y hy => c.injOn hy hx (Subtype.ext (Subsingleton.elim _ _))⟩
    exact eq ▸ c.open_source
  have : Finite M := finite_of_compact_of_discrete
  let : Fintype M := Fintype.ofFinite _
  have : BorelSpace M := ⟨rfl⟩
  have hcount := zero_volume hd μ
  let I := Fin E.rank
  let H := EuclideanSpace ℂ (M × I)
  choose fr hfr using fiberUnitary C.h
  let j : E.sections →ₗ[ℂ] H :=
    { toFun := fun f => WithLp.toLp 2 fun a : M × I => fr a.1 (f.val a.1) a.2
      map_add' := by intro f v; ext a; simp; rfl
      map_smul' := by intro c f; ext a; simp; rfl }
  have sm (s : Sec E) : E.SectionOn univ s :=
    fun _ _ => contMDiff_of_discreteTopology.contMDiffOn
  have hj : Coordinates C μ j := by
    refine ⟨?_,Function.Surjective.denseRange ?_,?_⟩
    · intro f u eq
      apply Subtype.ext
      funext x
      apply (fr x).injective
      exact funext fun i => congrArg (fun z : H => z (x,i)) eq
    · intro z
      let f : Sec E := fun x => (fr x).symm fun i => z (x,i)
      refine ⟨⟨f,sm f⟩,?_⟩
      ext a
      simp [j,f]
    · intro f v
      have hu (x : M) : C.h.h x (f.val x) (v.val x) =
          ∑ i, fr x (f.val x) i * star (fr x (v.val x) i) := by
        exact hfr x _ _
      rw [Sobolev.l2Pair,Measure.restrict_univ,hcount,integral_count,
        EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]
      simp only [hu]
      rfl
  obtain ⟨K,hK⟩ := zeroKernel C hd μ j hj
  refine ⟨H,inferInstance,inferInstance,inferInstance,j,fun _ => 1,K,hj,hK,?_⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin] with t ht x
  have hid : K t x x = 1 := by
    apply LinearMap.ext
    intro v
    apply (fr x).injective
    funext i
    let F := (LinearMap.proj i).comp (fr x).toLinearMap
    let u : Sec E := Pi.single x v
    have h := (Spectral.zeroAction hd μ hv hj hK t ht ⟨u,sm u⟩ x F).2
    rw [hcount,integral_count,Finset.sum_eq_single x] at h
    · simpa [u,F] using h.symm
    · intro y _ hy
      simp [u,Pi.single_eq_of_ne hy]
    · simp
  rw [hid,dist_self]
  exact hε

private lemma integrateRealized {ρ : M → ℂ} (hd : Even M.dim)
    (μ : Volume g) (hv : C05_02.Volume g μ.ν) (hr : Realized G ρ μ) :
    FormulaAt G μ ρ := by
  obtain ⟨H,n,i,cH,j,T,K,hj,hk,hu⟩ := hr
  obtain ⟨D,J,R,hD,hJ,_,hp,hn,ht⟩ :=
    mckeanSinger G hd μ hv j hj T K hk
  have : IsFiniteMeasure μ.ν.μ := hv.1
  obtain ⟨hi,eq⟩ := integrate_limit (ν := μ.ν.μ) hu (fun t h => (ht t h).2.1)
    (fun t h => (ht t h).2.2.1.trans (ht t h).2.2.2)
  exact ⟨H,n,i,cH,j,T,K,hj,hk,hu,hi,D,J,hD,hJ,hp,hn,eq⟩

theorem localIndex : result := by
  intro M g E C G m r hd B μ hv
  apply integrateRealized G (ρ := fun p => density (B p).Q (B p).s) ⟨m,by omega⟩ μ hv
  ·
    by_cases h : M.dim = 0
    · have hm : m = 0 := by omega
      subst m
      have eq : (fun p => density (B p).Q (B p).s) = fun p => supertrace G p 1 :=
        funext fun p => ((SupertraceDensity.zero_dim G h).2 p (B p)).1.symm
      rw [eq]
      exact zero_dimensional G h μ hv
    exact positive_dim G hd B μ (by omega)

private lemma densityAtPoint {o : Orientation M} {b : Bool} {W : SmoothBundle M ℂ}
    (P : FrameLift g o b) (hd : M.dim = 2*0) (D : W.Connection)
    (F : ScalarCurv M) (x : M) :
    orientedDensity P hd D F x = (o.sign x (P.e x x) : ℂ) * W.rank := by
  have e : top 0 1 = 1 := by
    unfold top
    rw [ExteriorAlgebra.liftAlternating_one]
    change (Pi.basisFun ℂ (Fin 0)).det 0 = 1
    rw [Subsingleton.elim (0 : Fin 0 → Fin 0 → ℂ) (⇑(Pi.basisFun ℂ (Fin 0)))]
    exact Module.Basis.det_self _
  have en (n : ℕ) : top 0 (n : Getzler.Λ 0) = n := by
    simpa [e] using map_nsmul (top 0) n (1 : Getzler.Λ 0)
  simp [orientedDensity, ahat, en]

theorem twistedIndexZero : geometricResult 0 := by
  intro M g o b S W E P hd α F _ f C G _ _ _ _ hc h D a B J _ hj μ hv
  have eq : orientedDensity P hd D F = fun x => supertrace J x 1 := by
    funext x
    rw [densityAtPoint, supertrace, mul_one, hj, twistTrace P hd f G hc a]
  rw [eq]
  exact integrateRealized J hc.1 μ hv (zero_dimensional J hd μ hv)

open Getzler
open scoped Matrix.Norms.Elementwise

/-- A change of coefficient frame acts by a scalar matrix over the
exterior algebra. Cyclicity only needs central entries in that matrix. -/
private lemma traceChange {n : ℕ} (A B U V : FM n r)
    (hU : ∀ i j x, Commute (U i j) x) (hu : U * V = 1) (hv : V * U = 1)
    (h : U * A = B * U) (c : ℂ) (m : ℕ) :
    (∑ i, (∑ k ∈ Finset.range (m+1), ((Nat.factorial k : ℂ)⁻¹) • (c • A)^k) i i) =
    ∑ i, (∑ k ∈ Finset.range (m+1), ((Nat.factorial k : ℂ)⁻¹) • (c • B)^k) i i := by
  have cyc (Z : FM n r) : Matrix.trace (U * Z) = Matrix.trace (Z * U) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hU j i _).eq
  have sc : SemiconjBy U (c • A) (c • B) := by
    unfold SemiconjBy
    rw [Matrix.mul_smul, Matrix.smul_mul, h]
  have tr (k : ℕ) : Matrix.trace ((c • A)^k) = Matrix.trace ((c • B)^k) := by
    have z := cyc ((c • A)^k * V)
    rw [← Matrix.mul_assoc, (sc.pow_right k).eq, Matrix.mul_assoc, hu,
      Matrix.mul_one, Matrix.mul_assoc, hv, Matrix.mul_one] at z
    exact z.symm
  change Matrix.trace (∑ k ∈ Finset.range (m+1), ((Nat.factorial k : ℂ)⁻¹) • (c • A)^k) =
    Matrix.trace (∑ k ∈ Finset.range (m+1), ((Nat.factorial k : ℂ)⁻¹) • (c • B)^k)
  simp only [Matrix.trace_sum, Matrix.trace_smul, tr]

variable {o : Orientation M} {b : Bool} {W : SmoothBundle M ℂ}

/-- Curvature comparisons at the centre of a synchronous chart. The initial
tangent frame is P.e, while the coefficient frame may differ from W.coord. -/
structure Synchronous (P : FrameLift g o b) (hd : M.dim = 2*m)
    (D : W.Connection) (F : ScalarCurv M) (x : M) where
  model : LocalSpin G m W.rank x
  ordinary : ∀ i, model.s i = true
  tangent : ∀ (i j a d : Fin (2*m)),
    let e := fun k => P.e x x (Fin.cast hd.symm k)
    pd i (model.Q.LC j) 0 a d - pd j (model.Q.LC i) 0 a d =
      rm g x (e i) (e j) (e d) (e a)
  line : ∀ (i j : Fin (2*m)),
    let e := fun k => P.e x x (Fin.cast hd.symm k)
    pd i (model.Q.L j) 0 - pd j (model.Q.L i) 0 = F x (e i) (e j)
  U : FM (2*m) W.rank
  V : FM (2*m) W.rank
  central : ∀ i j z, Commute (U i j) z
  right_inv : U * V = 1
  left_inv : V * U = 1
  coeff :
    let e := fun k => P.e x x (Fin.cast hd.symm k)
    U * (Matrix.of fun a d => twoForm fun i j =>
      pd i (model.Q.W j) 0 a d - pd j (model.Q.W i) 0 a d) =
    (Matrix.of fun a d => twoForm fun i j =>
      Characteristic.bundleMatrix D x (e i) (e j) a d) * U

theorem synchronousDensity {P : FrameLift g o b} {hd : M.dim = 2*m}
    {D : W.Connection} {F : ScalarCurv M} {x : M}
    (B : Synchronous G P hd D F x) (hp : M.dim ≠ 0) :
    density B.model.Q B.model.s = orientedDensity P hd D F x := by
  have tr := traceChange _ _ _ _ B.central B.right_inv B.left_inv B.coeff
    Characteristic.normFactor m
  simp only [density, orientedDensity, P.oriented x x (P.covers x) hp,
    Complex.ofReal_one, one_mul, B.ordinary, ite_true, B.tangent, B.line, tr]

/-- The remaining geometric construction, separated from both heat analysis
and the comparison of exterior power series. -/
def HasSynchronousModels : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M} {b : Bool}
    {S W E : SmoothBundle M ℂ} (P : FrameLift g o b) (hd : M.dim = 2*m)
    (α : LocalForm M) (F : ScalarCurv M), Central P α F →
    ∀ (f : SpinCoordinates S) (C : CliffordModule g S) (G : Grading C),
    Associated P f → SpinMetric P f C.h → SpinAction P f C.c →
    SpinConnection P f α C.D → Chirality P f G.gamma →
    ∀ (h : W.Metric) (D : W.Connection) (a : TensorFrame S W E)
      (B : CliffordModule g E) (J : Grading B),
    Twist C h D a B.h B.D B.c → J.gamma = twistedGamma G a →
    ∀ (_ : Volume g) (x : M), Nonempty (Synchronous J P hd D F x)

theorem twistedIndexOfModels (models : HasSynchronousModels) : twistedResult := by
  intro m M g o b S W E P hd α F hF f C G ha hs hc hn hg h D a B J ht hj μ hv
  by_cases hm : m = 0
  · subst m
    exact twistedIndexZero P hd α F hF f C G ha hs hc hn hg h D a B J ht hj μ hv
  let Z := fun x => Classical.choice
    (models m (Nat.pos_of_ne_zero hm) P hd α F hF f C G ha hs hc hn hg h D a B J ht hj μ x)
  have eq : orientedDensity P hd D F = fun x => density (Z x).model.Q (Z x).model.s :=
    funext fun x => (synchronousDensity J (Z x) (by omega)).symm
  rw [eq]
  exact localIndex J hd (fun x => (Z x).model) μ hv


open Heat.Radial Heat.Radial.C0303

/-- A smooth radial trivialization by the central fiber, preserving the metric.
The connection vanishes along the Euler vector field. -/
theorem radialTrivialization (A : Data E) {δ : ℝ} (N : Normal A.g δ)
    (μ : Volume A.g) (y : M) :
    ∃ τ : ∀ x, E.fiber y →ₗ[ℂ] E.fiber x,
      τ y = LinearMap.id ∧
      (∀ w, E.SectionOn {x | tube A N x y} (fun x => τ x w)) ∧
      ∀ x (hx : tube A N x y), Function.Bijective (τ x) ∧
        (∀ v w, A.h.h x (τ x v) (τ x w) = A.h.h y v w) ∧
        ∀ v, covD A.D (fun z => τ z v) x (radialVector A N hx) = 0 := by
  obtain ⟨τ,hτ⟩ := transports_exists N
  obtain ⟨hi,hs,hp⟩ := radial_transport N hτ
  have smooth := coeff_section A N μ hs y
  refine ⟨fun x => τ x y, hi y, smooth, ?_⟩
  intro x hx
  let u := (N.e y).symm x
  let c := fun t : ℝ => N.e y (t • u)
  have h0 : c 0 = y := by simp [c,(normalGeometry A μ N).center]
  have h1 : c 1 = x := by simpa [c,u] using (N.e y).right_inv hx.1
  have par (v : E.fiber y) :
      parallelTransport A.D c 0 1 (τ (c 0) y v) (τ (c 1) y v) := by
    refine ⟨fun t => τ (c t) y v, ?_, rfl, rfl⟩
    rw [uIcc_of_le zero_le_one]
    exact hp y u hx.2 v
  have iso (v w : E.fiber y) : A.h.h x (τ x y v) (τ x y w) = A.h.h y v w := by
    have eq := transport_pair A (par v) (par w)
    rw [h0,h1,hi] at eq
    exact eq
  have bij := family_bijective (A := A) (hi y) h0 (hp y u hx.2)
  rw [h1] at bij
  refine ⟨bij, iso, ?_⟩
  have rad (h : tube A N (c 1) y) (v : E.fiber y) :
      covD A.D (fun z => τ z y v) (c 1) (radialVector A N h) = 0 := by
    rw [← velocity_one N hx.2 h]
    exact parallel_covD A (c := c) (tubeOpen N μ y) (smooth v) h (hp y u hx.2 v)
      (right_mem_Icc.mpr zero_le_one) (unitUnique (right_mem_Icc.mpr zero_le_one))
  rw [h1] at rad
  exact rad hx

/-- Use the connection Laplacian with zero potential to access the
parallel transport construction for an arbitrary unitary bundle. -/
def transportData (g : RiemannianMetric M) (cl : Closed M) (hd : 1 ≤ M.dim)
    (h : E.Metric) (D : E.Connection) (hu : Unitary h D) : Data E where
  closed := cl
  dim := hd
  g := g
  h := h
  D := D
  metric := hu
  V := fun _ => 0
  smooth := by
    intro U _ s _ a i
    simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply]
    exact contMDiffOn_const
  symmetric := by
    intro x v w
    have hz (u : E.fiber x) : h.h x 0 u = 0 := by simpa using h.linear x 0 u u
    simp only [LinearMap.zero_apply,hz]
    rw [h.hermitian,hz,star_zero]

theorem radialFrame (A : Data E) {δ : ℝ} (N : Normal A.g δ)
    (μ : Volume A.g) (y : M) :
    ∃ f : ∀ x, (Fin E.rank → ℂ) ≃ₗ[ℂ] E.fiber x,
      (∀ v, E.SectionOn {x | tube A N x y} (fun x => f x v)) ∧
      ∀ x (hx : tube A N x y),
        (∀ v w, A.h.h x (f x v) (f x w) = ∑ i, v i * star (w i)) ∧
        ∀ v, covD A.D (fun z => f z v) x (radialVector A N hx) = 0 := by
  classical
  obtain ⟨τ,_,hs,ht⟩ := radialTrivialization A N μ y
  obtain ⟨b,hb⟩ := fiberUnitary A.h y
  let f := fun x => if h : tube A N x y then
    b.symm.trans (LinearEquiv.ofBijective (τ x) (ht x h).1)
    else (E.coord x x).symm
  have eq (x : M) (hx : tube A N x y) (v) : f x v = τ x (b.symm v) := by
    simp [f,hx]
  have sm (v) : E.SectionOn {x | tube A N x y} (fun x => f x v) := by
    intro a i
    apply (hs (b.symm v) a i).congr
    intro x hx
    exact congrArg (fun u => E.coord a x u i) (eq x hx.1 v)
  refine ⟨f, sm, fun x hx => ⟨fun v w => ?_, fun v => ?_⟩⟩
  · rw [eq x hx, eq x hx, (ht x hx).2.1, hb, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  · have hloc := A.D.locality _ (tubeOpen N μ y) _ _ (sm v) (hs (b.symm v))
      (fun z hz => eq z hz v) x hx
    unfold covD
    rw [hloc]
    exact (ht x hx).2.2 (b.symm v)

open scoped _root_.Manifold ContDiff TensorProduct Kronecker

namespace Moving
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S : SmoothBundle M ℂ} {U : Set M}

abbrev Coords (E : SmoothBundle M ℂ) (ι : Type) :=
  ∀ x, E.fiber x ≃ₗ[ℂ] (ι → ℂ)

def column (u : Coords E ι) (i : ι) : Sec E :=
  fun x => (u x).symm (Pi.single i 1)

structure Ortho (h : E.Metric) (U : Set M) (u : Coords E ι) : Prop where
  sm : ∀ i, E.SectionOn U (column u i)
  pair : ∀ x ∈ U, ∀ v w, h.h x v w = ∑ i, u x v i * star (u x w i)

def tensor (a : TensorFrame S W E) (u : Coords S ι) (w : Coords W κ) :
    Coords E (ι × κ) := fun x =>
  (((Module.Basis.ofEquivFun (u x)).tensorProduct
    (Module.Basis.ofEquivFun (w x))).map (a x)).equivFun

theorem tensor_pure (a : TensorFrame S W E) (u : Coords S ι) (w : Coords W κ)
    (x : M) (v : S.fiber x) (z : W.fiber x) (i : ι × κ) :
    tensor a u w x (a x (v ⊗ₜ[ℂ] z)) i = u x v i.1 * w x z i.2 := by
  rcases i with ⟨i,j⟩
  simp [tensor, Module.Basis.equivFun_apply, mul_comm]

theorem tensor_column (a : TensorFrame S W E) (u : Coords S ι) (w : Coords W κ)
    (i : ι × κ) :
    column (tensor a u w) i = pureSection a (column u i.1) (column w i.2) := by
  funext x
  apply (tensor a u w x).injective
  funext j
  rw [column,LinearEquiv.apply_symm_apply,pureSection,tensor_pure]
  simp [column,Pi.single_apply,Prod.ext_iff,ite_and]
  split_ifs <;> simp_all

variable {C₀ : CliffordModule g S} {h : W.Metric} {D : W.Connection}
  {a : TensorFrame S W E} {u : Coords S ι} {w : Coords W κ}

theorem tensor_ortho (ht : Twist C₀ h D a C.h C.D C.c) (ho : IsOpen U)
    (hu : Ortho C₀.h U u) (hw : Ortho h U w) : Ortho C.h U (tensor a u w) := by
  constructor
  · intro i
    rw [tensor_column]
    exact (ht.2.2.2 U ho _ _ (hu.sm _) (hw.sm _)).1
  intro x hx v z
  let t := tensor a u w x
  refine C0501.fiberInduction a x (fun v => C.h.h x v z = ∑ i, t v i * star (t z i)) ?_ ?_ v
  · intro p q
    let v' := a x (p ⊗ₜ[ℂ] q)
    refine C0501.fiberInduction a x (fun z => C.h.h x v' z = ∑ i, t v' i * star (t z i)) ?_ ?_ z
    · intro r s
      simp only [v',t,ht.2.1,hu.pair x hx,hw.pair x hx,tensor_pure,
        Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,star_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · intro l r hl hr
      simp only [C0501.rightAdd,hl,hr,map_add,Pi.add_apply,star_add,mul_add,Finset.sum_add_distrib]
  · intro l r hl hr
    simp only [C.h.add,hl,hr,map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]

variable {k : E.Metric} {v : Coords E ι} {x : M}

theorem Ortho.component (hv : Ortho k U v) (hx : x ∈ U) (z : E.fiber x) (i : ι) :
    k.h x z (column v i x) = v x z i := by
  simp [hv.pair x hx,column,Pi.single_apply]

theorem Ortho.smooth (hv : Ortho k U v) (ho : IsOpen U)
    {s : Sec E} (hs : E.SectionOn U s) (i : ι) :
    ScalarOn M U (fun y => v y (s y) i) := by
  apply (k.smooth U ho s _ hs (hv.sm i)).congr
  exact fun y hy => (hv.component hy _ i).symm

def omega (B : E.Connection) (v : Coords E ι) (x : M) (d : Tangent M x) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => v x (covD B (column v j) x d) i

theorem Ortho.skew {B : E.Connection} (hv : Ortho k U v) (hk : Unitary k B)
    (ho : IsOpen U) (hx : x ∈ U) (d : Tangent M x) :
    (omega B v x d).conjTranspose = -omega B v x d := by
  ext i j
  have H := hk U ho _ _ (hv.sm j) (hv.sm i) x hx d
  have eq : (fun y => k.h y (column v j y) (column v i y)) =ᶠ[𝓝 x]
      fun _ => (Pi.single j 1 : ι → ℂ) i := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [hv.component hy, column,LinearEquiv.apply_symm_apply]
  rw [SpinAction.diffCongr eq, hv.component hx, k.hermitian x _ (column v j x), hv.component hx] at H
  simp only [diff,mfderiv_const,ContinuousLinearMap.zero_apply] at H
  change (0 : ℂ) = _ at H
  change star (v x (covD B (column v i) x d) j) = -v x (covD B (column v j) x d) i
  linear_combination -H


theorem Ortho.derivative {B : E.Connection} (hv : Ortho k U v) (hk : Unitary k B)
    (ho : IsOpen U) (hx : x ∈ U) {s : Sec E} (hs : E.SectionOn U s) (d : Tangent M x)
    (i : ι) :
    v x (covD B s x d) i =
      diff (fun y => v y (s y) i) x d + (omega B v x d).mulVec (v x (s x)) i := by
  have H := hk U ho s _ hs (hv.sm i) x hx d
  have eq : (fun y => k.h y (s y) (column v i y)) =ᶠ[𝓝 x] fun y => v y (s y) i :=
    by filter_upwards [ho.mem_nhds hx] with y hy using hv.component hy _ i
  rw [SpinAction.diffCongr eq, hv.component hx, hv.pair x hx] at H
  rw [H, add_assoc]
  symm
  apply add_eq_left.mpr
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  have e := congrFun (congrFun (hv.skew hk ho hx d) i) j
  change star (v x (covD B (column v i) x d) j) = -omega B v x d i j at e
  rw [e]
  ring

variable {n : ℕ} {c : Getzler.X n → M} {z : Getzler.X n}

theorem Ortho.pullSmooth (hv : Ortho k U v) (ho : IsOpen U) (hz : c z ∈ U)
    {s : Sec E} (hs : E.SectionOn U s) (hc : ContMDiffAt 𝓘(ℝ, Getzler.X n) M.model ∞ c z) :
    ContDiffAt ℝ ∞ (fun t => v (c t) (s (c t))) z :=
  contDiffAt_pi.mpr fun i => contMDiffAt_iff_contDiffAt.mp
    (((hv.smooth ho hs i).contMDiffAt (ho.mem_nhds hz)).comp z hc)

def direction (c : Getzler.X n → M) (z : Getzler.X n) (i : Fin n) : Tangent M (c z) :=
  mfderiv 𝓘(ℝ, Getzler.X n) M.model c z (Pi.single i 1)

theorem Ortho.pullDerivative {B : E.Connection} (hv : Ortho k U v) (hk : Unitary k B)
    (ho : IsOpen U) (hz : c z ∈ U) {s : Sec E} (hs : E.SectionOn U s)
    (hc : ContMDiffAt 𝓘(ℝ, Getzler.X n) M.model ∞ c z) (i : Fin n) :
    v (c z) (covD B s (c z) (direction c z i)) =
      pd i (fun t => v (c t) (s (c t))) z +
      (omega B v (c z) (direction c z i)).mulVec (v (c z) (s (c z))) := by
  funext j
  rw [hv.derivative hk ho hz hs, Pi.add_apply]
  congr 1
  have h := mfderiv_comp z
    (((hv.smooth ho hs j).contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  have he := fderiv_apply ((hv.pullSmooth ho hz hs hc).differentiableAt (by simp)) j
  exact congrArg (fun L : Getzler.X n →L[ℝ] ℂ => L (Pi.single i 1)) (h.symm.trans he)

theorem tensor_omega (ht : Twist C₀ h D a C.h C.D C.c) (ho : IsOpen U)
    (hu : Ortho C₀.h U u) (hw : Ortho h U w) (hx : x ∈ U) (d : Tangent M x) :
    omega C.D (tensor a u w) x d =
      omega C₀.D u x d ⊗ₖ (1 : Matrix κ κ ℂ) +
      (1 : Matrix ι ι ℂ) ⊗ₖ omega D w x d := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  simp only [omega, Matrix.of_apply, tensor_column,
    (ht.2.2.2 U ho _ _ (hu.sm j₁) (hw.sm j₂)).2 x hx d,
    map_add, Pi.add_apply, tensor_pure, Matrix.add_apply, Matrix.kronecker_apply]
  simp only [column,LinearEquiv.apply_symm_apply,Pi.single_apply,Matrix.one_apply]

theorem tensor_action (L : Module.End ℂ (S.fiber x)) (T : Module.End ℂ (E.fiber x))
    (A : Matrix ι ι ℂ)
    (hT : ∀ p q, T (a x (p ⊗ₜ[ℂ] q)) = a x (L p ⊗ₜ[ℂ] q))
    (hL : ∀ p, u x (L p) = A.mulVec (u x p)) (z : E.fiber x) :
    tensor a u w x (T z) =
      (A ⊗ₖ (1 : Matrix κ κ ℂ)).mulVec (tensor a u w x z) := by
  refine C0501.fiberInduction a x
    (fun z => tensor a u w x (T z) =
      (A ⊗ₖ (1 : Matrix κ κ ℂ)).mulVec (tensor a u w x z)) ?_ ?_ z
  · intro p q
    funext ⟨i,j⟩
    rw [hT,tensor_pure,hL]
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,tensor_pure,
      Matrix.one_apply,Finset.sum_mul,mul_assoc]
  · intro p q hp hq
    rw [map_add,map_add,map_add,Matrix.mulVec_add,hp,hq]

def spinForm (Q : Getzler.Ball n r) (z : Getzler.X n) (i : Fin n) : Spin.Mat n :=
  (Q.L i z / 2) • (1 : Spin.Mat n) + ∑ a, ∑ b, ((Q.LC i z b a : ℂ) / 4) •
    (generator n a * generator n b)

theorem conn_split (Q : Getzler.Ball n r) (z : Getzler.X n) (i : Fin n) :
    Q.conn i z = spinForm Q z i ⊗ₖ (1 : Coef r) + (1 : Spin.Mat n) ⊗ₖ Q.W i z := by
  ext ⟨j₁,j₂⟩ ⟨k₁,k₂⟩
  simp only [Getzler.Ball.conn,spinForm,Matrix.add_apply,Matrix.kronecker_apply,
    Matrix.smul_apply,Matrix.sum_apply,Finset.sum_mul,smul_eq_mul,mul_add,add_mul]
  simp only [mul_assoc]
  ring

theorem diracInFrame (hd : M.dim = n) (Q : Getzler.Ball n r)
    (e : Frame M (c z)) (he : orthonormal g (c z) e)
    (de : ∀ j : Fin n, e (Fin.cast hd.symm j) =
      ∑ i, Q.e z i j • direction c z i)
    (t : Coords E (Word n × Fin r))
    (hcl : ∀ j : Fin n, ∀ y, t (c z) (C.c (c z) (e (Fin.cast hd.symm j)) y) =
      (generator n j ⊗ₖ (1 : Coef r)).mulVec (t (c z) y))
    (s : Sec E) (conn : ∀ i, t (c z) (covD C.D s (c z) (direction c z i)) =
      pd i (fun x => t (c x) (s (c x))) z + (Q.conn i z).mulVec (t (c z) (s (c z)))) :
    t (c z) (dirac C s (c z)) = SupertraceDensity.localD Q (fun x => t (c x) (s (c x))) z := by
  rw [Support.CompatibleDirac.diracOrtho C s e he, map_sum, SupertraceDensity.localD]
  refine Fintype.sum_equiv (finCongr hd) _ _ ?_
  intro l
  let j := Fin.cast hd l
  have eq : e l = ∑ i, Q.e z i j • direction c z i := by simpa [j] using de j
  have lin : covD C.D s (c z) (e l) =
      ∑ i, (Q.e z i j : ℂ) • covD C.D s (c z) (direction c z i) := by
    rw [eq]
    unfold covD
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact (Complex.coe_smul _ _).symm
  have act := hcl j
  rw [show Fin.cast hd.symm j = l from rfl] at act
  rw [lin,act,map_sum,Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, conn, Matrix.mulVec_smul]
  rfl

/-- A radial model for the separate spinor and coefficient connections.
The action on arbitrary sections of the product is derived below. -/
structure Frames (C₀ : CliffordModule g S) (G₀ : Grading C₀)
    (h : W.Metric) (D : W.Connection) (n : ℕ) (p : M) where
  dim : M.dim = n
  Q : Getzler.Ball (n) W.rank
  chart : OpenPartialHomeomorph (Getzler.X (n)) M
  center : chart 0 = p
  mem : 0 ∈ chart.source
  smooth : ContMDiffOn 𝓘(ℝ, Getzler.X (n)) M.model ∞ chart chart.source
  inverse : ContMDiffOn M.model 𝓘(ℝ, Getzler.X (n)) ∞ chart.symm chart.target
  metric : ∀ᶠ x in 𝓝 0, ∀ u v,
    let d := mfderiv 𝓘(ℝ, Getzler.X (n)) M.model chart x
    g.g (chart x) (d u) (d v) =
      ∑ i, (Q.θ x).mulVec u i * (Q.θ x).mulVec v i
  u : Coords S (Word (n))
  w : Coords W (Fin W.rank)
  U : Set M
  opened : IsOpen U
  base : p ∈ U
  spin : Ortho C₀.h U u
  twist : Ortho h U w
  grade : ∀ᶠ z in 𝓝 0, ∀ v, u (chart z) (G₀.gamma (chart z) v) =
    (volumeMatrix (n)).mulVec (u (chart z) v)
  frame : ∀ᶠ z in 𝓝 0, ∃ e : Frame M (chart z), orthonormal g (chart z) e ∧
    ∀ j : Fin (n),
      (e (Fin.cast dim.symm j) = ∑ i, Q.e z i j • direction chart z i) ∧
      ∀ v, u (chart z) (C₀.c (chart z) (e (Fin.cast dim.symm j)) v) =
        (generator (n) j).mulVec (u (chart z) v)
  forms : ∀ᶠ z in 𝓝 0, ∀ i,
    omega C₀.D u (chart z) (direction chart z i) = spinForm Q z i ∧
    omega D w (chart z) (direction chart z i) = Q.W i z

variable {G₀ : Grading C₀} {p : M}

theorem Ortho.mono (hv : Ortho k U v) {V : Set M} (sub : V ⊆ U) :
    Ortho k V v :=
  ⟨fun i a j => (hv.sm i a j).mono (inter_subset_inter_left _ sub),
    fun x hx => hv.pair x (sub hx)⟩

def Frames.model (B : Frames C₀ G₀ h D (2*m) p) (J : Grading C)
    (ht : Twist C₀ h D a C.h C.D C.c) (hj : J.gamma = twistedGamma G₀ a) :
    LocalSpin J m W.rank p where
  Q := B.Q
  s := fun _ => true
  parallel := by
    have e : gradingMatrix (fun _ : Fin W.rank => true) = 1 := by
      ext i j
      simp [gradingMatrix,Matrix.diagonal_apply,Matrix.one_apply]
    simp [e,Commute.one_left]
  chart := B.chart
  center := B.center
  mem := B.mem
  smooth := B.smooth
  inverse := B.inverse
  metric := B.metric
  frame := tensor a B.u B.w
  unitary := by
    have h0 := B.opened.mem_nhds (B.center.symm ▸ B.base : B.chart 0 ∈ B.U)
    filter_upwards [B.chart.continuousAt B.mem h0] with z hz
    exact (tensor_ortho ht B.opened B.spin B.twist).pair _ hz
  grade := by
    have e : gradingMatrix (fun _ : Fin W.rank => true) = 1 := by
      ext i j
      simp [gradingMatrix,Matrix.diagonal_apply,Matrix.one_apply]
    filter_upwards [B.grade] with z hz y
    rw [hj,e]
    exact tensor_action _ _ _ (C0501.gammaPure G₀ a _) hz y
  action := by
    intro V hV hp s hs
    let R := V ∩ B.U
    have hR : IsOpen R := hV.inter B.opened
    have h0 : B.chart 0 ∈ R := by rw [B.center]; exact ⟨hp,B.base⟩
    have hsec : E.SectionOn R s := fun a i => (hs a i).mono
      (fun _ hx => ⟨hx.1.1,hx.2⟩)
    have hv := (tensor_ortho ht B.opened B.spin B.twist).mono (show R ⊆ B.U from inter_subset_right)
    refine ⟨hv.pullSmooth hR h0 hsec
      (B.smooth.contMDiffAt (B.chart.open_source.mem_nhds B.mem)), ?_⟩
    filter_upwards [B.chart.continuousAt B.mem (hR.mem_nhds h0),
      B.chart.open_source.mem_nhds B.mem, B.frame, B.forms] with z hz hz' hf hm
    obtain ⟨e,he,hc⟩ := hf
    refine diracInFrame B.dim B.Q e he (fun j => (hc j).1) _ ?_ s ?_
    · intro j y
      exact tensor_action _ _ _ (ht.2.2.1 _ _) (hc j).2 y
    intro i
    rw [hv.pullDerivative C.unitary hR hz hsec
      (B.smooth.contMDiffAt (B.chart.open_source.mem_nhds hz')) i,
      tensor_omega ht B.opened B.spin B.twist hz.2, (hm i).1, (hm i).2, conn_split]

section Transport
variable {A : Data E} {δ : ℝ} {N : Normal A.g δ}

structure RadialBasis (A : Data E) {δ : ℝ} (N : Normal A.g δ)
    (p : M) (v : Coords E ι) : Prop extends Ortho A.h {x | tube A N x p} v where
  flat : ∀ i x (hx : tube A N x p),
    covD A.D (column v i) x (radialVector A N hx) = 0

theorem centerTube (A : Data E) {δ : ℝ} (N : Normal A.g δ) (p : M) :
    tube A N p p := by
  have h := normal_tube N (y := p) (v := 0) (by
    change Real.sqrt (A.g.g p (0 : Tangent M p) 0) < δ
    simpa using N.pos)
  rwa [center_eq N p] at h

theorem radialExtend (A : Data E) {δ : ℝ} (N : Normal A.g δ) (μ : Volume A.g)
    (p : M) (v₀ : E.fiber p ≃ₗ[ℂ] (ι → ℂ))
    (iso : ∀ l r, A.h.h p l r = ∑ i, v₀ l i * star (v₀ r i)) :
    ∃ v : Coords E ι, v p = v₀ ∧ RadialBasis A N p v := by
  classical
  obtain ⟨τ,hi,hs,ht⟩ := radialTrivialization A N μ p
  let L : ∀ x, E.fiber p ≃ₗ[ℂ] E.fiber x := fun x =>
    if h : tube A N x p then LinearEquiv.ofBijective (τ x) (ht x h).1
    else (E.coord p p).trans (E.coord p x).symm
  let v : Coords E ι := fun x => (L x).symm.trans v₀
  have eq (x : M) (hx : tube A N x p) (y) : L x y = τ x y := by simp [L,hx]
  have col (i : ι) (x : M) (hx : tube A N x p) :
      column v i x = τ x (v₀.symm (Pi.single i 1)) := eq x hx _
  have smooth (i) : E.SectionOn {x | tube A N x p} (column v i) := by
    intro a j
    apply (hs (v₀.symm (Pi.single i 1)) a j).congr
    intro x hx
    exact congrArg (fun y => E.coord a x y j) (col i x hx.1)
  refine ⟨v, ?_, ⟨⟨smooth,?_⟩,?_⟩⟩
  · have e : L p = LinearEquiv.refl ℂ _ := by
      ext y
      rw [eq p (centerTube A N p),hi]
      rfl
    simp [v,e]
  · intro x hx l r
    obtain ⟨l,rfl⟩ := (L x).surjective l
    obtain ⟨r,rfl⟩ := (L x).surjective r
    simp only [v,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rw [eq x hx,eq x hx,(ht x hx).2.1,iso]
  · intro i x hx
    have H := A.D.locality _ (tubeOpen N μ p) _ _ (smooth i)
      (hs (v₀.symm (Pi.single i 1))) (col i) x hx
    unfold covD
    rw [H]
    exact (ht x hx).2.2 _

theorem radialConstant (A : Data E) {δ : ℝ} (N : Normal A.g δ) (p : M)
    {f : M → ℂ} (hs : ScalarOn M {x | tube A N x p} f) (μ : Volume A.g)
    (hf : ∀ x (hx : tube A N x p), diff f x (radialVector A N hx) = 0) :
    ∀ᶠ x in 𝓝 p, f x = f p := by
  have sm := (N.e p).open_source.mem_nhds (zero_mem N p)
  have small : ∀ᶠ z in 𝓝 (0 : Sobolev.X M), radius A.g p z < δ :=
    (Bounds.radius_continuous A.g p).continuousAt.eventually
      (gt_mem_nhds (by change Real.sqrt (A.g.g p (0 : Tangent M p) 0) < δ; simpa using N.pos))
  have H : ∀ᶠ z in 𝓝 (0 : Sobolev.X M), (f ∘ N.e p) z = (f ∘ N.e p) 0 := by
    apply SupertraceDensity.ChartComparison.euler_constant
    filter_upwards [sm,small] with z hz h
    have hm := (N.smooth p).contMDiffAt ((N.e p).open_source.mem_nhds hz)
    have hf' := hs.contMDiffAt ((tubeOpen N μ p).mem_nhds (normal_tube N h))
    refine ⟨(contMDiffAt_iff_contDiffAt.mp (hf'.comp z hm)).differentiableAt (by simp), ?_⟩
    have e := mfderiv_comp z (hf'.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    have hzero := hf _ (normal_tube N h)
    rw [radialVector_exp N h] at hzero
    exact (congrArg (fun L : Sobolev.X M →L[ℝ] ℂ => L z) e).trans hzero
  have ht := (N.e p).tendsto_symm (zero_mem N p)
  have hm := (N.e p).map_source (zero_mem N p)
  rw [center_eq N p] at ht hm
  filter_upwards [ht.eventually H,(N.e p).open_target.mem_nhds hm] with x he hx
  simpa only [Function.comp_apply,(N.e p).right_inv hx,center_eq N] using he

theorem RadialBasis.constant (hv : RadialBasis A N p v) (μ : Volume A.g)
    {s : Sec E} (hs : E.SectionOn {x | tube A N x p} s)
    (h : ∀ x (hx : tube A N x p), covD A.D s x (radialVector A N hx) = 0) :
    ∀ᶠ x in 𝓝 p, v x (s x) = v p (s p) := by
  have all (i : ι) : ∀ᶠ x in 𝓝 p, v x (s x) i = v p (s p) i := by
    have ho := tubeOpen N μ p
    apply radialConstant A N p (hv.toOrtho.smooth ho hs i) μ
    intro x hx
    have H := hv.toOrtho.derivative (show Unitary A.h A.D from A.metric)
      ho hx hs (radialVector A N hx) i
    have e : omega A.D v x (radialVector A N hx) = 0 := by
      ext j l
      simp [omega,hv.flat l x hx]
    simpa [h x hx,e] using H.symm
  exact (eventually_all.mpr all).mono fun _ h => funext h

theorem RadialBasis.endomorphism (hv : RadialBasis A N p v) (μ : Volume A.g)
    (T : EndField E) (B : Matrix ι ι ℂ)
    (init : ∀ l, v p (T p l) = B.mulVec (v p l))
    (smooth : ∀ i, E.SectionOn {x | tube A N x p} (fun x => T x (column v i x)))
    (flat : ∀ i x (hx : tube A N x p),
      covD A.D (fun y => T y (column v i y)) x (radialVector A N hx) = 0) :
    ∀ᶠ x in 𝓝 p, ∀ l, v x (T x l) = B.mulVec (v x l) := by
  filter_upwards [eventually_all.mpr (fun i => hv.constant μ (smooth i) (flat i))] with x hx
  have H : (v x).toLinearMap.comp (T x) =
      (Matrix.toLin' B).comp (v x).toLinearMap := by
    apply (Module.Basis.ofEquivFun (v x)).ext
    intro i
    change v x (T x ((Module.Basis.ofEquivFun (v x)) i)) =
      B.mulVec (v x ((Module.Basis.ofEquivFun (v x)) i))
    simpa only [Module.Basis.coe_ofEquivFun,column,init,LinearEquiv.apply_symm_apply] using hx i
  exact fun l => LinearMap.congr_fun H l

end Transport

abbrev spinData (C : CliffordModule g E) (hp : 1 ≤ M.dim) :=
  transportData g C.closed hp C.h C.D C.unitary

variable {hp : 1 ≤ M.dim} {δ : ℝ} {N : Normal g δ}

theorem RadialBasis.grading (hv : RadialBasis (spinData C hp) N p v)
    (μ : Volume g) (B : Matrix ι ι ℂ) (init : ∀ l, v p (G.gamma p l) = B.mulVec (v p l)) :
    ∀ᶠ x in 𝓝 p, ∀ l, v x (G.gamma x l) = B.mulVec (v x l) := by
  have ho := tubeOpen (A := spinData C hp) N μ p
  apply hv.endomorphism μ G.gamma B init (fun i => G.smooth _ ho _ (hv.sm i))
  intro i x hx
  change covD C.D _ x _ = _
  rw [G.parallel _ ho _ (hv.sm i) x hx,show covD C.D _ x _ = 0 from hv.flat i x hx,map_zero]

theorem RadialBasis.clifford (hv : RadialBasis (spinData C hp) N p v)
    (μ : Volume g) (Y : TangentField M)
    (hY : VectorFieldOn M {x | tube (spinData C hp) N x p} Y)
    (hy : ∀ x (hx : tube (spinData C hp) N x p),
      leviCivita g Y x (radialVector (spinData C hp) N hx) = 0)
    (B : Matrix ι ι ℂ) (init : ∀ l, v p (C.c p (Y p) l) = B.mulVec (v p l)) :
    ∀ᶠ x in 𝓝 p, ∀ l, v x (C.c x (Y x) l) = B.mulVec (v x l) := by
  have ho := tubeOpen (A := spinData C hp) N μ p
  apply hv.endomorphism μ (fun x => C.c x (Y x)) B init
    (fun i => C.smooth _ ho _ _ hY (hv.sm i))
  intro i x hx
  change covD C.D _ x _ = _
  rw [C.compatible _ ho _ _ hY (hv.sm i) x hx,hy x hx,
    show covD C.D _ x _ = 0 from hv.flat i x hx,map_zero,map_zero]
  simp

theorem spinBasis (hp : 1 ≤ M.dim) (N : Normal g δ) (μ : Volume g) (p : M)
    (P : FrameLift g o b) (f : SpinCoordinates E) (hm : SpinMetric P f C.h)
    (ha : SpinAction P f C.c) (hc : Chirality P f G.gamma) :
    ∃ v : Coords E (Word M.dim), v p = f p p ∧ RadialBasis (spinData C hp) N p v ∧
      (∀ᶠ x in 𝓝 p, ∀ l, v x (G.gamma x l) = (volumeMatrix M.dim).mulVec (v x l)) ∧
      ∀ (e : ∀ x, Frame M x), e p = P.e p p →
        FrameOn M {x | tube (spinData C hp) N x p} e →
        (∀ i x (hx : tube (spinData C hp) N x p),
          leviCivita g (fun y => e y i) x (radialVector (spinData C hp) N hx) = 0) →
        ∀ᶠ x in 𝓝 p, ∀ i l, v x (C.c x (e x i) l) =
          (generator M.dim i).mulVec (v x l) := by
  obtain ⟨v,hi,hv⟩ := radialExtend (spinData C hp) N μ p (f p p) (hm p p (P.covers p))
  refine ⟨v,hi,hv,hv.grading G μ _ ?_,?_⟩
  · intro l
    rw [hi,hc.2 p p (P.covers p),P.oriented p p (P.covers p) (by omega),
      Complex.ofReal_one,one_smul]
  intro e he hs hy
  apply eventually_all.mpr
  intro i
  apply hv.clifford μ (fun x => e x i) (hs i) (hy i)
  intro l
  rw [hi,he,ha p p (P.covers p)]

open TensorCalculus Transport.Native Support.CompatibleDirac

/-- Recover a real tangent field by pairing a pair of spinor sections against
Clifford multiplication. -/
def currentField (C : CliffordModule g E) (s t : Sec E) : TangentField M :=
  raised g (current C Complex.reCLM s t)

theorem currentPair (C : CliffordModule g E) (s t : Sec E) (x : M) (y : Tangent M x) :
    g.g x y (currentField C s t x) = Complex.reCLM (C.h.h x (C.c x y (s x)) (t x)) :=
  metricDual M g x (current C Complex.reCLM s t x) y

theorem currentSmooth (C : CliffordModule g E) {s t : Sec E} (ho : IsOpen U)
    (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    VectorFieldOn M U (currentField C s t) := by
  apply raised_smooth g ho
  intro V hV hsub Y hY
  exact Complex.reCLM.contMDiff.comp_contMDiffOn (C.h.smooth V hV _ _
    (C.smooth V hV _ _ hY (restrictSec hs hsub)) (restrictSec ht hsub))

theorem currentFlat (C : CliffordModule g E) {s t : Sec E} (ho : IsOpen U)
    (hs : E.SectionOn U s) (ht : E.SectionOn U t) (hx : x ∈ U) (d : Tangent M x)
    (hs' : covD C.D s x d = 0) (ht' : covD C.D t x d = 0) :
    leviCivita g (currentField C s t) x d = 0 := by
  apply metric_ext g x
  intro i
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have he (w : Tangent M x) : VectorFieldOn M V (extend x w) :=
    (extend_smooth x w).mono inter_subset_right
  have h := compatible M g V hv _ _ _ (he d) (he (basis x i))
    ((currentSmooth C ho hs ht).mono inter_subset_left) x hm
  have hsV := restrictSec hs (show V ⊆ U from inter_subset_left)
  have htV := restrictSec ht (show V ⊆ U from inter_subset_left)
  simp only [nabla,extend_self,currentPair] at h
  rw [pairDiff C Complex.reCLM hv (C.smooth V hv _ _ (he _) hsV) htV hm,
    C.compatible V hv _ _ (he _) hsV x hm,hs',ht',map_zero,add_zero] at h
  have hz (u : E.fiber x) : C.h.h x u 0 = 0 := by
    rw [C.h.hermitian]
    simp [show C.h.h x 0 u = 0 by simpa using C.h.linear x 0 u u]
  rw [hz,map_zero,add_zero] at h
  rw [map_zero]
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem currentInitial (C : CliffordModule g E) (s t : Sec E) (x : M)
    (v : Tangent M x) (hs : C.h.h x (s x) (s x) = 1) (ht : t x = C.c x v (s x)) :
    currentField C s t x = v := by
  apply metric_ext g x
  intro i
  let w := basis x i
  have h := congrArg (fun z => C.h.h x (s x) z)
    (LinearMap.congr_fun (C.clifford x w v) (s x))
  simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
    C0501.rightAdd] at h
  rw [currentPair,ht]
  change (C.h.h x (C.c x w (s x)) (C.c x v (s x))).re = g.g x w v
  have eq := C.h.hermitian x (C.c x w (s x)) (C.c x v (s x))
  rw [C.h.hermitian x ((_ : ℂ) • s x) (s x),C.h.linear,hs] at h
  have r := congrArg Complex.re h
  norm_num [Complex.star_def,Complex.mul_re] at r
  have e := congrArg Complex.re eq
  simp only [Complex.star_def,Complex.conj_re] at e
  have a := congrArg Complex.re (C.skew x w (s x) (C.c x v (s x)))
  have b := congrArg Complex.re (C.skew x v (s x) (C.c x w (s x)))
  simp only [Complex.neg_re] at a b
  linarith only [a,b,e,r]

theorem radialReal (A : Data E) {δ : ℝ} (N : Normal A.g δ) (p : M)
    {f : M → ℝ} (hs : ScalarOn M {x | tube A N x p} f) (μ : Volume A.g)
    (hf : ∀ x (hx : tube A N x p), Geometry.d f x (radialVector A N hx) = 0)
    (x : M) (hx : tube A N x p) : f x = f p := by
  let u := (N.e p).symm x
  let F := f ∘ (N.e p)
  have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      DifferentiableAt ℝ F ((1-t) • u) ∧ fderiv ℝ F ((1-t) • u) ((1-t) • u) = 0 := by
    let z := (1-t) • u
    have h : radius A.g p z < δ :=
      short_scale (t := 1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ hx.2
    have hm := (N.smooth p).contMDiffAt ((N.e p).open_source.mem_nhds (normal_mem N h))
    have hf' := hs.contMDiffAt ((tubeOpen N μ p).mem_nhds (normal_tube N h))
    refine ⟨(contMDiffAt_iff_contDiffAt.mp (hf'.comp z hm)).differentiableAt (by simp),?_⟩
    have e := mfderiv_comp z (hf'.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    have hzero := hf _ (normal_tube N h)
    rw [radialVector_exp N h] at hzero
    exact (congrArg (fun L : Sobolev.X M →L[ℝ] ℝ => L z) e).trans hzero
  let q := fun t : ℝ => F ((1-t) • u)
  have hq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt q (fderiv ℝ F ((1-t) • u) ((-1:ℝ) • u)) t :=
    (H t ht).1.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).const_sub (1:ℝ)).smul_const u)
  have he := constant_of_has_deriv_right_zero
    (show ContinuousOn q (Icc (0:ℝ) 1) from fun t ht => (hq t ht).continuousAt.continuousWithinAt)
    (by
      intro t ht
      have ht' := Ico_subset_Icc_self ht
      have hz := (H t ht').2
      rw [map_smul,smul_eq_zero] at hz
      have e := hq t ht'
      rw [map_smul,hz.resolve_left (sub_pos.mpr ht.2).ne',smul_zero] at e
      exact e.hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [q,F,u,center_eq N,(N.e p).right_inv hx.1] using he.symm

theorem radialInner (A : Data E) {δ : ℝ} (N : Normal A.g δ) (μ : Volume A.g)
    (p : M) {Y Z : TangentField M}
    (hy : VectorFieldOn M {x | tube A N x p} Y)
    (hz : VectorFieldOn M {x | tube A N x p} Z)
    (fy : ∀ x (h : tube A N x p), leviCivita A.g Y x (radialVector A N h) = 0)
    (fz : ∀ x (h : tube A N x p), leviCivita A.g Z x (radialVector A N h) = 0)
    (x : M) (hx : tube A N x p) :
    A.g.g x (Y x) (Z x) = A.g.g p (Y p) (Z p) := by
  have ho := tubeOpen N μ p
  apply radialReal A N p (A.g.smooth _ ho _ _ hy hz) μ _ x hx
  intro y h
  let d := radialVector A N h
  have H := compatible M A.g _ (ho.inter (isOpen_extChartAt_source y))
    (extend y d) Y Z ((extend_smooth y d).mono inter_subset_right)
    (hy.mono inter_subset_left) (hz.mono inter_subset_left) y ⟨h, mem_extChartAt_source y⟩
  simpa only [nabla,extend_self,d,fy y h,fz y h,map_zero,LinearMap.zero_apply,add_zero] using H

theorem frameOfGram (g : RiemannianMetric M) (x : M) (Y : Fin M.dim → Tangent M x)
    (h : ∀ i j, g.g x (Y i) (Y j) = if i = j then 1 else 0) :
    ∃ b : Frame M x, ∀ i, b i = Y i := by
  have li : LinearIndependent ℝ Y := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    have H := congrArg (g.g x (Y i)) hf
    simpa [map_sum,h] using H
  have hd : Fintype.card (Fin M.dim) = Module.finrank ℝ (Tangent M x) :=
    (Module.finrank_eq_card_basis (basis x)).symm
  exact ⟨Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank' hd).ge, by simp⟩

/-- Obtain synchronous tangent vectors from two radially parallel spinors,
using the Clifford relation to prescribe any desired initial vector. -/
theorem tangentExtension (C : CliffordModule g E) (hp : 1 ≤ M.dim)
    (N : Normal g δ) (μ : Volume g) (p : M) (u : E.fiber p) (hu : C.h.h p u u = 1)
    (w : Tangent M p) :
    ∃ Y : TangentField M, Y p = w ∧ VectorFieldOn M {x | tube (spinData C hp) N x p} Y ∧
      ∀ x (hx : tube (spinData C hp) N x p),
        leviCivita g Y x (radialVector (spinData C hp) N hx) = 0 := by
  obtain ⟨τ,hi,hs,ht⟩ := radialTrivialization (spinData C hp) N μ p
  let s : Sec E := fun x => τ x u
  let t : Sec E := fun x => τ x (C.c p w u)
  have ho := tubeOpen (A := spinData C hp) N μ p
  exact ⟨currentField C s t, currentInitial C s t p w (by simpa [s,hi] using hu)
    (by simp [s,t,hi]), currentSmooth C ho (hs u) (hs _),
    fun x hx => currentFlat C ho (hs u) (hs _) hx _ ((ht x hx).2.2 u) ((ht x hx).2.2 _)⟩

theorem tangentBasis (C : CliffordModule g E) (hp : 1 ≤ M.dim)
    (N : Normal g δ) (μ : Volume g) (p : M) (u : E.fiber p) (hu : C.h.h p u u = 1)
    (b : Frame M p) (hb : orthonormal g p b) :
    ∃ e : ∀ x, Frame M x, e p = b ∧ FrameOn M {x | tube (spinData C hp) N x p} e ∧
      (∀ x, tube (spinData C hp) N x p → orthonormal g x (e x)) ∧
      ∀ i x (hx : tube (spinData C hp) N x p),
        leviCivita g (fun y => e y i) x (radialVector (spinData C hp) N hx) = 0 := by
  classical
  let A := spinData C hp
  let V := {x | tube A N x p}
  choose Y hi hs hf using fun i => tangentExtension C hp N μ p u hu (b i)
  have gramY (x : M) (hx : x ∈ V) (i j : Fin M.dim) :
      g.g x (Y i x) (Y j x) = if i = j then 1 else 0 := by
    have he := radialInner A N μ p (hs i) (hs j) (hf i) (hf j) x hx
    rw [hi,hi] at he
    exact he.trans (show g.g p (b i) (b j) = if i = j then 1 else 0 from
      congrFun (congrFun (show gram g p b = 1 from hb) i) j)
  have build (x : M) : ∃ e : Frame M x, x ∈ V → ∀ i, e i = Y i x := by
    by_cases hx : x ∈ V
    · obtain ⟨e,h⟩ := frameOfGram g x (fun i => Y i x) (gramY x hx)
      exact ⟨e,fun _ => h⟩
    exact ⟨basis x,fun h => (hx h).elim⟩
  choose e he using build
  refine ⟨e,?_,?_,?_,?_⟩
  · ext i
    exact (he p (centerTube A N p) i).trans (hi i)
  · intro i
    apply (hs i).congr
    intro x hx
    exact congrArg (fun z => (⟨x,z⟩ : TangentBundle M.model M)) (he x hx i)
  · intro x hx
    ext i j
    change g.g x (e x i) (e x j) = if i = j then 1 else 0
    rw [he x hx,he x hx,gramY x hx]
  · intro i x hx
    have heq : (fun y => e y i) =ᶠ[𝓝 x] Y i :=
      eventuallyEq_of_mem ((tubeOpen (A := A) N μ p).mem_nhds hx) fun y hy => he y hy i
    have H := nabla_congr g (extend x (radialVector A N hx)) heq
    simp only [nabla,extend_self] at H
    exact H.trans (hf i x hx)

/-- A common radial gauge for the tangent, spinor and ordinary coefficient
bundles. The spin lift fixes the initial tangent and spinor coordinates. -/
structure GaugeData (C : CliffordModule g E) (G : Grading C)
    (P : FrameLift g o b) (f : SpinCoordinates E)
    (h : W.Metric) (D : W.Connection) (hu : Unitary h D)
    (hp : 1 ≤ M.dim) {δ : ℝ} (N : Normal g δ) (p : M) where
  e : ∀ x, Frame M x
  u : Coords E (Word M.dim)
  w : Coords W (Fin W.rank)
  e0 : e p = P.e p p
  u0 : u p = f p p
  smooth : FrameOn M {x | tube (spinData C hp) N x p} e
  orth : ∀ x, tube (spinData C hp) N x p → orthonormal g x (e x)
  flat : ∀ i x (hx : tube (spinData C hp) N x p),
    leviCivita g (fun y => e y i) x (radialVector (spinData C hp) N hx) = 0
  spin : RadialBasis (spinData C hp) N p u
  twist : RadialBasis (transportData g C.closed hp h D hu) N p w
  grade : ∀ᶠ x in 𝓝 p, ∀ l, u x (G.gamma x l) = (volumeMatrix M.dim).mulVec (u x l)
  cliff : ∀ᶠ x in 𝓝 p, ∀ i l, u x (C.c x (e x i) l) = (generator M.dim i).mulVec (u x l)

theorem gaugeExists (hp : 1 ≤ M.dim) (N : Normal g δ) (μ : Volume g) (p : M)
    (P : FrameLift g o b) (f : SpinCoordinates E) (hm : SpinMetric P f C.h)
    (ha : SpinAction P f C.c) (hc : Chirality P f G.gamma)
    (h : W.Metric) (D : W.Connection) (hu : Unitary h D) :
    Nonempty (GaugeData C G P f h D hu hp N p) := by
  let s := (f p p).symm (Pi.single ∅ 1)
  have hunit : C.h.h p s s = 1 := by
    rw [hm p p (P.covers p)]
    simp [s, Pi.single_apply]
  obtain ⟨e,he,hs,ho,hflat⟩ := tangentBasis C hp N μ p s hunit (P.e p p) (P.orth p p (P.covers p))
  obtain ⟨u,hi,hr,hg,hc'⟩ := spinBasis G hp N μ p P f hm ha hc
  obtain ⟨w₀,hw⟩ := fiberUnitary h p
  obtain ⟨w,_,hw'⟩ := radialExtend (transportData g C.closed hp h D hu) N μ p w₀ hw
  exact ⟨⟨e,u,w,he,hi,hs,ho,hflat,hr,hw',hg,hc' e he hs hflat⟩⟩

section NormalChart
variable {A : Data E} {ρ : ℝ} (R : Normal A.g ρ) (b₀ : Frame M p)
open Gaussian

theorem chartZero : normalMap R b₀ 0 = p := by
  change R.e p (frameMap b₀ 0) = p
  rw [map_zero,center_eq R]

theorem chartMem : 0 ∈ (normalMap R b₀).source := by
  rw [normalMap_source,map_zero]
  exact zero_mem R p

theorem chartInv : ContMDiffOn M.model 𝓘(ℝ, Sobolev.X M) ∞
    (normalMap R b₀).symm (normalMap R b₀).target := by
  rw [normalMap_target]
  exact (frameMap b₀).symm.contDiff.contMDiff.comp_contMDiffOn (R.inverse p)

theorem chartNear : Tendsto (normalMap R b₀) (𝓝 0) (𝓝 p) := by
  simpa only [chartZero] using ((normalMap R b₀).continuousAt (chartMem R b₀)).tendsto

abbrev coord (i : Fin M.dim) := parallelCoord R p (b₀ i)

theorem coordSmooth (i : Fin M.dim) :
    VectorFieldOn M {x | tube A R x p} (coord R b₀ i) :=
  (pushed_smooth R p (F := fun _ => b₀ i) contDiff_const).mono fun _ h => h.1

theorem coordZero (i : Fin M.dim) : coord R b₀ i p = b₀ i := by
  have he := pushed_exp R p (fun _ => b₀ i) (zero_mem R p)
  have h : @id (Sobolev.X M) (coord R b₀ i (R.e p 0)) = b₀ i :=
    he.trans (derivative_zero R p (b₀ i))
  rw [center_eq R p] at h
  exact h

open VectorField
theorem coordBracket (i j : Fin M.dim) (hx : tube A R x p) :
    bracket (coord R b₀ i) (coord R b₀ j) x = 0 := by
    have hi := (R.inverse p).contMDiffAt ((R.e p).open_target.mem_nhds hx.1)
    have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
    have h := mpullback_mlieBracket
      ((flat_smooth (M := M) (contDiff_const (c := (@id (Sobolev.X M) (b₀ i)))) _).mdifferentiableAt (by simp))
      ((flat_smooth (M := M) (contDiff_const (c := (@id (Sobolev.X M) (b₀ j)))) _).mdifferentiableAt (by simp))
      hi (by simp)
    have ee : mlieBracket 𝓘(ℝ,Sobolev.X M) (fun _ : Sobolev.X M => (@id (Sobolev.X M) (b₀ i)))
        (fun _ => (@id (Sobolev.X M) (b₀ j))) = 0 := by
      refine (mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := Sobolev.X M)
        (V := fun _ => @id (Sobolev.X M) (b₀ i)) (W := fun _ => @id (Sobolev.X M) (b₀ j)) (s := univ)).trans ?_
      funext t
      simp only [lieBracketWithin, fderivWithin_univ, fderiv_const_apply, zero_apply, sub_self, Pi.zero_apply]
      rfl
    rw [ee] at h
    exact h.symm.trans (by simp [mpullback])

theorem coordDirection {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source) (i : Fin M.dim) :
    direction (normalMap R b₀) y i = coord R b₀ i (normalMap R b₀ y) := by
  have h := (normalMap_source R).mp hy
  have hd := mfderiv_comp y ((normal_differentiable R p).mdifferentiableAt h)
    (mdifferentiableAt_iff_differentiableAt.mpr (frameMap b₀).differentiableAt)
  rw [mfderiv_eq_fderiv,(frameMap b₀).hasFDerivAt.fderiv] at hd
  change mfderiv 𝓘(ℝ,Sobolev.X M) M.model (R.e p ∘ frameMap b₀) y (Pi.single i 1) =
    pushed R p (fun _ => b₀ i) (R.e p (frameMap b₀ y))
  refine (congrArg (fun L => L (Pi.single i 1)) hd).trans ?_
  refine Eq.trans ?_ (pushed_exp R p (fun _ => b₀ i) h).symm
  have he : frameMap b₀ (Pi.single i 1) = b₀ i := by
    change b₀.equivFun.symm (Pi.single i 1) = b₀ i
    rw [← Pi.basisFun_apply]
    simp
  exact congrArg (normalDifferential R h) he

variable (e : ∀ x, Frame M x)

def theta (y : Sobolev.X M) : Rotation M.dim :=
  let z := normalMap R b₀ y
  Matrix.of fun i j => A.g.g z (e z i) (coord R b₀ j z)

def lc (j : Fin M.dim) (y : Sobolev.X M) : Rotation M.dim :=
  let z := normalMap R b₀ y
  Matrix.of fun i k => A.g.g z (e z i) (nabla A.g (coord R b₀ j) (fun x => e x k) z)

theorem orthoPair {g : RiemannianMetric M} {b : Frame M x} (h : orthonormal g x b) (i j) :
    g.g x (b i) (b j) = if i = j then 1 else 0 :=
  congrFun (congrFun (show gram g x b = 1 from h) i) j

theorem orthoComp {g : RiemannianMetric M} {b : Frame M x} (h : orthonormal g x b)
    (v : Tangent M x) (i) : g.g x (b i) v = b.repr v i := by
  conv_lhs => rhs; rw [← b.sum_repr v]
  rw [map_sum]
  simp [orthoPair h]

theorem orthoProduct {g : RiemannianMetric M} {b : Frame M x} (h : orthonormal g x b)
    (v w : Tangent M x) : g.g x v w = ∑ i, g.g x (b i) v * g.g x (b i) w := by
  simp only [orthoComp h]
  conv_lhs => lhs; rhs; rw [← b.sum_repr v]
  rw [map_sum,LinearMap.sum_apply]
  simp [orthoComp h]

theorem thetaZero (hi : e p = b₀) (hb : orthonormal A.g p b₀) : theta R b₀ e 0 = 1 := by
  ext i j
  exact (congrArg (fun z => A.g.g z (e z i) (coord R b₀ j z)) (chartZero R b₀)).trans (by rw [hi,coordZero,orthoPair hb,Matrix.one_apply])

theorem thetaMul {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    (v : Sobolev.X M) (i : Fin M.dim) :
    (theta R b₀ e y).mulVec v i =
      A.g.g (normalMap R b₀ y) (e (normalMap R b₀ y) i)
        (mfderiv 𝓘(ℝ,Sobolev.X M) M.model (normalMap R b₀) y v) := by
  let L : Sobolev.X M →ₗ[ℝ] ℝ := (A.g.g (normalMap R b₀ y) (e (normalMap R b₀ y) i)).comp
    (mfderiv 𝓘(ℝ,Sobolev.X M) M.model (normalMap R b₀) y).toLinearMap
  change _ = L v
  conv_rhs => rw [← (Pi.basisFun ℝ _).sum_repr v,map_sum]
  simp only [Matrix.mulVec,dotProduct,theta,Matrix.of_apply,map_smul,smul_eq_mul,
    Pi.basisFun_repr]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,← coordDirection R b₀ hy,Pi.basisFun_apply]
  rfl

theorem chartScalar {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    {f : M → ℝ} (ho : IsOpen U) (hz : normalMap R b₀ y ∈ U) (hf : ScalarOn M U f)
    (i : Fin M.dim) :
    pd i (fun t => f (normalMap R b₀ t)) y =
      Geometry.d f (normalMap R b₀ y) (coord R b₀ i (normalMap R b₀ y)) := by
  have hm := (normalMap_smooth R b₀).contMDiffAt ((normalMap R b₀).open_source.mem_nhds hy)
  have h := mfderiv_comp y ((hf.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  rw [← coordDirection R b₀ hy i]
  exact congrArg (fun L : Sobolev.X M →L[ℝ] ℝ => L (Pi.single i 1)) h

theorem matrixSmooth {𝕜 : Type} [RCLike 𝕜] {I : Type} [Fintype I]
    {F : Sobolev.X M → Matrix (I) (I) 𝕜} {y : Sobolev.X M}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => F z i j) y) :
    ContDiffAt ℝ ∞ F y := by
  let L : (I → I → 𝕜) →L[ℝ] Matrix (I) (I) 𝕜 :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i))

theorem chartSmooth {f : M → ℝ} (hs : ScalarOn M {x | tube A R x p} f)
    (μ : Volume A.g) {y : Sobolev.X M}
    (hy : y ∈ (normalMap R b₀).source) (hz : tube A R (normalMap R b₀ y) p) :
    ContDiffAt ℝ ∞ (fun z => f (normalMap R b₀ z)) y :=
  contMDiffAt_iff_contDiffAt.mp ((hs.contMDiffAt ((tubeOpen R μ p).mem_nhds hz)).comp y
    ((normalMap_smooth R b₀).contMDiffAt ((normalMap R b₀).open_source.mem_nhds hy)))

variable (μ : Volume A.g) (hs : FrameOn M {x | tube A R x p} e)
    (ho : ∀ x, tube A R x p → orthonormal A.g x (e x))

include hs μ in
theorem thetaSmooth {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    (hz : tube A R (normalMap R b₀ y) p) : ContDiffAt ℝ ∞ (theta R b₀ e) y := by
  apply matrixSmooth
  intro i j
  exact chartSmooth R b₀ (A.g.smooth _ (tubeOpen R μ p) _ _ (hs i) (coordSmooth R b₀ j))
    μ hy hz

include hs μ in
theorem lcSmooth {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    (hz : tube A R (normalMap R b₀ y) p) (i : Fin M.dim) :
    ContDiffAt ℝ ∞ (lc R b₀ e i) y := by
  apply matrixSmooth
  intro j k
  exact chartSmooth R b₀ (A.g.smooth _ (tubeOpen R μ p) _ _ (hs j)
    (nabla_smooth A.g (tubeOpen R μ p) (coordSmooth R b₀ i) (hs k))) μ hy hz

include hs μ ho in
theorem lcSkew {y : Sobolev.X M} (hz : tube A R (normalMap R b₀ y) p) (i : Fin M.dim) :
    (lc R b₀ e i y).transpose = -lc R b₀ e i y := by
  ext j k
  let x := normalMap R b₀ y
  have H := compatible M A.g _ (tubeOpen R μ p) _ _ _ (coordSmooth R b₀ i) (hs j) (hs k) x hz
  have he : (fun z => A.g.g z (e z j) (e z k)) =ᶠ[𝓝 x]
      fun _ => if j = k then 1 else 0 :=
    eventuallyEq_of_mem ((tubeOpen R μ p).mem_nhds hz) fun z h => orthoPair (ho z h) j k
  rw [d_congr he,A.g.symm x (nabla _ _ _ x)] at H
  simp only [Geometry.d,mfderiv_const,ContinuousLinearMap.zero_apply] at H
  exact eq_neg_of_add_eq_zero_left H.symm

include hs μ ho in
theorem cartanEntry {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    (hz : tube A R (normalMap R b₀ y) p) (i j k : Fin M.dim) :
    pd i (theta R b₀ e) y k j + ∑ a, lc R b₀ e i y k a * theta R b₀ e y a j =
      A.g.g (normalMap R b₀ y) (e (normalMap R b₀ y) k)
        (nabla A.g (coord R b₀ i) (coord R b₀ j) (normalMap R b₀ y)) := by
  let x := normalMap R b₀ y
  let X := coord R b₀ i
  let Y := coord R b₀ j
  let Z := fun z => e z k
  have hV := tubeOpen R μ p
  have hdiff := (thetaSmooth R b₀ e μ hs hy hz).differentiableAt (by simp)
  let L := (Matrix.entryLinearMap ℝ ℝ k j).toContinuousLinearMap
  have hpd : pd i (theta R b₀ e) y k j =
      pd i (fun t => theta R b₀ e t k j) y :=
    (congrArg (fun D => D (Pi.single i 1)) (L.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv).symm
  have hd := chartScalar R b₀ hy hV hz
    (A.g.smooth _ hV Z Y (hs k) (coordSmooth R b₀ j)) i
  have eq : pd i (theta R b₀ e) y k j =
      A.g.g x (nabla A.g X Z x) (Y x) + A.g.g x (Z x) (nabla A.g X Y x) :=
    hpd.trans (hd.trans (compatible M A.g _ hV X Z Y (coordSmooth R b₀ i)
      (hs k) (coordSmooth R b₀ j) x hz))
  have neg : ∑ a, lc R b₀ e i y k a * theta R b₀ e y a j =
      -A.g.g x (nabla A.g X Z x) (Y x) := by
    rw [orthoProduct (ho x hz),← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have ha : lc R b₀ e i y k a = -lc R b₀ e i y a k :=
      congrFun (congrFun (lcSkew R b₀ e μ hs ho hz i) a) k
    rw [ha,neg_mul]
    rfl
  rw [eq,neg,add_comm,← add_assoc,neg_add_cancel,zero_add]

include hs μ ho in
theorem torsion {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    (hz : tube A R (normalMap R b₀ y) p) (i j k : Fin M.dim) :
    pd i (theta R b₀ e) y k j + ∑ a, lc R b₀ e i y k a * theta R b₀ e y a j =
    pd j (theta R b₀ e) y k i + ∑ a, lc R b₀ e j y k a * theta R b₀ e y a i := by
  have ht := torsionFree M A.g _ (tubeOpen R μ p) _ _ (coordSmooth R b₀ i)
    (coordSmooth R b₀ j) _ hz
  rw [coordBracket R b₀ i j hz, sub_eq_zero] at ht
  rw [cartanEntry R b₀ e μ hs ho hy hz,cartanEntry R b₀ e μ hs ho hy hz,ht]

/-- Smooth inversion at the identity, using the linear operator norm for inversion. -/
theorem smoothDual {F : Sobolev.X M → Rotation M.dim} (hf : ContDiffAt ℝ ∞ F 0)
    (h0 : F 0 = 1) :
    ∃ B : Sobolev.X M → Rotation M.dim, ContDiffAt ℝ ∞ B 0 ∧
      ∀ᶠ y in 𝓝 0, F y * B y = 1 := by
  let L : Rotation M.dim →L[ℝ] (Sobolev.X M →L[ℝ] Sobolev.X M) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have H : (L (F 0)).IsInvertible := by
    rw [h0]
    have e : L 1 = ContinuousLinearMap.id ℝ _ := by
      ext v
      change ((1 : Rotation M.dim).mulVec v) _ = _
      rw [Matrix.one_mulVec]
      rfl
    rw [e]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hl := L.contDiff.contDiffAt.comp (0 : Sobolev.X M) hf
  let B := fun y => LinearMap.toMatrix' (L (F y)).inverse.toLinearMap
  refine ⟨B, ?_, ?_⟩
  · have hi : ContDiffAt ℝ ∞ (fun y => (L (F y)).inverse) 0 :=
      H.contDiffAt_map_inverse.comp (f := L ∘ F) 0 hl
    apply matrixSmooth
    intro i j
    exact contDiffAt_pi.mp (hi.clm_apply (contDiffAt_const (c := Pi.single j 1))) i
  filter_upwards [hl.continuousAt.eventually H.eventually_nhds] with y hy
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.one_mulVec,← Matrix.mulVec_mulVec]
  unfold B
  rw [LinearMap.toMatrix'_mulVec]
  exact hy.self_apply_inverse v

theorem dualFrame {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    (he : orthonormal A.g (normalMap R b₀ y) (e (normalMap R b₀ y)))
    (B : Rotation M.dim) (hB : theta R b₀ e y * B = 1) (j : Fin M.dim) :
    e (normalMap R b₀ y) j = ∑ i, B i j • direction (normalMap R b₀) y i := by
  let x := normalMap R b₀ y
  apply (e x).equivFun.injective
  funext k
  rw [Module.Basis.equivFun_apply,Module.Basis.equivFun_apply,← orthoComp he,← orthoComp he,
    orthoPair he,map_sum]
  have h := congrFun (congrFun hB k) j
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,coordDirection R b₀ hy,mul_comm]
  rfl

theorem eulerRadial (hx : tube A R x p) :
    euler R p x = radialVector A R hx :=
  (gradient_euler R p hx.1).symm.trans (gradient_radial R p hx)

theorem radialVelocityPair {Y : TangentField M}
    (hY : VectorFieldOn M {x | tube A R x p} Y)
    (flat : ∀ x (hx : tube A R x p), leviCivita A.g Y x (radialVector A R hx) = 0)
    {u : Sobolev.X M} (hu : radius A.g p u < ρ) :
    A.g.g (R.e p u) (euler R p (R.e p u)) (Y (R.e p u)) = A.g.g p u (Y p) := by
  have hv := normal_mem R hu
  obtain ⟨c,hc,h0,h1⟩ := path_exists R p u hv
  let P (t : ℝ) := A.g.g (c t) (velocity c Geometry.unitInterval t) (Y (c t))
  let d (t : ℝ) := A.g.g (c t) (velocity c Geometry.unitInterval t)
    (leviCivita A.g Y (c t) (velocity c Geometry.unitInterval t))
  have mem (t : ℝ) (ht : t ∈ Geometry.unitInterval) : tube A R (c t) p := by
    rw [← radial_path R p u hc h0 t ht (ray_mem R p hv ht)]
    exact normal_tube R (short_scale ht hu)
  have ho' := tube_open A R p
  have hd (t : ℝ) (ht : t ∈ Geometry.unitInterval) :
      HasDerivWithinAt P (d t) Geometry.unitInterval t :=
    test_velocity hc ht ho' (mem t ht) hY
  have hz (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) : d t = 0 := by
    have hm := interior_subset ht
    have h := flat (c t) (mem t hm)
    rw [← eulerRadial R (mem t hm),ray_velocity R p hv hc h0 hm] at h
    have hlin := nabla_smul_left A.g (f := fun _ => t) mdifferentiableAt_const
      (diff_extend (velocity c Geometry.unitInterval t)) (diff_of_smooth ho' (mem t hm) hY)
    simp only [nabla,Pi.smul_apply',extend_self] at hlin
    rw [hlin,smul_eq_zero] at h
    rw [interior_Icc] at ht
    unfold d
    rw [h.resolve_left ht.1.ne',map_zero]
  have cont : ContinuousOn P (Icc (0:ℝ) 1) := fun t ht => (hd t ht).continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _) cont
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset) (fun t ht => (hz t ht).ge)
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _) cont
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset) (fun t ht => (hz t ht).le)
  have eq : P 1 = P 0 := le_antisymm
    (ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
    (hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
  rw [← h1,ray_velocity R p hv hc h0 (right_mem_Icc.mpr zero_le_one),one_smul]
  refine eq.trans ?_
  let H := fun z : State M => A.g.g z.1 z.2 (Y z.1)
  exact congrArg H h0

theorem sumCoord (y : Sobolev.X M) (hy : y ∈ (normalMap R b₀).source) :
    ∑ i, y i • coord R b₀ i (normalMap R b₀ y) =
      euler R p (normalMap R b₀ y) := by
  have hm := (normalMap_source R).mp hy
  change ∑ i, y i • pushed R p (fun _ => b₀ i) (R.e p (frameMap b₀ y)) =
    pushed R p id (R.e p (frameMap b₀ y))
  rw [pushed_exp R p id hm]
  change _ = normalDifferential R hm (b₀.equivFun.symm y)
  rw [b₀.equivFun_symm_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,pushed_exp R p (fun _ => b₀ i) hm]

include R in
theorem chartRadius : ∀ᶠ y in 𝓝 0, radius A.g p (frameMap b₀ y) < ρ := by
  have h : radius A.g p (frameMap b₀ 0) < ρ := by
    rw [map_zero]
    change Real.sqrt (A.g.g p (0 : Tangent M p) 0) < ρ
    simpa using R.pos
  exact ((Bounds.radius_continuous A.g p).comp (frameMap b₀).continuous).continuousAt.eventually
    (gt_mem_nhds h)

variable (hf : ∀ i x (hx : tube A R x p),
  leviCivita A.g (fun y => e y i) x (radialVector A R hx) = 0)

include hs hf in
theorem thetaRadial (hi : e p = b₀) (hb : orthonormal A.g p b₀)
    {y : Sobolev.X M} (hy : radius A.g p (frameMap b₀ y) < ρ) :
    (theta R b₀ e y).mulVec y = y := by
  have hm := (normalMap_source R).mpr (normal_mem R hy)
  funext i
  have h := radialVelocityPair R (hs i) (hf i) hy
  change A.g.g (normalMap R b₀ y) (euler R p (normalMap R b₀ y))
      (e (normalMap R b₀ y) i) = A.g.g p (b₀.equivFun.symm y) (e p i) at h
  rw [hi,A.g.symm p (b₀.equivFun.symm y),orthoComp hb,← sumCoord R b₀ y hm,A.g.symm] at h
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  unfold Matrix.mulVec dotProduct
  simp only [theta,Matrix.of_apply]
  simp_rw [mul_comm _ (y _)]
  refine h.trans ?_
  exact congrFun (b₀.equivFun.apply_symm_apply y) i

include μ hs hf in
theorem lcRadial {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    (hz : tube A R (normalMap R b₀ y) p) :
    ∑ i, y i • lc R b₀ e i y = 0 := by
  ext j k
  let x := normalMap R b₀ y
  let L := leviLinear A.g (diff_of_smooth (tubeOpen R μ p) hz (hs k))
  have H : L (euler R p x) = 0 := by
    rw [eulerRadial R hz]
    exact hf k x hz
  unfold x at H
  rw [← sumCoord R b₀ y hy,map_sum] at H
  have eq := congrArg (A.g.g x (e x j)) H
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at eq
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul]
  exact eq

def form {F : SmoothBundle M ℂ} (D : F.Connection) (w : Coords F ι)
    (i : Fin M.dim) (y : Sobolev.X M) : Matrix ι ι ℂ :=
  omega D w (normalMap R b₀ y) (coord R b₀ i (normalMap R b₀ y))

include μ in
theorem formSmooth {w : Coords E ι}
    (hw : RadialBasis A R p w) (i : Fin M.dim) :
    ContDiffAt ℝ ∞ (form R b₀ A.D w i) 0 := by
  have hm := chartMem R b₀
  have hz : tube A R (normalMap R b₀ 0) p := by rw [chartZero]; exact centerTube A R p
  have hc := (normalMap_smooth R b₀).contMDiffAt ((normalMap R b₀).open_source.mem_nhds hm)
  have hV := tubeOpen R μ p
  apply matrixSmooth
  intro j k
  have hs' := A.D.smooth _ hV _ _ (hw.sm k) (coordSmooth R b₀ i)
  exact contMDiffAt_iff_contDiffAt.mp
    (((hw.toOrtho.smooth hV hs' j).contMDiffAt (hV.mem_nhds hz)).comp _ hc)

theorem formRadial {w : Coords E ι}
    (hw : RadialBasis A R p w) {y : Sobolev.X M} (hy : y ∈ (normalMap R b₀).source)
    (hz : tube A R (normalMap R b₀ y) p) :
    ∑ i, y i • form R b₀ A.D w i y = 0 := by
  ext j k
  let x := normalMap R b₀ y
  have H : covD A.D (column w k) x (euler R p x) = 0 := by
    rw [eulerRadial R hz]
    exact hw.flat k x hz
  unfold x covD at H
  rw [← sumCoord R b₀ y hy,map_sum] at H
  have hh : (∑ i, (y i : ℂ) • covD A.D (column w k) x (coord R b₀ i x)) = 0 := by
    refine Eq.trans ?_ H
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  have eq := congrArg (w x) hh
  rw [map_sum, map_zero] at eq
  have h := congrFun eq j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,Pi.zero_apply] at h
  simp only [Complex.coe_smul] at h
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.zero_apply]
  exact h


include hs μ ho in
theorem lcCurvature (hi : e p = b₀) (Q : Ball M.dim r) (he : Q.LC = lc R b₀ e)
    (i j a k : Fin M.dim) :
    pd i (Q.LC j) 0 a k - pd j (Q.LC i) 0 a k =
      rm A.g p (b₀ i) (b₀ j) (b₀ k) (b₀ a) := by
  let x := normalMap R b₀ 0
  have hz : tube A R x p := (chartZero R b₀).symm ▸ centerTube A R p
  have hy := chartMem R b₀
  have hV := tubeOpen R μ p
  let X := coord R b₀
  let Z := fun z => e z k
  have entry (l t : Fin M.dim) :
      pd l (Q.LC t) 0 a k = A.g.g x (e x a) (nabla A.g (X l) (nabla A.g (X t) Z) x) := by
    let Y := nabla A.g (X t) Z
    have hY := nabla_smooth A.g hV (coordSmooth R b₀ t) (hs k)
    have hdiff := (lcSmooth R b₀ e μ hs hy hz t).differentiableAt (by simp)
    let L := (Matrix.entryLinearMap ℝ ℝ a k).toContinuousLinearMap
    have hpd : pd l (lc R b₀ e t) 0 a k =
        pd l (fun y => lc R b₀ e t y a k) 0 :=
      (congrArg (fun D => D (Pi.single l 1)) (L.hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv).symm
    have hd := chartScalar R b₀ hy hV hz (A.g.smooth _ hV _ Y (hs a) hY) l
    have zero : A.g.g x (nabla A.g (X l) (fun z => e z a) x) (Y x) = 0 := by
      rw [orthoProduct (ho x hz)]
      apply Finset.sum_eq_zero
      intro d _
      change lc R b₀ e l 0 d a * _ = 0
      rw [← he,(Q.radialLC l).1,Matrix.zero_apply,zero_mul]
    rw [he]
    refine hpd.trans (hd.trans ?_)
    exact (compatible M A.g _ hV (X l) (fun z => e z a) Y (coordSmooth R b₀ l)
      (hs a) hY x hz).trans (by rw [zero,zero_add])
  rw [entry,entry,← map_sub,A.g.symm]
  have eq := representsCurvature M A.g _ hV (X i) (X j) Z (coordSmooth R b₀ i)
    (coordSmooth R b₀ j) (hs k) x hz (e x a)
  have hb : bracket (X i) (X j) x = 0 := coordBracket R b₀ i j hz
  have hzero : nabla A.g (bracket (X i) (X j)) Z x = 0 := by
    rw [nabla,hb]
    exact map_zero (leviLinear A.g (diff_of_smooth hV hz (hs k)))
  rw [curvature,hzero,sub_zero] at eq
  refine eq.trans ?_
  dsimp only [x,X,Z]
  rw [chartZero,coordZero,coordZero,hi]
  rfl

include μ in
theorem formCurvature {w : Coords E ι} (hw : RadialBasis A R p w)
    (i j : Fin M.dim) (a k : ι) :
    pd i (form R b₀ A.D w j) 0 a k - pd j (form R b₀ A.D w i) 0 a k =
    w p (bundleCurvature A.D (coord R b₀ i) (coord R b₀ j) (column w k) p) a := by
  let c := normalMap R b₀
  let x := c 0
  have hz : tube A R x p := by
    dsimp only [x,c]
    rw [chartZero]
    exact centerTube A R p
  have hy := chartMem R b₀
  have hV := tubeOpen R μ p
  let X := coord R b₀
  let Z := column w k
  let B := form R b₀ A.D w
  have near := (chartNear R b₀).eventually (hV.eventually_mem (centerTube A R p))
  have zero (l : Fin M.dim) : B l 0 = 0 := by
    refine (radial_jets (formSmooth R b₀ μ hw) ?_ l).1
    filter_upwards [near,c.open_source.eventually_mem hy] with y h₁ h₂
    exact formRadial R b₀ hw h₂ h₁
  have entry (l t : Fin M.dim) :
      pd l (B t) 0 a k = w x (bundleNabla A.D (X l) (bundleNabla A.D (X t) Z) x) a := by
    let Y := bundleNabla A.D (X t) Z
    have hY := A.D.smooth _ hV _ _ (hw.sm k) (coordSmooth R b₀ t)
    have hdiff := (formSmooth R b₀ μ hw t).differentiableAt (by simp)
    let L := ((Matrix.entryLinearMap ℂ ℂ a k).restrictScalars ℝ).toContinuousLinearMap
    have hpd : pd l (B t) 0 a k = pd l (fun y => w (c y) (Y (c y)) a) 0 :=
      (congrArg (fun D => D (Pi.single l 1)) (L.hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv).symm
    have hc := (normalMap_smooth R b₀).contMDiffAt (c.open_source.mem_nhds hy)
    have H := mfderiv_comp 0
      (((hw.toOrtho.smooth hV hY a).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at H
    have he := hw.toOrtho.derivative (show Unitary A.h A.D from A.metric) hV hz hY (X l x) a
    change _ = _ + (B l 0).mulVec _ a at he
    rw [zero,Matrix.zero_mulVec,Pi.zero_apply,add_zero] at he
    refine hpd.trans (Eq.trans ?_ he.symm)
    dsimp only [X,x,c]
    rw [← coordDirection R b₀ hy l]
    exact congrArg (fun L : Sobolev.X M →L[ℝ] ℂ => L (Pi.single l 1)) H
  have hb : bundleNabla A.D (bracket (X i) (X j)) Z x = 0 := by
    unfold bundleNabla covD X
    rw [coordBracket R b₀ i j hz,map_zero]
    rfl
  refine Eq.trans ?_ (congrArg (fun z => w z (bundleCurvature A.D (X i) (X j) Z z) a)
    (chartZero R b₀))
  change pd i (B j) 0 a k - pd j (B i) 0 a k = w x (bundleCurvature A.D (X i) (X j) Z x) a
  rw [entry,entry,bundleCurvature,hb,sub_zero,map_sub,Pi.sub_apply]
end NormalChart

def centralForm (B : Spin.Mat n) : ℂ :=
  (2 / (Fintype.card (Word n) : ℂ)) * Matrix.trace B

def centralLinear (n : ℕ) : Spin.Mat n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (((2 / (Fintype.card (Word n) : ℂ)) • Matrix.traceLinearMap (Word n) ℂ ℂ).restrictScalars ℝ)


theorem centralCurvature {A : Data E} {ρ : ℝ} (R : Normal A.g ρ) (b₀ : Frame M p)
    (μ : Volume A.g) {w : Coords E (Word M.dim)} (hw : RadialBasis A R p w)
    (i j : Fin M.dim) :
    pd i (fun y => centralForm (form R b₀ A.D w j y)) 0 -
      pd j (fun y => centralForm (form R b₀ A.D w i y)) 0 =
    centralForm (Matrix.of fun a k =>
      w p (bundleCurvature A.D (coord R b₀ i) (coord R b₀ j) (column w k) p) a) := by
  let B := form R b₀ A.D w
  let L := centralLinear M.dim
  have entry (l t : Fin M.dim) :
      pd l (fun y => centralForm (B t y)) 0 = L (pd l (B t) 0) := by
    have hd := (formSmooth R b₀ μ hw t).differentiableAt (by simp)
    exact congrArg (fun D => D (Pi.single l 1)) (L.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  refine (congrArg₂ (· - ·) (entry i j) (entry j i)).trans ?_
  rw [← map_sub]
  apply congrArg L
  ext a k
  exact formCurvature R b₀ μ hw i j a k
theorem centralSkew (B : Spin.Mat n) (h : B.conjTranspose = -B) :
    star (centralForm B) = -centralForm B := by
  have e : star (Matrix.trace B) = -Matrix.trace B := by
    rw [← Matrix.trace_conjTranspose,h,Matrix.trace_neg]
  simp [centralForm,star_mul,e,mul_comm]

def rotationForm (T : Rotation n) : Spin.Mat n :=
  ∑ i, ∑ j, ((T j i : ℂ) / 4) • (generator n i * generator n j)

theorem rotationComm (T : Rotation n) (h : T.transpose = -T) (k : Fin n) :
    rotationForm T * generator n k - generator n k * rotationForm T =
      vectorMatrix (fun i => T i k) := by
  unfold rotationForm vectorMatrix
  have comm (i j : Fin n) := SpinAction.commutator i j k
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,smul_mul_assoc,
    mul_smul_comm,← smul_sub,comm]
  simp only [smul_sub,Finset.sum_sub_distrib,
    smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hki : T k i = -T i k := congrFun (congrFun h i) k
  rw [hki,Complex.ofReal_neg]
  module

theorem rotationTrace (T : Rotation n) (h : T.transpose = -T) :
    Matrix.trace (rotationForm T) = 0 := by
  unfold rotationForm
  simp only [Matrix.trace_sum,Matrix.trace_smul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i = j
  · subst j
    have e : T i i = -T i i := congrFun (congrFun h i) i
    simp [show T i i = 0 by linarith]
  have e := congrArg Matrix.trace (SpinAction.generatorAnti i j hij)
  rw [Matrix.trace_neg, Matrix.trace_mul_comm (generator n j)] at e
  rw [CharZero.neg_eq_self_iff.mp e.symm,smul_zero]

theorem splitOmega (B : Spin.Mat n) (T : Rotation n) (h : T.transpose = -T)
    (comm : ∀ i, B * generator n i - generator n i * B = vectorMatrix (fun j => T j i)) :
    B = (centralForm B / 2) • (1 : Spin.Mat n) + rotationForm T := by
  let a := (B - rotationForm T) ∅ ∅
  have e : B - rotationForm T = a • (1 : Spin.Mat n) := by
    apply SpinAction.centralScalar
    intro i
    rw [sub_mul,mul_sub]
    have q := (comm i).trans (rotationComm T h i).symm
    exact sub_eq_zero.mp (by rw [show _ = _ from sub_sub_sub_comm _ _ _ _,q,sub_self])
  have tr := congrArg Matrix.trace e
  rw [Matrix.trace_sub, rotationTrace T h, sub_zero,Matrix.trace_smul,Matrix.trace_one,
    smul_eq_mul] at tr
  have hcard : (Fintype.card (Word n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ec : centralForm B / 2 = a := by
    unfold centralForm
    rw [tr]
    field_simp
  rw [ec]
  exact sub_eq_iff_eq_add.mp e

theorem cliffVector {e : Frame M x} (he : orthonormal g x e)
    (u : Coords E (Word M.dim))
    (hc : ∀ i l, u x (C.c x (e i) l) = (generator M.dim i).mulVec (u x l))
    (w : Tangent M x) (l : E.fiber x) :
    u x (C.c x w l) = (vectorMatrix (fun j => g.g x (e j) w)).mulVec (u x l) := by
  conv_lhs => rw [← e.sum_repr w]
  rw [map_sum,LinearMap.sum_apply,map_sum]
  simp only [map_smul,LinearMap.smul_apply,vectorMatrix,Matrix.sum_mulVec,Matrix.smul_mulVec,
    orthoComp he]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.coe_smul,map_smul,hc]

theorem spinComm {u : Coords E (Word M.dim)} (hu : Ortho C.h U u)
    (hU : IsOpen U) (hx : x ∈ U)
    (e : ∀ z, Frame M z) (hs : FrameOn M U e) (he : orthonormal g x (e x))
    (hc : ∀ᶠ y in 𝓝 x, ∀ i l, u y (C.c y (e y i) l) = (generator M.dim i).mulVec (u y l))
    (d : Tangent M x) (i : Fin M.dim) :
    omega C.D u x d * generator M.dim i - generator M.dim i * omega C.D u x d =
      vectorMatrix (fun j => g.g x (e x j) (leviCivita g (fun y => e y i) x d)) := by
  ext l j
  let s := column u j
  let Y := fun y => e y i
  let t : Sec E := fun y => C.c y (Y y) (s y)
  have H := hu.derivative C.unitary hU hx (C.smooth _ hU _ _ (hs i) (hu.sm j)) d l
  have eq : (fun y => u y (t y) l) =ᶠ[𝓝 x] fun _ => generator M.dim i l j := by
    filter_upwards [hc] with y hy
    simp only [t,Y,hy,s,column,LinearEquiv.apply_symm_apply,Matrix.mulVec_single_one]
    rfl
  rw [SpinAction.diffCongr eq,C.compatible _ hU _ _ (hs i) (hu.sm j) x hx d,map_add,
    cliffVector he u hc.self_of_nhds,hc.self_of_nhds,hc.self_of_nhds] at H
  simp only [column,LinearEquiv.apply_symm_apply,Matrix.mulVec_single_one,Pi.add_apply,
    diff,mfderiv_const,zero_apply,zero_add] at H
  rw [Matrix.sub_apply,sub_eq_iff_eq_add]
  exact (zero_add _).symm.trans H.symm

section Assembly
variable {P : FrameLift g o b} {f : SpinCoordinates E} {hu : Unitary h D}
  {H : Grading C} (Z : GaugeData C H P f h D hu hp N p)

include Z in
theorem makeBall (μ : Volume g) (even : Even M.dim) :
    ∃ Q : Getzler.Ball M.dim W.rank,
      Q.θ = theta (A := spinData C hp) N (P.e p p) Z.e ∧
      Q.LC = lc (A := spinData C hp) N (P.e p p) Z.e ∧
      Q.W = form (A := spinData C hp) N (P.e p p) D Z.w ∧
      Q.L = fun i y => centralForm (form (A := spinData C hp) N (P.e p p) C.D Z.u i y) := by
  let A := spinData C hp
  let K := transportData g C.closed hp h D hu
  let d := P.e p p
  have hd := P.orth p p (P.covers p)
  have hm := chartMem (A := A) N d
  have hz : tube A N (normalMap (A := A) N d 0) p := by
    erw [chartZero (A := A) N d]
    exact centerTube A N p
  have hθ := thetaSmooth (A := A) N d Z.e μ Z.smooth hm hz
  have h0 := thetaZero (A := A) N d Z.e Z.e0 hd
  obtain ⟨B,hB,hdual⟩ := smoothDual hθ h0
  have near : ∀ᶠ y in 𝓝 0, y ∈ (normalMap (A := A) N d).source ∧
      tube A N (normalMap (A := A) N d y) p :=
    ((normalMap (A := A) N d).open_source.eventually_mem hm).and
      ((chartNear (A := A) N d).eventually ((tubeOpen (A := A) N μ p).eventually_mem
        (centerTube A N p)))
  refine ⟨{
    even := even
    θ := theta (A := A) N d Z.e
    e := B
    LC := lc (A := A) N d Z.e
    W := form (A := A) N d D Z.w
    L := fun i y => centralForm (form (A := A) N d C.D Z.u i y)
    smooth := ⟨hθ,hB,fun i => ⟨lcSmooth (A := A) N d Z.e μ Z.smooth hm hz i,
      formSmooth (A := K) N d μ Z.twist i,
      (centralLinear M.dim).contDiff.contDiffAt.comp 0 (formSmooth (A := A) N d μ Z.spin i)⟩⟩
    origin := h0
    dual := hdual
    skew := ?_
    torsion := ?_
    radial := ?_
  },rfl,rfl,rfl,rfl⟩
  · filter_upwards [near] with y hy i
    exact ⟨lcSkew (A := A) N d Z.e μ Z.smooth Z.orth hy.2 i,
      Z.twist.toOrtho.skew hu (tubeOpen (A := K) N μ p) hy.2 _,
      centralSkew _ (Z.spin.toOrtho.skew C.unitary (tubeOpen (A := A) N μ p) hy.2 _)⟩
  · filter_upwards [near] with y hy
    exact torsion (A := A) N d Z.e μ Z.smooth Z.orth hy.1 hy.2
  · filter_upwards [near,chartRadius (A := A) N d] with y hy hr
    refine ⟨thetaRadial (A := A) N d Z.e Z.smooth Z.flat Z.e0 hd hr,
      lcRadial (A := A) N d Z.e μ Z.smooth Z.flat hy.1 hy.2,
      formRadial (A := K) N d Z.twist hy.1 hy.2,?_⟩
    have he := congrArg (centralLinear M.dim) (formRadial (A := A) N d Z.spin hy.1 hy.2)
    rw [map_sum,map_zero] at he
    simp only [map_smul] at he
    exact he

include Z in
theorem assemble (μ : Volume g) (even : Even M.dim) :
    ∃ B : Frames C H h D M.dim p,
      B.Q.LC = lc (A := spinData C hp) N (P.e p p) Z.e ∧
      B.Q.W = form (A := spinData C hp) N (P.e p p) D Z.w ∧
      B.Q.L = fun i y => centralForm (form (A := spinData C hp) N (P.e p p) C.D Z.u i y) := by
  obtain ⟨Q,hθ,hL,hW,hF⟩ := makeBall Z μ even
  let A := spinData C hp
  let d := P.e p p
  let c := normalMap (A := A) N d
  let V := {x | tube A N x p}
  have hV : IsOpen V := tubeOpen (A := A) N μ p
  have hm : 0 ∈ c.source := chartMem (A := A) N d
  have ht : Tendsto c (𝓝 0) (𝓝 p) := chartNear (A := A) N d
  have near : ∀ᶠ y in 𝓝 0, y ∈ c.source ∧ c y ∈ V :=
    (c.open_source.eventually_mem hm).and
      (ht.eventually (hV.eventually_mem (centerTube A N p)))
  refine ⟨{
    dim := rfl
    Q := Q
    chart := c
    center := chartZero (A := A) N d
    mem := hm
    smooth := normalMap_smooth (A := A) N d
    inverse := chartInv (A := A) N d
    metric := ?_
    u := Z.u
    w := Z.w
    U := V
    opened := hV
    base := centerTube A N p
    spin := Z.spin.toOrtho
    twist := Z.twist.toOrtho
    grade := ht.eventually Z.grade
    frame := ?_
    forms := ?_
  }, hL,hW,hF⟩
  · filter_upwards [near] with y hy v w
    dsimp only
    rw [hθ]
    refine (orthoProduct (Z.orth _ hy.2) _ _).trans ?_
    exact Finset.sum_congr rfl fun i _ =>
      congrArg₂ (· * ·) (thetaMul (A := A) N d Z.e hy.1 v i).symm
        (thetaMul (A := A) N d Z.e hy.1 w i).symm
  · filter_upwards [near,ht.eventually Z.cliff,Q.dual] with y hy hc he
    rw [hθ] at he
    exact ⟨Z.e (c y), Z.orth _ hy.2,fun i =>
      ⟨dualFrame (A := A) N d Z.e hy.1 (Z.orth _ hy.2) (Q.e y) he i,hc i⟩⟩
  · filter_upwards [near,ht.eventually Z.cliff.eventually_nhds,Q.skew] with y hy hc hk i
    erw [coordDirection (A := A) N d hy.1 i]
    refine ⟨?_,by rw [hW]; rfl⟩
    unfold spinForm
    rw [hF]
    apply splitOmega _ (Q.LC i y) (hk i).1
    rw [hL]
    exact spinComm (C := C) Z.spin.toOrtho hV hy.2 Z.e Z.smooth (Z.orth _ hy.2) hc _

end Assembly

theorem geometricModel (P : FrameLift g o b) (hd : M.dim = 2*m) (hm : 0 < m)
    (f : SpinCoordinates S) (H : Grading C₀) (hs : SpinMetric P f C₀.h)
    (ha : SpinAction P f C₀.c) (hc : Chirality P f H.gamma)
    (J : Grading C) (ht : Twist C₀ h D a C.h C.D C.c) (hj : J.gamma = twistedGamma H a)
    (μ : Volume g) (p : M) :
    ∃ B : LocalSpin J m W.rank p, ∀ i, B.s i = true := by
  have hp : 1 ≤ M.dim := by omega
  obtain ⟨δ,⟨N⟩⟩ := normal_exists (spinData C₀ hp)
  obtain ⟨Z⟩ := gaugeExists H hp N μ p P f hs ha hc h D ht.1
  obtain ⟨B,_,_,_⟩ := assemble Z μ hc.1
  let T : Frames C₀ H h D (2*m) p := hd ▸ B
  exact ⟨T.model J ht hj, fun _ => rfl⟩

theorem geometricHeat (P : FrameLift g o b) (hd : M.dim = 2*m) (hm : 0 < m)
    (f : SpinCoordinates S) (H : Grading C₀) (hs : SpinMetric P f C₀.h)
    (ha : SpinAction P f C₀.c) (hc : Chirality P f H.gamma)
    (J : Grading C) (ht : Twist C₀ h D a C.h C.D C.c) (hj : J.gamma = twistedGamma H a)
    (μ : Volume g) (hv : C05_02.Volume g μ.ν) :
    ∃ B : ∀ p, LocalSpin J m W.rank p, (∀ p i, (B p).s i = true) ∧
      FormulaAt J μ (fun p => density (B p).Q (B p).s) := by
  choose B hB using geometricModel P hd hm f H hs ha hc J ht hj μ
  exact ⟨B,hB,localIndex J hd B μ hv⟩


def twoLinear (n : ℕ) : (Fin n → Fin n → ℂ) →ₗ[ℂ] Λ n where
  toFun := twoForm
  map_add' f g := by simp only [twoForm, Pi.add_apply,add_div,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [twoForm,Pi.smul_apply,smul_eq_mul,mul_div_assoc,RingHom.id_apply,
      Finset.smul_sum,smul_smul]

theorem liftIntertwiner (A B : Fin n → Fin n → Coef r) (U V : Coef r)
    (hr : U * V = 1) (hl : V * U = 1) (he : ∀ i j, U * A i j = B i j * U) :
    ∃ T S : FM n r, (∀ i j z, Commute (T i j) z) ∧ T * S = 1 ∧ S * T = 1 ∧
      T * (Matrix.of fun a k => twoForm fun i j => A i j a k) =
        (Matrix.of fun a k => twoForm fun i j => B i j a k) * T := by
  let f := algebraMap ℂ (Λ n)
  refine ⟨U.map f,V.map f,fun i j z => Algebra.commutes (U i j) z,?_,?_,?_⟩
  · rw [← Matrix.map_mul,hr,Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul,hl,Matrix.map_one _ (map_zero f) (map_one f)]
  ext a k
  have h : ∑ l, U a l • (fun i j => A i j l k) =
      ∑ l, U l k • (fun i j => B i j a l) := by
    funext i j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [Matrix.mul_apply,mul_comm] using congrFun (congrFun (he i j) a) k
  have H := congrArg (twoLinear n) h
  simp only [map_sum,map_smul] at H
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply,f,
    ← Algebra.smul_def,← Algebra.commutes]
  exact H

theorem liftBasisChange (A B : Fin n → Fin n → Coef r)
    (u : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ))
    (he : ∀ i j v, u ((A i j).mulVec v) = (B i j).mulVec (u v)) :
    ∃ T S : FM n r, (∀ i j z, Commute (T i j) z) ∧ T * S = 1 ∧ S * T = 1 ∧
      T * (Matrix.of fun a k => twoForm fun i j => A i j a k) =
        (Matrix.of fun a k => twoForm fun i j => B i j a k) * T := by
  apply liftIntertwiner A B (LinearMap.toMatrix' u.toLinearMap)
    (LinearMap.toMatrix' u.symm.toLinearMap)
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
      Matrix.one_mulVec]
    exact u.apply_symm_apply _
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
      Matrix.one_mulVec]
    exact u.symm_apply_apply _
  · intro i j
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact he i j _

theorem centralRotation (T : Rotation n) (hs : T.transpose = -T) (z : ℂ) :
    centralForm (rotationForm T + (z / 2) • (1 : Spin.Mat n)) = z := by
  rw [centralForm,Matrix.trace_add,rotationTrace T hs,zero_add,Matrix.trace_smul,
    Matrix.trace_one,smul_eq_mul]
  have hn : (Fintype.card (Word n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp


section Tensorial
open VectorField Bundle
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : TangentField M} {s t : Sec E} {B : E.Connection}
  (hu : Unitary k B) (L : ℂ →L[ℝ] ℝ)

def pairingField (k : E.Metric) (L : ℂ →L[ℝ] ℝ) (s t : Sec E) (y : M) :=
  L (k.h y (s y) (t y))

theorem pairingSmooth (ho : IsOpen U) (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    ScalarOn M U (pairingField k L s t) :=
  L.contMDiff.comp_contMDiffOn (k.smooth _ ho _ _ hs ht)

include hu in
theorem firstPair (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (X : TangentField M) :
    Geometry.d (pairingField k L s t) x (X x) =
      pairingField k L (bundleNabla B X s) t x + pairingField k L s (bundleNabla B X t) x := by
  have hd := ((k.smooth U ho _ _ hs ht).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  change mfderiv M.model 𝓘(ℝ, ℝ) (L ∘ fun y => k.h y (s y) (t y)) x (X x) =
    L (k.h x (covD B s x (X x)) (t x)) + L (k.h x (s x) (covD B t x (X x)))
  rw [mfderiv_comp_apply x ((L.contMDiff (n := ∞)).mdifferentiable (by simp) _) hd,
    mfderiv_eq_fderiv,L.fderiv,← map_add,← hu U ho _ _ hs ht x hx]
  rfl

include hu in
theorem secondPair (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (X : TangentField M) (hY : VectorFieldOn M U Y) :
    act X (act Y (pairingField k L s t)) x =
      pairingField k L (bundleNabla B X (bundleNabla B Y s)) t x +
      pairingField k L (bundleNabla B Y s) (bundleNabla B X t) x +
      (pairingField k L (bundleNabla B X s) (bundleNabla B Y t) x +
       pairingField k L s (bundleNabla B X (bundleNabla B Y t)) x) := by
  have ha : E.SectionOn U (bundleNabla B Y s) := B.smooth U ho _ _ hs hY
  have hb : E.SectionOn U (bundleNabla B Y t) := B.smooth U ho _ _ ht hY
  have e : act Y (pairingField k L s t) =ᶠ[𝓝 x] fun y =>
      pairingField k L (bundleNabla B Y s) t y + pairingField k L s (bundleNabla B Y t) y :=
    eventuallyEq_of_mem (ho.mem_nhds hx) fun _ hy => firstPair hu L ho hy hs ht Y
  rw [act,d_congr e,d_add (diff_scalar_on ho hx (pairingSmooth (k := k) L ho ha ht))
    (diff_scalar_on ho hx (pairingSmooth (k := k) L ho hs hb)),
    firstPair hu L ho hx ha ht X,firstPair hu L ho hx hs hb X]

theorem metricSub (k : E.Metric) (a b c : E.fiber x) :
    k.h x (a-b) c = k.h x a c - k.h x b c := by
  rw [eq_sub_iff_add_eq,← k.add,sub_add_cancel]

theorem metricSubRight (k : E.Metric) (a b c : E.fiber x) :
    k.h x a (b-c) = k.h x a b - k.h x a c := by
  rw [k.hermitian x (b-c),metricSub,star_sub,← k.hermitian,← k.hermitian]

include hu in
theorem curvatureSkew (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    k.h x (bundleCurvature B X Y s x) (t x) = -k.h x (s x) (bundleCurvature B X Y t x) := by
  have eq (L : ℂ →L[ℝ] ℝ) :
      L (k.h x (bundleCurvature B X Y s x) (t x)) =
        L (-k.h x (s x) (bundleCurvature B X Y t x)) := by
    have H := act_commute ho hx (pairingSmooth (k := k) L ho hs ht) hX hY
    rw [secondPair hu L ho hx hs ht X hY, secondPair hu L ho hx hs ht Y hX,
      act,firstPair hu L ho hx hs ht] at H
    unfold pairingField at H
    simp only [bundleCurvature,metricSub,metricSubRight,map_neg,map_sub]
    linarith only [H]
  exact Complex.ext (eq Complex.reCLM) (eq Complex.imCLM)


theorem curvAdd (B : E.Connection) (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (hX : VectorFieldOn M U X) (hZ : VectorFieldOn M U Z) (Y : TangentField M) :
    bundleCurvature B (X + Z) Y s x =
      bundleCurvature B X Y s x + bundleCurvature B Z Y s x := by
  have e : bundleNabla B (X + Z) s = fun y => bundleNabla B X s y + bundleNabla B Z s y := by
    funext y
    exact map_add (B.D s y) _ _
  have a := B.add U ho (bundleNabla B X s) (bundleNabla B Z s)
    (B.smooth U ho _ _ hs hX) (B.smooth U ho _ _ hs hZ) x hx
  have h₁ : bundleNabla B (X + Z) (bundleNabla B Y s) x =
      bundleNabla B X (bundleNabla B Y s) x + bundleNabla B Z (bundleNabla B Y s) x :=
    map_add (B.D _ x) _ _
  have h₂ : bundleNabla B Y (bundleNabla B (X + Z) s) x =
      bundleNabla B Y (bundleNabla B X s) x + bundleNabla B Y (bundleNabla B Z s) x := by
    rw [e]
    exact DFunLike.congr_fun a (Y x)
  have h₃ : bundleNabla B (bracket (X + Z) Y) s x =
      bundleNabla B (bracket X Y) s x + bundleNabla B (bracket Z Y) s x := by
    unfold bundleNabla bracket
    rw [mlieBracket_add_left (diff_of_smooth ho hx hX) (diff_of_smooth ho hx hZ)]
    exact map_add (B.D _ x) _ _
  unfold bundleCurvature
  rw [h₁,h₂,h₃]
  abel

theorem curvSmul (B : E.Connection) (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    {r : M → ℝ} (hr : ScalarOn M U r) (hX : VectorFieldOn M U X) (Y : TangentField M) :
    bundleCurvature B (r • X) Y s x =
      (r x : ℂ) • bundleCurvature B X Y s x := by
  have e : bundleNabla B (r • X) s = fun y => (r y : ℂ) • bundleNabla B X s y := by
    funext y
    rw [Complex.coe_smul]
    exact map_smul (B.D s y) _ _
  have a := B.leibniz U ho (fun y => (r y : ℂ)) (bundleNabla B X s)
    (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hr) (B.smooth U ho _ _ hs hX) x hx (Y x)
  change _ = diff (fun y => Complex.ofRealCLM (r y)) x (Y x) • bundleNabla B X s x +
    (r x : ℂ) • covD B (bundleNabla B X s) x (Y x) at a
  rw [SpinAction.diffCLM (ho.mem_nhds hx) hr] at a
  let q : ℝ := mfderiv M.model 𝓘(ℝ,ℝ) r x (Y x)
  have h₁ : bundleNabla B (r • X) (bundleNabla B Y s) x =
      (r x : ℂ) • bundleNabla B X (bundleNabla B Y s) x := by
    rw [Complex.coe_smul]
    exact map_smul (B.D _ x) _ _
  have h₂ : bundleNabla B Y (bundleNabla B (r • X) s) x =
      (q : ℂ) • bundleNabla B X s x + (r x : ℂ) • bundleNabla B Y (bundleNabla B X s) x := by
    rw [e]
    exact a
  have h₃ : bundleNabla B (bracket (r • X) Y) s x =
      -((q : ℂ) • bundleNabla B X s x) + (r x : ℂ) • bundleNabla B (bracket X Y) s x := by
    unfold bundleNabla bracket covD
    rw [mlieBracket_smul_left (diff_scalar_on ho hx hr) (diff_of_smooth ho hx hX),
      map_add,map_smul,map_smul,neg_smul,Complex.coe_smul,Complex.coe_smul]
    rfl
  unfold bundleCurvature
  rw [h₁,h₂,h₃,smul_sub,smul_sub]
  abel

theorem curvExpand (B : E.Connection) (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (hX : VectorFieldOn M U X) (Y : TangentField M) (e : ∀ y, Frame M y)
    (he : FrameOn M U e) (hg : ∀ y ∈ U, orthonormal g y (e y)) :
    bundleCurvature B X Y s x = ∑ i, (g.g x (e x i) (X x) : ℂ) •
      bundleCurvature B (fun y => e y i) Y s x := by
  let c (i : Fin M.dim) (y : M) := g.g y (e y i) (X y)
  let T (i : Fin M.dim) : TangentField M := c i • (fun y => e y i)
  have hc (i) : ScalarOn M U (c i) := g.smooth _ ho _ _ (he i) hX
  have ht (i) : VectorFieldOn M U (T i) := (hc i).smul_section (he i)
  have hsum (l : Finset (Fin M.dim)) : VectorFieldOn M U (fun y => ∑ i ∈ l, T i y) :=
    ContMDiffOn.sum_section fun i _ => ht i
  have eq : X =ᶠ[𝓝 x] fun y => ∑ i, T i y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [T,c,Pi.smul_apply',orthoComp (hg y hy)]
    exact ((e y).sum_repr _).symm
  let W : TangentField M := fun y => ∑ i, T i y
  have loc := B.locality _ ho (bundleNabla B X s) (bundleNabla B W s)
    (B.smooth _ ho _ _ hs hX) (B.smooth _ ho _ _ hs (hsum .univ)) (by
      intro y hy
      have h : X y = W y := by
        simp only [W,T,c,Pi.smul_apply',orthoComp (hg y hy)]
        exact ((e y).sum_repr _).symm
      exact congrArg (covD B s y) h) x hx
  have hbr : bracket X Y x = bracket W Y x := eq.mlieBracket_vectorField_eq EventuallyEq.rfl
  have hw : bundleCurvature B X Y s x = bundleCurvature B W Y s x := by
    have ex : X x = W x := eq.self_of_nhds
    unfold bundleCurvature
    exact congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (congrArg (covD B (bundleNabla B Y s) x) ex)
        (DFunLike.congr_fun loc (Y x)))
      (congrArg (covD B s x) hbr)
  rw [hw]
  suffices ∀ l : Finset (Fin M.dim), bundleCurvature B (fun y => ∑ i ∈ l, T i y) Y s x =
      ∑ i ∈ l, (c i x : ℂ) • bundleCurvature B (fun y => e y i) Y s x from this .univ
  intro l
  induction l using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : VectorFieldOn M U (0 : TangentField M) := contMDiffOn_zeroSection _ _
    have h := curvAdd B ho hx hs h0 h0 Y
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (curvAdd B ho hx hs (ht i) (hsum l) Y).trans
      (congrArg₂ (· + ·) (curvSmul B ho hx hs (hc i) (he i) Y) ih)


theorem metricSep (k : E.Metric) {a b : E.fiber x}
    (h : ∀ w, k.h x a w = k.h x b w) : a = b := by
  by_contra hn
  have hp := k.positive x (a-b) (sub_ne_zero.mpr hn)
  rw [metricSub,h,sub_self,map_zero] at hp
  exact lt_irrefl _ hp

def fixedSec (x : M) (v : E.fiber x) : Sec E :=
  fun y => (E.coord x y).symm (E.coord x x v)

theorem fixedSmooth (v : E.fiber x) : E.SectionOn (E.patch x) (fixedSec x v) :=
  fun b i => (E.transition b x (E.coord x x v) i).mono (fun _ hy => ⟨hy.2,hy.1⟩)

theorem fixedValue (v : E.fiber x) : fixedSec x v x = v :=
  (E.coord x x).symm_apply_apply _

def endValue (B : E.Connection) (x : M) (u v : Tangent M x) (z : E.fiber x) :=
  bundleCurvature B (extend x u) (extend x v) (fixedSec x z) x

include hu in
theorem endPair (u v : Tangent M x) (a b : E.fiber x) :
    k.h x (endValue B x u v a) b = -k.h x a (endValue B x u v b) := by
  have H := curvatureSkew hu ((E.opened x).inter (isOpen_extChartAt_source x))
    ⟨E.covers x,mem_extChartAt_source x⟩ (restrictSec (fixedSmooth a) inter_subset_left)
    (restrictSec (fixedSmooth b) inter_subset_left)
    ((extend_smooth x u).mono inter_subset_right) ((extend_smooth x v).mono inter_subset_right)
  rw [fixedValue,fixedValue] at H
  exact H

def curvatureEnd (hu : Unitary k B) (x : M) (u v : Tangent M x) : Module.End ℂ (E.fiber x) where
  toFun := endValue B x u v
  map_add' a b := by
    apply metricSep k
    intro w
    rw [k.add,endPair hu,endPair hu,endPair hu,k.add,neg_add]
  map_smul' c a := by
    apply metricSep k
    intro w
    rw [k.linear,endPair hu,endPair hu,k.linear,mul_neg,RingHom.id_apply]

include hu in
theorem endSection (u v : Tangent M x) (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) :
    bundleCurvature B (extend x u) (extend x v) s x = curvatureEnd hu x u v (s x) := by
  apply metricSep k
  intro w
  have H := curvatureSkew hu (ho.inter ((E.opened x).inter (isOpen_extChartAt_source x)))
    ⟨hx,E.covers x,mem_extChartAt_source x⟩ (restrictSec hs inter_subset_left)
    (restrictSec (fixedSmooth w) (fun _ h => h.2.1))
    ((extend_smooth x u).mono (fun _ h => h.2.2)) ((extend_smooth x v).mono (fun _ h => h.2.2))
  rw [fixedValue] at H
  exact H.trans (endPair hu u v (s x) w).symm


include hu in
theorem curvFields (P : FrameLift g o b) (ho : IsOpen U) (hx : x ∈ U)
    (hs : E.SectionOn U s) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    bundleCurvature B X Y s x = curvatureEnd hu x (X x) (Y x) (s x) := by
  let V := U ∩ P.U x ∩ (extChartAt M.model x).source
  have hv : IsOpen V := (ho.inter (P.opened x)).inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨⟨hx,P.covers x⟩,mem_extChartAt_source x⟩
  have hVU : V ⊆ U := fun _ h => h.1.1
  have he : FrameOn M V (P.e x) := fun i => (P.smooth x i).mono fun _ h => h.1.2
  have hg : ∀ y ∈ V, orthonormal g y (P.e x y) := fun y h => P.orth x y h.1.2
  have swap (T : TangentField M) (hT : VectorFieldOn M U T) (R : TangentField M) :
      bundleCurvature B T R s x = bundleCurvature B (extend x (T x)) R s x := by
    rw [curvExpand B hv hm (restrictSec hs hVU) (hT.mono hVU) R _ he hg,
      curvExpand B hv hm (restrictSec hs hVU)
        ((extend_smooth x (T x)).mono inter_subset_right) R _ he hg,extend_self]
  rw [swap X hX,bundle_swap x B,swap Y hY,bundle_swap x B (extend x (Y x))]
  simp only [neg_neg]
  exact endSection hu _ _ ho hx hs

def inBasis (A : Module.End ℂ (E.fiber x)) (u : E.fiber x ≃ₗ[ℂ] (ι → ℂ)) : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (u.toLinearMap.comp (A.comp u.symm.toLinearMap))

theorem inBasis_apply (A : Module.End ℂ (E.fiber x)) (u : E.fiber x ≃ₗ[ℂ] (ι → ℂ))
    (z : ι → ℂ) : (inBasis A u).mulVec z = u (A (u.symm z)) :=
  LinearMap.toMatrix'_mulVec _ _

include hu in
theorem preferred (u v : Tangent M x) :
    Characteristic.bundleMatrix B x u v = inBasis (curvatureEnd hu x u v) (E.coord x x) := by
  ext i j
  let s : Sec E := fun y => (E.coord x y).symm (Pi.single j 1)
  have hs : E.SectionOn (E.patch x) s := fun a b =>
    (E.transition a x _ b).mono (fun _ hy => ⟨hy.2,hy.1⟩)
  let z := E.coord x x (bundleCurvature B (extend x u) (extend x v) s x) i
  change (z.re : ℂ) + Complex.I * (z.im : ℂ) = E.coord x x (curvatureEnd hu x u v (s x)) i
  rw [mul_comm,Complex.re_add_im]
  unfold z
  rw [endSection hu u v (E.opened x) (E.covers x) hs]

include hu in
theorem lineTrace {P : FrameLift g o true} {α : LocalForm M} {l : SpinC.LineCoords E}
    (hl : SpinC.LineFrame P k B α l) (x : M) (u v : Tangent M x) :
    SpinC.lineCurv B l x x u v = Matrix.trace (Characteristic.bundleMatrix B x u v) := by
  let A := curvatureEnd hu x u v
  let e := l x x
  let z := e (A (e.symm 1))
  have hr : E.rank = 1 := by
    have h := ((E.coord x x).symm.trans e).finrank_eq
    simpa using h
  have scalar (w : E.fiber x) : A w = z • w := by
    have hw : w = e w • e.symm 1 := e.injective (by rw [map_smul,e.apply_symm_apply,smul_eq_mul,mul_one])
    apply e.injective
    rw [map_smul]
    conv_lhs => rw [hw,map_smul,map_smul]
    exact mul_comm _ _
  have eq : inBasis A (E.coord x x) = z • (1 : Coef E.rank) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [inBasis_apply,scalar,map_smul,LinearEquiv.apply_symm_apply,Matrix.smul_mulVec,
      Matrix.one_mulVec]
  unfold SpinC.lineCurv
  rw [endSection hu u v (P.opened x) (P.covers x) (hl.2.2.1 x 1),preferred hu,eq,
    Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,hr,Nat.cast_one,smul_eq_mul,mul_one]
end Tensorial

section CurvatureComparison
set_option backward.isDefEq.respectTransparency false
variable {P : FrameLift g o b} {f : SpinCoordinates E} {α : LocalForm M} {F : ScalarCurv M}

theorem spinEnd (hF : Central P α F) (hf : Associated P f) (ha : SpinAction P f C.c)
    (hd : SpinConnection P f α C.D) (x : M) (v w : Tangent M x) (u : Spinor M.dim) :
    curvatureEnd C.unitary x v w ((f x x).symm u) =
      (1/4 : ℂ) • SpinC.grav C (P.e x x) v w ((f x x).symm u) +
      (F x v w / 2) • (f x x).symm u := by
  have hh := endSection C.unitary v w (P.opened x) (P.covers x) (hf.2 x u)
  refine hh.symm.trans ?_
  cases b with
  | false =>
    simp only [Central,Bool.false_eq_true,if_false] at hF
    obtain ⟨rfl,rfl⟩ := hF
    rw [zero_div,zero_smul,add_zero]
    exact C0503.spinLift C P f ha hd hf x (P.covers x) v w u
  | true =>
    simp only [Central,if_true] at hF
    obtain ⟨L,k,B,hL,rfl⟩ := hF
    obtain ⟨l,hl⟩ := SpinC.lineFrames hL
    dsimp only
    rw [← lineTrace hL.1 hl]
    exact SpinC.spinCurvature C P f hl hf ha hd (P.covers x) (P.e x x)
      (P.orth x x (P.covers x)) u v w

theorem spinTrace (hF : Central P α F) (hf : Associated P f) (ha : SpinAction P f C.c)
    (hd : SpinConnection P f α C.D) (x : M) (v w : Tangent M x) :
    centralForm (inBasis (curvatureEnd C.unitary x v w) (f x x)) = F x v w := by
  let T : Rotation M.dim := Matrix.of fun j i => rm g x v w (P.e x x i) (P.e x x j)
  have ht : T.transpose = -T := by
    ext i j
    exact lastSkew g v w _ _
  refine Eq.trans (congrArg centralForm ?_) (centralRotation T ht (F x v w))
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [inBasis_apply,spinEnd hF hf ha hd]
  simp only [map_add,map_smul,SpinC.grav,map_sum,ha x x (P.covers x),
    LinearEquiv.apply_symm_apply,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    rotationForm,T,Matrix.sum_mulVec,Matrix.of_apply,Matrix.mulVec_mulVec]
  simp only [Finset.smul_sum,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  ring

theorem chartCurvature {A : Data E} {ρ : ℝ} (R : Normal A.g ρ)
    (P : FrameLift A.g o b) (μ : Volume A.g) {w : Coords E ι} (hw : RadialBasis A R p w)
    (i j : Fin M.dim) :
    (Matrix.of fun a k => w p (bundleCurvature A.D
      (coord (A := A) R (P.e p p) i) (coord (A := A) R (P.e p p) j) (column w k) p) a) =
    inBasis (curvatureEnd (show Unitary A.h A.D from A.metric) p (P.e p p i) (P.e p p j)) (w p) := by
  ext a k
  rw [Matrix.of_apply,curvFields (show Unitary A.h A.D from A.metric) P
    (tubeOpen (A := A) R μ p) (centerTube A R p) (hw.sm k)
    (coordSmooth (A := A) R (P.e p p) i) (coordSmooth (A := A) R (P.e p p) j),
    coordZero (A := A),coordZero (A := A)]
  rfl

end CurvatureComparison

def matched (H : Grading C₀) (h : W.Metric) (D : W.Connection)
    (P : FrameLift g o b) (F : ScalarCurv M) (p : M) (hd : M.dim = n) : Prop :=
  let e := fun i : Fin n => P.e p p (Fin.cast hd.symm i)
  ∃ B : Frames C₀ H h D n p,
    (∀ i j a d, pd i (B.Q.LC j) 0 a d - pd j (B.Q.LC i) 0 a d =
      rm g p (e i) (e j) (e d) (e a)) ∧
    (∀ i j, pd i (B.Q.L j) 0 - pd j (B.Q.L i) 0 = F p (e i) (e j)) ∧
    ∃ u : (Fin W.rank → ℂ) ≃ₗ[ℂ] (Fin W.rank → ℂ), ∀ i j v,
      u ((pd i (B.Q.W j) 0 - pd j (B.Q.W i) 0).mulVec v) =
      (Characteristic.bundleMatrix D p (e i) (e j)).mulVec (u v)

theorem matchedExists (P : FrameLift g o b) (hd : M.dim = n) (hp : 1 ≤ M.dim)
    {α : LocalForm M} {F : ScalarCurv M} (hF : Central P α F)
    (f : SpinCoordinates S) (H : Grading C₀) (hf : Associated P f) (hs : SpinMetric P f C₀.h)
    (ha : SpinAction P f C₀.c) (hn : SpinConnection P f α C₀.D) (hc : Chirality P f H.gamma)
    (hu : Unitary h D) (μ : Volume g) (p : M) : matched H h D P F p hd := by
  subst n
  let A := spinData C₀ hp
  let K := transportData g C₀.closed hp h D hu
  let d := P.e p p
  obtain ⟨δ,⟨N⟩⟩ := normal_exists A
  obtain ⟨Z⟩ := gaugeExists H hp N μ p P f hs ha hc h D hu
  obtain ⟨B,hLC,hW,hL⟩ := assemble Z μ hc.1
  refine ⟨B,lcCurvature (A := A) N d Z.e μ Z.smooth Z.orth Z.e0 B.Q hLC,?_,
    (Z.w p).symm.trans (W.coord p p),?_⟩
  · intro i j
    rw [hL]
    refine (centralCurvature (A := A) N d μ Z.spin i j).trans ?_
    rw [chartCurvature (A := A) N P μ Z.spin i j,Z.u0]
    exact spinTrace hF hf ha hn p (d i) (d j)
  · intro i j v
    have eq : pd i (B.Q.W j) 0 - pd j (B.Q.W i) 0 =
        inBasis (curvatureEnd hu p (d i) (d j)) (Z.w p) := by
      rw [hW]
      refine Eq.trans ?_ (chartCurvature (A := K) N P μ Z.twist i j)
      ext a k
      exact formCurvature (A := K) N d μ Z.twist i j a k
    rw [eq,preferred hu,inBasis_apply,inBasis_apply]
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl

theorem synchronousModels : HasSynchronousModels := by
  intro m hm M g o b S W E P hd α F hF f C H hf hs ha hn hc h D a B J ht hj μ p
  obtain ⟨T,hR,hL,u,he⟩ :=
    matchedExists P hd (by omega) hF f H hf hs ha hn hc ht.1 μ p
  let e := fun i : Fin (2*m) => P.e p p (Fin.cast hd.symm i)
  obtain ⟨U,V,hc,hr,hl,hq⟩ := liftBasisChange
    (fun i j => pd i (T.Q.W j) 0 - pd j (T.Q.W i) 0)
    (fun i j => Characteristic.bundleMatrix D p (e i) (e j)) u he
  exact ⟨⟨T.model J ht hj,fun _ => rfl,hR,hL,U,V,hc,hr,hl,hq⟩⟩

end Moving

theorem twistedIndex : twistedResult := twistedIndexOfModels Moving.synchronousModels

end IndexGeometry.GEO12.D01_07
