import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Conformal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SliceRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeSlice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeGreenC2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeTimeIntegrals
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeQuotientCalculus

noncomputable section
open Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Yamabe.SliceData
open Geometry Parabolic.Systems TensorCalculus
variable {M : Manifold}

theorem section_iff (U : Set M) (u : M → ℝ) :
    (line M).SectionOn U u ↔ ScalarOn M U u := by
  constructor
  · intro h x hx
    exact ((h x 0).mono (show U ⊆ U ∩ univ from fun y hy => ⟨hy, trivial⟩)) x hx
  · intro h a i
    exact h.mono inter_subset_left

def connection (M : Manifold) : (line M).Connection where
  D u x := (mfderiv M.model 𝓘(ℝ, ℝ) u x).toLinearMap
  smooth U ho s X hs hX := (section_iff U _).mpr
    (Transport.Native.directional_smooth ho ((section_iff U s).mp hs) hX)
  locality U ho s t _ _ he x hx := by
    apply LinearMap.ext
    intro v
    exact d_congr (x := x) (f := s) (h := t) (Filter.eventuallyEq_of_mem
      (ho.mem_nhds hx) he) v
  add U ho s t hs ht x hx := by
    apply LinearMap.ext
    intro v
    exact d_add (diff_scalar_on ho hx ((section_iff U s).mp hs))
      (diff_scalar_on ho hx ((section_iff U t).mp ht)) v
  leibniz U ho f s hf hs x hx v := by
    change d (fun y => f y * s y) x v = d f x v * s x + f x * d s x v
    rw [d_mul (diff_scalar_on ho hx hf) (diff_scalar_on ho hx ((section_iff U s).mp hs))]
    ring

theorem scalar_time (I : Set ℝ) (v : ℝ → M → ℝ) (t : ℝ) (x : M) :
    timeDerivative (E := line M) I v t x = derivWithin (fun s => v s x) I t := by
  let f : ℝ → Fin 1 → ℝ := fun s _ => v s x
  change derivWithin f I t 0 = _
  by_cases h : DifferentiableWithinAt ℝ (fun s => v s x) I t
  · rw [derivWithin_pi (φ := f) (fun _ => h)]
  · have hn : ¬ DifferentiableWithinAt ℝ f I t :=
      fun hf => h (differentiableWithinAt_pi.mp hf 0)
    rw [derivWithin_zero_of_not_differentiableWithinAt hn,
      derivWithin_zero_of_not_differentiableWithinAt h]
    rfl

theorem admissible_iff (G : Background (line M)) (g : RiemannianMetric M)
    (t : ℝ) (u : M → ℝ) : admissible G (data g) t u ↔ ∀ x, 0 < u x := by
  constructor
  · exact fun h x => (h x).2
  · intro h x
    exact ⟨⟨x, ⟨⟨mem_extChartAt_source x, trivial⟩, trivial⟩, rfl⟩, h x⟩

theorem integral_empty [IsEmpty M] (P : ChartPartition M) (g : RiemannianMetric M)
    (f : M → ℝ) : integral P g f = 0 := by
  unfold integral
  let : IsEmpty P.indices := ⟨fun i => isEmptyElim (P.center i)⟩
  exact tsum_empty

theorem realize_empty [IsEmpty M] (hc : Closed M) (P : ChartPartition M)
    (g : RiemannianMetric M) : realization P g := by
  let A : Sobolev.Partition (line M) univ :=
    { count := 0
      center := Fin.elim0
      cut := Fin.elim0
      smooth := fun j => Fin.elim0 j
      nonneg := fun j => Fin.elim0 j
      subordinate := fun j => Fin.elim0 j
      unity := fun x => isEmptyElim x }
  let G : Background (line M) := ⟨hc,g,connection M,A⟩
  have hQ : QuasilinearSystem G (data g) :=
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  refine ⟨section_iff univ, ?_, scalar_time, ?_, ?_, G, rfl, fun _ _ _ => rfl, hQ,
    admissible_iff G g, fun _ _ _ x => isEmptyElim x, ?_⟩
  · intro I v
    exact ⟨fun _ z => isEmptyElim z.2, fun _ x => isEmptyElim x⟩
  · intro u _ _
    exact ⟨fun ⟨x⟩ => isEmptyElim x, fun _ => by
      simp [average, denominator, integral_empty]⟩
  · intro u _ _
    constructor
    · intro g' _
      simp [average, denominator, r, integral_empty]
    · intro h _
      simpa [average, denominator, variation, integral_empty] using
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · intro α ha hb
    have hf : forcing P g = 0 := funext fun _ => funext fun _ => funext fun x => isEmptyElim x
    have hs := Support.SliceRegularity.full_zero G (data g) α hQ ha hb
    rw [← hf] at hs
    obtain ⟨J,h₀,hm,hr,ht⟩ := hs.1.2.2
    exact ⟨hs,J,h₀,hm,hr,ht,fun _ _ _ _ _ _ _ _ _ _ _ x => isEmptyElim x⟩

theorem variation_of_derivatives (P : ChartPartition M) (g : RiemannianMetric M)
    (u h : M → ℝ) (hd : 0 < denominator P g u)
    (hE : HasDerivAt (fun s : ℝ => energy P g (u + s • h))
      (2 * integral P g (fun x => L₀ g u x * h x)) 0)
    (hD : HasDerivAt (fun s : ℝ => denominator P g (u + s • h))
      (q M.dim * integral P g (fun x => u x ^ (q M.dim - 1) * h x)) 0) :
    HasDerivAt (fun s : ℝ => average P g (u + s • h)) (variation P g u h) 0 := by
  have hn : denominator P g (u + (0 : ℝ) • h) ≠ 0 := by simpa using hd.ne'
  convert hE.div hD hn using 1
  · rfl
  simp only [variation, average, zero_smul, add_zero]
  field_simp

theorem forcing_derivative (P : ChartPartition M) (g : RiemannianMetric M)
    (t : ℝ) (u h : M → ℝ)
    (hr : HasDerivAt (fun s : ℝ => average P g (u + s • h)) (variation P g u h) 0)
    (x : M) :
    HasDerivAt (fun s : ℝ => (forcing P g t (u + s • h) x : ℝ))
      (c M.dim * (average P g u * h x + u x * variation P g u h)) 0 := by
  have hv := ((hasDerivAt_id' (0 : ℝ)).mul_const (h x)).const_add (u x)
  convert (hv.const_mul (c M.dim)).mul hr using 1
  · rfl
  simp
  ring

theorem atlas_exists (hc : Closed M) : Nonempty (Sobolev.Partition (line M) univ) := by
  classical
  let : CompactSpace M := hc.1
  let U := fun a : M => (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) a).source
  have ho : ∀ a, IsOpen (U a) := fun a => (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) a).open_source
  have hcov : (univ : Set M) ⊆ ⋃ a, U a :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  let e := (Fintype.equivFin s).symm
  let b := fun i => (e i).val
  have hv : (univ : Set M) ⊆ ⋃ i, U (b i) := by
    intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨ha,hx⟩ := mem_iUnion.mp ha
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
    exact mem_iUnion.mpr ⟨i, by simpa [b,hi] using hx⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun i => U (b i)) (fun _ => ho _) hv
  exact ⟨{
    count := Fintype.card s
    center := b
    cut := fun i => ρ i
    smooth := fun i => (ρ i).contMDiff.contMDiffOn
    nonneg := fun i x _ => ρ.nonneg i x
    subordinate := fun i _ hx => ⟨by rw [Sobolev.chart, extChartAt_source]; exact hρ i hx,trivial⟩
    unity := fun x hx => by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx }⟩

open Sobolev Transport.Native
open scoped Topology

theorem domain_line (b : M) : domain (line M) b univ = (chart b).target := by
  change chart b '' (((chart b).source ∩ univ) ∩ univ) = _
  rw [inter_univ, inter_univ, PartialEquiv.image_source_eq_target]

theorem smoothPath_iff (I : Set ℝ) (v : ℝ → M → ℝ) :
    SmoothPath (E := line M) I v ↔
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => v z.1 z.2) (I ×ˢ univ) := by
  have equiv (b : M) :
      ContDiffOn ℝ ∞ (fun p : X M × ℝ => fun _ : Fin 1 => v p.2 ((chart b).symm p.1))
        (domain (line M) b univ ×ˢ I) ↔
      ContDiffOn ℝ ∞ (fun p : X M × ℝ => v p.2 ((chart b).symm p.1))
        ((chart b).target ×ˢ I) := by
    rw [domain_line, contDiffOn_pi]
    exact ⟨fun h => h 0, fun h _ => h⟩
  have h := Support.YamabeTimeIntegrals.charts (I := I) (u := v)
  exact (forall_congr' equiv).trans h.symm

variable (g : RiemannianMetric M) {b x : M}

def chartGram (b x : M) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => g.g x (coordField b i x) (coordField b j x)

theorem chartGram_pos (hx : x ∈ (chart b).source) : (chartGram g b x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, chartGram, g.symm x (coordField b j x) (coordField b i x)]
  intro v hv
  have hn : ∑ i, v i • coordField b i x ≠ 0 := by
    intro he
    apply hv
    funext i
    have h := congrArg (coframe b i x) he
    simpa [map_sum, coframe_basis hx] using h
  simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec, chartGram, Matrix.of_apply,
    Finset.mul_sum, g.symm, mul_comm, mul_left_comm, mul_assoc] using g.positive x _ hn

theorem chart_coordinates (hx : x ∈ (chart b).source) (v : Tangent M x) (i : Fin M.dim) :
    coframe b i x v = ∑ j, inverseMetric g b x i j * g.g x v (coordField b j x) := by
  let w := fun k => coframe b k x v
  have he : (chartGram g b x).mulVec w = fun j => g.g x v (coordField b j x) := by
    funext j
    rw [g.symm]
    conv_rhs => rw [← coframe_span hx v]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, chartGram,
      Matrix.of_apply, w, mul_comm]
  change w i = (((chartGram g b x)⁻¹).mulVec (fun j => g.g x v (coordField b j x))) i
  rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (chartGram_pos g hx).det_pos.ne'), Matrix.one_mulVec]

theorem inverse_smooth (b : M) (i j : Fin M.dim) :
    ScalarOn M (chart b).source (fun x => inverseMetric g b x i j) := by
  have ho := isOpen_extChartAt_source (I := M.model) b
  apply (coframe_smooth (x := b) i _ ho Subset.rfl _
    (raised_smooth g ho (coframe_smooth (x := b) j))).congr
  intro x hx
  rw [chart_coordinates g hx]
  simp only [raised, g.symm x (sharp g x _), metricDual M, coframe_basis hx]
  simp

theorem first_scalar {u : M → ℝ} (hu : DiffScalar x u) (v : Tangent M x) :
    first (connection M) u x v = d u x v := by
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have h := mvfderiv_comp_apply x (g := L) L.differentiableAt.mdifferentiableAt hu v
  rw [show mvfderiv 𝓘(ℝ, ℝ) L (u x) = L.comp
    (NormedSpace.fromTangentSpace (u x)).toContinuousLinearMap by
      unfold mvfderiv
      rw [mfderiv_eq_fderiv, L.fderiv]
      rfl] at h
  have hz (i : Fin (line M).rank) :
      covD (connection M) (fun y => ((line M).coord x y).symm (Pi.single i 1)) x v = 0 := by
    change (mfderiv M.model 𝓘(ℝ, ℝ) (fun _ : M => (Pi.single i 1 : Fin 1 → ℝ) 0) x v : ℝ) = 0
    rw [mfderiv_const]
    rfl
  unfold first
  simp only [hz, smul_zero, Finset.sum_const_zero, add_zero]
  exact congrFun h 0

theorem second_scalar {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hb : x ∈ (chart b).source) {u : M → ℝ} (hu : ScalarOn M U u) (i j : Ix M) :
    second g (connection M) b u x i j =
      g.g x (leviCivita g (gradient g u) x (coordField b i x)) (coordField b j x) := by
  let V := U ∩ (chart b).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source b)
  have hy : x ∈ V := ⟨hx,hb⟩
  have hs : ScalarOn M V u := hu.mono inter_subset_left
  have hc (k : Ix M) : VectorFieldOn M V (coordField b k) :=
    (extend_smooth b (basis b k)).mono inter_subset_right
  have hg : VectorFieldOn M V (gradient g u) := by
    apply smooth_of_metric g hv
    intro B hB hsub Z hz
    simp only [Conformal.grad_pair]
    exact directional_smooth hB (hs.mono hsub) hz
  let w : M → ℝ := fun y => first (connection M) u y (axis b y j)
  have he : EqOn w (fun y => d u y (coordField b j y)) V :=
    fun y h => first_scalar (diff_scalar_on hv h hs) _
  have hw : ScalarOn M V w := (directional_smooth hv hs (hc j)).congr he
  have ht := compatible M g V hv _ _ _ (hc i) (hc j) hg x hy
  simp only [Conformal.grad_pair] at ht
  rw [g.symm x (coordField b j x)] at ht
  change (first (connection M) w x (coordField b i x) : ℝ) -
    first (connection M) u x (leviCivita g (coordField b j) x (coordField b i x)) = _
  rw [first_scalar (diff_scalar_on hv hy hw), first_scalar (diff_scalar_on hv hy hs),
    d_congr (Filter.eventuallyEq_of_mem (hv.mem_nhds hy) he)]
  exact sub_eq_of_eq_add' ht

theorem trace_second {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hb : x ∈ (chart b).source) {u : M → ℝ} (hu : ScalarOn M U u) :
    (∑ i, ∑ j, inverseMetric g b x i j * second g (connection M) b u x i j) =
      laplacian g u x := by
  have hg : VectorFieldOn M U (gradient g u) := by
    apply smooth_of_metric g ho
    intro B hB hsub Z hz
    simp only [Conformal.grad_pair]
    exact directional_smooth hB (hu.mono hsub) hz
  let A := leviLinear g (diff_of_smooth ho hx hg)
  change _ = traceMetric g x (fun v w => g.g x (A v) w)
  rw [trace_chart g hb A]
  simp_rw [chart_coordinates g hb, second_scalar g ho hx hb hu]
  rfl

def background (hc : Closed M) (A : Partition (line M) univ) : Background (line M) :=
  ⟨hc,g,connection M,A⟩

variable (hc : Closed M) (A : Partition (line M) univ)

theorem quasi_scalar {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hb : x ∈ (chart b).source) {u : M → ℝ} (hu : ScalarOn M U u) (t : ℝ) :
    quasiAt (background g hc A) (data g) b t u x =
      ((M.dim : ℝ) - 1) * u x ^ (1 - p M.dim) * laplacian g u x -
      c M.dim * scalar g x * u x ^ (2 - p M.dim) := by
  let s := ((M.dim : ℝ) - 1) * u x ^ (1 - p M.dim)
  change (∑ i, ∑ j, (s * inverseMetric g b ((chart b).symm (chart b x)) i j) *
    (second g (connection M) b u x i j : ℝ)) +
    -c M.dim * scalar g ((chart b).symm (chart b x)) * u x ^ (2 - p M.dim) =
      s * laplacian g u x - _
  rw [(chart b).left_inv hb, ← trace_second g ho hx hb hu]
  simp only [Finset.mul_sum, mul_assoc, neg_mul, sub_eq_add_neg]

theorem evolution_scalar (P : ChartPartition M) (v : ℝ → M → ℝ) (t : ℝ)
    (hv : ScalarOn M univ (v t)) (x : M) :
    evolution (background g hc A) (data g) (forcing P g) v t x = rhs P g (v t) x := by
  unfold evolution
  rw [quasi_scalar g hc A isOpen_univ (mem_univ x) (mem_extChartAt_source x) hv]
  rfl

theorem positive_principal (hn : 3 ≤ M.dim) (b : M) (z : Jet (line M))
    (hz : z ∈ (data g).allowed b) : Positive ((data g).A b z) := by
  have ht := hz.1
  rw [domain_line] at ht
  let y := (chart b).symm z.1
  have hp : (inverseMetric g b y).PosDef := (chartGram_pos g ((chart b).map_target ht)).inv
  let s := ((M.dim : ℝ) - 1) * z.2.2.1 0 ^ (1 - p M.dim)
  have hs : 0 < s := mul_pos (sub_pos.mpr (by exact_mod_cast (show 1 < M.dim by omega)))
    (Real.rpow_pos_of_pos hz.2 _)
  constructor
  · intro i j
    change s * inverseMetric g b y i j = s * inverseMetric g b y j i
    exact congrArg (s * ·) (by simpa [Matrix.conjTranspose_apply] using hp.isHermitian.apply j i)
  · intro ξ hξ
    change 0 < ∑ i, ∑ j, s * inverseMetric g b y i j * ξ i * ξ j
    simpa only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Finset.sum_mul,
      mul_comm, mul_left_comm, mul_assoc] using mul_pos hs (hp.dotProduct_mulVec_pos hξ)

theorem system (hn : 3 ≤ M.dim) :
    QuasilinearSystem (background g hc A) (data g) := by
  constructor
  · intro b
    let S := (data g).allowed b
    have hv : ContDiff ℝ ∞ (fun z : Jet (line M) => z.2.2.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp contDiff_snd.snd.fst
    have hr (r : ℝ) : ContDiffOn ℝ ∞ (fun z : Jet (line M) => z.2.2.1 0 ^ r) S :=
      hv.contDiffOn.rpow_const_of_ne (fun _ hz => hz.2.ne')
    have he {f : M → ℝ} (hf : ScalarOn M (chart b).source f) :
        ContDiffOn ℝ ∞ (fun z : Jet (line M) => f ((chart b).symm z.1)) S := by
      have h := (hf.comp (contMDiffOn_extChartAt_symm b) (chart b).mapsTo_symm).contDiffOn
      exact h.comp contDiffOn_fst (fun _ hz => domain_line b ▸ hz.1)
    refine ⟨?_, fun z hz => ⟨hz.1,positive_principal g hn b z hz⟩, ?_, ?_⟩
    · exact ((Localization.Charts.domain_open (E := line M) hc b).preimage continuous_fst).inter
        (isOpen_lt continuous_const hv.continuous)
    · apply contDiffOn_pi.mpr
      intro i
      apply contDiffOn_pi.mpr
      intro j
      exact (contDiffOn_const.mul (hr _)).mul (he (inverse_smooth g b i j))
    · apply contDiffOn_pi.mpr
      intro i
      exact (contDiffOn_const.mul (he ((Conformal.scalar_smooth g).mono (subset_univ _)))).mul (hr _)
  · intro b x hb t u U ho hx hu
    have h := (section_iff U u).mp hu
    have ha (a : M) (hy : x ∈ (chart a).source) :
        jet (connection M) a t u x ∈ (data g).allowed a ↔ 0 < (u x : ℝ) :=
      ⟨fun hz => hz.2, fun hp => ⟨⟨x,⟨⟨hy,trivial⟩,trivial⟩,rfl⟩,hp⟩⟩
    exact ⟨(ha b hb.1).trans (ha x (mem_extChartAt_source x)).symm, fun _ =>
      (quasi_scalar g hc A ho hx hb.1 h t).trans
        (quasi_scalar g hc A ho hx (mem_extChartAt_source x) h t).symm⟩

theorem change_density (hn : 3 ≤ M.dim) {g' : RiemannianMetric M} {u : M → ℝ}
    (hu : conformal g g' u) (b x : M) :
    coordinateDensity g' b x = u x ^ q M.dim * coordinateDensity g b x := by
  have he : chartGram g' b x = Conformal.scale M.dim (u x) • chartGram g b x := by
    ext i j
    exact (hu x).2 _ _
  have hp : 0 < Conformal.scale M.dim (u x) := Real.rpow_pos_of_pos (hu x).1 _
  change Real.sqrt (chartGram g' b x).det = _ * Real.sqrt (chartGram g b x).det
  rw [he, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hp.le _),
    Conformal.scale_volume (hu x).1]
  have eq : q M.dim = Conformal.p M.dim := Support.Yamabe.q_eq_critical _ hn
  rw [eq]

theorem change_integral (hn : 3 ≤ M.dim) (P : ChartPartition M)
    {g' : RiemannianMetric M} {u : M → ℝ} (hu : conformal g g' u) (f : M → ℝ) :
    integral P g' f = integral P g (fun x => f x * u x ^ q M.dim) := by
  unfold integral
  simp_rw [change_density g hn hu, mul_assoc]

theorem conformal_average (hn : 3 ≤ M.dim) (P : ChartPartition M)
    {g' : RiemannianMetric M} {u : M → ℝ} (hu : conformal g g' u)
    (hs : ScalarOn M univ u) :
    r P g' = integral P g (fun x => L₀ g u x * u x) / denominator P g u := by
  have hp : ∀ x, 0 < u x := fun x => (hu x).1
  have hR := Conformal.curvature M hn g g' u hs hp (fun x => (hu x).2)
  have eq : q M.dim = Conformal.p M.dim := Support.Yamabe.q_eq_critical _ hn
  have e : (fun x => scalar g' x * u x ^ q M.dim) = fun x => L₀ g u x * u x := by
    funext x
    have h : scalar g' x * u x ^ (q M.dim - 1) = L₀ g u x := by
      rw [eq]
      exact hR x
    rw [← h, mul_assoc, ← Real.rpow_add_one (hp x).ne', sub_add_cancel]
  unfold r volume denominator
  rw [change_integral g hn P hu, change_integral g hn P hu, e]
  simp only [one_mul]

open MeasureTheory
open scoped CompactlySupported
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

include hc in
theorem measure_exists :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧
      ∀ (P : ChartPartition M) (f : M → ℝ), Continuous f →
        integral P g f = ∫ x, f x ∂μ := by
  exact Support.YamabeTimeIntegrals.representation g hc

open GreenC2
open private gradient_C1 divergence_C1 linearity from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeGreenC2

include hc in
theorem div_integral (P : ChartPartition M) {Y : TangentField M}
    (hy : VectorFieldOn M univ Y) : integral P g (divergence g Y) = 0 := by
  exact (divergence_C1 g hc P (X := Y)
    ((contMDiffOn_univ.mp hy).of_le (by simp))).2.2

theorem integrands_smooth {u : M → ℝ} (hu : ScalarOn M univ u) :
    ScalarOn M univ (L₀ g u) := by
  exact (contMDiffOn_const.mul (Conformal.div_smooth g (Conformal.grad_smooth g hu))).add
    ((Conformal.scalar_smooth g).mul hu)

open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding
  from MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

include hc in
theorem denominator_pos [Nonempty M] (P : ChartPartition M)
    {u : M → ℝ} (hu : Continuous u) (hp : ∀ x, 0 < u x) :
    0 < denominator P g u := by
  let : CompactSpace M := hc.1
  obtain ⟨G,hg,_⟩ := Transport.existence g
  obtain ⟨μ,⟨hr,hfin,hμ⟩,_⟩ := measure_representation_exists G
  let : IsFiniteMeasure μ := ⟨hfin _ isCompact_univ⟩
  let : μ.Regular := hr
  obtain ⟨b⟩ := ‹Nonempty M›
  let c := Atlas.chart M b
  let hm := M.compatible (chart_mem_atlas _ b)
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hem := chartEmbedding_measurableEmbedding c
  have hv : 0 < (MeasureTheory.volume.comap (chartEmbedding c)) univ := by
    rw [hem.comap_apply, image_univ]
    have ho := Localization.Charts.domain_open (E := line M) hc b
    have hb : chart b b ∈ domain (line M) b univ :=
      ⟨b,⟨⟨mem_extChartAt_source b,trivial⟩,trivial⟩,rfl⟩
    apply lt_of_lt_of_le (ho.measure_pos MeasureTheory.volume ⟨_,hb⟩)
    apply measure_mono
    rintro _ ⟨y,hy,rfl⟩
    have hy' : y ∈ c.source := by
      have h := hy.1.1
      rwa [Sobolev.chart, extChartAt_source] at h
    exact ⟨⟨y,hy'⟩,(Support.AtlasComparison.extValue M b y).symm⟩
  have hpos : 0 < μ univ := by
    have h : 0 < (μ.comap (Subtype.val : c.source → M)) univ := by
      rw [measure_chart_local G μ hμ K c hm, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ, lintegral_pos_iff_support]
      · have he : Function.support (fun p => ENNReal.ofReal (chartWeight G K c hm p)) = univ := by
          apply eq_univ_of_forall
          intro p
          have h := density_coordinates G K c hm p
          exact (ENNReal.ofReal_pos.mpr (show 0 < chartWeight G K c hm p by
            unfold chartWeight
            rw [h.1]
            exact h.2)).ne'
        rwa [he]
      · exact (show Continuous (chartWeight G K c hm) from
          (density_properties G).2.2.1 K c hm).measurable.ennreal_ofReal
    rw [(MeasurableEmbedding.subtype_coe c.open_source.measurableSet).comap_apply] at h
    exact h.trans_le (measure_mono (subset_univ _))
  let F : C_c(M, ℝ) := ⟨⟨fun x => u x ^ q M.dim,
    hu.rpow_const (fun x => Or.inl (hp x).ne')⟩,HasCompactSupport.of_compactSpace _⟩
  have hpF (x : M) : 0 < F x := Real.rpow_pos_of_pos (hp x) _
  have he : Function.support F = univ := eq_univ_of_forall fun x => (hpF x).ne'
  have h := (integral_pos_iff_support_of_nonneg (f := F) (μ := μ) (fun x => (hpF x).le)
    (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport)).mpr (he.symm ▸ hpos)
  rw [hμ F, Support.Integration.volumeComparison M g G hg P F] at h
  exact h

include hc in
theorem parameter_derivative (P : ChartPartition M) (F D : ℝ → M → ℝ)
    (hf : ∀ t, Continuous (F t))
    (hd : Continuous (fun z : ℝ × M => D z.1 z.2))
    (h : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t) :
    HasDerivAt (fun s => integral P g (F s)) (integral P g (D 0)) 0 := by
  let : CompactSpace M := hc.1
  obtain ⟨μ,hfin,hμ⟩ := measure_exists g hc
  have hd0 : Continuous (D 0) := hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hd.continuousOn
  have hi : Integrable (F 0) μ :=
    (hf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [fun t => hμ P (F t) (hf t), hμ P (D 0) hd0]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
    (Filter.Eventually.of_forall fun t => (hf t).aestronglyMeasurable) hi
    hd0.aestronglyMeasurable (Filter.Eventually.of_forall fun x t ht => hC (t,x) ⟨ht,trivial⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun x t _ => h t x)).2

include hc in
theorem denominator_derivative (hn : 3 ≤ M.dim) (P : ChartPartition M) {u h : M → ℝ}
    (hu : Continuous u) (hh : Continuous h) :
    HasDerivAt (fun s : ℝ => denominator P g (u + s • h))
      (q M.dim * integral P g (fun x => u x ^ (q M.dim - 1) * h x)) 0 := by
  have hq : 1 < q M.dim := by
    have hn' : 2 < (M.dim : ℝ) := by exact_mod_cast (show 2 < M.dim by omega)
    unfold q p
    exact lt_add_of_pos_left _ (div_pos (by positivity) (by linarith))
  let F := fun (s : ℝ) (x : M) => (u x + s * h x) ^ q M.dim
  let D := fun (s : ℝ) (x : M) => q M.dim * ((u x + s * h x) ^ (q M.dim - 1) * h x)
  have he : Continuous (fun z : ℝ × M => u z.2 + z.1 * h z.2) :=
    (hu.comp continuous_snd).add (continuous_fst.mul (hh.comp continuous_snd))
  have hd : Continuous (fun z : ℝ × M => D z.1 z.2) :=
    continuous_const.mul ((he.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hq.le))).mul
      (hh.comp continuous_snd))
  have hf (s) : Continuous (F s) :=
    (hu.add (continuous_const.mul hh)).rpow_const (fun _ => Or.inr (by linarith))
  have ht (t : ℝ) (x : M) : HasDerivAt (fun s => F s x) (D t x) t := by
    convert (((hasDerivAt_id' t).mul_const (h x)).const_add (u x)).rpow_const (Or.inr hq.le) using 1
    unfold D
    ring
  have hder := parameter_derivative g hc P F D hf hd ht
  have eq : integral P g (D 0) = q M.dim * integral P g (fun x => u x ^ (q M.dim - 1) * h x) := by
    unfold integral D
    simp only [zero_mul, add_zero, mul_assoc, integral_const_mul, tsum_mul_left]
  rw [eq] at hder
  exact hder

def pairing (u v : M → ℝ) (x : M) :=
  a M.dim * g.g x (gradient g u x) (gradient g v x) + scalar g x * u x * v x

theorem pairing_cont {u v : M → ℝ} (hu : ScalarOn M univ u) (hv : ScalarOn M univ v) :
    Continuous (pairing g u v) :=
  Conformal.smooth_cont ((contMDiffOn_const.mul (g.smooth _ isOpen_univ _ _
    (Conformal.grad_smooth g hu) (Conformal.grad_smooth g hv))).add
      (((Conformal.scalar_smooth g).mul hu).mul hv))

theorem grad_line_diff {u v : M → ℝ} (hu : MDifferentiable M.model 𝓘(ℝ, ℝ) u) (hv : MDifferentiable M.model 𝓘(ℝ, ℝ) v)
    (s : ℝ) (x : M) :
    gradient g (u + s • v) x = gradient g u x + s • gradient g v x := by
  apply metric_ext g
  intro i
  rw [map_add, map_smul, Conformal.grad_pair, Conformal.grad_pair, Conformal.grad_pair]
  have hu' := hu x
  have hv' := hv x
  have hs : DiffScalar x (fun _ => s) := mdifferentiableAt_const
  change d (fun y => u y + s * v y) x _ = _
  have hmul : DiffScalar x (fun y => s * v y) := hs.mul hv'
  rw [d_add hu' hmul, d_mul hs hv']
  have hz : d (fun _ : M => s) x (basis x i) = 0 := by
    unfold d
    rw [mfderiv_const]
    rfl
  rw [hz, mul_zero, add_zero, smul_eq_mul]

theorem grad_line {u v : M → ℝ} (hu : ScalarOn M univ u) (hv : ScalarOn M univ v)
    (s : ℝ) (x : M) :
    gradient g (u + s • v) x = gradient g u x + s • gradient g v x :=
  grad_line_diff g (fun y => diff_scalar_on isOpen_univ (mem_univ y) hu)
    (fun y => diff_scalar_on isOpen_univ (mem_univ y) hv) s x

include hc in
theorem integral_sum (P : ChartPartition M) {f k : M → ℝ} (hf : Continuous f)
    (hk : Continuous k) (s : ℝ) :
    integral P g (fun x => f x + s * k x) = integral P g f + s * integral P g k := by
  exact linearity g hc P hf hk s

include hc in
theorem pairing_integral (P : ChartPartition M) {u v : M → ℝ}
    (hu : ScalarOn M univ u) (hv : ScalarOn M univ v) :
    integral P g (pairing g u v) = integral P g (fun x => L₀ g u x * v x) := by
  have hg := Conformal.grad_smooth g hu
  have hy : VectorFieldOn M univ (v • gradient g u) := hv.smul_section hg
  have he : pairing g u v = fun x => L₀ g u x * v x +
      a M.dim * divergence g (v • gradient g u) x := by
    funext x
    unfold pairing
    rw [Conformal.div_mul g (diff_scalar_on isOpen_univ (mem_univ x) hv)
      (diff_of_smooth isOpen_univ (mem_univ x) hg), Conformal.grad_pair]
    unfold L₀ laplacian
    ring
  rw [he, integral_sum g hc P (f := fun x => L₀ g u x * v x)
    ((Conformal.smooth_cont (integrands_smooth g hu)).mul (Conformal.smooth_cont hv))
    (Conformal.smooth_cont (Conformal.div_smooth g hy)), div_integral g hc P hy, mul_zero, add_zero]

include hc in
theorem energy_eq (P : ChartPartition M) {u : M → ℝ} (hu : ScalarOn M univ u) :
    energy P g u = integral P g (fun x => L₀ g u x * u x) := by
  exact (QuotientCalculus.E_nil P g u).trans (pairing_integral g hc P hu hu)

include hc in
theorem average_eq (hn : 3 ≤ M.dim) (P : ChartPartition M)
    {g' : RiemannianMetric M} {u : M → ℝ} (hu : conformal g g' u)
    (hs : ScalarOn M univ u) : average P g u = r P g' := by
  rw [average, energy_eq g hc P hs, conformal_average g hn P hu hs]

include hc in
theorem energy_derivative (P : ChartPartition M) {u h : M → ℝ}
    (hu : ScalarOn M univ u) (hh : ScalarOn M univ h) :
    HasDerivAt (fun s : ℝ => energy P g (u + s • h))
      (2 * integral P g (fun x => L₀ g u x * h x)) 0 := by
  have he (s : ℝ) : energy P g (u + s • h) =
      integral P g (pairing g u u) + (2 * s) * integral P g (pairing g u h) +
        s ^ 2 * integral P g (pairing g h h) := by
    rw [← integral_sum g hc P (pairing_cont g hu hu) (pairing_cont g hu hh),
      ← integral_sum g hc P (f := fun x => pairing g u u x + 2 * s * pairing g u h x)
        ((pairing_cont g hu hu).add (continuous_const.mul (pairing_cont g hu hh)))
        (pairing_cont g hh hh)]
    unfold energy
    apply congrArg (integral P g)
    funext x
    unfold pairing
    rw [grad_line g hu hh]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, g.symm x (gradient g h x) (gradient g u x)]
    ring
  simp_rw [he, pairing_integral g hc P hu hh]
  have t := hasDerivAt_id' (0 : ℝ)
  convert ((((t.const_mul 2).mul_const (integral P g (fun x => L₀ g u x * h x))).const_add
    (integral P g (pairing g u u))).add ((t.pow 2).mul_const (integral P g (pairing g h h)))) using 1
  simp

include hc in
theorem average_derivative (hn : 3 ≤ M.dim) (P : ChartPartition M) {u h : M → ℝ}
    (hu : ScalarOn M univ u) (hp : ∀ x, 0 < u x) (hh : ScalarOn M univ h) :
    HasDerivAt (fun s : ℝ => average P g (u + s • h)) (variation P g u h) 0 := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    simpa [average, denominator, variation, integral_empty] using
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  | inr hM =>
    exact variation_of_derivatives P g u h
      (denominator_pos g hc P (Conformal.smooth_cont hu) hp)
      (energy_derivative g hc P hu hh)
      (denominator_derivative g hc hn P (Conformal.smooth_cont hu) (Conformal.smooth_cont hh))

theorem realize_of_estimates (hn : 3 ≤ M.dim) (P : ChartPartition M)
    (hscale : ∀ α : ℝ, 0 < α → α < 1 →
      LowerOrderOnScales (background g hc A) (data g) α (forcing P g) ∧
      ∃ J : Tower (line M), (∀ t v, J 0 t v [] = forcing P g t v) ∧
        Multilinear (background g hc A) J (data g) ∧ ScaleSmooth (background g hc A) (data g) J α ∧
        TimeCompatible (background g hc A) (data g) J ∧
        ∀ (k : ℕ) (a b : ℝ), a < b →
          ∀ v ∈ Parabolic.Systems.Holder A (Icc a b) (k+2) α,
          (∀ t ∈ Icc a b, ∀ x, 0 < v t x) →
          ∀ h ∈ Parabolic.Systems.Holder A (Icc a b) k α, ∀ t ∈ Icc a b,
            differential P g J t (v t) (h t)) :
    realization P g := by
  let G := background g hc A
  refine ⟨section_iff univ, smoothPath_iff, scalar_time, ?_, ?_, G, rfl,
    fun _ _ _ => rfl, system g hc A hn, admissible_iff G g, evolution_scalar g hc A P, ?_⟩
  · intro u hu hp
    exact ⟨fun _ => denominator_pos g hc P hu hp, fun _ => by
      simp [average, denominator, integral_empty]⟩
  · intro u hu hp
    exact ⟨fun _ h => average_eq g hc hn P h hu,
      fun _ hh => average_derivative g hc hn P hu hp hh⟩
  · intro α ha hb
    obtain ⟨hl,J,hf,hm,hs,ht,hd⟩ := hscale α ha hb
    exact ⟨⟨⟨ha,hb,J,hf,hm,hs,ht⟩,hl⟩,J,hf,hm,hs,ht,hd⟩


/-- Algebraic retraction for the first differential. The norm estimates will
only use this map on continuous fields, where it acts as the identity. -/
def retractContinuous (M : Manifold) : (M → ℝ) →ₗ[ℝ] C(M, ℝ) :=
  let L : C(M, ℝ) →ₗ[ℝ] M → ℝ := ContinuousMap.coeFnLinearMap ℝ
  Classical.choose (L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ e => ContinuousMap.ext (congrFun e))))

theorem retract_apply {h : M → ℝ} (hh : Continuous h) : ⇑(retractContinuous M h) = h := by
  let L : C(M, ℝ) →ₗ[ℝ] M → ℝ := ContinuousMap.coeFnLinearMap ℝ
  have he : (retractContinuous M).comp L = LinearMap.id :=
    Classical.choose_spec (L.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (fun _ _ e => ContinuousMap.ext (congrFun e))))
  exact congrArg (fun f : C(M, ℝ) => ⇑f) (DFunLike.congr_fun he (⟨h,hh⟩ : C(M, ℝ)))

def firstVariation (P : ChartPartition M) (u h : M → ℝ) (x : M) : ℝ :=
  c M.dim * (average P g u * h x + u x * variation P g u (retractContinuous M h))

theorem firstVariation_eq (P : ChartPartition M) (u : M → ℝ) {h : M → ℝ}
    (hh : Continuous h) (x : M) :
    firstVariation g P u h x =
    c M.dim * (average P g u * h x + u x * variation P g u h) := by
  rw [firstVariation, retract_apply hh]

include hc in
theorem firstVariation_linear (P : ChartPartition M) {u : M → ℝ} (hu : Continuous u)
    (hl : Continuous (L₀ g u)) (hp : ∀ x, 0 < u x) (h k : M → ℝ) (s : ℝ) :
    firstVariation g P u (h + s • k) = firstVariation g P u h + s • firstVariation g P u k := by
  have he (f : M → ℝ) (hf : Continuous f) :
      integral P g (fun x => f x * retractContinuous M (h + s • k) x) =
      integral P g (fun x => f x * retractContinuous M h x) +
        s * integral P g (fun x => f x * retractContinuous M k x) := by
    rw [← integral_sum g hc P (f := fun x => f x * retractContinuous M h x)
      (k := fun x => f x * retractContinuous M k x)
      (hf.mul (retractContinuous M h).continuous) (hf.mul (retractContinuous M k).continuous)]
    apply congrArg (integral P g)
    funext x
    simp [mul_add, mul_left_comm]
  funext x
  simp only [firstVariation, variation, he _ hl,
    he (fun x => u x ^ (q M.dim - 1)) (hu.rpow_const (fun x => Or.inl (hp x).ne')),
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem holder_slice {I : Set ℝ} {k : ℕ} {α t : ℝ} {v : ℝ → M → ℝ}
    (hv : v ∈ Parabolic.Systems.Holder A I k α) (ht : t ∈ I) :
    ContMDiff M.model 𝓘(ℝ, ℝ) k (v t) := by
  intro x
  obtain ⟨j,hj⟩ : ∃ j, A.cut j x ≠ 0 := by
    by_contra! h
    have e := A.unity x trivial
    simp [h] at e
  let b := A.center j
  have hx : x ∈ (chart b).source :=
    (A.subordinate j (subset_tsupport _ hj)).1
  let f := component A (v t) j 0
  have hd : ContDiffOn ℝ k f (domain (line M) b univ) := by
    let e := continuousMultilinearCurryFin0 ℝ ℝ ℝ
    have h := (hv.2.2.2.2 j 0 0 (by omega)).2.1 t ht
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply, Nat.mul_zero, Nat.sub_zero] at h
    simpa [e,Function.comp_def,f,b] using e.contDiff.comp_contDiffOn h
  have he : ContMDiffAt M.model 𝓘(ℝ, X M) k (chart b) x :=
    contMDiffAt_extChartAt' (by simpa [chart] using hx)
  have hf := (hd.contDiffAt (Localization.chart_domain_nhds hv.1
    (show x ∈ patch (line M) b from ⟨hx,trivial⟩))).contMDiffAt.comp x he
  have hc := ((A.smooth j).contMDiffAt (show univ ∈ 𝓝 x from Filter.univ_mem)).of_le
    (show (k : WithTop ℕ∞) ≤ ∞ by simp)
  apply (hf.div₀ hc hj).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source b).mem_nhds hx, hc.continuousAt.eventually_ne hj]
    with y hy hn
  change v t y = A.cut j ((chart b).symm (chart b y)) * v t ((chart b).symm (chart b y)) / A.cut j y
  rw [(chart b).left_inv hy, mul_div_cancel_left₀ _ hn]

theorem differential_of_firstVariation (P : ChartPartition M) (J : Tower (line M))
    (hJ : ∀ t (u h : M → ℝ), Continuous u → Continuous h → (∀ x, 0 < u x) →
      J 0 t u [h] = firstVariation g P u h)
    (k : ℕ) (a b α : ℝ)
    (v : ℝ → M → ℝ) (hv : v ∈ Parabolic.Systems.Holder A (Icc a b) (k+2) α)
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < v t x)
    (h : ℝ → M → ℝ) (hh : h ∈ Parabolic.Systems.Holder A (Icc a b) k α)
    (t : ℝ) (ht : t ∈ Icc a b) :
    differential P g J t (v t) (h t) := by
  have hv' := (holder_slice A hv ht).continuous
  have hh' := (holder_slice A hh ht).continuous
  intro x
  rw [hJ t _ _ hv' hh' (hp t ht)]
  exact firstVariation_eq g P _ hh' x


include hc in
theorem variation_bound (P : ChartPartition M) {u : M → ℝ} (hu : Continuous u)
    (hl : Continuous (L₀ g u)) (hp : ∀ x, 0 < u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : M → ℝ), Continuous h → ∀ B : ℝ, 0 ≤ B →
      (∀ x, ‖h x‖ ≤ B) → ‖variation P g u h‖ ≤ C * B := by
  let : CompactSpace M := hc.1
  obtain ⟨μ,hfin,hμ⟩ := measure_exists g hc
  let N := fun f : M → ℝ => ∫ x, ‖f x‖ ∂μ
  let W := fun x => u x ^ (q M.dim - 1)
  have hw : Continuous W := hu.rpow_const (fun x => Or.inl (hp x).ne')
  have hn (f : M → ℝ) : 0 ≤ N f := integral_nonneg (fun _ => norm_nonneg _)
  let R := q M.dim * average P g u
  refine ⟨(‖(2 : ℝ)‖ * N (L₀ g u) + ‖R‖ * N W) / ‖denominator P g u‖,
    div_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (hn _))
      (mul_nonneg (norm_nonneg _) (hn _))) (norm_nonneg _), ?_⟩
  intro h hh B hB hb
  have est (f : M → ℝ) (hf : Continuous f) :
      ‖integral P g (fun x => f x * h x)‖ ≤ N f * B := by
    rw [hμ P (fun x => f x * h x) (hf.mul hh), show N f * B = ∫ x, ‖f x‖ * B ∂μ
      from (integral_mul_const B (fun x => ‖f x‖)).symm]
    apply norm_integral_le_of_norm_le
      ((hf.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const B)
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  unfold variation
  rw [norm_div, div_mul_eq_mul_div, add_mul, mul_assoc ‖(2 : ℝ)‖, mul_assoc ‖R‖]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (est _ hl) (norm_nonneg (2 : ℝ))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (est _ hw) (norm_nonneg R)

include hc in
theorem firstVariation_bound (P : ChartPartition M) {u : M → ℝ} (hu : Continuous u)
    (hl : Continuous (L₀ g u)) (hp : ∀ x, 0 < u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : M → ℝ), Continuous h → ∀ B : ℝ, 0 ≤ B →
      (∀ x, ‖h x‖ ≤ B) → ∀ x, ‖firstVariation g P u h x‖ ≤ C * B := by
  let : CompactSpace M := hc.1
  obtain ⟨C,hC,hest⟩ := variation_bound g hc P hu hl hp
  obtain ⟨U,hU⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨‖c M.dim‖ * (‖average P g u‖ + |U| * C), by positivity, ?_⟩
  intro h hh B hB hb x
  rw [firstVariation_eq g P u hh x, norm_mul, mul_assoc ‖c M.dim‖, add_mul, mul_assoc |U|]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul ((hU x trivial).trans (le_abs_self _)) (hest h hh B hB hb)
      (norm_nonneg _) (abs_nonneg _)

include hc in
theorem firstVariation_deriv (hn : 3 ≤ M.dim) (P : ChartPartition M)
    {u h : M → ℝ} (hu : ScalarOn M univ u) (hp : ∀ x, 0 < u x)
    (hh : ScalarOn M univ h) (t : ℝ) (x : M) :
    HasDerivAt (fun s : ℝ => (forcing P g t (u + s • h) x : ℝ))
      (firstVariation g P u h x) 0 := by
  rw [firstVariation_eq g P u (Conformal.smooth_cont hh)]
  exact forcing_derivative P g t u h (average_derivative g hc hn P hu hp hh) x


/-! Iterated product rules. Each slot is assigned to exactly one of the two factors.
The order in each sublist is preserved. -/
section Leibniz
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def slotLinear (f : List V → ℝ) : Prop :=
  ∀ (l r : List V) (h k : V) (s : ℝ),
    f (l ++ (h + s • k) :: r) = f (l ++ h :: r) + s * f (l ++ k :: r)

omit [AddCommGroup V] [Module ℝ V] in
theorem leibniz_left (f f' g : List V → ℝ) (s : ℝ) (l : List V) :
    QuotientCalculus.conv (fun r => f r + s * f' r) g l =
      QuotientCalculus.conv f g l + s * QuotientCalculus.conv f' g l := by
  exact (QuotientCalculus.conv_add f f' g s l).1

omit [AddCommGroup V] [Module ℝ V] in
theorem leibniz_right (f g g' : List V → ℝ) (s : ℝ) (l : List V) :
    QuotientCalculus.conv f (fun r => g r + s * g' r) l =
      QuotientCalculus.conv f g l + s * QuotientCalculus.conv f g' l := by
  exact (QuotientCalculus.conv_add g g' f s l).2

theorem slotLinear.leibniz {f g : List V → ℝ} (hf : slotLinear f) (hg : slotLinear g) :
    slotLinear (QuotientCalculus.conv f g) := by
  intro l r h k s
  induction l generalizing f g with
  | nil =>
    have ef : (fun t => f ((h + s • k) :: t)) =
        fun t => f (h :: t) + s * f (k :: t) := funext fun t => hf [] t h k s
    have eg : (fun t => g ((h + s • k) :: t)) =
        fun t => g (h :: t) + s * g (k :: t) := funext fun t => hg [] t h k s
    simp only [List.nil_append, QuotientCalculus.conv, ef, eg, leibniz_left, leibniz_right]
    ring
  | cons x l ih =>
    have hf' : slotLinear (fun t => f (x :: t)) := fun a b => hf (x :: a) b
    have hg' : slotLinear (fun t => g (x :: t)) := fun a b => hg (x :: a) b
    simp only [List.cons_append, QuotientCalculus.conv, ih hf' hg, ih hf hg']
    ring

omit [AddCommGroup V] [Module ℝ V] in
theorem leibniz_congr_right (f g g' : List V → ℝ) (l : List V)
    (he : ∀ r : List V, r.length ≤ l.length → g r = g' r) :
    QuotientCalculus.conv f g l = QuotientCalculus.conv f g' l := by
  induction l generalizing f g g' with
  | nil => simp only [QuotientCalculus.conv, he [] le_rfl]
  | cons h l ih =>
    rw [QuotientCalculus.conv, QuotientCalculus.conv]
    exact congrArg₂ (· + ·) (ih _ _ _ fun r hr => he r (by simp; omega))
      (ih _ _ _ fun r hr => he (h :: r) (by simpa using hr))

omit [AddCommGroup V] [Module ℝ V] in
theorem leibniz_congr_tail (f g g' : List V → ℝ) (l : List V) (hf : f [] = 0)
    (he : ∀ r : List V, r.length < l.length → g r = g' r) :
    QuotientCalculus.conv f g l = QuotientCalculus.conv f g' l := by
  induction l generalizing g g' with
  | nil => simp [QuotientCalculus.conv,hf]
  | cons h l ih =>
    rw [QuotientCalculus.conv, QuotientCalculus.conv]
    exact congrArg₂ (· + ·) (leibniz_congr_right _ _ _ l fun r hr => he r (by simpa using hr))
      (ih _ _ fun r hr => he (h :: r) (by simpa using hr))

end Leibniz

def diffFields (M : Manifold) : Submodule ℝ (M → ℝ) where
  carrier := {u | MDifferentiable M.model 𝓘(ℝ, ℝ) u}
  zero_mem' := mdifferentiable_const
  add_mem' := fun {_ _} h k => MDifferentiable.add h k
  smul_mem' := fun s _ h => MDifferentiable.const_smul s h

def diffProjection (M : Manifold) : (M → ℝ) →ₗ[ℝ] diffFields M :=
  Classical.choose ((diffFields M).subtype.exists_leftInverse_of_injective
    (diffFields M).ker_subtype)

theorem diffProjection_eq {u : M → ℝ} (hu : MDifferentiable M.model 𝓘(ℝ, ℝ) u) :
    (diffProjection M u).val = u := by
  have he : (diffProjection M).comp (diffFields M).subtype = LinearMap.id :=
    Classical.choose_spec ((diffFields M).subtype.exists_leftInverse_of_injective
      (diffFields M).ker_subtype)
  exact congrArg Subtype.val (DFunLike.congr_fun he (⟨u,hu⟩ : diffFields M))

def extendedIntegral (P : ChartPartition M) (f : M → ℝ) :=
  integral P g (retractContinuous M f)

include hc in
theorem extendedIntegral_linear (P : ChartPartition M) (f k : M → ℝ) (s : ℝ) :
    extendedIntegral g P (f + s • k) = extendedIntegral g P f + s * extendedIntegral g P k := by
  unfold extendedIntegral
  rw [map_add, map_smul]
  exact integral_sum g hc P (retractContinuous M f).continuous (retractContinuous M k).continuous s

def polar (P : ChartPartition M) (h k : M → ℝ) :=
  extendedIntegral g P (pairing g (diffProjection M h).val (diffProjection M k).val)

include hc in
theorem polar_linear (P : ChartPartition M) (u v w : M → ℝ) (s : ℝ) :
    polar g P (u + s • v) w = polar g P u w + s * polar g P v w := by
  unfold polar
  rw [← extendedIntegral_linear g hc, map_add, map_smul]
  apply congrArg (extendedIntegral g P)
  funext x
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, pairing,
    grad_line_diff g (u := (diffProjection M u).val) (v := (diffProjection M v).val)
      (diffProjection M u).property (diffProjection M v).property,
    Pi.add_apply, Pi.smul_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem polar_comm (P : ChartPartition M) (u v : M → ℝ) :
    polar g P u v = polar g P v u := by
  unfold polar
  apply congrArg (extendedIntegral g P)
  funext x
  unfold pairing
  rw [g.symm]
  ring

def energyJet (P : ChartPartition M) (u : M → ℝ) : List (M → ℝ) → ℝ
  | [] => energy P g u
  | [h] => 2 * extendedIntegral g P (fun x => L₀ g u x * h x)
  | [h,k] => 2 * polar g P h k
  | _ => 0

include hc in
theorem energyJet_linear (P : ChartPartition M) (u : M → ℝ) :
    slotLinear (energyJet g P u) := by
  intro l r h k s
  match l, r with
  | [], [] =>
    have e : (fun x => L₀ g u x * ((h + s • k) x)) =
        (fun x => L₀ g u x * h x) + s • (fun x => L₀ g u x * k x) := by
      funext x
      simp [mul_add, mul_left_comm]
    simp only [List.nil_append, energyJet, e, extendedIntegral_linear g hc]
    ring
  | [], [w] =>
    simp only [List.nil_append, energyJet, polar_linear g hc]
    ring
  | [w], [] =>
    simp only [List.cons_append, List.nil_append, energyJet]
    rw [polar_comm g P w, polar_linear g hc, polar_comm g P w h, polar_comm g P w k]
    ring
  | [], _ :: _ :: _ | [_], _ :: _ | _ :: _ :: _, _ => simp [energyJet]

def falling (q : ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, (q - i)

def denominatorJet (P : ChartPartition M) (u : M → ℝ) (l : List (M → ℝ)) :=
  falling (q M.dim) l.length * extendedIntegral g P
    (fun x => u x ^ (q M.dim - l.length) * (l.map (fun h => h x)).prod)

include hc in
theorem denominatorJet_linear (P : ChartPartition M) (u : M → ℝ) :
    slotLinear (denominatorJet g P u) := by
  intro l r h k s
  let B := fun w : M → ℝ => fun x => u x ^ (q M.dim - ((l.length + (r.length + 1) : ℕ) : ℝ)) *
    ((l.map (fun f => f x)).prod * (w x * (r.map (fun f => f x)).prod))
  have e : B (h + s • k) = B h + s • B k := by
    funext x
    simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [denominatorJet, List.length_append, List.length_cons, List.map_append,
    List.map_cons, List.prod_append, List.prod_cons]
  rw [show extendedIntegral g P (B (h + s • k)) = extendedIntegral g P (B h) +
      s * extendedIntegral g P (B k) by rw [e, extendedIntegral_linear g hc]]
  ring

def properD (P : ChartPartition M) (u : M → ℝ) : List (M → ℝ) → ℝ
  | [] => 0
  | h :: l => denominatorJet g P u (h :: l)

include hc in
theorem properD_linear (P : ChartPartition M) (u : M → ℝ) :
    slotLinear (properD g P u) := by
  intro l r h k s
  have e := denominatorJet_linear g hc P u l r h k s
  cases l <;> exact e

/-- Solve D r = E order by order. The convolution with the nonconstant
part of D only uses lower coefficients of r. -/
def approxAverage (P : ChartPartition M) (u : M → ℝ) : ℕ → List (M → ℝ) → ℝ
  | 0 => fun _ => 0
  | n+1 => fun l => (energyJet g P u l -
      QuotientCalculus.conv (properD g P u) (approxAverage P u n) l) / denominator P g u

include hc in
theorem approxAverage_linear (P : ChartPartition M) (u : M → ℝ) (n : ℕ) :
    slotLinear (approxAverage g P u n) := by
  induction n with
  | zero => intro l r h k s; simp [approxAverage]
  | succ n ih =>
    intro l r h k s
    simp only [approxAverage, energyJet_linear g hc P u l r h k s,
      (properD_linear g hc P u).leibniz ih l r h k s]
    ring

def averageJet (P : ChartPartition M) (u : M → ℝ) (l : List (M → ℝ)) :=
  approxAverage g P u (l.length + 1) l

theorem approx_stable (P : ChartPartition M) (u : M → ℝ) (n : ℕ)
    (l : List (M → ℝ)) (h : l.length < n) :
    approxAverage g P u n l = averageJet g P u l := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases n with
    | zero => omega
    | succ m =>
      unfold averageJet
      rw [approxAverage, approxAverage]
      apply congrArg (fun z : ℝ => (energyJet g P u l - z) / denominator P g u)
      apply leibniz_congr_tail (properD g P u) _ _ l rfl
      intro r hr
      exact (ih m (by omega) r (by omega)).trans (ih l.length h r hr).symm

theorem averageJet_rule (P : ChartPartition M) (u : M → ℝ) (l : List (M → ℝ)) :
    averageJet g P u l = (energyJet g P u l -
      QuotientCalculus.conv (properD g P u) (averageJet g P u) l) / denominator P g u := by
  conv_lhs => unfold averageJet; rw [approxAverage]
  apply congrArg (fun z : ℝ => (energyJet g P u l - z) / denominator P g u)
  apply leibniz_congr_tail (properD g P u) _ _ l rfl
  exact fun r hr => approx_stable g P u _ r hr

include hc in
theorem averageJet_linear (P : ChartPartition M) (u : M → ℝ) :
    slotLinear (averageJet g P u) := by
  intro l r h k s
  simp only [averageJet, List.length_append, List.length_cons]
  exact approxAverage_linear g hc P u _ l r h k s

theorem averageJet_nil (P : ChartPartition M) (u : M → ℝ) :
    averageJet g P u [] = average P g u := by
  simp [averageJet, approxAverage, QuotientCalculus.conv, properD, energyJet, average]

theorem averageJet_one (P : ChartPartition M) {u h : M → ℝ}
    (hu : Continuous u) (hl : Continuous (L₀ g u)) (hp : ∀ x, 0 < u x)
    (hh : Continuous h) : averageJet g P u [h] = variation P g u h := by
  have hw : Continuous (fun x => u x ^ (q M.dim - 1) * h x) :=
    (hu.rpow_const (fun x => Or.inl (hp x).ne')).mul hh
  have he : Continuous (fun x => L₀ g u x * h x) := hl.mul hh
  rw [averageJet_rule]
  simp only [energyJet, QuotientCalculus.conv, properD, denominatorJet, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    zero_add, mul_one, zero_mul, add_zero, averageJet_nil, extendedIntegral, falling,
    Finset.prod_range_one, Nat.cast_zero, Nat.cast_one, sub_zero,
    retract_apply hw, retract_apply he, variation]
  ring

theorem valueJet_linear (u : M → ℝ) (x : M) : slotLinear (QuotientCalculus.V u x) := by
  intro l r h k s
  cases l <;> cases r <;> simp [QuotientCalculus.V]

def yamabeTower (P : ChartPartition M) : Tower (line M)
  | 0, _, u, l => fun x => c M.dim * QuotientCalculus.conv (QuotientCalculus.V u x) (averageJet g P u) l
  | _+1, _, _, _ => 0

theorem tower_nil (P : ChartPartition M) (t : ℝ) (u : M → ℝ) :
    yamabeTower g P 0 t u [] = forcing P g t u := by
  funext x
  simp [yamabeTower, QuotientCalculus.conv, QuotientCalculus.V, averageJet_nil, forcing, mul_assoc]

include hc in
theorem tower_multilinear (P : ChartPartition M) (G : Background (line M)) :
    Multilinear G (yamabeTower g P) (data g) := by
  intro m t u _ l r h k s
  cases m with
  | succ m => simp [yamabeTower]
  | zero =>
    funext x
    have e := (valueJet_linear u x).leibniz (averageJet_linear g hc P u) l r h k s
    simp only [yamabeTower, Pi.add_apply, Pi.smul_apply, show (RCLike.ofReal s : ℝ) = s from rfl]
    rw [e]
    change (_ : ℝ) = _ + s * _
    ring

theorem tower_one (P : ChartPartition M) (t : ℝ) {u h : M → ℝ}
    (hu : Continuous u) (hl : Continuous (L₀ g u)) (hp : ∀ x, 0 < u x)
    (hh : Continuous h) : differential P g (yamabeTower g P) t u h := by
  intro x
  simp only [yamabeTower, QuotientCalculus.conv, QuotientCalculus.V, averageJet_nil, averageJet_one g P hu hl hp hh]
  ring

section FiniteRegularity
open Bundle
variable {u : M → ℝ}

theorem direction_regular {m n : WithTop ℕ∞} (hm : m + 1 ≤ n) (hm' : m ≤ ∞)
    {X : TangentField M} {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffAt M.model 𝓘(ℝ, ℝ) n u x) (hX : VectorFieldOn M U X) :
    ContMDiffAt M.model 𝓘(ℝ, ℝ) m (fun y => d u y (X y)) x := by
  have hu := (hX.contMDiffAt (ho.mem_nhds hx)).of_le hm'
  have ht := hf.contMDiffAt_tangentMap (X := (⟨x, X x⟩ : TangentBundle M.model M))
    (m := m) hm
  exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := m)).contMDiffAt.comp x
    (ht.comp x hu))

theorem grad_frame (hb : x ∈ (chart b).source) (u : M → ℝ) :
    gradient g u x = ∑ i, d u x (coordField b i x) • raised g (coframe b i) x := by
  exact Support.YamabeTimeIntegrals.frameExpansion g hb u

theorem grad_diff (hu : ContMDiff M.model 𝓘(ℝ, ℝ) 2 u) (x : M) :
    DiffField x (gradient g u) := by
  exact (gradient_C1 g hu x).mdifferentiableAt (by simp)

theorem hessian_formula (hu : ContMDiff M.model 𝓘(ℝ, ℝ) 2 u)
    (hb : x ∈ (chart b).source) (i j : Fin M.dim) :
    g.g x (leviCivita g (gradient g u) x (coordField b i x)) (coordField b j x) =
      d (fun y => d u y (coordField b j y)) x (coordField b i x) -
        d u x (nabla g (coordField b i) (coordField b j) x) := by
  have hf (k : Fin M.dim) : DiffField x (coordField b k) :=
    diff_of_smooth (isOpen_extChartAt_source b) hb (extend_smooth b (basis b k))
  have h := expression_metric g x (coordField b i) (coordField b j) (gradient g u)
  rw [← koszul_field g (hf i) (hf j) (grad_diff g hu x),
      ← koszul_field g (hf i) (grad_diff g hu x) (hf j),
      g.symm x (gradient g u x), g.symm x (coordField b j x)] at h
  simp only [Conformal.grad_pair] at h
  exact eq_sub_of_add_eq' h

def lapTerm (b : M) (u : M → ℝ) (i j : Fin M.dim) (x : M) :=
  inverseMetric g b x i j *
    (d (fun y => d u y (coordField b j y)) x (coordField b i x) -
      d u x (nabla g (coordField b i) (coordField b j) x))

theorem lap_frame (hu : ContMDiff M.model 𝓘(ℝ, ℝ) 2 u) (hb : x ∈ (chart b).source) :
    laplacian g u x = ∑ i, ∑ j, lapTerm g b u i j x := by
  let L := leviLinear g (grad_diff g hu x)
  change traceMetric g x (fun v w => g.g x (L v) w) = _
  rw [trace_chart g hb L]
  apply Finset.sum_congr rfl
  intro i _
  rw [chart_coordinates g hb]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (inverseMetric g b x i j * ·) (hessian_formula g hu hb i j)

theorem lap_cont (hu : ContMDiff M.model 𝓘(ℝ, ℝ) 2 u) : Continuous (laplacian g u) := by
  rw [continuous_iff_continuousAt]
  intro x
  let V := (chart x).source
  have ho : IsOpen V := isOpen_extChartAt_source x
  have hx : x ∈ V := mem_extChartAt_source x
  have hv (i : Fin M.dim) : VectorFieldOn M V (coordField x i) :=
    extend_smooth x (basis x i)
  have ht (i j : Fin M.dim) : ContinuousAt (lapTerm g x u i j) x := by
    have h₁ := direction_regular (m := 1) (n := 2) (by decide) (by simp) ho hx (hu x) (hv j)
    have h₂ := direction_regular (m := 0) (n := 1) (by decide) (by simp) ho hx h₁ (hv i)
    have h₃ := direction_regular (m := 0) (n := 2) (by decide) (by simp) ho hx (hu x)
      (nabla_smooth g ho (hv i) (hv j))
    exact ((inverse_smooth g x i j).contMDiffAt (ho.mem_nhds hx)).continuousAt.mul
      (h₂.continuousAt.sub h₃.continuousAt)
  have hh : ContinuousAt (fun y => ∑ i, ∑ j, lapTerm g x u i j y) x :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ht i j
  exact hh.congr (Filter.eventuallyEq_of_mem (ho.mem_nhds hx) (fun _ hy => (lap_frame g hu hy).symm))

theorem L₀_cont (hu : ContMDiff M.model 𝓘(ℝ, ℝ) 2 u) : Continuous (L₀ g u) :=
  (continuous_const.mul (lap_cont g hu)).add
    ((Conformal.smooth_cont (Conformal.scalar_smooth g)).mul hu.continuous)

end FiniteRegularity

theorem tower_differential (P : ChartPartition M) (α : ℝ) (k : ℕ) (a b : ℝ)
    (v : ℝ → M → ℝ) (hv : v ∈ Parabolic.Systems.Holder A (Icc a b) (k+2) α)
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < v t x)
    (h : ℝ → M → ℝ) (hh : h ∈ Parabolic.Systems.Holder A (Icc a b) k α)
    (t : ℝ) (ht : t ∈ Icc a b) :
    differential P g (yamabeTower g P) t (v t) (h t) := by
  have hu : ContMDiff M.model 𝓘(ℝ, ℝ) 2 (v t) :=
    (holder_slice A hv ht).of_le (by exact_mod_cast (show 2 ≤ k+2 by omega))
  exact tower_one g P t hu.continuous (L₀_cont g hu) (hp t ht) (holder_slice A hh ht).continuous

theorem realize_of_tower (hn : 3 ≤ M.dim) (P : ChartPartition M)
    (hscale : ∀ α : ℝ, 0 < α → α < 1 →
      LowerOrderOnScales (background g hc A) (data g) α (forcing P g) ∧
      ScaleSmooth (background g hc A) (data g) (yamabeTower g P) α)
    (htime : TimeCompatible (background g hc A) (data g) (yamabeTower g P)) :
    realization P g := by
  apply realize_of_estimates g hc A hn P
  intro α ha hb
  obtain ⟨hl,hs⟩ := hscale α ha hb
  exact ⟨hl,yamabeTower g P,tower_nil g P,tower_multilinear g hc P _,hs,htime,
    fun k a b _ => tower_differential g A P α k a b⟩

section Scale
open _root_.IndexGeometry.GEO12.Localization Localization.Higher Support.SliceRegularity
open Parabolic.Systems
open scoped ENNReal
variable (G : Background (line M))

theorem chartJets_bound (S : SchauderCover G) (m : ℕ) {α T : ℝ}
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
      ∀ (v : Path (line M)) (B : ℝ), 0 ≤ B → chartJets S (Icc a b) m α B v →
        v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α ∧
        scaleNorm G.atlas (Icc a b) m α v ≤ C * B := by
  obtain ⟨D,hD,inn⟩ := inner S m α T ha ha' ht
  obtain ⟨L,hL,ofJ⟩ := jets_to_controlled M ℝ m α T ha ha' ht
  refine ⟨D*L,by positivity,?_⟩
  intro a b hab hab' v B hB hv
  have h := inn a b hab hab' v (L*B) (by positivity)
    (fun j i => ofJ _ _ a b _ hab hab' hB _
      ((hv j i).restrict Metric.isOpen_ball (uniqueDiffOn_Icc hab)
        (Metric.ball_subset_ball (S.margin j).le) Subset.rfl (fun _ _ => rfl)))
  refine ⟨h.1,(ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2).trans ?_⟩
  rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]

theorem holder_product (m : ℕ) {α T : ℝ} (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α,
      ∀ w ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α,
        (fun t x => v t x * w t x) ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α ∧
        scaleNorm G.atlas (Icc a b) m α (fun t x => v t x * w t x) ≤
          C * scaleNorm G.atlas (Icc a b) m α v * scaleNorm G.atlas (Icc a b) m α w := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m ha ha' ht
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S m ha ha' ht
  refine ⟨D*2^(m+1)*C*C, by positivity,?_⟩
  intro a b hab ht' v hv w hw
  let N := scaleNorm G.atlas (Icc a b) m α
  have hp (f) : 0 ≤ N f := ENNReal.toReal_nonneg
  have h := inn a b hab ht' (fun t x => v t x * w t x)
    (2^(m+1)*(C*N v)*(C*N w))
    (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hC.le (hp _))) (mul_nonneg hC.le (hp _)))
    (fun j i => (out a b hab ht' v hv j i).mul (out a b hab ht' w hw j i)
      Metric.isOpen_ball (uniqueDiffOn_Icc hab))
  exact ⟨h.1,h.2.trans_eq (by unfold N; ring)⟩

theorem holder_sup (m : ℕ) {α T : ℝ} (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α,
      ∀ t ∈ Icc a b, ∀ x : M, ‖(v t x : ℝ)‖ ≤ C * scaleNorm G.atlas (Icc a b) m α v := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m ha ha' ht
  refine ⟨C,hC,?_⟩
  intro a b hab ht' v hv t ht x
  obtain ⟨j,hx,hy⟩ := S.covers x
  let b' := G.atlas.center (S.index j)
  have h := (out a b hab ht' v hv j 0).val.norm (chart b' x,t)
    ⟨Metric.ball_subset_ball (S.margin j).le hy,ht⟩
  change ‖(v t ((chart b').symm (chart b' x)) : ℝ)‖ ≤ _ at h
  rw [(chart b').left_inv hx.1] at h
  exact h

open Filter Flat
variable {D : Set (X M)} {I : Set ℝ} {k : ℕ} {α B : ℝ}

theorem jets_constant (M : Manifold) (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α : ℝ)
    {B r : ℝ} (hr : ‖r‖ ≤ B) : Jets M D I k α B (fun _ => r) := by
  have hb := (norm_nonneg _).trans hr
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    rw [Jets]
    refine ⟨⟨hb,fun _ _ => hr,fun p _ q _ => ?_⟩,fun hk => ?_,fun hk => ?_⟩
    · rw [sub_self,norm_zero]
      exact mul_nonneg hb (Real.rpow_nonneg (distance_nonneg p q) _)
    · refine ⟨fun x _ t _ u _ => ?_,fun p _ => differentiableAt_const r,fun e _ => ?_⟩
      · rw [sub_self,norm_zero]
        positivity
      · have hz : Higher.dx M e (fun _ => r) = fun _ => 0 := by funext p; simp [Higher.dx]
        rw [hz]
        exact ih _ (by omega) (by simpa using hb)
    · refine ⟨fun _ _ => differentiableWithinAt_const _,?_⟩
      have hz : dt M I (fun _ => r) = fun _ => 0 := by funext p; simp [dt]
      rw [hz]
      exact ih _ (by omega) (by simpa using hb)

theorem jets_freeze {v : Fn M ℝ} (h : Jets M D I k α B v)
    (ha : 0 < α) {y : X M} (hy : y ∈ D) :
    Jets M univ I k α B (fun p => v (y,p.2)) := by
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    rw [Jets]
    refine ⟨⟨h.val.pos,fun p hp => h.val.norm _ ⟨hy,hp.2⟩,fun p hp q hq => ?_⟩,
      fun hk => ?_, fun hk => ?_⟩
    · refine (h.val.diff (y,p.2) ⟨hy,hp.2⟩ (y,q.2) ⟨hy,hq.2⟩).trans ?_
      apply mul_le_mul_of_nonneg_left _ h.val.pos
      apply Real.rpow_le_rpow (distance_nonneg _ _) _ ha.le
      simp [Parabolic.Systems.distance,dist_nonneg]
    · refine ⟨fun _ _ t ht u hu => (h.space hk).1 y hy t ht u hu,
        fun p _ => differentiableAt_const (v (y,p.2)),fun e _ => ?_⟩
      have hz : Higher.dx M e (fun p => v (y,p.2)) = fun _ => 0 := by funext p; simp [Higher.dx]
      rw [hz]
      exact jets_constant M _ _ _ _ (by simpa using h.val.pos)
    · exact ⟨fun p hp => (h.time hk).1 (y,p.2) ⟨hy,hp.2⟩,
        ih _ (by omega) (h.time hk).2⟩

theorem jets_weighted_sum {ι : Type} (s : Finset ι) (f : ι → Fn M ℝ) (w : ι → ℝ)
    (ho : IsOpen D) (hi : UniqueDiffOn ℝ I)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, Jets M D I k α B (f i)) :
    Jets M D I k α ((∑ i ∈ s, w i) * B) (fun p => ∑ i ∈ s, w i * f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,zero_mul]
    exact jets_constant M _ _ _ _ (by simp)
  | @insert i s his ih =>
    simp only [Finset.sum_insert his,add_mul]
    have h := ((hf i).smul (w i) ho hi).add ih ho hi
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hw i),smul_eq_mul] using h

theorem simple_samples {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (s : SimpleFunc Z Z) (f : Z → ℝ) :
    (∫ x, f (s x) ∂μ) = ∑ y ∈ s.range, μ.real (s ⁻¹' {y}) * f y := by
  classical
  have he : (fun x => f (s x)) = fun x =>
      ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun _ => f y) x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
    · symm; exact indicator_of_mem (show x ∈ s ⁻¹' {s x} from rfl) _
    · intro y _ hy
      exact indicator_of_notMem (show x ∉ s ⁻¹' {y} from Ne.symm hy) _
  rw [he, integral_finsetSum _ (fun y _ => (integrable_const _).indicator (s.measurableSet_fiber y))]
  exact Finset.sum_congr rfl fun y _ => by
    rw [integral_indicator (s.measurableSet_fiber y),setIntegral_const,smul_eq_mul]

theorem jets_measure {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (hid : StronglyMeasurable (id : Z → Z))
    (ho : IsOpen D) (hd : Convex ℝ D) (hi : Convex ℝ I) (hu : UniqueDiffOn ℝ I) (ha : 0 < α)
    (F : Z → Fn M ℝ) (hf : ∀ x, Jets M D I k α B (F x))
    (hcont : ∀ p ∈ D ×ˢ I, Continuous (fun x => F x p)) :
    Jets M D I k α (μ.real univ * B) (fun p => ∫ x, F x p ∂μ) := by
  obtain ⟨s,hs⟩ := hid
  let u := fun n (p : X M × ℝ) => ∑ y ∈ (s n).range, μ.real (s n ⁻¹' {y}) * F y p
  apply Jets.limit (L := atTop) (u := u) ho hd hi hu ha
  · apply Eventually.of_forall
    intro n
    have e : ∑ y ∈ (s n).range, μ.real (s n ⁻¹' {y}) = μ.real univ := by
      rw [sum_measureReal_preimage_singleton _ (fun y _ => (s n).measurableSet_fiber y),
        SimpleFunc.coe_range,preimage_range]
    rw [← e]
    exact jets_weighted_sum _ F _ ho hu (fun _ => measureReal_nonneg) hf
  intro p hp
  have e : u = fun n p => ∫ x, F (s n x) p ∂μ :=
    funext fun n => funext fun p => (simple_samples μ (s n) (fun x => F x p)).symm
  rw [e]
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => ((hcont p hp).measurable.comp (s n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => (hf (s n x)).val.norm _ hp)
    (Eventually.of_forall fun x => ((hcont p hp).tendsto x).comp (hs x))

include hc in
theorem jets_integral (P : ChartPartition M) (ho : IsOpen D) (hd : Convex ℝ D)
    (hi : Convex ℝ I) (hu : UniqueDiffOn ℝ I) (ha : 0 < α)
    (F : M → Fn M ℝ) (hf : ∀ x, Jets M D I k α B (F x))
    (hcont : ∀ p ∈ D ×ˢ I, Continuous (fun x => F x p)) :
    Jets M D I k α (volume P g * B) (fun p => integral P g (fun x => F x p)) := by
  let : CompactSpace M := hc.1
  let : TopologicalSpace.PseudoMetrizableSpace M := inferInstance
  obtain ⟨μ,hfin,hμ⟩ := measure_exists g hc
  have hV : volume P g = μ.real univ := by
    rw [volume,hμ P _ continuous_const,integral_const,smul_eq_mul,mul_one]
  rw [hV]
  apply (jets_measure μ stronglyMeasurable_id ho hd hi hu ha F hf hcont).restrict
    ho hu Subset.rfl Subset.rfl
  exact fun p hp => hμ P _ (hcont p hp)

theorem holder_freeze (m : ℕ) {α T : ℝ} (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α, ∀ x : M,
        Jets M univ (Icc a b) m α (C * scaleNorm G.atlas (Icc a b) m α v)
          (fun p => (v p.2 x : ℝ)) := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m ha ha' ht
  refine ⟨C,hC,?_⟩
  intro a b hab ht' v hv x
  obtain ⟨j,hx,hy⟩ := S.covers x
  let z := G.atlas.center (S.index j)
  have h := jets_freeze (out a b hab ht' v hv j 0) ha
    (Metric.ball_subset_ball (S.margin j).le hy)
  change Jets M univ (Icc a b) m α _ (fun p => (v p.2 ((chart z).symm (chart z x)) : ℝ)) at h
  rw [(chart z).left_inv hx.1] at h
  exact h

include hc in
theorem holder_integral (P : ChartPartition M) (m : ℕ) {α T : ℝ}
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α,
        (fun t _ => integral P g (v t)) ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α ∧
        scaleNorm G.atlas (Icc a b) m α (fun t _ => integral P g (v t)) ≤
          C * scaleNorm G.atlas (Icc a b) m α v := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := holder_freeze G m ha ha' ht
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S m ha ha' ht
  refine ⟨|D * volume P g * C| + 1,by positivity,?_⟩
  intro a b hab ht' v hv
  have h := jets_integral g hc P isOpen_univ convex_univ (convex_Icc a b)
    (uniqueDiffOn_Icc hab) ha (fun x p => (v p.2 x : ℝ)) (out a b hab ht' v hv)
    (fun p hp => (holder_slice G.atlas hv hp.2).continuous)
  have r := inn a b hab ht' (fun t _ => integral P g (v t)) _ h.val.pos
    (fun j i => h.restrict Metric.isOpen_ball (uniqueDiffOn_Icc hab) (subset_univ _)
      Subset.rfl (fun _ _ => rfl))
  refine ⟨r.1,r.2.trans ?_⟩
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    ENNReal.toReal_nonneg

theorem jets_rpow (M : Manifold) (k : ℕ) (B l r : ℝ) (hl : 0 < l) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (X M)) (I : Set ℝ) (α : ℝ),
      IsOpen D → UniqueDiffOn ℝ I → ∀ v : Fn M ℝ, Jets M D I k α B v →
      (∀ p ∈ D ×ˢ I, l ≤ v p) → Jets M D I k α C (fun p => v p ^ r) := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    have powbd (s : ℝ) : ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Icc l B, ‖x ^ s‖ ≤ L := by
      have hc : ContinuousOn (fun x : ℝ => x ^ s) (Icc l B) :=
        continuousOn_id.rpow_const (fun x hx => Or.inl (hl.trans_le hx.1).ne')
      obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact ⟨|L|+1,by positivity,fun x hx => (hL x hx).trans
        ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))⟩
    obtain ⟨L,hL,hf⟩ := powbd r
    obtain ⟨R,hR,hr⟩ := powbd (r-1)
    have lip (x : ℝ) (hx : x ∈ Icc l B) (y : ℝ) (hy : y ∈ Icc l B) :
        ‖x ^ r - y ^ r‖ ≤ ‖r‖ * R * ‖x-y‖ := by
      apply (convex_Icc l B).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => z ^ r) (f' := fun z => r * z ^ (r-1)) _ _ hy hx
      · exact fun z hz => (Real.hasDerivAt_rpow_const (Or.inl (hl.trans_le hz.1).ne')).hasDerivWithinAt
      · intro z hz
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hr z hz) (norm_nonneg _)
    obtain ⟨H,hH,prev⟩ : ∃ H : ℝ, 0 < H ∧ (1 ≤ k → ∀ (D : Set (X M)) (I : Set ℝ)
        (α : ℝ), IsOpen D → UniqueDiffOn ℝ I → ∀ v : Fn M ℝ, Jets M D I (k-1) α B v →
        (∀ p ∈ D ×ˢ I, l ≤ v p) → Jets M D I (k-1) α H (fun p => v p ^ (r-1))) := by
      by_cases hk : 1 ≤ k
      · obtain ⟨H,hH,p⟩ := ih (k-1) (by omega) (r-1)
        exact ⟨H,hH,fun _ => p⟩
      · exact ⟨1,one_pos,fun h => (hk h).elim⟩
    let C := max L (max (‖r‖ * R * B) (2^(k-1+1) * (‖r‖ * H) * B))
    have hC : L ≤ C := le_max_left _ _
    have hC' : ‖r‖ * R * B ≤ C := le_max_of_le_right (le_max_left _ _)
    have hC'' : 2^(k-1+1) * (‖r‖ * H) * B ≤ C := le_max_of_le_right (le_max_right _ _)
    refine ⟨C,hL.trans_le hC,?_⟩
    intro D I α ho hi v hv hm
    have rng (p) (hp : p ∈ D ×ˢ I) : v p ∈ Icc l B :=
      ⟨hm p hp,(le_abs_self _).trans (hv.val.norm p hp)⟩
    have diff (p) (hp : p ∈ D ×ˢ I) (q) (hq : q ∈ D ×ˢ I) (d : ℝ) (hd : 0 ≤ d)
        (he : ‖v p - v q‖ ≤ B * d) : ‖v p ^ r - v q ^ r‖ ≤ C * d := by
      refine (lip _ (rng p hp) _ (rng q hq)).trans
        ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC' hd
    have der (hk : 1 ≤ k) := (prev hk D I α ho hi v (hv.lower (by omega) le_rfl) hm).smul r ho hi
    rw [Jets]
    refine ⟨⟨hL.le.trans hC,fun p hp => (hf _ (rng p hp)).trans hC,
      fun p hp q hq => diff p hp q hq _ (Real.rpow_nonneg (distance_nonneg p q) _)
        (hv.val.diff p hp q hq)⟩,fun hk => ?_,fun hk => ?_⟩
    · obtain ⟨ht,hs,he⟩ := hv.space hk
      refine ⟨fun x hx t ht' u hu => diff (x,t) ⟨hx,ht'⟩ (x,u) ⟨hx,hu⟩ _ (by positivity)
        (ht x hx t ht' u hu),fun p hp => ((hs p hp).hasFDerivAt.rpow_const
        (p := r) (Or.inl (hl.trans_le (hm p hp)).ne')).differentiableAt,fun e en => ?_⟩
      apply (((der hk).mul (he e en) ho hi).lower le_rfl hC'').restrict ho hi Subset.rfl Subset.rfl
      intro p hp
      unfold Higher.dx
      rw [((hs p hp).hasFDerivAt.rpow_const (p := r) (Or.inl (hl.trans_le (hm p hp)).ne')).fderiv]
      rfl
    · obtain ⟨ht,hd⟩ := hv.time hk
      have ht' (p) (hp : p ∈ D ×ˢ I) := (ht p hp).hasDerivWithinAt.rpow_const
        (p := r) (Or.inl (hl.trans_le (hm p hp)).ne')
      refine ⟨fun p hp => (ht' p hp).differentiableWithinAt,?_⟩
      have H' := (der (by omega)).lower (show k-2 ≤ k-1 by omega) le_rfl
      have hn : (2:ℝ)^(k-2+1) * (‖r‖ * H) * B ≤ C := by
        apply le_trans _ hC''
        gcongr <;> first | omega | norm_num
      apply ((H'.mul hd ho hi).lower le_rfl hn).restrict ho hi Subset.rfl Subset.rfl
      intro p hp
      unfold dt
      rw [(ht' p hp).derivWithin (hi _ hp.2)]
      simp only [Prod.mk.eta,smul_eq_mul]
      ring

theorem holder_rpow (m : ℕ) {α T l B : ℝ} (r : ℝ)
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) (hl : 0 < l) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α,
        scaleNorm G.atlas (Icc a b) m α v ≤ B → (∀ t ∈ Icc a b, ∀ x, l ≤ v t x) →
        (fun t x => (v t x : ℝ) ^ r) ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α ∧
        scaleNorm G.atlas (Icc a b) m α (fun t x => (v t x : ℝ) ^ r) ≤ C := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m ha ha' ht
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S m ha ha' ht
  obtain ⟨K,hK,pow⟩ := jets_rpow M m (C*B) l r hl (by positivity)
  refine ⟨D*K,by positivity,?_⟩
  intro a b hab ht' v hv hn hm
  apply inn a b hab ht' _ K hK.le
  intro j i
  exact pow _ _ α Metric.isOpen_ball (uniqueDiffOn_Icc hab) _
    ((out a b hab ht' v hv j i).lower le_rfl (mul_le_mul_of_nonneg_left hn hC.le))
    (fun p hp => hm p.2 hp.2 _)

include hc in
theorem denominator_lower (hn : 3 ≤ M.dim) (P : ChartPartition M) {l : ℝ} (hl : 0 < l)
    {v : M → ℝ} (hv : Continuous v) (hm : ∀ x, l ≤ v x) :
    denominator P g (fun _ => l) ≤ denominator P g v := by
  let : CompactSpace M := hc.1
  obtain ⟨μ,hfin,hμ⟩ := measure_exists g hc
  have hq : 0 ≤ q M.dim := by
    have hn' : 2 < (M.dim : ℝ) := by exact_mod_cast (show 2 < M.dim by omega)
    unfold q p
    exact add_nonneg (div_nonneg (by positivity) (by linarith)) zero_le_one
  have hpow : Continuous (fun x => v x ^ q M.dim) :=
    hv.rpow_const (fun x => Or.inl (hl.trans_le (hm x)).ne')
  unfold denominator
  rw [hμ P _ continuous_const,hμ P _ hpow]
  exact integral_mono (integrable_const _) (hpow.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (fun x => Real.rpow_le_rpow hl.le (hm x) hq)

include hc in
theorem holder_inv_denominator [Nonempty M] (hn : 3 ≤ M.dim) (P : ChartPartition M)
    (m : ℕ) {α T l B : ℝ} (ha : 0 < α) (ha' : α < 1) (ht : 0 < T)
    (hl : 0 < l) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α,
        scaleNorm G.atlas (Icc a b) m α v ≤ B → (∀ t ∈ Icc a b, ∀ x, l ≤ v t x) →
        (fun t _ => (denominator P g (v t))⁻¹) ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α ∧
        scaleNorm G.atlas (Icc a b) m α (fun t _ => (denominator P g (v t))⁻¹) ≤ C := by
  obtain ⟨K,hK,pow⟩ := holder_rpow G m (q M.dim) ha ha' ht hl hb
  obtain ⟨D,hD,integ⟩ := holder_integral g hc G P m ha ha' ht
  have hpos : 0 < denominator P g (fun _ => l) :=
    denominator_pos g hc P continuous_const (fun _ => hl)
  obtain ⟨C,hC,inv⟩ := holder_rpow G m (-1) ha ha' ht hpos (mul_pos hD hK).le
  refine ⟨C,hC,?_⟩
  intro a b hab ht' v hv hB hm
  obtain ⟨hp,hp'⟩ := pow a b hab ht' v hv hB hm
  obtain ⟨hi,hi'⟩ := integ a b hab ht' _ hp
  have h := inv a b hab ht' (fun t _ => denominator P g (v t)) hi
    (hi'.trans (mul_le_mul_of_nonneg_left hp' hD.le))
    (fun t h _ => denominator_lower g hc hn P hl (holder_slice G.atlas hv h).continuous (hm t h))
  simpa only [Real.rpow_neg_one] using h

open Localization.Charts

theorem holder_margin (m : ℕ) {a b α : ℝ} (hab : a < b) {v : Path (line M)}
    (hv : v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α)
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < v t x) :
    ∃ l : ℝ, 0 < l ∧ ∀ t ∈ Icc a b, ∀ x, l ≤ v t x := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m hv.2.1 hv.2.2.1 (sub_pos.mpr hab)
  let K := fun j => Metric.closedBall (S.center j) (S.r j) ×ˢ Icc a b
  let F := fun j => rawComponents S v j 0
  have step (j) : ∃ L : ℝ, 0 < L ∧ ∀ p ∈ K j, (F j p : ℝ)⁻¹ ≤ L := by
    have h : ContinuousOn (F j) (K j) :=
      (Comparison.continuous_bound hv.2.1 (out a b hab le_rfl v hv j 0).val).mono
        (prod_mono (Metric.closedBall_subset_ball (S.margin j)) Subset.rfl)
    have h' : ContinuousOn (fun p => (F j p : ℝ)⁻¹) (K j) :=
      h.inv₀ (fun p h => (hp p.2 h.2 _).ne')
    obtain ⟨L,hL⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn h'
    refine ⟨|L|+1,by positivity,fun p h => (le_abs_self _).trans ?_⟩
    exact (hL p h).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨D,hD,h⟩ := uniform_finite (Q := fun j L => ∀ p ∈ K j, (F j p : ℝ)⁻¹ ≤ L) step
  refine ⟨D⁻¹,inv_pos.mpr hD,?_⟩
  intro t ht x
  obtain ⟨j,hx,hy⟩ := S.covers x
  obtain ⟨L,hL,hj⟩ := h j
  let z := G.atlas.center (S.index j)
  have e := hj (chart z x,t) ⟨Metric.ball_subset_closedBall hy,ht⟩
  change (v t ((chart z).symm (chart z x)) : ℝ)⁻¹ ≤ L at e
  rw [(chart z).left_inv hx.1] at e
  exact (inv_le_comm₀ hD (hp t ht x)).mpr (e.trans hL)

theorem holder_ball (m : ℕ) {a b α : ℝ} (hab : a < b) {v : Path (line M)}
    (hv : v ∈ Parabolic.Systems.Holder G.atlas (Icc a b) m α)
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < v t x) :
    ∃ δ l B : ℝ, 0 < δ ∧ 0 < l ∧ 0 < B ∧ ∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
      ∀ u ∈ Parabolic.Systems.Holder G.atlas (Icc c d) m α,
      scaleNorm G.atlas (Icc c d) m α (u-v) < δ →
        scaleNorm G.atlas (Icc c d) m α u ≤ B ∧ ∀ t ∈ Icc c d, ∀ x, l ≤ u t x := by
  obtain ⟨l,hl,hmin⟩ := holder_margin G m hab hv hp
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m hv.2.1 hv.2.2.1 (sub_pos.mpr hab)
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S m hv.2.1 hv.2.2.1 (sub_pos.mpr hab)
  obtain ⟨E,hE,sup⟩ := holder_sup G m hv.2.1 hv.2.2.1 (sub_pos.mpr hab)
  let δ := (l/2)/E
  have hd : 0 < δ := by unfold δ; positivity
  let V := C * scaleNorm G.atlas (Icc a b) m α v
  have hV : 0 ≤ V := mul_nonneg hC.le ENNReal.toReal_nonneg
  refine ⟨δ,l/2,D*(C*δ+V),hd,by positivity,by positivity,?_⟩
  intro c d h1 h2 h3 u hu hn
  have sub := Icc_subset_Icc h1 h3
  have len := sub_le_sub h3 h1
  have hw := holder_sub G h2 hu (restrict_holder G hab hv h2 sub)
  constructor
  · refine (inn c d h2 len u (C*δ+V) (by positivity) ?_).2
    intro j i
    have w := (out c d h2 len _ hw j i).lower le_rfl (mul_le_mul_of_nonneg_left hn.le hC.le)
    have r := (out a b hab le_rfl v hv j i).restrict (w := rawComponents S v j i)
      Metric.isOpen_ball (uniqueDiffOn_Icc h2) Subset.rfl sub (fun _ _ => rfl)
    apply (w.add r Metric.isOpen_ball (uniqueDiffOn_Icc h2)).restrict
      Metric.isOpen_ball (uniqueDiffOn_Icc h2) Subset.rfl Subset.rfl
    intro p _
    exact (sub_add_cancel _ _).symm
  intro t ht x
  have h := (sup c d h2 len _ hw t ht x).trans_lt ((lt_div_iff₀' hE).mp hn)
  change ‖(u t x : ℝ) - v t x‖ < l / 2 at h
  rw [Real.norm_eq_abs] at h
  linarith [(abs_lt.mp h).1, hmin t (sub ht) x]

theorem gradient_pair_frame (hx : x ∈ (chart b).source) (u v : M → ℝ) :
    g.g x (gradient g u x) (gradient g v x) =
    ∑ i, ∑ j, inverseMetric g b x i j *
      (d v x (coordField b j x) * d u x (coordField b i x)) := by
  conv_lhs => rw [← coframe_span hx (gradient g v x)]
  simp only [map_sum, map_smul, smul_eq_mul,chart_coordinates g hx,
    Finset.sum_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [g.symm x (gradient g v x),g.symm x (gradient g u x),Conformal.grad_pair,Conformal.grad_pair]

theorem pairing_cont_one {u v : M → ℝ} (hu : ContMDiff M.model 𝓘(ℝ, ℝ) 1 u)
    (hv : ContMDiff M.model 𝓘(ℝ, ℝ) 1 v) : Continuous (pairing g u v) := by
  have hg : Continuous (fun y => g.g y (gradient g u y) (gradient g v y)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have ho := isOpen_extChartAt_source (I := M.model) x
    have hx : x ∈ (chart x).source := mem_extChartAt_source x
    have hd (w : M → ℝ) (hw : ContMDiff M.model 𝓘(ℝ, ℝ) 1 w) (i : Fin M.dim) :
        ContinuousAt (fun y => d w y (coordField x i y)) x :=
      (direction_regular (m := 0) (n := 1) (by decide) (by simp) ho hx (hw x)
        (extend_smooth x (basis x i))).continuousAt
    have hh : ContinuousAt (fun y => ∑ i, ∑ j, inverseMetric g x y i j *
        (d v y (coordField x j y) * d u y (coordField x i y))) x :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((inverse_smooth g x i j).contMDiffAt (ho.mem_nhds hx)).continuousAt.mul
          ((hd v hv j).mul (hd u hu i))
    exact hh.congr (eventuallyEq_of_mem (ho.mem_nhds hx) fun _ hy =>
      (gradient_pair_frame g hy u v).symm)
  exact (continuous_const.mul hg).add (((Conformal.smooth_cont
    (Conformal.scalar_smooth g)).mul hu.continuous).mul hv.continuous)

theorem freeze_direction (S : SchauderCover G) (j : Fin S.count)
    (v : Path (line M)) (h : chartJets S I (k+1) α B v) (ha : 0 < α)
    (hi : UniqueDiffOn ℝ I) (x : M)
    (hx : x ∈ (chart (G.atlas.center (S.index j))).source)
    (hy : chart (G.atlas.center (S.index j)) x ∈ Metric.ball (S.center j) (S.R j))
    (i : Fin M.dim) :
    Jets M univ I k α B (fun p =>
      d (v p.2) x (coordField (G.atlas.center (S.index j)) i x)) := by
  let z := G.atlas.center (S.index j)
  have hs := (h j 0).space (by omega)
  have he : ‖(Pi.single i 1 : X M)‖ ≤ 1 := by simp [Pi.norm_single]
  apply (jets_freeze (hs.2.2 _ he) ha hy).restrict isOpen_univ hi Subset.rfl Subset.rfl
  intro p hp
  exact Bundle.chart_differential hx (v p.2) (hs.2.1 (chart z x,p.2) ⟨hy,hp.2⟩) i

theorem chart_coefficient_bound (S : SchauderCover G) {ι : Type} [Fintype ι]
    (F : M → ι → M → ℝ) (h : ∀ z i, ContinuousOn (F z i) (chart z).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : Fin S.count, ∀ i : ι, ∀ x : M,
      x ∈ (chart (G.atlas.center (S.index j))).source →
      chart (G.atlas.center (S.index j)) x ∈ Metric.ball (S.center j) (S.R j) →
      ‖F (G.atlas.center (S.index j)) i x‖ ≤ C := by
  let K := fun j => Metric.closedBall (S.center j) (S.R j)
  let z := fun j => G.atlas.center (S.index j)
  let f := fun ji : Fin S.count × ι => F (z ji.1) ji.2 ∘ (chart (z ji.1)).symm
  have step (ji : Fin S.count × ι) : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K ji.1, ‖f ji y‖ ≤ C := by
    obtain ⟨j,i⟩ := ji
    have sub : K j ⊆ (chart (z j)).target := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := S.inside j hy
      exact (chart (z j)).map_source hx.1.1
    have hf : ContinuousOn (f (j,i)) (K j) :=
      (h (z j) i).comp ((continuousOn_extChartAt_symm (I := M.model) (z j)).mono sub)
        (fun _ hy => (chart (z j)).map_target (sub hy))
    obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
    exact ⟨|C|+1,by positivity,fun y hy => (hC y hy).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩
  obtain ⟨C,hC,hc⟩ := uniform_finite (Q := fun ji L => ∀ y ∈ K ji.1, ‖f ji y‖ ≤ L) step
  refine ⟨C,hC,?_⟩
  intro j i x hx hy
  obtain ⟨L,hL,hl⟩ := hc (j,i)
  have hh := hl (chart (z j) x) (Metric.ball_subset_closedBall hy)
  change ‖F (z j) i ((chart (z j)).symm (chart (z j) x))‖ ≤ L at hh
  rw [(chart (z j)).left_inv hx] at hh
  exact hh.trans hL

theorem jets_sum {ι : Type} [Fintype ι] (hi : UniqueDiffOn ℝ I)
    {f : ι → Fn M ℝ} (h : ∀ i, Jets M univ I k α B (f i)) :
    Jets M univ I k α (Fintype.card ι * B) (fun p => ∑ i, f i p) := by
  simpa using jets_weighted_sum Finset.univ f (fun _ => 1) isOpen_univ hi
    (fun _ => zero_le_one) h

theorem jets_coeff {v : Fn M ℝ} (h : Jets M univ I k α B v) (hi : UniqueDiffOn ℝ I)
    {r C : ℝ} (hr : ‖r‖ ≤ C) :
    Jets M univ I k α (C * B) (fun p => r * v p) :=
  (h.smul r isOpen_univ hi).lower le_rfl (mul_le_mul_of_nonneg_right hr h.val.pos)

theorem jets_pairing (S : SchauderCover G) (ha : 0 < α) (hi : UniqueDiffOn ℝ I)
    {U V L R : ℝ}
    (hinv : ∀ j : Fin S.count, ∀ i r : Fin M.dim, ∀ x : M,
      x ∈ (chart (G.atlas.center (S.index j))).source →
      chart (G.atlas.center (S.index j)) x ∈ Metric.ball (S.center j) (S.R j) →
      ‖inverseMetric g (G.atlas.center (S.index j)) x i r‖ ≤ L)
    (hsc : ∀ x, ‖scalar g x‖ ≤ R)
    {u v : Path (line M)} (hu : chartJets S I (k+1) α U u) (hv : chartJets S I (k+1) α V v)
    (x : M) :
    Jets M univ I k α
      (‖a M.dim‖ * (M.dim * (M.dim * (L * (2^(k+1)*V*U)))) + R * (2^(k+1)*U*V))
      (fun p => pairing g (u p.2) (v p.2) x) := by
  obtain ⟨j,hx,hy⟩ := S.covers x
  let z := G.atlas.center (S.index j)
  have hy' := Metric.ball_subset_ball (S.margin j).le hy
  have val {w : Path (line M)} {W : ℝ} (hw : chartJets S I (k+1) α W w) :
      Jets M univ I k α W (fun p => (w p.2 x : ℝ)) := by
    have h := jets_freeze (hw j 0) ha hy'
    change Jets M univ I (k+1) α W (fun p => (w p.2 ((chart z).symm (chart z x)) : ℝ)) at h
    rw [(chart z).left_inv hx.1] at h
    exact h.lower (by omega) le_rfl
  let f := fun i r (p : X M × ℝ) => inverseMetric g z x i r *
    (d (v p.2) x (coordField z r x) * d (u p.2) x (coordField z i x))
  have h (i r : Fin M.dim) : Jets M univ I k α (L * (2^(k+1)*V*U)) (f i r) :=
    jets_coeff ((freeze_direction G S j v hv ha hi x hx.1 hy' r).mul
      (freeze_direction G S j u hu ha hi x hx.1 hy' i) isOpen_univ hi) hi (hinv j i r x hx.1 hy')
  have H := jets_sum hi (f := fun i p => ∑ r, f i r p)
    (fun i => jets_sum hi (f := f i) (h i))
  simp only [Fintype.card_fin] at H
  have e := (jets_coeff H hi (le_refl ‖a M.dim‖)).add
    (jets_coeff ((val hu).mul (val hv) isOpen_univ hi) hi (hsc x)) isOpen_univ hi
  apply e.restrict isOpen_univ hi Subset.rfl Subset.rfl
  intro p _
  simp only [pairing, gradient_pair_frame g hx.1, f, z, mul_assoc]


include hc in
theorem integrate_frozen (P : ChartPartition M) {s t : ℝ} (hst : s < t) (ha : 0 < α)
    (F : Path (line M)) (h : ∀ x : M, Jets M univ (Icc s t) k α B (fun p => (F p.2 x : ℝ)))
    (hcont : ∀ r ∈ Icc s t, Continuous (F r)) :
    Jets M univ (Icc s t) k α (volume P g * B)
      (fun p => integral P g (F p.2)) :=
  jets_integral g hc P isOpen_univ convex_univ (convex_Icc s t) (uniqueDiffOn_Icc hst) ha
    (fun x p => (F p.2 x : ℝ)) h (fun p hp => hcont p.2 hp.2)

include hc in
theorem holder_pairing (P : ChartPartition M) (m : ℕ) {α T : ℝ}
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
      ∀ u ∈ Parabolic.Systems.Holder G.atlas (Icc s t) (m+1) α,
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc s t) (m+1) α,
        (fun r _ => integral P g (pairing g (u r) (v r))) ∈
          Parabolic.Systems.Holder G.atlas (Icc s t) m α ∧
        scaleNorm G.atlas (Icc s t) m α (fun r _ => integral P g (pairing g (u r) (v r))) ≤
          C * scaleNorm G.atlas (Icc s t) (m+1) α u * scaleNorm G.atlas (Icc s t) (m+1) α v := by
  let : CompactSpace M := hc.1
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S (m+1) ha ha' ht
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S m ha ha' ht
  obtain ⟨L,hL,hinv⟩ := chart_coefficient_bound G S
    (fun z (ij : Fin M.dim × Fin M.dim) x => inverseMetric g z x ij.1 ij.2)
    (fun z ij => (inverse_smooth g z ij.1 ij.2).continuousOn)
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Conformal.scalar_smooth g).continuousOn
  let K := D * (volume P g * ((‖a M.dim‖ * M.dim * M.dim * L + R) * 2^(m+1) * C * C))
  refine ⟨|K|+1,by positivity,?_⟩
  intro s t hst hT u hu v hv
  have h := integrate_frozen g hc P hst ha (fun r => pairing g (u r) (v r))
    (jets_pairing g G S ha (uniqueDiffOn_Icc hst) (fun j i r => hinv j (i,r))
      (fun x => hR x trivial) (out s t hst hT _ hu) (out s t hst hT _ hv))
    (fun r hr => pairing_cont_one g
      ((holder_slice G.atlas hu hr).of_le (by exact_mod_cast (show 1 ≤ m+1 by omega)))
      ((holder_slice G.atlas hv hr).of_le (by exact_mod_cast (show 1 ≤ m+1 by omega))))
  have e := inn s t hst hT (fun r _ => integral P g (pairing g (u r) (v r))) _ h.val.pos
    (fun j i => h.restrict Metric.isOpen_ball (uniqueDiffOn_Icc hst) (subset_univ _)
      Subset.rfl (fun _ _ => rfl))
  let N := scaleNorm G.atlas (Icc s t) (m+1) α
  refine ⟨e.1,e.2.trans (le_trans (b := K * N u * N v) (le_of_eq ?_) ?_)⟩
  · unfold K N
    ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg

theorem energy_pairing (P : ChartPartition M) (u : M → ℝ) :
    energy P g u = integral P g (pairing g u u) := by
  exact QuotientCalculus.E_nil P g u

include hc in
theorem lower_order [Nonempty M] (hn : 3 ≤ M.dim) (P : ChartPartition M)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    Parabolic.Systems.LowerOrderOnScales G (data g) α (forcing P g) := by
  intro k s t hst I v hv hp
  have ht := sub_pos.mpr hst
  have pos : ∀ r ∈ Icc s t, ∀ x, 0 < v r x :=
    fun r hr => (admissible_iff G g r _).mp (hp r hr)
  obtain ⟨l,hl,hlv⟩ := holder_margin G (k+2) hst hv pos
  obtain ⟨_,_,inc⟩ := inclusion G (k+2) (k+1) (by omega) α (t-s) ha ha' ht
  have hv' := (inc s t hst le_rfl v hv).1
  obtain ⟨_,_,mul⟩ := holder_product G (k+1) ha ha' ht
  obtain ⟨_,_,pair⟩ := holder_pairing g hc G P (k+1) ha ha' ht
  obtain ⟨_,_,inv⟩ := holder_inv_denominator g hc G hn P (k+1) ha ha' ht hl
    (show 0 ≤ scaleNorm G.atlas (Icc s t) (k+1) α v from ENNReal.toReal_nonneg)
  have hd := (inv s t hst le_rfl v hv' le_rfl hlv).1
  have he : (fun r _ => energy P g (v r)) ∈
      Parabolic.Systems.Holder G.atlas (Icc s t) (k+1) α := by
    simp only [energy_pairing]
    exact (pair s t hst le_rfl v hv v hv).1
  have hav := (mul s t hst le_rfl _ he _ hd).1
  obtain ⟨_,_,sm⟩ := smul_control G hst hv'
  have h := (mul s t hst le_rfl _ (sm (c M.dim)).1 _ hav).1
  change (fun r x => c M.dim * v r x * (energy P g (v r) / denominator P g (v r))) ∈
    Parabolic.Systems.Holder G.atlas (Icc s t) (k+1) α
  simpa only [div_eq_mul_inv, Pi.smul_apply,smul_eq_mul,
    RCLike.ofReal_real_eq_id, id_eq] using h


theorem jets_direction (z : M) (i : Fin M.dim) (v : Path (line M))
    (ho : IsOpen D) (hd : D ⊆ (chart z).target) (hi : UniqueDiffOn ℝ I)
    (h : Jets M D I (k+1) α B (fun p => (v p.2 ((chart z).symm p.1) : ℝ))) :
    Jets M D I k α B (fun p => d (v p.2) ((chart z).symm p.1)
      (coordField z i ((chart z).symm p.1))) := by
  have hs := h.space (by omega)
  have he : ‖(Pi.single i 1 : X M)‖ ≤ 1 := by simp [Pi.norm_single]
  apply (hs.2.2 _ he).restrict ho hi Subset.rfl Subset.rfl
  intro p hp
  have hy := hd hp.1
  have eq := (chart z).right_inv hy
  have hf : DifferentiableAt ℝ (v p.2 ∘ (chart z).symm)
      (chart z ((chart z).symm p.1)) := by
    rw [eq]
    exact hs.2.1 p hp
  have e := Bundle.chart_differential ((chart z).map_target hy) (v p.2) hf i
  rw [eq] at e
  exact e

theorem freeze_second (S : SchauderCover G) (j : Fin S.count)
    (v : Path (line M)) (h : chartJets S I (k+2) α B v) (ha : 0 < α)
    (hi : UniqueDiffOn ℝ I) (x : M)
    (hx : x ∈ (chart (G.atlas.center (S.index j))).source)
    (hy : chart (G.atlas.center (S.index j)) x ∈ Metric.ball (S.center j) (S.R j))
    (i r : Fin M.dim) :
    let z := G.atlas.center (S.index j)
    Jets M univ I k α B (fun p =>
      d (fun y => d (v p.2) y (coordField z r y)) x (coordField z i x)) := by
  intro z
  have hd : Metric.ball (S.center j) (S.R j) ⊆ (chart z).target := by
    rw [← domain_line]
    exact Metric.ball_subset_closedBall.trans (S.inside j)
  have h₁ := jets_direction z r v Metric.isOpen_ball hd hi (k := k+1) (h j 0)
  have h₂ := jets_direction z i (fun t y => d (v t) y (coordField z r y))
    Metric.isOpen_ball hd hi (k := k) h₁
  have h₃ := jets_freeze h₂ ha hy
  change Jets M univ I k α B (fun p => d (fun y => d (v p.2) y (coordField z r y))
    ((chart z).symm (chart z x)) (coordField z i ((chart z).symm (chart z x)))) at h₃
  rw [(chart z).left_inv hx] at h₃
  exact h₃


def christoffel (z : M) (i r j : Fin M.dim) (x : M) :=
  coframe z j x (nabla g (coordField z i) (coordField z r) x)

theorem christoffel_cont (z : M) (i r j : Fin M.dim) :
    ContinuousOn (christoffel g z i r j) (chart z).source := by
  have ho := isOpen_extChartAt_source (I := M.model) z
  exact (coframe_smooth (x := z) j _ ho Subset.rfl _ (nabla_smooth g ho
    (extend_smooth z (basis z i)) (extend_smooth z (basis z r)))).continuousOn

theorem d_nabla (hx : x ∈ (chart b).source) (i r : Fin M.dim) (v : M → ℝ) :
    d v x (nabla g (coordField b i) (coordField b r) x) =
      ∑ j, christoffel g b i r j x * d v x (coordField b j x) := by
  conv_lhs => rw [← coframe_span hx (nabla g (coordField b i) (coordField b r) x)]
  change (mvfderiv M.model v x) _ = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem jets_L₀ (S : SchauderCover G) (ha : 0 < α) (hi : UniqueDiffOn ℝ I)
    {L R H : ℝ}
    (hinv : ∀ j : Fin S.count, ∀ i r : Fin M.dim, ∀ x : M,
      x ∈ (chart (G.atlas.center (S.index j))).source →
      chart (G.atlas.center (S.index j)) x ∈ Metric.ball (S.center j) (S.R j) →
      ‖inverseMetric g (G.atlas.center (S.index j)) x i r‖ ≤ L)
    (hΓ : ∀ j : Fin S.count, ∀ i r l : Fin M.dim, ∀ x : M,
      x ∈ (chart (G.atlas.center (S.index j))).source →
      chart (G.atlas.center (S.index j)) x ∈ Metric.ball (S.center j) (S.R j) →
      ‖christoffel g (G.atlas.center (S.index j)) i r l x‖ ≤ H)
    (hsc : ∀ x, ‖scalar g x‖ ≤ R)
    {v : Path (line M)} (hv : chartJets S I (k+2) α B v)
    (hc2 : ∀ t ∈ I, ContMDiff M.model 𝓘(ℝ, ℝ) 2 (v t)) (x : M) :
    Jets M univ I k α
      (‖-a M.dim‖ * (M.dim * (M.dim * (L * (B + M.dim * (H * B))))) + R * B)
      (fun p => L₀ g (v p.2) x) := by
  obtain ⟨j,hx,hy⟩ := S.covers x
  let z := G.atlas.center (S.index j)
  have hy' := Metric.ball_subset_ball (S.margin j).le hy
  have val : Jets M univ I k α B (fun p => (v p.2 x : ℝ)) := by
    have h := jets_freeze (hv j 0) ha hy'
    change Jets M univ I (k+2) α B (fun p => (v p.2 ((chart z).symm (chart z x)) : ℝ)) at h
    rw [(chart z).left_inv hx.1] at h
    exact h.lower (by omega) le_rfl
  let f := fun i r (p : X M × ℝ) => lapTerm g z (v p.2) i r x
  have h (i r : Fin M.dim) : Jets M univ I k α (L * (B + M.dim * (H * B))) (f i r) := by
    let w := fun l (p : X M × ℝ) => -christoffel g z i r l x * d (v p.2) x (coordField z l x)
    have hw : ∀ l, Jets M univ I k α (H*B) (w l) := fun l =>
      jets_coeff ((freeze_direction G S j v hv ha hi x hx.1 hy' l).lower (by omega) le_rfl)
        hi ((norm_neg _).le.trans (hΓ j i r l x hx.1 hy'))
    have hs := jets_sum hi (f := w) hw
    rw [Fintype.card_fin] at hs
    have e := (freeze_second G S j v hv ha hi x hx.1 hy' i r).add hs isOpen_univ hi
    apply (jets_coeff e hi (hinv j i r x hx.1 hy')).restrict isOpen_univ hi Subset.rfl Subset.rfl
    intro p _
    simp only [f,lapTerm,w,z,d_nabla g hx.1,neg_mul,Finset.sum_neg_distrib, sub_eq_add_neg]
  have hh := jets_sum hi (f := fun i p => ∑ r, f i r p)
    (fun i => jets_sum hi (f := f i) (h i))
  simp only [Fintype.card_fin] at hh
  have e := (jets_coeff hh hi (le_refl ‖-a M.dim‖)).add
    (jets_coeff val hi (hsc x)) isOpen_univ hi
  apply e.restrict isOpen_univ hi Subset.rfl Subset.rfl
  intro p hp
  simp only [L₀,lap_frame g (hc2 p.2 hp.2) hx.1,f,z]

include hc in
theorem holder_L₀_pair (P : ChartPartition M) (m : ℕ) {α T : ℝ}
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
      ∀ u ∈ Parabolic.Systems.Holder G.atlas (Icc s t) (m+2) α,
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α,
        (fun r _ => integral P g (fun x => L₀ g (u r) x * v r x)) ∈
          Parabolic.Systems.Holder G.atlas (Icc s t) m α ∧
        scaleNorm G.atlas (Icc s t) m α (fun r _ => integral P g (fun x => L₀ g (u r) x * v r x)) ≤
          C * scaleNorm G.atlas (Icc s t) (m+2) α u * scaleNorm G.atlas (Icc s t) m α v := by
  let : CompactSpace M := hc.1
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S (m+2) ha ha' ht
  obtain ⟨E,hE,freeze⟩ := holder_freeze G m ha ha' ht
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S m ha ha' ht
  obtain ⟨L,hL,hinv⟩ := chart_coefficient_bound G S
    (fun z (ij : Fin M.dim × Fin M.dim) x => inverseMetric g z x ij.1 ij.2)
    (fun z ij => (inverse_smooth g z ij.1 ij.2).continuousOn)
  obtain ⟨H,hH,hΓ⟩ := chart_coefficient_bound G S
    (fun z (ij : Fin M.dim × Fin M.dim × Fin M.dim) => christoffel g z ij.1 ij.2.1 ij.2.2)
    (fun z ij => christoffel_cont g z ij.1 ij.2.1 ij.2.2)
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Conformal.scalar_smooth g).continuousOn
  let K := D * (volume P g * (2^(m+1) * (‖-a M.dim‖ * (M.dim * (M.dim *
    (L * (C + M.dim * (H * C))))) + R*C) * E))
  refine ⟨|K|+1,by positivity,?_⟩
  intro s t hst hT u hu v hv
  have hu' (r) (hr : r ∈ Icc s t) : ContMDiff M.model 𝓘(ℝ, ℝ) 2 (u r) :=
    (holder_slice G.atlas hu hr).of_le (by exact_mod_cast (show 2 ≤ m+2 by omega))
  have hL₀ := jets_L₀ g G S ha (uniqueDiffOn_Icc hst) (fun j i r => hinv j (i,r))
    (fun j i r l => hΓ j (i,r,l)) (fun x => hR x trivial) (out s t hst hT _ hu) hu'
  have h := integrate_frozen g hc P hst ha (fun r x => L₀ g (u r) x * v r x)
    (fun x => (hL₀ x).mul (freeze s t hst hT v hv x) isOpen_univ (uniqueDiffOn_Icc hst))
    (fun r hr => (L₀_cont g (hu' r hr)).mul (holder_slice G.atlas hv hr).continuous)
  have e := inn s t hst hT (fun r _ => integral P g (fun x => L₀ g (u r) x * v r x)) _ h.val.pos
    (fun j i => h.restrict Metric.isOpen_ball (uniqueDiffOn_Icc hst) (subset_univ _)
      Subset.rfl (fun _ _ => rfl))
  let N := scaleNorm G.atlas (Icc s t)
  refine ⟨e.1,e.2.trans (le_trans (b := K * N (m+2) α u * N m α v) (le_of_eq ?_) ?_)⟩
  · unfold K N
    ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg


def yFirstCost (n k : ℕ) (U A D L Q E : ℝ) :=
  let Z : ℝ := 2^(k+1)
  ‖c n‖ * (Z*A*E + Z*U*(Z*D*(‖(2:ℝ)‖*L + ‖-q n‖*(Z*A*Q))))

theorem chart_first (S : SchauderCover G) (P : ChartPartition M)
    {s t U A D L Q E N : ℝ} (hst : s < t) {u h : Path (line M)}
    (hdiff : ∀ r ∈ Icc s t, differential P g (yamabeTower g P) r (u r) (h r))
    (hu : chartJets S (Icc s t) k α U u)
    (hh : chartJets S (Icc s t) k α (E*N) h)
    (ha : chartJets S (Icc s t) k α A (fun r _ => average P g (u r)))
    (hd : chartJets S (Icc s t) k α D (fun r _ => (denominator P g (u r))⁻¹))
    (hl : chartJets S (Icc s t) k α (L*N)
      (fun r _ => integral P g (fun x => L₀ g (u r) x * h r x)))
    (hq : chartJets S (Icc s t) k α (Q*N)
      (fun r _ => integral P g (fun x => (u r x : ℝ) ^ (q M.dim - 1) * h r x))) :
    chartJets S (Icc s t) k α (yFirstCost M.dim k U A D L Q E * N)
      (liftTower (yamabeTower g P) 0 u [h]) := by
  intro j i
  have ho := Metric.isOpen_ball (x := S.center j) (ε := S.R j)
  have hi := uniqueDiffOn_Icc hst
  have e₁ := ((hl j i).smul 2 ho hi).add
    (((ha j i).mul (hq j i) ho hi).smul (-q M.dim) ho hi) ho hi
  have e₂ := (hd j i).mul e₁ ho hi
  have e₃ := (((ha j i).mul (hh j i) ho hi).add
    ((hu j i).mul e₂ ho hi) ho hi).smul (c M.dim) ho hi
  apply (e₃.lower le_rfl (show _ ≤ yFirstCost M.dim k U A D L Q E * N from
    le_of_eq (by unfold yFirstCost; ring))).restrict ho hi Subset.rfl Subset.rfl
  intro p hp
  let x := (chart (G.atlas.center (S.index j))).symm p.1
  change yamabeTower g P 0 p.2 (u p.2) [h p.2] x =
    c M.dim * (average P g (u p.2) * h p.2 x + u p.2 x *
      ((denominator P g (u p.2))⁻¹ * (2 * integral P g (fun y => L₀ g (u p.2) y * h p.2 y) +
        -q M.dim * (average P g (u p.2) *
          integral P g (fun y => (u p.2 y : ℝ) ^ (q M.dim - 1) * h p.2 y)))))
  rw [hdiff p.2 hp.2 x]
  unfold variation
  ring

theorem holder_lower_bound (m n : ℕ) (hm : n ≤ m) {α T : ℝ}
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
      ∀ u ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α,
        u ∈ Parabolic.Systems.Holder G.atlas (Icc s t) n α ∧
        scaleNorm G.atlas (Icc s t) n α u ≤ C * scaleNorm G.atlas (Icc s t) m α u := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m ha ha' ht
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S n ha ha' ht
  refine ⟨D*C,by positivity,?_⟩
  intro s t hst hT u hu
  rw [mul_assoc]
  exact inn s t hst hT u _ (mul_nonneg hC.le ENNReal.toReal_nonneg)
    (fun j i => (out s t hst hT u hu j i).lower hm le_rfl)

include hc in
theorem holder_average [Nonempty M] (hn : 3 ≤ M.dim) (P : ChartPartition M) (m : ℕ)
    {α T l B : ℝ} (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) (hl : 0 < l) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc s t) (m+1) α,
        scaleNorm G.atlas (Icc s t) (m+1) α v ≤ B → (∀ r ∈ Icc s t, ∀ x, l ≤ v r x) →
        (fun r _ => average P g (v r)) ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α ∧
        scaleNorm G.atlas (Icc s t) m α (fun r _ => average P g (v r)) ≤ C := by
  obtain ⟨E,hE,inc⟩ := holder_lower_bound G (m+1) m (by omega) ha ha' ht
  obtain ⟨L,hL,pair⟩ := holder_pairing g hc G P m ha ha' ht
  obtain ⟨D,hD,inv⟩ := holder_inv_denominator g hc G hn P m ha ha' ht hl (mul_pos hE hb).le
  obtain ⟨C,hC,mul⟩ := holder_product G m ha ha' ht
  refine ⟨C*(L*B*B)*D,by positivity,?_⟩
  intro s t hst hT v hv hB hp
  obtain ⟨hv',hB'⟩ := inc s t hst hT v hv
  obtain ⟨hi,hi'⟩ := inv s t hst hT _ hv' (hB'.trans (mul_le_mul_of_nonneg_left hB hE.le)) hp
  obtain ⟨he,he'⟩ := pair s t hst hT v hv v hv
  obtain ⟨hm,hm'⟩ := mul s t hst hT _ he _ hi
  simp only [average,energy_pairing,div_eq_mul_inv]
  refine ⟨hm,hm'.trans ?_⟩
  apply mul_le_mul _ hi' ENNReal.toReal_nonneg (by positivity)
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact he'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hB hL.le) hB
    ENNReal.toReal_nonneg (by positivity))

theorem chart_of_bound {S : SchauderCover G} {u : Path (line M)} {s t C F : ℝ}
    (hu : chartJets S (Icc s t) k α (C * scaleNorm G.atlas (Icc s t) k α u) u)
    (hc : 0 < C) (hn : scaleNorm G.atlas (Icc s t) k α u ≤ F) :
    chartJets S (Icc s t) k α (C*F) u :=
  fun j i => (hu j i).lower le_rfl (mul_le_mul_of_nonneg_left hn hc.le)

include hc in
theorem holder_first [Nonempty M] (hn : 3 ≤ M.dim) (P : ChartPartition M) (m : ℕ)
    {α T l B : ℝ} (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) (hl : 0 < l) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
      ∀ u ∈ Parabolic.Systems.Holder G.atlas (Icc s t) (m+2) α,
        scaleNorm G.atlas (Icc s t) (m+2) α u ≤ B → (∀ r ∈ Icc s t, ∀ x, l ≤ u r x) →
      ∀ h ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α,
        liftTower (yamabeTower g P) 0 u [h] ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α ∧
        scaleNorm G.atlas (Icc s t) m α (liftTower (yamabeTower g P) 0 u [h]) ≤
          C * scaleNorm G.atlas (Icc s t) m α h := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨E,hE,out⟩ := chart_bound S m ha ha' ht
  obtain ⟨F,hF,inn⟩ := chartJets_bound G S m ha ha' ht
  obtain ⟨U,hU,inc⟩ := holder_lower_bound G (m+2) m (by omega) ha ha' ht
  obtain ⟨V,hV,inc'⟩ := holder_lower_bound G (m+2) (m+1) (by omega) ha ha' ht
  obtain ⟨A,hA,avg⟩ := holder_average g hc G hn P m ha ha' ht hl (mul_pos hV hb)
  obtain ⟨D,hD,inv⟩ := holder_inv_denominator g hc G hn P m ha ha' ht hl (mul_pos hU hb).le
  obtain ⟨L,hL,lap⟩ := holder_L₀_pair g hc G P m ha ha' ht
  obtain ⟨Q,hQ,pow⟩ := holder_rpow G m (q M.dim - 1) ha ha' ht hl (mul_pos hU hb).le
  obtain ⟨J,hJ,integ⟩ := holder_integral g hc G P m ha ha' ht
  obtain ⟨W,hW,mul⟩ := holder_product G m ha ha' ht
  let K := yFirstCost M.dim m (E*(U*B)) (E*A) (E*D) (E*(L*B)) (E*(J*(W*Q))) E
  refine ⟨|F*K|+1,by positivity,?_⟩
  intro s t hst hT u hu hB hp h hh
  let N := scaleNorm G.atlas (Icc s t) m α h
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  obtain ⟨hu',hU'⟩ := inc s t hst hT u hu
  obtain ⟨hu'',hV'⟩ := inc' s t hst hT u hu
  have bu := hU'.trans (mul_le_mul_of_nonneg_left hB hU.le)
  obtain ⟨ha₁,ha₂⟩ := avg s t hst hT u hu'' (hV'.trans (mul_le_mul_of_nonneg_left hB hV.le)) hp
  obtain ⟨hd₁,hd₂⟩ := inv s t hst hT u hu' bu hp
  obtain ⟨hl₁,hl₂⟩ := lap s t hst hT u hu h hh
  obtain ⟨hq₁,hq₂⟩ := pow s t hst hT u hu' bu hp
  obtain ⟨hw₁,hw₂⟩ := mul s t hst hT _ hq₁ h hh
  obtain ⟨hj₁,hj₂⟩ := integ s t hst hT _ hw₁
  have hL' := hl₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hL.le) hN)
  have hJ' := hj₂.trans (mul_le_mul_of_nonneg_left
    (hw₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq₂ hW.le) hN)) hJ.le)
  have yl := chart_of_bound G (out s t hst hT _ hl₁) hE hL'
  have yq := chart_of_bound G (out s t hst hT _ hj₁) hE hJ'
  rw [← mul_assoc] at yl
  rw [← mul_assoc J, ← mul_assoc E] at yq
  have j : chartJets S (Icc s t) m α (K*N) (liftTower (yamabeTower g P) 0 u [h]) :=
    chart_first g G S P hst (tower_differential g G.atlas P α m s t u hu
      (fun r hr x => hl.trans_le (hp r hr x)) h hh)
      (chart_of_bound G (out s t hst hT u hu') hE bu) (out s t hst hT h hh)
      (chart_of_bound G (out s t hst hT _ ha₁) hE ha₂)
      (chart_of_bound G (out s t hst hT _ hd₁) hE hd₂) yl yq
  have hK : 0 ≤ K := by unfold K yFirstCost; dsimp; positivity
  have y := inn s t hst hT _ _ (mul_nonneg hK hN) j
  refine ⟨y.1,y.2.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)) hN

theorem jets_interval (ho : IsOpen D) (hd : Convex ℝ D) (hi : Convex ℝ I)
    (hu : UniqueDiffOn ℝ I) (ha : 0 < α) (F : ℝ → Fn M ℝ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, Jets M D I k α B (F x))
    (hcont : ∀ p ∈ D ×ˢ I, ContinuousOn (fun x => F x p) (Icc (0:ℝ) 1)) :
    Jets M D I k α B (fun p => ∫ x in (0:ℝ)..1, F x p) := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Ioc (0:ℝ) 1)
  let f := fun x : ℝ => min (max x 0) 1
  have hmem (x) : f x ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  have hc : Continuous f := (continuous_id.max continuous_const).min continuous_const
  have h := jets_measure μ stronglyMeasurable_id ho hd hi hu ha (fun x => F (f x))
    (fun x => hf _ (hmem x)) (fun p hp => (hcont p hp).comp_continuous hc hmem)
  have e : μ.real univ = 1 := by
    simp [μ,measureReal_def,Real.volume_Ioc]
  rw [e,one_mul] at h
  apply h.restrict ho hu Subset.rfl Subset.rfl
  intro p _
  dsimp only
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [f,max_eq_left hx.1.le,min_eq_left hx.2]

theorem jets_taylor (ho : IsOpen D) (hd : Convex ℝ D) (hi : Convex ℝ I)
    (hu : UniqueDiffOn ℝ I) (ha : 0 < α) (F F' F'' : ℝ → Fn M ℝ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, Jets M D I k α B (F'' x))
    (hcont : ∀ p ∈ D ×ˢ I, ContinuousOn (fun x => F'' x p) (Icc (0:ℝ) 1))
    (hder : ∀ p ∈ D ×ˢ I, ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun y => F y p) (F' x p) x ∧ HasDerivAt (fun y => F' y p) (F'' x p) x) :
    Jets M D I k α B (fun p => F 1 p - F 0 p - F' 0 p) := by
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      Jets M D I k α B (fun p => (1-x) * F'' x p) := by
    have e : ‖1-x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.2)]
      exact sub_le_self _ hx.1
    exact ((hf x hx).smul (1-x) ho hu).lower le_rfl
      (mul_le_of_le_one_left (hf x hx).val.pos e)
  have hc (p) (hp : p ∈ D ×ˢ I) : ContinuousOn (fun x => (1-x)*F'' x p) (Icc (0:ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).mul (hcont p hp)
  apply (jets_interval ho hd hi hu ha _ h hc).restrict ho hu Subset.rfl Subset.rfl
  intro p hp
  have H (x) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt
      (fun y => F y p + (1-y)*F' y p) ((1-x)*F'' x p) x := by
    rw [uIcc_of_le zero_le_one] at hx
    obtain ⟨h₁,h₂⟩ := hder p hp x hx
    convert h₁.add (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).mul h₂) using 1
    simp only [Pi.sub_apply]
    ring
  have hI := (show ContinuousOn (fun x => (1-x)*F'' x p) (uIcc (0:ℝ) 1) by
    rw [uIcc_of_le zero_le_one]; exact hc p hp).intervalIntegrable (μ := MeasureTheory.volume)
  dsimp only
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H hI]
  ring

theorem holder_taylor (m : ℕ) {α T : ℝ} (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T → ∀ B : ℝ, 0 ≤ B →
      ∀ F F' F'' : ℝ → Path (line M),
        (∀ y ∈ Icc (0:ℝ) 1, F'' y ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α ∧
          scaleNorm G.atlas (Icc s t) m α (F'' y) ≤ B) →
        (∀ r ∈ Icc s t, ∀ x : M, ∀ y ∈ Icc (0:ℝ) 1,
          HasDerivAt (fun z => (F z r x : ℝ)) (F' y r x) y ∧
          HasDerivAt (fun z => (F' z r x : ℝ)) (F'' y r x) y ∧
          ContinuousAt (fun z => (F'' z r x : ℝ)) y) →
        scaleNorm G.atlas (Icc s t) m α (F 1 - F 0 - F' 0) ≤ C * B := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m ha ha' ht
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S m ha ha' ht
  refine ⟨D*C,by positivity,?_⟩
  intro s t hst hT B hB F F' F'' hf hder
  rw [mul_assoc]
  refine (inn s t hst hT _ (C*B) (by positivity) ?_).2
  intro j i
  let f := fun (U : ℝ → Path (line M)) y => rawComponents S (U y) j i
  let x := fun p : X M × ℝ => (chart (G.atlas.center (S.index j))).symm p.1
  exact jets_taylor Metric.isOpen_ball (convex_ball _ _) (convex_Icc s t)
    (uniqueDiffOn_Icc hst) ha (f F) (f F') (f F'')
    (fun y hy => chart_of_bound G (out s t hst hT _ (hf y hy).1) hC (hf y hy).2 j i)
    (fun p hp y hy => (hder p.2 hp.2 (x p) y hy).2.2.continuousWithinAt)
    (fun p hp y hy => ⟨(hder p.2 hp.2 (x p) y hy).1,(hder p.2 hp.2 (x p) y hy).2.1⟩)

theorem holder_segment (m : ℕ) {α T : ℝ} (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T → ∀ B : ℝ, 0 ≤ B →
      ∀ u w : Path (line M),
        u ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α →
        u+w ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α →
        scaleNorm G.atlas (Icc s t) m α u ≤ B →
        scaleNorm G.atlas (Icc s t) m α (u+w) ≤ B →
        ∀ y ∈ Icc (0:ℝ) 1, u + y • w ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α ∧
          scaleNorm G.atlas (Icc s t) m α (u + y • w) ≤ C * B := by
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,out⟩ := chart_bound S m ha ha' ht
  obtain ⟨D,hD,inn⟩ := chartJets_bound G S m ha ha' ht
  refine ⟨D*C,by positivity,?_⟩
  intro s t hst hT B hB u w hu hw bu bw y hy
  rw [mul_assoc]
  apply inn s t hst hT _ (C*B) (by positivity)
  have hi := uniqueDiffOn_Icc hst
  have h := chart_add (chart_smul (chart_of_bound G (out s t hst hT u hu) hC bu) hi (1-y))
    (chart_smul (chart_of_bound G (out s t hst hT _ hw) hC bw) hi y) hi
  rw [abs_of_nonneg hy.1,abs_of_nonneg (sub_nonneg.mpr hy.2),
    show (1-y)*(C*B)+y*(C*B) = C*B by ring] at h
  simpa only [RCLike.ofReal_real_eq_id,id_eq,smul_add,sub_smul,one_smul,← add_assoc,
    sub_add_cancel] using h

def TowerBounds (P : ChartPartition M) (α : ℝ) :=
  ∀ (m n : ℕ) (T l B : ℝ), 0 < T → 0 < l → 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
    let H := Parabolic.Systems.Holder G.atlas (Icc s t) (m+2) α
    let N := scaleNorm G.atlas (Icc s t) (m+2) α
    ∀ u ∈ H, N u ≤ B → (∀ r ∈ Icc s t, ∀ x, l ≤ u r x) →
    ∀ h : List (Path (line M)), h.length = n → (∀ v ∈ h, v ∈ H) →
      liftTower (yamabeTower g P) 0 u h ∈ Parabolic.Systems.Holder G.atlas (Icc s t) m α ∧
      scaleNorm G.atlas (Icc s t) m α (liftTower (yamabeTower g P) 0 u h) ≤ C * (h.map N).prod

def TowerDerivative (P : ChartPartition M) :=
  ∀ (r : ℝ) (x : M) (u w : M → ℝ) (h : List (M → ℝ)),
    ContMDiff M.model 𝓘(ℝ, ℝ) 2 u → ContMDiff M.model 𝓘(ℝ, ℝ) 2 w →
    (∀ v ∈ h, ContMDiff M.model 𝓘(ℝ, ℝ) 2 v) →
    ∀ y : ℝ, (∀ z, 0 < u z + y * w z) →
      HasDerivAt (fun s : ℝ => yamabeTower g P 0 r (u + s • w) h x)
        (yamabeTower g P 0 r (u + y • w) (w :: h) x) y

include hc in
theorem scale_of_bounds [Nonempty M] (hn : 3 ≤ M.dim) (P : ChartPartition M)
    (ha : 0 < α) (ha' : α < 1)
    (bounds : TowerBounds g G P α) (der : TowerDerivative g P) :
    ScaleSmooth G (data g) (yamabeTower g P) α := by
  intro m n a b hab v hv hp
  have ht := sub_pos.mpr hab
  obtain ⟨δ,l,B,hδ,hl,hB,ball⟩ := holder_ball G (m+2) hab hv
    (fun r hr => (admissible_iff G g r _).mp (hp r hr))
  obtain ⟨E,hE,first⟩ := holder_first g hc G hn P m ha ha' ht hl hB
  obtain ⟨C,hC,base⟩ := bounds m n _ _ _ ht hl hB
  obtain ⟨D,hD,seg⟩ := holder_segment G (m+2) ha ha' ht
  obtain ⟨L,hL,high⟩ := bounds m (n+2) _ _ _ ht hl (mul_pos hD hB)
  obtain ⟨K,hK,tay⟩ := holder_taylor G m ha ha' ht
  let A := max E (max C (K*L))
  have he : E ≤ A := le_max_left _ _
  have hc' : C ≤ A := le_max_of_le_right (le_max_left _ _)
  have hk : K*L ≤ A := le_max_of_le_right (le_max_right _ _)
  refine ⟨δ,A,hδ,hE.trans_le he,?_⟩
  intro s t hs hst ht' I H N Y R u hu hnu
  have len := sub_le_sub ht' hs
  obtain ⟨bu,pu⟩ := ball s t hs hst ht' u hu hnu
  refine ⟨fun r hr => (admissible_iff G g r _).mpr (fun x => hl.trans_le (pu r hr x)),?_,?_⟩
  · intro h hh
    have e := first s t hst len u hu bu pu h hh
    exact ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg)⟩
  intro h hlen hh
  have prod : 0 ≤ (h.map N).prod :=
    List.prod_nonneg (fun z hz => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      exact ENNReal.toReal_nonneg)
  have e := base s t hst len u hu bu pu h hlen hh
  refine ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right hc' prod),?_⟩
  intro w hw hw'
  have huw := holder_add G hst hu hw
  obtain ⟨bw,pw⟩ := ball s t hs hst ht' _ huw hw'
  let F := fun (l : List (Path (line M))) (y : ℝ) =>
    liftTower (yamabeTower g P) 0 (u + y • w) l
  have pos (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (r) (hr : r ∈ I) (x : M) :
      l ≤ (u r x : ℝ) + y * w r x := by
    have hwx : l ≤ (u r x : ℝ) + w r x := pw r hr x
    nlinarith only [mul_le_mul_of_nonneg_left hwx hy.1,
      mul_le_mul_of_nonneg_left (pu r hr x) (sub_nonneg.mpr hy.2)]
  have hwh : ∀ z ∈ w :: h, z ∈ H := List.forall_mem_cons.mpr ⟨hw,hh⟩
  have hww : ∀ z ∈ w :: w :: h, z ∈ H := List.forall_mem_cons.mpr ⟨hw,hwh⟩
  have hN : 0 ≤ N w := ENNReal.toReal_nonneg
  have hb := mul_nonneg hL.le (mul_nonneg hN (mul_nonneg hN prod))
  have est := tay s t hst len _ hb (F h) (F (w :: h)) (F (w :: w :: h))
  have hs' (y) (hy : y ∈ Icc (0:ℝ) 1) := seg s t hst len B hB.le u w hu huw bu bw y hy
  have hF := est (fun y hy => high s t hst len _ (hs' y hy).1 (hs' y hy).2
    (pos y hy) (w :: w :: h) (by simp [hlen]) hww)
  have hder (r) (hr : r ∈ I) (x : M) (y) (hy : y ∈ Icc (0:ℝ) 1)
      (l' : List (Path (line M))) (hh' : ∀ z ∈ l', z ∈ H) :
      HasDerivAt (fun z => (F l' z r x : ℝ)) (F (w :: l') y r x) y := by
    have reg (z : Path (line M)) (hz : z ∈ H) : ContMDiff M.model 𝓘(ℝ, ℝ) 2 (z r) :=
      (holder_slice G.atlas hz hr).of_le (by exact_mod_cast (show 2 ≤ m+2 by omega))
    apply der r x (u r) (w r) (l'.map (fun z => z r)) (reg _ hu) (reg _ hw) _ y
      (fun z => hl.trans_le (pos y hy r hr z))
    intro z hz
    obtain ⟨z,hmem,rfl⟩ := List.mem_map.mp hz
    exact reg z (hh' z hmem)
  have hT := hF (fun r hr x y hy => ⟨hder r hr x y hy h hh,hder r hr x y hy _ hwh,
    (hder r hr x y hy _ hww).continuousAt⟩)
  simp only [F,one_smul,zero_smul,add_zero] at hT
  refine hT.trans ?_
  calc
    _ = K*L*(h.map N).prod*(N w)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk prod) (sq_nonneg _)

theorem realize_of_bounds [Nonempty M] (hn : 3 ≤ M.dim) (P : ChartPartition M)
    (bounds : ∀ α : ℝ, 0 < α → α < 1 → TowerBounds g (background g hc A) P α)
    (der : TowerDerivative g P)
    (time : TimeCompatible (background g hc A) (data g) (yamabeTower g P)) :
    realization P g := by
  apply realize_of_tower g hc A hn P _ time
  intro α ha ha'
  exact ⟨lower_order g hc _ hn P ha ha',
    scale_of_bounds g hc _ hn P ha ha' (bounds α ha ha') der⟩


abbrev SliceJet (M : Manifold) := ℝ → (M → ℝ) → M → List (M → ℝ) → ℝ

def liftJet (J : SliceJet M) (u : Path (line M)) (h : List (Path (line M))) :
    Path (line M) := fun r x => J r (u r) x (h.map (fun w => w r))

def convolution (J K : SliceJet M) : SliceJet M :=
  fun r u x => QuotientCalculus.conv (J r u x) (K r u x)

def controlled (S : SchauderCover G) (I : Set ℝ) (k : ℕ) (α : ℝ)
    (u : Path (line M)) (n : ℕ) (C : ℝ) (J : SliceJet M) : Prop :=
  ∀ h : List (Path (line M)), h.length ≤ n →
    (∀ v ∈ h, v ∈ Parabolic.Systems.Holder G.atlas I (k+2) α) →
    chartJets S I k α (C * (h.map (scaleNorm G.atlas I (k+2) α)).prod) (liftJet J u h)

theorem prod_norm_nonneg (I : Set ℝ) (k : ℕ) (α : ℝ) (h : List (Path (line M))) :
    0 ≤ (h.map (scaleNorm G.atlas I k α)).prod := by
  apply List.prod_nonneg
  intro z hz
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
  exact ENNReal.toReal_nonneg

theorem control_conv (S : SchauderCover G) (hi : UniqueDiffOn ℝ I)
    {u : Path (line M)} {n : ℕ} {C D : ℝ} {J K : SliceJet M}
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hf : controlled G S I k α u n C J) (hg : controlled G S I k α u n D K) :
    controlled G S I k α u n (2^n * 2^(k+1) * C * D) (convolution J K) := by
  let N := scaleNorm G.atlas I (k+2) α
  let H := Parabolic.Systems.Holder G.atlas I (k+2) α
  intro h hn hh j i
  induction h generalizing n C D J K with
  | nil =>
    have e := (hf [] hn hh j i).mul (hg [] hn hh j i) Metric.isOpen_ball hi
    apply e.lower le_rfl
    simp only [List.map_nil,List.prod_nil,mul_one]
    rw [show 2^(k+1)*C*D = (1:ℝ)*2^(k+1)*C*D by ring]
    gcongr
    exact one_le_pow₀ (by norm_num)
  | cons v h ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hn' : h.length ≤ n := by simpa using hn
      obtain ⟨hv,hh'⟩ := List.forall_mem_cons.mp hh
      have nv : 0 ≤ N v := ENNReal.toReal_nonneg
      let push := fun J : SliceJet M => fun r u x l => J r u x (v r :: l)
      have pre {A : ℝ} {F : SliceJet M} (hF : controlled G S I k α u (n+1) A F) :
          controlled G S I k α u n (A*N v) (push F) := by
        intro l hl hmem
        have e := hF (v :: l) (by simpa using hl) (List.forall_mem_cons.mpr ⟨hv,hmem⟩)
        simp only [List.map_cons,List.prod_cons,← mul_assoc] at e
        exact e
      have tail {A : ℝ} {F : SliceJet M} (hF : controlled G S I k α u (n+1) A F) :
          controlled G S I k α u n A F :=
        fun l hl => hF l (by omega)
      have a := ih (mul_nonneg hc nv) hd (pre hf) (tail hg) hn' hh'
      have b := ih hc (mul_nonneg hd nv) (tail hf) (pre hg) hn' hh'
      apply (a.add b Metric.isOpen_ball hi).lower le_rfl
      simp only [N,List.map_cons,List.prod_cons,pow_succ]
      exact le_of_eq (by ring)


/- On regular fields the algebraic projections in the tower act as the identity.
This identifies the recursion with the integral quotient in the calculus rules. -/
section Calculus
open QuotientCalculus

theorem energyJet_regular (P : ChartPartition M) {u : M → ℝ} {h : List (M → ℝ)}
    (hu : QuotientCalculus.Regular u) (hh : ∀ v ∈ h, QuotientCalculus.Regular v) :
    energyJet g P u h = E P g u h := by
  match h with
  | [] => rfl
  | [v] =>
    have hf : Continuous (fun x => L₀ g u x * v x) :=
      (L₀_cont g hu).mul (hh v (by simp)).continuous
    rw [energyJet, extendedIntegral, retract_apply hf]
    rfl
  | [v,w] =>
    have hv := hh v (by simp)
    have hw := hh w (by simp)
    rw [energyJet, polar, diffProjection_eq (hv.mdifferentiable (by decide)),
      diffProjection_eq (hw.mdifferentiable (by decide)), extendedIntegral,
      retract_apply (pairing_cont_one g (hv.of_le (by decide)) (hw.of_le (by decide)))]
    rfl
  | _::_::_::_ => rfl

theorem denominatorJet_regular (P : ChartPartition M) {u : M → ℝ} {h : List (M → ℝ)}
    (hu : Continuous u) (hp : ∀ x, 0 < u x) (hh : ∀ v ∈ h, QuotientCalculus.Regular v) :
    denominatorJet g P u h = QuotientCalculus.D P g u h := by
  have hf : Continuous (fun x => (h.map (fun v => v x)).prod) := by
    induction h with
    | nil => exact continuous_const
    | cons v h ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (hh v (by simp)).continuous.mul (ih (fun w hw => hh w (List.mem_cons_of_mem _ hw)))
  have hw : Continuous (fun x => u x ^ (q M.dim - h.length) * (h.map (fun v => v x)).prod) :=
    (hu.rpow_const (fun x => Or.inl (hp x).ne')).mul hf
  rw [denominatorJet, extendedIntegral, retract_apply hw]
  rfl

/-- Separate the term where the left factor receives no arguments. -/
theorem conv_split {V : Type} {p : V → Prop}
    (f d r : List V → ℝ) (h : List V) (hh : ∀ v ∈ h, p v)
    (he : ∀ a l, p a → (∀ v ∈ l, p v) → f (a :: l) = d (a :: l)) :
    QuotientCalculus.conv f r h = (f [] - d []) * r h + QuotientCalculus.conv d r h := by
  induction h generalizing f d r with
  | nil => simp only [QuotientCalculus.conv]; ring
  | cons a h ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp hh
    have H := ih (fun l => f (a :: l)) (fun l => d (a :: l)) r ht
      (fun v l hv hl => he a _ ha (List.forall_mem_cons.mpr ⟨hv,hl⟩))
    have K := ih f d (fun l => r (a :: l)) ht he
    rw [QuotientCalculus.conv, QuotientCalculus.conv, H, K, he a [] ha (by simp)]
    ring

include hc in
theorem tower_values [Nonempty M] (P : ChartPartition M) :
    Values P g (yamabeTower g P) (averageJet g P) := by
  intro u h hu hp hh
  refine ⟨?_,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩
  have e := conv_split (QuotientCalculus.D P g u) (properD g P u) (averageJet g P u) h hh
    (fun v l hv hl => (denominatorJet_regular g P hu.continuous hp
      (List.forall_mem_cons.mpr ⟨hv,hl⟩)).symm)
  have hd := denominator_pos g hc P hu.continuous hp
  have hr := (eq_div_iff hd.ne').mp (averageJet_rule g P u h)
  rw [e, D_nil, show properD g P u [] = 0 from rfl, sub_zero, mul_comm, hr,
    sub_add_cancel, energyJet_regular g P hu hh]

include hc in
theorem tower_calculus [Nonempty M] (hn : 3 ≤ M.dim) (P : ChartPartition M) :
    TowerDerivative g P ∧ TimeCompatible G (data g) (yamabeTower g P) := by
  obtain ⟨hd,ht⟩ := QuotientCalculus.rules hc hn ‹Nonempty M› P g _ _ (tower_values g hc P)
    (fun _ hu hp => denominator_pos g hc P hu hp)
  exact ⟨hd,ht G smoothPath_iff scalar_time (admissible_iff G g)⟩

end Calculus

/-- The bounds for the quotient recursion are simultaneous in all lists of
length at most n. The time interval enters the constant only via its upper
length bound T. The base has norm at most B and is bounded below by l. -/
def UniformControl (S : SchauderCover G) (k n : ℕ) (α T l B : ℝ) (J : SliceJet M) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
    ∀ u ∈ Parabolic.Systems.Holder G.atlas (Icc s t) (k+2) α,
      scaleNorm G.atlas (Icc s t) (k+2) α u ≤ B → (∀ r ∈ Icc s t, ∀ x, l ≤ u r x) →
      controlled G S (Icc s t) k α u n C J

variable {T l : ℝ} {n : ℕ}

theorem uniform_conv (S : SchauderCover G) {J K : SliceJet M}
    (hf : UniformControl G S k n α T l B J) (hg : UniformControl G S k n α T l B K) :
    UniformControl G S k n α T l B (convolution J K) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨2^n * 2^(k+1) * C * D,by positivity,?_⟩
  intro s t hst hT u hu hb hp
  exact control_conv G S (uniqueDiffOn_Icc hst) hC.le hD.le (hf s t hst hT u hu hb hp)
    (hg s t hst hT u hu hb hp)

theorem chart_scale_lower {S : SchauderCover G} {s t C F : ℝ} {m : ℕ}
    {u v : Path (line M)} (hst : s < t) (h : chartJets S (Icc s t) m α C u)
    (a : ℝ) (hk : k ≤ m) (he : ∀ r ∈ Icc s t, ∀ x, (v r x : ℝ) = a * u r x)
    (hle : ‖a‖ * C ≤ F) : chartJets S (Icc s t) k α F v := by
  intro j i
  have ho := Metric.isOpen_ball (x := S.center j) (ε := S.R j)
  have hi := uniqueDiffOn_Icc hst
  apply (((h j i).smul a ho hi).lower hk hle).restrict ho hi Subset.rfl Subset.rfl
  exact fun p hp => he p.2 hp.2 _

theorem chart_zero {S : SchauderCover G} (hB : 0 ≤ B) :
    chartJets S I k α B (fun _ _ => 0) := by
  intro j i
  exact jets_constant M _ _ k α (r := 0) (by simpa using hB)

theorem regular_slice {v : Path (line M)} {r : ℝ}
    (hv : v ∈ Parabolic.Systems.Holder G.atlas I (k+2) α) (hr : r ∈ I) :
    QuotientCalculus.Regular (v r) :=
  (holder_slice G.atlas hv hr).of_le (by exact_mod_cast (show 2 ≤ k+2 by omega))

theorem uniform_value (S : SchauderCover G)
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    UniformControl G S k n α T l B (fun _ u x => QuotientCalculus.V u x) := by
  obtain ⟨A,hA,out⟩ := chart_bound S (k+2) ha ha' ht
  let C := max (A*B) A
  have hc : 0 < C := hA.trans_le (le_max_right _ _)
  refine ⟨C,hc,?_⟩
  intro s t hst hT u hu hB _ h _ hh
  match h with
  | [] =>
    intro j i
    apply (out s t hst hT u hu j i).lower (by omega : k ≤ k+2)
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact (mul_le_mul_of_nonneg_left hB hA.le).trans (le_max_left _ _)
  | [v] =>
    intro j i
    apply (out s t hst hT v (hh v (by simp)) j i).lower (by omega : k ≤ k+2)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg
  | v::w::h =>
    exact chart_zero G (mul_nonneg hc.le (prod_norm_nonneg G _ _ _ _))

include hc in
theorem chart_pairing_bound (S : SchauderCover G) (P : ChartPartition M) (m : ℕ)
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
      ∀ v ∈ Parabolic.Systems.Holder G.atlas (Icc s t) (m+2) α,
      ∀ w ∈ Parabolic.Systems.Holder G.atlas (Icc s t) (m+2) α,
      let N := scaleNorm G.atlas (Icc s t) (m+2) α
      chartJets S (Icc s t) m α (C * N v * N w)
        (fun r _ => integral P g (pairing g (v r) (w r))) := by
  obtain ⟨A,hA,out⟩ := chart_bound S m ha ha' ht
  obtain ⟨D,hD,inc⟩ := holder_lower_bound G (m+2) (m+1) (by omega) ha ha' ht
  obtain ⟨L,hL,pair⟩ := holder_pairing g hc G P m ha ha' ht
  refine ⟨A*L*D*D,by positivity,?_⟩
  intro s t hst hT v hv w hw N
  obtain ⟨hv',bv⟩ := inc s t hst hT v hv
  obtain ⟨hw',bw⟩ := inc s t hst hT w hw
  obtain ⟨hp,bp⟩ := pair s t hst hT v hv' w hw'
  have nv : 0 ≤ N v := ENNReal.toReal_nonneg
  have b := bp.trans (mul_le_mul (mul_le_mul_of_nonneg_left bv hL.le) bw
    ENNReal.toReal_nonneg (mul_nonneg hL.le (mul_nonneg hD.le nv)))
  rw [show A*L*D*D*N v*N w = A*(L*(D*N v)*(D*N w)) by ring]
  exact chart_of_bound G (out s t hst hT _ hp) hA b

include hc in
theorem uniform_energy [Nonempty M] (hn : 3 ≤ M.dim) (S : SchauderCover G)
    (P : ChartPartition M) (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) (hb : 0 < B) :
    UniformControl G S k n α T l B (fun _ u _ => energyJet g P u) := by
  obtain ⟨L,hL,pair⟩ := chart_pairing_bound g hc G S P k ha ha' ht
  let C := max (L*B*B) (max (‖(2:ℝ)‖*(L*B)) (‖(2:ℝ)‖*L))
  have hc' : 0 < C := (mul_pos (mul_pos hL hb) hb).trans_le (le_max_left _ _)
  refine ⟨C,hc',?_⟩
  intro s t hst hT u hu hB _ h _ hh
  let N := scaleNorm G.atlas (Icc s t) (k+2) α
  have hN (v) : 0 ≤ N v := ENNReal.toReal_nonneg
  match h with
  | [] =>
    refine chart_scale_lower G hst (pair s t hst hT u hu u hu) 1 le_rfl ?_ ?_
    · intro r _ x
      exact (energy_pairing g P (u r)).trans (one_mul _).symm
    · simp only [norm_one,one_mul,List.map_nil,List.prod_nil,mul_one]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hB hL.le) hB (hN u)
        (mul_pos hL hb).le).trans (le_max_left _ _)
  | [v] =>
    have hv := hh v (by simp)
    refine chart_scale_lower G hst (pair s t hst hT u hu v hv) 2 le_rfl ?_ ?_
    · intro r hr x
      have hv' := regular_slice G hv hr
      exact (energyJet_regular g P (h := [v r]) (regular_slice G hu hr)
        (by simpa using hv')).trans
        (QuotientCalculus.E_one hc hn ‹Nonempty M› P g (regular_slice G hu hr) hv')
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      rw [← mul_assoc]
      have hl : ‖(2:ℝ)‖*(L*B) ≤ C := le_max_of_le_right (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB hL.le) (norm_nonneg _)).trans hl) (hN v)
  | [v,w] =>
    have hv := hh v (by simp)
    have hw := hh w (by simp)
    refine chart_scale_lower G hst (pair s t hst hT v hv w hw) 2 le_rfl ?_ ?_
    · intro r hr x
      exact energyJet_regular g P (h := [v r,w r]) (regular_slice G hu hr)
        (by simp [regular_slice G hv hr,regular_slice G hw hr])
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_right _ _)) (hN v)) (hN w)
  | v::w::z::h =>
    exact chart_zero G (mul_nonneg hc'.le (prod_norm_nonneg G _ _ _ _))

/-- Multiply a weight by the pointwise product of an arbitrary list of
directions. The product of the norms is kept even if one of them vanishes. -/
def weighted (v : Path (line M)) (h : List (Path (line M))) : Path (line M) :=
  fun r x => v r x * (h.map (fun w => (w r x : ℝ))).prod

theorem holder_weighted (m : ℕ) (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t → t-s ≤ T →
      let H := Parabolic.Systems.Holder G.atlas (Icc s t) m α
      let N := scaleNorm G.atlas (Icc s t) m α
      ∀ v ∈ H, ∀ h : List (Path (line M)), (∀ w ∈ h, w ∈ H) →
        weighted v h ∈ H ∧ N (weighted v h) ≤ C ^ h.length * N v * (h.map N).prod := by
  obtain ⟨C,hC,mul⟩ := holder_product G m ha ha' ht
  refine ⟨C,hC,?_⟩
  intro s t hst hT H N v hv h hh
  induction h generalizing v with
  | nil =>
    have e : weighted v [] = v := by funext r x; simp [weighted]
    simp [e,hv]
  | cons w h ih =>
    obtain ⟨hw,hh'⟩ := List.forall_mem_cons.mp hh
    let f : Path (line M) := fun r x => v r x * w r x
    obtain ⟨hf,bf⟩ := mul s t hst hT v hv w hw
    have e : weighted v (w::h) = weighted f h := by
      funext r x
      simp only [weighted,f,List.map_cons,List.prod_cons,mul_assoc]
    rw [e]
    obtain ⟨hm,bm⟩ := ih f hf hh'
    refine ⟨hm,bm.trans ?_⟩
    calc
      C ^ h.length * N f * (h.map N).prod ≤
          C ^ h.length * (C * N v * N w) * (h.map N).prod :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bf (by positivity))
          (prod_norm_nonneg G _ _ _ _)
      _ = _ := by simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]; ring

include hc in
theorem uniform_proper (S : SchauderCover G) (P : ChartPartition M)
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) (hl : 0 < l) (hb : 0 < B) :
    UniformControl G S k n α T l B (fun _ u _ => properD g P u) := by
  obtain ⟨A,hA,out⟩ := chart_bound S (k+2) ha ha' ht
  obtain ⟨W,hW,mul⟩ := holder_weighted G (k+2) ha ha' ht
  obtain ⟨L,hL,integ⟩ := holder_integral g hc G P (k+2) ha ha' ht
  choose R hR pow using fun j : ℕ =>
    holder_rpow G (k+2) (q M.dim - j) ha ha' ht hl hb.le
  let K := fun j : ℕ => ‖falling (q M.dim) j‖ * (A * (L * (W^j * R j)))
  obtain ⟨C,hC⟩ := ((Set.finite_Iic n).image K).bddAbove
  have hmax : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 C,hmax,?_⟩
  intro s t hst hT u hu hB hp h hlen hh
  cases h with
  | nil => exact chart_zero G (mul_nonneg hmax.le (prod_norm_nonneg G _ _ _ _))
  | cons w ws =>
    let h := w :: ws
    let j := h.length
    let N := scaleNorm G.atlas (Icc s t) (k+2) α
    have hprod : 0 ≤ (h.map N).prod := prod_norm_nonneg G _ _ _ _
    let f : Path (line M) := fun r x => (u r x : ℝ) ^ (q M.dim - j)
    obtain ⟨hf,bf⟩ := pow j s t hst hT u hu hB hp
    obtain ⟨hm,bm⟩ := mul s t hst hT f hf h hh
    obtain ⟨hi,bi⟩ := integ s t hst hT _ hm
    have b := bi.trans (mul_le_mul_of_nonneg_left (bm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bf (pow_nonneg hW.le j)) hprod)) hL.le)
    have bound := chart_of_bound G (out s t hst hT _ hi) hA b
    refine chart_scale_lower G hst bound (falling (q M.dim) j) (by omega) ?_ ?_
    · intro r hr x
      have reg : ∀ v ∈ h.map (fun z => z r), QuotientCalculus.Regular v := by
        intro v hv
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
        exact regular_slice G (hh z hz) hr
      change denominatorJet g P (u r) (h.map (fun z => z r)) =
        falling (q M.dim) j * integral P g (weighted f h r)
      rw [denominatorJet_regular g P (regular_slice G hu hr).continuous
        (fun x => hl.trans_le (hp r hr x)) reg]
      simp only [QuotientCalculus.D,falling,List.length_map,List.map_map,Function.comp_def,
        f,j]
      rfl
    · have hj : K j ≤ max 1 C := (hC (show K j ∈ K '' Iic n from
        ⟨j,hlen,rfl⟩)).trans (le_max_right _ _)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hj hprod)
      unfold K
      simp only [j,mul_assoc]
      rfl

include hc in
theorem uniform_quotient_step [Nonempty M] (hn : 3 ≤ M.dim) (S : SchauderCover G)
    (P : ChartPartition M) (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) (hl : 0 < l) (hb : 0 < B)
    {J K : SliceJet M} (hJ : UniformControl G S k n α T l B J)
    (hK : UniformControl G S k n α T l B K) :
    UniformControl G S k n α T l B
      (fun r u x h => (J r u x h - K r u x h) / denominator P g u) := by
  obtain ⟨C,hC,hJ⟩ := hJ
  obtain ⟨D,hD,hK⟩ := hK
  obtain ⟨A,hA,out⟩ := chart_bound S (k+2) ha ha' ht
  obtain ⟨L,hL,inv⟩ := holder_inv_denominator g hc G hn P (k+2) ha ha' ht hl hb.le
  refine ⟨2^(k+1) * (C+D) * (A*L),by positivity,?_⟩
  intro s t hst hT u hu hB hp h hlen hh
  have hi := uniqueDiffOn_Icc hst
  have sub := chart_sub (hJ s t hst hT u hu hB hp h hlen hh)
    (hK s t hst hT u hu hB hp h hlen hh) Subset.rfl hi
  obtain ⟨hd,bd⟩ := inv s t hst hT u hu hB hp
  have d := chart_of_bound G (out s t hst hT _ hd) hA bd
  intro j i
  have ho := Metric.isOpen_ball (x := S.center j) (ε := S.R j)
  have e := (sub j i).mul ((d j i).lower (by omega : k ≤ k+2) le_rfl) ho hi
  let Q := (h.map (scaleNorm G.atlas (Icc s t) (k+2) α)).prod
  have eq : 2^(k+1) * (C*Q + ‖(-1:ℝ)‖ * (D*Q)) * (A*L) =
      2^(k+1) * (C+D) * (A*L) * Q := by
    rw [norm_neg,norm_one]
    ring
  apply (e.lower le_rfl eq.le).restrict ho hi Subset.rfl Subset.rfl
  intro p _
  exact div_eq_mul_inv _ _

include hc in
/-- At a fixed cap on the number of directions, every finite stage in the
division algorithm has a uniform bound. -/
theorem uniform_approx [Nonempty M] (hn : 3 ≤ M.dim) (S : SchauderCover G)
    (P : ChartPartition M) (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) (hl : 0 < l) (hb : 0 < B)
    (d : ℕ) :
    UniformControl G S k n α T l B (fun _ u _ => approxAverage g P u d) := by
  induction d with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro s t _ _ u _ _ _ h _ _
    exact chart_zero G (mul_nonneg zero_le_one (prod_norm_nonneg G _ _ _ _))
  | succ d ih =>
    exact uniform_quotient_step g hc G hn S P ha ha' ht hl hb
      (uniform_energy g hc G hn S P ha ha' ht hb)
      (uniform_conv G S (uniform_proper g hc G S P ha ha' ht hl hb) ih)

include hc in
theorem uniform_average [Nonempty M] (hn : 3 ≤ M.dim) (S : SchauderCover G)
    (P : ChartPartition M) (ha : 0 < α) (ha' : α < 1) (ht : 0 < T) (hl : 0 < l) (hb : 0 < B) :
    UniformControl G S k n α T l B (fun _ u _ => averageJet g P u) := by
  obtain ⟨C,hC,H⟩ := uniform_approx g hc G (k := k) (n := n) hn S P ha ha' ht hl hb (n+1)
  refine ⟨C,hC,?_⟩
  intro s t hst hT u hu hB hp h hlen hh
  have e : liftJet (fun _ v _ => averageJet g P v) u h =
      liftJet (fun _ v _ => approxAverage g P v (n+1)) u h := by
    funext r x
    exact (approx_stable g P (u r) (n+1) (h.map (fun v => v r))
      (by simpa using Nat.lt_succ_of_le hlen)).symm
  rw [e]
  exact H s t hst hT u hu hB hp h hlen hh

include hc in
theorem tower_bounds [Nonempty M] (hn : 3 ≤ M.dim) (P : ChartPartition M)
    (ha : 0 < α) (ha' : α < 1) : TowerBounds g G P α := by
  intro m n T l B ht hl hb
  obtain ⟨S⟩ := exists_schauderCover G
  obtain ⟨C,hC,H⟩ := uniform_conv G S (k := m) (n := n)
    (uniform_value G S ha ha' ht) (uniform_average g hc G hn S P ha ha' ht hl hb)
  obtain ⟨A,hA,inn⟩ := chartJets_bound G S m ha ha' ht
  have hpos : 0 < c M.dim := by
    have hn' : 2 < (M.dim : ℝ) := by exact_mod_cast (show 2 < M.dim by omega)
    exact div_pos (sub_pos.mpr hn') (by norm_num)
  have hc' := norm_pos_iff.mpr hpos.ne'
  refine ⟨A * (‖c M.dim‖ * C),by positivity,?_⟩
  intro s t hst hT V N u hu hB hp h hlen hh
  have e := H s t hst hT u hu hB hp h hlen.le hh
  rw [mul_assoc A]
  apply inn s t hst hT _ _ (mul_nonneg (mul_pos hc' hC).le (prod_norm_nonneg G _ _ _ _))
  exact chart_scale_lower G hst e (c M.dim) le_rfl (fun _ _ _ => rfl)
    (le_of_eq (mul_assoc _ _ _).symm)

end Scale

/-- Realize the conformal factor equation, in the original time variable,
with one background and one autonomous slice tower at all Hölder exponents. -/
theorem realize : Specs.IndexGeometry.GEO12.YamabeSlice.result := by
  intro M hc hn P g
  cases isEmpty_or_nonempty M with
  | inl h => exact realize_empty hc P g
  | inr h =>
    obtain ⟨A⟩ := atlas_exists hc
    obtain ⟨hd,ht⟩ := tower_calculus g hc (background g hc A) hn P
    exact realize_of_bounds g hc A hn P
      (fun _ ha ha' => tower_bounds g hc _ hn P ha ha') hd ht

end IndexGeometry.GEO12.Yamabe.SliceData
