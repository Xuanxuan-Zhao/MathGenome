import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeClosed
import MathGenome.Internal.FourierSobolev.P102.Sobolev.PolyaSzego
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskRellich

noncomputable section
open MeasureTheory P102.U4 Filter Set
open scoped Topology NNReal ENNReal ContDiff Matrix
namespace IndexGeometry.GEO12.Support.GaugeClosed
open IndexGeometry.GEO12.BoundaryHodge IndexGeometry.GEO12.GaugeClosed
open IndexGeometry.GEO12.GaugeSpaces IndexGeometry.GEO12.GaugeBounds
open ExpandedFA.PartIV.VectorLpReflexive ExpandedFA.P1.C04CanonicalMap.Spec
open P102.Sobolev.Rearrangement

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k r : ℕ}

theorem reflexive (hp : 1 < p) (ht : p < ⊤) :
    IsReflexiveValue ℝ (Sobolev ℂ ball k p) := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  have hc : IsReflexiveValue ℝ ℂ := reflexive_of_equiv e
    (finite_pi_reflexive (fun _ : Fin 2 => ℝ) (fun _ => (endpoint_counterexamples ℝ).1))
  have hl : IsReflexiveValue ℝ (DomainLp ℂ ball p) := lp_reflexive ℝ hc μ p hp ht.ne
  have h := finite_pi_reflexive (fun _ : SobolevIndex 4 k => DomainLp ℂ ball p) (fun _ => hl)
  exact closed_subspace_reflexive ((sobolevSubmodule ℂ ball k p).restrictScalars ℝ)
    (sobolevSubmodule_isClosed ball k p)
    (reflexive_of_equiv (PiLp.continuousLinearEquiv 1 ℝ _).symm h)

theorem compactDrop (hp : 1 < p) (ht : p < ⊤) (k : ℕ) :
    ∃ J : Sobolev ℂ ball (k+1) p →L[ℂ] Sobolev ℂ ball k p,
      (∀ u, sobolevUnderlying (J u) = sobolevUnderlying u) ∧
      ∀ R : ℝ, IsCompact (J '' Metric.closedBall 0 R) := by
  obtain ⟨q,rfl⟩ : ∃ q : ℝ≥0, (q : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal ht.ne⟩
  let disk : A056.Disk (3+1) := ⟨by decide, 0, 1, one_pos⟩
  obtain ⟨J,_,hJ,hK⟩ := JointAnalysis.AN11.rellichLebesgue ℂ 3 ball
    disk.isBoundedLipschitzOpen (k+1) k (by omega) q q
    (by apply sub_lt_self; simp)
  refine ⟨J,fun u => Lp.ext (hJ u),fun R => ?_⟩
  have hc := isClosed_linear_image_of_reflexive (reflexive hp ht) (J.restrictScalars ℝ)
    (Metric.isClosed_closedBall (x := 0) (ε := R)) Metric.isBounded_closedBall
    (convex_closedBall _ _)
  have H := hK (Metric.closedBall 0 R) Metric.isBounded_closedBall
  change IsClosed (J '' Metric.closedBall 0 R) at hc
  rwa [hc.closure_eq] at H

theorem extract {ι : Type} [Fintype ι] (hp : 1 < p) (ht : p < ⊤)
    (f : ℕ → ι → Sobolev ℂ ball (k+1) p) {R : ℝ} (hf : ∀ n i, ‖f n i‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (u : ι → Sobolev ℂ ball (k+1) p), StrictMono σ ∧
      (∀ i, ‖u i‖ ≤ R) ∧
      (∀ i, Tendsto (fun n => sobolevUnderlying (f (σ n) i)) atTop
        (𝓝 (sobolevUnderlying (u i)))) ∧
      ∀ L : Sobolev ℂ ball (k+1) p →L[ℂ] Sobolev ℂ ball k p,
        (∀ w, sobolevUnderlying (L w) = sobolevUnderlying w) →
        ∀ i, Tendsto (fun n => L (f (σ n) i)) atTop (𝓝 (L (u i))) := by
  obtain ⟨J,hJ,hK⟩ := compactDrop hp ht k
  have hc := isCompact_pi_infinite (fun _ : ι => hK R)
  have hm (n : ℕ) : (fun i => J (f n i)) ∈ Set.pi univ
      (fun _ => J '' Metric.closedBall 0 R) :=
    fun i _ => ⟨_,by simpa using hf n i,rfl⟩
  obtain ⟨y,hy,σ,hσ,hs⟩ := hc.tendsto_subseq (x := fun n i => J (f n i)) (fun n i => hm n i (mem_univ i))
  choose u hu he using fun i => hy i
  have H (i : ι) : Tendsto (fun n => J (f (σ n) i)) atTop (𝓝 (J (u i))) := by
    rw [he i]
    exact tendsto_pi_nhds.mp hs i
  refine ⟨σ,u,hσ,fun i => by simpa using hu i,?_,?_⟩
  · intro i
    have h := ((sobolevUnderlyingCLM (𝕜 := ℂ) ball k p).continuous.tendsto _).comp (H i)
    change Tendsto (fun n => sobolevUnderlying (J (f (σ n) i))) atTop
      (𝓝 (sobolevUnderlying (J (u i)))) at h
    simpa only [hJ] using h
  · intro L hL
    have e : L = J := ContinuousLinearMap.ext fun w =>
      sobolevUnderlying_injective ball k p ((hL w).trans (hJ w).symm)
    subst L
    exact H

theorem aeExtract {ι : Type} [Fintype ι] (f : ℕ → ι → DomainLp ℂ ball p)
    (u : ι → DomainLp ℂ ball p) (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (u i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => f (σ n) i x) atTop (𝓝 (u i x)) := by
  classical
  suffices H : ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ i ∈ s,
      Tendsto (fun n => f (σ n) i x) atTop (𝓝 (u i x)) by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hs,hσ⟩ := ih
    obtain ⟨τ,ht,hτ⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((h i).comp hs.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨σ ∘ τ, hs.comp ht, ?_⟩
    filter_upwards [hσ,hτ] with x hx hy
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hy
    · exact (hx j hj).comp ht.tendsto_atTop

variable {T : Type} [TopologicalSpace T] {m : Metrics T} {t : T}

def LpLimit (a : ℕ → Forms r p) (b : Forms r p) :=
  ∀ i u v, Tendsto (fun n => sobolevUnderlying (a n i u v)) atTop
    (𝓝 (sobolevUnderlying (b i u v)))

theorem coulombLimit {a : ℕ → Forms r p} {b : Forms r p}
    (h : LpLimit a b) (ha : ∀ n, Coulomb m t (a n)) : Coulomb m t b := by
  intro u v φ hφ
  let q := ENNReal.conjExponent p
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let K := Metric.closedBall (0 : BoundaryHodge.X) 1
  let w := fun (j : D) x => (m.density t x : ℂ) * ∑ i,
    (m.inv t x i j : ℂ) * (BoundaryHodge.partialAt φ i x : ℂ)
  have hd : ContinuousOn (m.density t) K := by
    have H : ContinuousOn (fun x => (m.inv t x).det) K := by
      simp_rw [Matrix.det_apply']
      exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd _ fun i _ => (m.smooth t (σ i) i).continuousOn)
    exact H.sqrt.inv₀ fun x hx => (Real.sqrt_pos.mpr (m.positive t x hx).det_pos).ne'
  have hw (j : D) : MemLp (w j) q μ := by
    have ofR {f : BoundaryHodge.X → ℝ} (hf : ContinuousOn f K) :
        ContinuousOn (fun x => (f x : ℂ)) K := Complex.continuous_ofReal.comp_continuousOn hf
    have hc : ContinuousOn (w j) K :=
      (ofR hd).mul (continuousOn_finsetSum _ fun i _ =>
        (ofR (m.smooth t i j).continuousOn).mul
          (ofR (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)))
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
    obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
    refine MemLp.of_bound ((hc.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      ball.isOpen.measurableSet) M ?_
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    exact hM _ (Metric.ball_subset_closedBall hx)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let L := fun j => (B.lpPairing μ p q).flip ((hw j).toLp (w j))
  have he (c : Forms r p) :
      (∑ j, L j (sobolevUnderlying (c j u v))) =
      ∫ x, (m.density t x : ℂ) * (∑ i, ∑ j, (m.inv t x i j : ℂ) *
        value (c j) x u v * (BoundaryHodge.partialAt φ i x : ℂ)) ∂μ := by
    have e (j : D) : L j (sobolevUnderlying (c j u v)) =
        ∫ x, value (c j) x u v * w j x ∂μ := by
      change B.lpPairing μ p q _ _ = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      exact integral_congr_ae (Filter.EventuallyEq.rfl.mul (hw j).coeFn_toLp)
    simp_rw [e]
    have hi (j : D) : Integrable (fun x => value (c j) x u v * w j x) μ :=
      (Lp.memLp (sobolevUnderlying (c j u v))).integrable_mul (hw j)
    rw [← integral_finsetSum _ (fun j _ => hi j)]
    apply integral_congr_ae
    filter_upwards with x
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => (m.inv t x i j : ℂ) * value (c j) x u v *
        (BoundaryHodge.partialAt φ i x : ℂ))]
    simp only [w,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [← he b]
  have hh := tendsto_finsetSum Finset.univ (fun j _ =>
    ((L j).continuous.tendsto _).comp (h j u v))
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr fun n => ((he (a n)).trans
    (ha n u v φ hφ)).symm)

open Gauge (Mat StructureGroup)
abbrev Entries (r : ℕ) (p : ℝ≥0∞) := Fin r → Fin r → DomainLp ℂ ball p
def readMat (a : Entries r p) (x : BoundaryHodge.X) : Mat r :=
  Matrix.of fun i j => a i j x

theorem matrixExtract {ι : Type} [Fintype ι] (f : ℕ → ι → Entries r p)
    (u : ι → Entries r p) (h : ∀ i j k, Tendsto (fun n => f n i j k) atTop (𝓝 (u i j k))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => readMat (f (σ n) i) x) atTop (𝓝 (readMat (u i) x)) := by
  obtain ⟨σ,hs,he⟩ := aeExtract
    (fun n (z : ι × Fin r × Fin r) => f n z.1 z.2.1 z.2.2)
    (fun z => u z.1 z.2.1 z.2.2) (fun z => h z.1 z.2.1 z.2.2)
  refine ⟨σ,hs,?_⟩
  filter_upwards [he] with x hx
  intro i
  exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => hx (i,j,k)

def components (a : Forms r p) (i : D) : Entries r p :=
  fun u v => sobolevUnderlying (a i u v)

def jets (g : Coeff ball p r 2) : Option D → Entries r p
  | none => fun u v => sobolevUnderlying (g u v)
  | some i => fun u v => sobolevDerivative (g u v) ⟨{i}, by simp⟩

def JetLimit (g : ℕ → Coeff ball p r 2) (G : Coeff ball p r 2) :=
  ∀ i u v, Tendsto (fun n => jets (g n) i u v) atTop (𝓝 (jets G i u v))

theorem actionLimit {S : StructureGroup r} {A a : ℕ → Forms r p}
    {U b : Forms r p} {g : ℕ → Coeff ball p r 2} {G : Coeff ball p r 2}
    (hA : LpLimit A U) (ha : LpLimit a b) (hg : JetLimit g G)
    (hS : ∀ n, GaugeMap S (g n)) (he : ∀ n, Acts (A n) (g n) (a n)) :
    GaugeMap S G ∧ Acts U G b := by
  obtain ⟨σ,hs,hσ⟩ := matrixExtract (fun n => components (A n)) (components U) hA
  obtain ⟨τ,ht,hτ⟩ := matrixExtract (fun n => components (a (σ n))) (components b)
    (fun i u v => (ha i u v).comp hs.tendsto_atTop)
  obtain ⟨ρ,hr,hρ⟩ := matrixExtract (fun n => jets (g (σ (τ n)))) (jets G)
    (fun i u v => (hg i u v).comp (hs.comp ht).tendsto_atTop)
  let k := σ ∘ τ ∘ ρ
  have hg' : ∀ᵐ x ∂μ, ∀ n, value (g n) x ∈ S.carrier := ae_all_iff.mpr hS
  unfold Acts at he
  have H := ae_all_iff.mpr he
  unfold GaugeMap Acts
  rw [← eventually_and]
  filter_upwards [hg',H,hσ,hτ,hρ] with x hx ex hU hb hG
  have h : Tendsto (fun n => value (g (k n)) x) atTop (𝓝 (value G x)) := hG none
  refine ⟨S.compact.isClosed.mem_of_tendsto h (Eventually.of_forall fun _ => hx _),?_⟩
  intro i
  have hstar := (continuous_id.matrix_conjTranspose.tendsto _).comp h
  have h1 := (hstar.mul ((hU i).comp (ht.comp hr).tendsto_atTop)).mul h
  have h2 := hstar.mul (hG (some i))
  exact tendsto_nhds_unique ((hb i).comp hr.tendsto_atTop)
    ((h1.add h2).congr (fun n => (ex (k n) i).symm))

theorem sameLimit {a : ℕ → Forms r p} {b : Forms r p}
    {c : ℕ → Forms r 2} {d : Forms r 2} (ha : LpLimit a b) (hc : LpLimit c d)
    (he : ∀ n i, value (c n i) =ᵐ[μ] value (a n i)) :
    ∀ i, value (d i) =ᵐ[μ] value (b i) := by
  obtain ⟨σ,hs,hσ⟩ := matrixExtract (fun n => components (a n)) (components b) ha
  obtain ⟨τ,hmono,hτ⟩ := matrixExtract (fun n => components (c (σ n))) (components d)
    (fun i u v => (hc i u v).comp hs.tendsto_atTop)
  intro i
  have H : ∀ᵐ x ∂μ, ∀ n, value (c n i) x = value (a n i) x := ae_all_iff.mpr fun n => he n i
  filter_upwards [H,hσ,hτ] with x hx hb hd
  exact tendsto_nhds_unique (hd i) (((hb i).comp hmono.tendsto_atTop).congr
    (fun n => (hx (σ (τ n))).symm))

theorem extractForms (hp : 1 < p) (ht : p < ⊤)
    (f : ℕ → Forms r p) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ n, ‖f n‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (b : Forms r p), StrictMono σ ∧ ‖b‖ ≤ R ∧ LpLimit (f ∘ σ) b := by
  obtain ⟨σ,u,hs,hu,h,_⟩ := extract hp ht
    (fun n (z : D × Fin r × Fin r) => f n z.1 z.2.1 z.2.2)
    (R := R) (fun n z => (norm_le_pi_norm _ z.2.2).trans
      ((norm_le_pi_norm _ z.2.1).trans ((norm_le_pi_norm _ z.1).trans (hf n))))
  refine ⟨σ,fun i j k => u (i,j,k),hs,?_,fun i j k => h (i,j,k)⟩
  exact (pi_norm_le_iff_of_nonneg hR).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hR).mpr fun j =>
      (pi_norm_le_iff_of_nonneg hR).mpr fun k => hu (i,j,k)

theorem extractGauges (hp : 1 < p) (ht : p < ⊤)
    (f : ℕ → Coeff ball p r 2) {R : ℝ} (hf : ∀ n, ‖f n‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (g : Coeff ball p r 2), StrictMono σ ∧ JetLimit (f ∘ σ) g := by
  obtain ⟨σ,u,hs,_,h,h'⟩ := extract hp ht
    (fun n (z : Fin r × Fin r) => f n z.1 z.2)
    (R := R) (fun n z => (norm_le_pi_norm _ z.2).trans
      ((norm_le_pi_norm _ z.1).trans (hf n)))
  refine ⟨σ,fun j k => u (j,k),hs,?_⟩
  intro i j k
  cases i with
  | none => exact h (j,k)
  | some i =>
    let L := jetPart ball p (zeroSobolevIndex 4 1)
    have he (v : Sobolev ℂ ball 2 p) : sobolevUnderlying (L v) = sobolevUnderlying v :=
      jetPart_value _ _
    let d : Sobolev ℂ ball 1 p →L[ℂ] DomainLp ℂ ball p :=
      (PiLp.proj 1 _ (⟨{i},by simp⟩ : SobolevIndex 4 1)).comp (sobolevSubmodule ℂ ball 1 p).subtypeL
    have hd (v : Sobolev ℂ ball 2 p) : d (L v) = sobolevDerivative v ⟨{i},by simp⟩ := by
      change sobolevDerivative v (jetSum ⟨{i},by simp⟩ (zeroSobolevIndex 4 1)) = _
      simp [jetSum,zeroSobolevIndex]
    have hh := (d.continuous.tendsto _).comp (h' L he (j,k))
    simp only [Function.comp_def,hd] at hh
    exact hh

abbrev Interval := Set.Icc (0 : ℝ) 1

theorem closedOfBounds [CompactSpace T] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : 2 < q) (h4 : q < 4) {S : StructureGroup r} {η : ℝ} (hη : 0 < η)
    {A : Interval → Forms r q} (hA : Continuous A)
    (hc : ∀ s, Connection S (A s)) (hs : ∀ s i, SmoothRep (A s i))
    {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ s (g : Coeff ball q r 2) (a : Forms r q) (b : Forms r 2),
      GaugeMap S g → Acts (A s) g a → Coulomb m t a →
      (∀ i, value (b i) =ᵐ[μ] value (a i)) → ‖b‖ < η →
      ‖a‖ ≤ R ∧ ‖g‖ ≤ R ∧ ‖b‖ ≤ η / 2) :
    IsClosed {s | Admissible m t S η (A s)} := by
  have hp : 1 < (q : ℝ≥0∞) := by exact_mod_cast (show (1 : ℝ≥0) < q by linarith)
  apply IsSeqClosed.isClosed
  intro s z hz hsz
  change ∀ n, Admissible m t S η (A (s n)) at hz
  choose g a hg he hco hsmall _ using hz
  choose b hm hn using hsmall
  have H (n : ℕ) := hb _ _ _ _ (hg n) (he n) (hco n) (hm n) (hn n)
  obtain ⟨σ,G,hσ,hG⟩ := extractGauges hp ENNReal.coe_lt_top g (fun n => (H n).2.1)
  obtain ⟨τ,c,hτ,_,hc'⟩ := extractForms hp ENNReal.coe_lt_top (a ∘ σ) hR
    (fun n => (H (σ n)).1)
  obtain ⟨ρ,d,hρ,hd,hd'⟩ := extractForms (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
    (b ∘ σ ∘ τ) (half_pos hη).le (fun n => (H (σ (τ n))).2.2)
  let k := σ ∘ τ
  have hk := (hσ.comp hτ).tendsto_atTop
  have hA' : LpLimit (A ∘ s ∘ k) (A z) := by
    intro i u v
    have h : Continuous (fun y => sobolevUnderlying (A y i u v)) :=
      (sobolevUnderlyingCLM (𝕜 := ℂ) ball 1 q).continuous.comp (by fun_prop)
    exact (h.tendsto _).comp (hsz.comp hk)
  obtain ⟨hGS,hact⟩ := actionLimit (g := g ∘ k) (G := G) hA' hc'
    (fun i u v => (hG i u v).comp hτ.tendsto_atTop) (fun n => hg _) (fun n => he _)
  have hC := coulombLimit hc' (m := m) (t := t) (fun n => hco _)
  have hdC := sameLimit (a := a ∘ k ∘ ρ) (b := c)
    (fun i u v => (hc' i u v).comp hρ.tendsto_atTop) hd' (fun n => hm _)
  exact ⟨G,c,hGS,hact,hC,⟨d,hdC,hd.trans_lt (half_lt_self hη)⟩,
    GaugeBounds.bootstrap T m t q hq h4 r S (A z) c G (hc z) (hs z) hGS hact hC⟩

local notation "Y" => IndexGeometry.GEO12.BoundaryHodge.X
local notation "δ" => IndexGeometry.GEO12.GaugeSpaces.partialAt

def Cap (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Y → Mat r) (B : ℝ) :=
  ∀ i j, ∃ u : DomainLp ℂ ball p, (u : Y → ℂ) =ᵐ[μ] (fun x => f x i j) ∧ ‖u‖ ≤ B

variable {f g : Y → Mat r} {B C : ℝ}
theorem Cap.congr (hf : Cap p f B) (he : f =ᵐ[μ] g) : Cap p g B := by
  intro i j
  obtain ⟨u,h,b⟩ := hf i j
  exact ⟨u,h.trans (he.fun_comp (fun m => m i j)),b⟩

theorem Cap.add (hf : Cap p f B) (hg : Cap p g C) :
    Cap p (fun x => f x + g x) (B+C) := by
  intro i j
  obtain ⟨u,h,b⟩ := hf i j
  obtain ⟨v,k,c⟩ := hg i j
  exact ⟨u+v,(Lp.coeFn_add u v).trans (h.add k),(norm_add_le _ _).trans (add_le_add b c)⟩

theorem Cap.sub (hf : Cap p f B) (hg : Cap p g C) :
    Cap p (fun x => f x - g x) (B+C) := by
  intro i j
  obtain ⟨u,h,b⟩ := hf i j
  obtain ⟨v,k,c⟩ := hg i j
  exact ⟨u-v,(Lp.coeFn_sub u v).trans (h.sub k),(norm_sub_le _ _).trans (add_le_add b c)⟩

def mulK (r : ℕ) := (r : ℝ) * ‖ContinuousLinearMap.mul ℂ ℂ‖
theorem mulK_nonneg : 0 ≤ mulK r := by unfold mulK; positivity

theorem Cap.mul {q s : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ s)] [ENNReal.HolderTriple p q s]
    (hf : Cap p f B) (hg : Cap q g C) :
    Cap s (fun x => f x * g x) (mulK r * B * C) := by
  intro i j
  choose u hu bu using hf i
  choose v hv bv using fun k => hg k j
  let L := ContinuousLinearMap.mul ℂ ℂ
  let w := fun k => L.holder s (u k) (v k)
  refine ⟨∑ k, w k, (Lp.coeFn_fun_finsetSum _ w).trans ?_, (norm_sum_le _ _).trans ?_⟩
  · have h (k : Fin r) : (w k : Y → ℂ) =ᵐ[μ] fun x => f x i k * g x k j :=
      (L.coeFn_holder (r := s) (u k) (v k)).trans ((hu k).mul (hv k))
    filter_upwards [ae_all_iff.mpr h] with x hx
    exact Finset.sum_congr rfl fun k _ => hx k
  · calc
      _ ≤ ∑ _k : Fin r, ‖L‖ * B * C := by
        apply Finset.sum_le_sum
        intro k _
        refine (L.norm_holder_apply_apply_le (r := s) (u k) (v k)).trans ?_
        have hb := (norm_nonneg _).trans (bu k)
        gcongr
        · exact bu k
        · exact bv k
      _ = _ := by simp [mulK,L,mul_assoc]

open scoped Matrix.Norms.Elementwise in
theorem groupCap (S : StructureGroup r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : Coeff ball p r 2),
      GaugeMap S g → Cap ⊤ (value g) M ∧ Cap ⊤ (fun x => (value g x)ᴴ) M := by
  obtain ⟨M,hM⟩ := S.compact.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Mat r => x) S.carrier)
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 1 S.one)
  refine ⟨M,hm,?_⟩
  intro p _ g hg
  have aux {a : Y → ℂ} (ha : AEStronglyMeasurable a μ) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) :
      ∃ u : DomainLp ℂ ball ⊤, (u : Y → ℂ) =ᵐ[μ] a ∧ ‖u‖ ≤ M := by
    have h := memLp_top_of_bound ha M hb
    refine ⟨_,h.coeFn_toLp,?_⟩
    rw [Lp.norm_toLp, eLpNorm_exponent_top ha]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (eLpNormEssSup_le_of_ae_bound hb)).trans
      (ENNReal.toReal_ofReal hm).le
  have h (i j : Fin r) : ∀ᵐ x ∂μ, ‖value g x i j‖ ≤ M := by
    filter_upwards [hg] with x hx
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hM _ hx))
  refine ⟨fun i j => aux (Lp.aestronglyMeasurable (sobolevUnderlying (g i j))) (h i j),?_⟩
  intro i j
  apply aux (Lp.aestronglyMeasurable (sobolevUnderlying (g j i))).star
  change ∀ᵐ x ∂μ, ‖star (value g x j i)‖ ≤ M
  simpa only [norm_star] using h j i

open P102.Sobolev
open GaugeBounds (piece gaugeEq pieceFirst pieceZero)
open private coeffJet Jet.add Jet.mul Jet.unique doubleHolder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

open scoped Matrix.Norms.Operator in
theorem secondEquation {A a : Forms r p} {g : Coeff ball p r 2}
    {S : StructureGroup r} (hg : GaugeMap S g) (ha : Acts A g a) (i j : D) :
    ∀ᵐ x ∂μ, δ (piece g (firstIndex i)) j x =
      (value (piece g (firstIndex j)) x * value (a i) x + value g x * δ (a i) j x) -
      (δ (A i) j x * value g x + value (A i) x * value (piece g (firstIndex j)) x) := by
  have J := coeffJet (piece g (zeroSobolevIndex 4 1)) j
  simp only [pieceZero,pieceFirst] at J
  have h := Jet.unique (Jet.mul J (coeffJet (a i) j))
    (Jet.add (Jet.mul (coeffJet (A i) j) J) (coeffJet (piece g (firstIndex i)) j))
    (gaugeEq hg ha i)
  filter_upwards [h] with x hx
  rw [hx,add_sub_cancel_left]

theorem derivNorm (w : Sobolev ℂ ball k p) (α : SobolevIndex 4 k) :
    ‖sobolevDerivative w α‖ ≤ ‖w‖ := by
  rw [sobolev_norm ball k p]
  exact Finset.single_le_sum (f := fun β => ‖sobolevDerivative w β‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ α)

theorem formCap {a : Forms r p} (h : ‖a‖ ≤ B) (i j : D) :
    Cap p (value (a i)) B ∧ Cap p (δ (a i) j) B := by
  have H (u v : Fin r) : ‖a i u v‖ ≤ B := (norm_le_pi_norm _ v).trans
    ((norm_le_pi_norm _ u).trans ((norm_le_pi_norm _ i).trans h))
  exact ⟨fun u v => ⟨_,EventuallyEq.rfl,(derivNorm _ (zeroSobolevIndex 4 1)).trans (H u v)⟩,
    fun u v => ⟨_,EventuallyEq.rfl,(derivNorm _ (firstIndex j)).trans (H u v)⟩⟩

omit [Fact (1 ≤ p)] in
theorem capNorm {u : DomainLp ℂ ball p} {F : Y → ℂ}
    (h : ∃ v : DomainLp ℂ ball p, (v : Y → ℂ) =ᵐ[μ] F ∧ ‖v‖ ≤ B)
    (e : (u : Y → ℂ) =ᵐ[μ] F) : ‖u‖ ≤ B := by
  obtain ⟨v,hv,b⟩ := h
  rwa [show u = v from Lp.ext (e.trans hv.symm)]

theorem gaugeNorm {g : Coeff ball p r 2} {L : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : Cap p (value g) B) (h' : ∀ i, Cap p (value (piece g (firstIndex i))) C)
    (h'' : ∀ i j, Cap p (δ (piece g (firstIndex i)) j) L) :
    ‖g‖ ≤ Fintype.card (SobolevIndex 4 2) * (B + C + L) := by
  have hn : 0 ≤ (Fintype.card (SobolevIndex 4 2) : ℝ) * (B+C+L) := by positivity
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun u =>
    (pi_norm_le_iff_of_nonneg hn).mpr fun v => ?_
  rw [sobolev_norm ball 2 p]
  calc
    _ ≤ ∑ _ : SobolevIndex 4 2, (B+C+L) := by
      apply Finset.sum_le_sum
      rintro ⟨α,hα⟩ _
      rcases (show α.card = 0 ∨ α.card = 1 ∨ α.card = 2 by omega) with he|he|he
      · obtain rfl := Multiset.card_eq_zero.mp he
        exact (capNorm (h u v) EventuallyEq.rfl).trans (by linarith)
      · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp he
        exact (capNorm (h' i u v) (congrArg (fun w : DomainLp ℂ ball p => (w : Y → ℂ))
          (jetPart_value (firstIndex i) (g u v)).symm).eventuallyEq).trans (by linarith)
      · obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp he
        have e := capNorm (u := sobolevDerivative (g u v) (jetSum (firstIndex i) (firstIndex j)))
          (h'' j i u v) EventuallyEq.rfl
        exact e.trans (by linarith)
    _ = _ := by simp [mul_add]

theorem gaugeBound (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 ≤ q) (h4 : q < 4)
    (S : StructureGroup r) (B : ℝ) (hb : 0 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (A a : Forms r q) (g : Coeff ball q r 2),
      ‖A‖ ≤ B → ‖a‖ ≤ B → GaugeMap S g → Acts A g a → ‖g‖ ≤ R := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let s : ℝ≥0 := 2*q
  have hs : 1 ≤ s := by unfold s; rw [two_mul]; exact le_trans (by norm_num : (1:ℝ≥0) ≤ 2) (hq.trans le_self_add)
  let : Fact (1 ≤ (s : ℝ≥0∞)) := ⟨by exact_mod_cast hs⟩
  let : ENNReal.HolderTriple (s : ℝ≥0∞) s q := doubleHolder q
  obtain ⟨J,_,hJ⟩ := IndexGeometry.GEO12.GaugeSpaces.ballInclusion 0 1 one_pos q hq h4
  obtain ⟨M,hM,hm⟩ := groupCap S
  let w := (memLp_const (μ := μ) (p := (q : ℝ≥0∞)) (1 : ℂ)).toLp _
  let L := ContinuousLinearMap.mul ℂ ℂ
  let Z := ‖L‖ * M * ‖w‖
  let K := mulK r
  have hk : 0 ≤ K := mulK_nonneg
  let P := K*M*B + K*B*M
  let E := ‖J‖*B
  let Q := K*M*E + K*E*M
  let W := K*Q*E + K*M*B + (K*B*M + K*E*Q)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hp : 0 ≤ P := by unfold P; positivity
  have hw : 0 ≤ W := by unfold W Q E; positivity
  refine ⟨Fintype.card (SobolevIndex 4 2) * (Z + P + W),by positivity,?_⟩
  intro A a g hA ha hg he
  have H := (hm g hg).1
  have high (c : Forms r q) (hc : ‖c‖ ≤ B) (i : D) : Cap s (value (c i)) E := by
    intro u v
    refine ⟨_,hJ (c i u v),(J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg J))⟩
    exact (norm_le_pi_norm _ v).trans ((norm_le_pi_norm _ u).trans ((norm_le_pi_norm _ i).trans hc))
  have dg {z : ℝ≥0∞} [Fact (1 ≤ z)] {b : ℝ} (i : D)
      (hu : Cap z (value (a i)) b) (hv : Cap z (value (A i)) b) :
      Cap z (value (piece g (firstIndex i))) (K*M*b + K*b*M) := by
    apply ((H.mul (s := z) hu).sub (hv.mul (s := z) H)).congr
    filter_upwards [gaugeEq hg he i] with x hx
    rw [hx,add_sub_cancel_left]
  have Dg (j : D) : Cap s (value (piece g (firstIndex j))) Q :=
    dg j (high a ha j) (high A hA j)
  apply gaugeNorm hz hp hw
  · intro i j
    obtain ⟨u,hu,bu⟩ := H i j
    refine ⟨L.holder q u w, (L.coeFn_holder (r := (q : ℝ≥0∞)) u w).trans ?_,
      (L.norm_holder_apply_apply_le (r := (q : ℝ≥0∞)) u w).trans ?_⟩
    · have ew : (w : Y → ℂ) =ᵐ[μ] fun _ => 1 := (memLp_const _).coeFn_toLp
      filter_upwards [hu,ew] with x hx hw'
      change u x * w x = _
      rw [hx,hw',mul_one]
    · unfold Z
      gcongr
  · exact fun i => dg i (formCap ha i i).1 (formCap hA i i).1
  · intro i j
    exact ((((Dg j).mul (s := (q : ℝ≥0∞)) (high a ha i)).add
      (H.mul (s := (q : ℝ≥0∞)) (formCap ha i j).2)).sub
      (((formCap hA i j).2.mul (s := (q : ℝ≥0∞)) H).add
        ((high A hA i).mul (s := (q : ℝ≥0∞)) (Dg j)))).congr ((secondEquation hg he i j).mono fun _ hx => hx.symm)

open GaugeBounds (part partDerivative Equations ComplexEq curlRhs)
theorem projection (u : Sobolev ℂ ball 1 p) (b : Bool) :
    ∃ w : Scalar 1 p, ∀ α, (sobolevDerivative w α : Y → ℝ) =ᵐ[μ]
      fun x => part b (sobolevDerivative u α x) := by
  let f := fun x => part b (sobolevUnderlying u x)
  let d := fun i x => part b (firstWeakDerivative u i x)
  have h := partDerivative b u
  have hf : MemLp f p μ := (h 0).src
  have reg {a : Y → ℝ} (ha : MemLp a p μ) :
      regularDistribution ball (ha.toLp a) = regularDistribution ball a :=
    (regular_injectivity 4 ℝ ball _ _ (domainLp_locallyIntegrable ball p _)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable Fact.out))).mpr ha.coeFn_toLp
  obtain ⟨w,hw,hw'⟩ := firstOrder_graph ball p (hf.toLp f)
    (fun i => (h i).tgt.toLp (d i)) (by intro i; rw [reg,reg]; exact (h i).eq)
  refine ⟨w,?_⟩
  rintro ⟨α,hα⟩
  rcases (show α.card = 0 ∨ α.card = 1 by omega) with he|he
  · obtain rfl := Multiset.card_eq_zero.mp he
    exact (congrArg (fun v : DomainLp ℝ ball p => (v : Y → ℝ)) hw).eventuallyEq.trans hf.coeFn_toLp
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp he
    exact (congrArg (fun v : DomainLp ℝ ball p => (v : Y → ℝ)) (hw' i)).eventuallyEq.trans
      (h i).tgt.coeFn_toLp

theorem complexNorm (u : Sobolev ℂ ball 1 p) (w : Bool → Scalar 1 p)
    (h : ∀ b α, (sobolevDerivative (w b) α : Y → ℝ) =ᵐ[μ]
      fun x => part b (sobolevDerivative u α x)) :
    ‖u‖ ≤ ‖w true‖ + ‖w false‖ := by
  simp only [sobolev_norm ball 1 p, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro α _
  let v := sobolevDerivative u α
  let a := sobolevDerivative (w true) α
  let b := sobolevDerivative (w false) α
  let J := Complex.ofRealCLM
  let f := J.compLp a
  let g := J.compLp b
  have e : v = f + Complex.I • g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add f (Complex.I • g), Lp.coeFn_smul Complex.I g,
      J.coeFn_compLp a,J.coeFn_compLp b,h true α,h false α] with x hx hi ha hb hr hs
    rw [hx,Pi.add_apply,hi,Pi.smul_apply]
    change v x = J.compLp a x + Complex.I * J.compLp b x
    rw [ha,hb]
    change v x = (sobolevDerivative (w true) α x : ℂ) + Complex.I * (sobolevDerivative (w false) α x : ℂ)
    rw [hr,hs,mul_comm]
    exact (Complex.re_add_im (v x)).symm
  have le (z : DomainLp ℝ ball p) : ‖J.compLp z‖ ≤ ‖z‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [J.coeFn_compLp z] with x hx
    rw [hx]
    exact (Complex.norm_real (z x)).le
  change ‖v‖ ≤ ‖a‖ + ‖b‖
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add (le a) (le b)

theorem realEstimate [CompactSpace T] (m : Metrics T) (hp : 1 < p) (ht : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : T) (a : D → Y → ℝ) (d : D → D → Y → ℝ)
      (w : BoundaryHodge.Form 1 p) (B : ℝ), Equations m t a d →
      (∀ i, (sobolevUnderlying (w i) : Y → ℝ) =ᵐ[μ] a i) →
      (∀ i j, ∃ u : DomainLp ℝ ball p, (u : Y → ℝ) =ᵐ[μ] d i j ∧ ‖u‖ ≤ B) →
      ∀ i, ‖w i‖ ≤ C * B := by
  obtain ⟨C,hC,H⟩ := BoundaryHodge.regularity T m 0 p hp ht
  refine ⟨C*16,by positivity,?_⟩
  intro t a d w B he hw hd l
  choose u hu hb using hd
  choose v hv using fun i j => GaugeBounds.regularZero ((Lp.memLp (u i j)).ae_eq (hu i j))
  have hn (i j : D) : ‖v i j‖ ≤ B := by
    rw [GaugeBounds.orderZeroNorm,show sobolevUnderlying (v i j) = u i j from
      Lp.ext ((hv i j).trans (hu i j).symm)]
    exact hb i j
  have ha : Absolute m t (underlying w) (v,(0 : Scalar 0 p)) := by
    constructor
    · intro i j φ hφ hs
      refine Eq.trans (integral_congr_ae ((hv i j).mul EventuallyEq.rfl))
        ((he.1 i j φ hφ hs).trans ?_)
      apply integral_congr_ae
      filter_upwards [hw i,hw j] with x hi hj
      simp only [underlying,hi,hj]
    · intro φ hφ
      refine Eq.trans ?_ ((he.2 φ hφ).symm.trans ?_)
      · have hz : (sobolevUnderlying (0 : Scalar 0 p) : Y → ℝ) =ᵐ[μ] fun _ => 0 :=
          Lp.coeFn_zero ℝ p μ
        rw [← integral_zero Y ℝ (μ := μ)]
        apply integral_congr_ae
        filter_upwards [hz] with x hx
        simp only [hx,mul_zero,zero_mul]
      · apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hw] with x hx
        simp only [underlying,hx]
  obtain ⟨z,hz,h⟩ := H t 1 (fun _ => underlying w) (fun _ => (v,0)) (fun _ => ha)
  have e : z 0 = w := funext fun i =>
    sobolevUnderlying_injective ball 1 p (congrFun (hz 0) i)
  simp only [Fin.sum_univ_one,norm_zero,add_zero,e] at h
  refine (Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ l)).trans (h.trans ?_)
  calc
    _ ≤ C * (∑ _i : D, ∑ _j : D, B) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hn i j) hC.le
    _ = _ := by simp [D]; ring

theorem matrixEstimate [CompactSpace T] (m : Metrics T) (hp : 1 < p) (ht : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : T) (a : D → Y → Mat r) (d : D → D → Y → Mat r)
      (w : Forms r p) (B : ℝ), 0 ≤ B →
      (∀ u v b, Equations m t (fun i x => part b (a i x u v))
        (fun i j x => part b (d i j x u v))) →
      (∀ i, value (w i) =ᵐ[μ] a i) → (∀ i j, Cap p (d i j) B) →
      ‖w‖ ≤ C * B := by
  obtain ⟨C,hC,H⟩ := realEstimate m hp ht
  refine ⟨2*C,by positivity,?_⟩
  intro t a d w B hb he hw hd
  have hn : 0 ≤ 2*C*B := by positivity
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hn).mpr fun u =>
      (pi_norm_le_iff_of_nonneg hn).mpr fun v => ?_
  choose z hz using fun b j => projection (w j u v) b
  have h (b : Bool) : ‖z b i‖ ≤ C * B := by
    refine H t _ _ (z b) B (he u v b) ?_ ?_ i
    · intro j
      exact (hz b j (zeroSobolevIndex 4 1)).trans ((hw j).fun_comp (fun M => part b (M u v)))
    · intro j k
      obtain ⟨f,hf,bf⟩ := hd j k u v
      refine ⟨(part b).compLp f,?_,?_⟩
      · filter_upwards [(part b).coeFn_compLp f,hf] with x hx hy
        rw [hx,hy]
      refine le_trans (Lp.norm_le_norm_of_ae_le ?_) bf
      filter_upwards [(part b).coeFn_compLp f] with x hx
      rw [hx]
      cases b
      · exact Complex.abs_im_le_norm _
      · exact Complex.abs_re_le_norm _
  exact (complexNorm _ (fun b => z b i) (fun b => hz b i)).trans
    (by linarith [h true,h false])

theorem embeddingCap (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 1 ≤ q) (h4 : q < 4)
    [Fact (1 ≤ (criticalExponent 4 q : ℝ≥0∞))] :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms r q) i, Cap (criticalExponent 4 q) (value (w i)) (L*‖w‖) := by
  let disk : A056.Disk (3+1) := ⟨by decide, 0, 1, one_pos⟩
  obtain ⟨_,H⟩ := subcritical_lipschitz 3 (by decide) (P102.Fractional.geometryCoordinates 3)
    ball disk.isBoundedLipschitzOpen q hq (by norm_num; exact h4)
  obtain ⟨L,_,hL⟩ := (H ℂ).2
  refine ⟨‖L‖,norm_nonneg L,?_⟩
  intro w i u v
  refine ⟨_,hL (w i u v),(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))⟩
  exact (norm_le_pi_norm _ v).trans ((norm_le_pi_norm _ u).trans (norm_le_pi_norm _ i))

theorem mixedProduct (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 1 ≤ q) (h4 : q < 4) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms r q) (b : Forms r 2) i j,
      Cap q (fun x => value (b i) x * value (w j) x) (L * ‖b‖ * ‖w‖) := by
  let : Fact (1 ≤ (criticalExponent 4 q : ℝ≥0∞)) :=
    ⟨by exact_mod_cast one_le_criticalExponent hq (by norm_num; exact h4 : q < ((4 : ℕ) : ℝ≥0))⟩
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hc : (criticalExponent 4 2 : ℝ≥0∞) = 4 := by
    have he : criticalExponent 4 2 = 4 := by norm_num [criticalExponent]; apply NNReal.eq; norm_num
    simp [he]
  let : Fact (1 ≤ (criticalExponent 4 2 : ℝ≥0∞)) := ⟨by rw [hc]; norm_num⟩
  let : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have he : ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms r 2) i, Cap 4 (value (w i)) (L*‖w‖) := by
    have aux (p s : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ s)] (e : p = 2) (d : s = 4)
        (h : ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms r p) i, Cap s (value (w i)) (L*‖w‖)) :
        ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms r 2) i, Cap 4 (value (w i)) (L*‖w‖) := by
      subst p s
      exact h
    exact aux ((2 : ℝ≥0) : ℝ≥0∞) _ (by norm_num) hc (embeddingCap (r := r) 2 (by norm_num) (by norm_num))
  obtain ⟨L,hL,hl⟩ := he
  obtain ⟨N,hN,hn⟩ := embeddingCap (r := r) q hq h4
  let := GaugeBounds.mixedTriple q hq h4
  have hm : 0 ≤ mulK r := mulK_nonneg
  refine ⟨mulK r * L * N, by positivity,?_⟩
  intro w b i j
  rw [show mulK r * L * N * ‖b‖ * ‖w‖ = mulK r * (L * ‖b‖) * (N * ‖w‖) by ring]
  exact (hl b i).mul (hn w j)

theorem formBound [CompactSpace T] (m : Metrics T) (S : StructureGroup r)
    (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 ≤ q) (h4 : q < 4) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ (t : T) (A a : Forms r p) (g : Coeff ball p r 2) (b : Forms r 2)
      (w : Forms r q) (B : ℝ), 0 ≤ B →
      GaugeMap S g → Acts A g a → Coulomb m t a →
      (∀ i, value (b i) =ᵐ[μ] value (a i)) → (∀ i, value (w i) =ᵐ[μ] value (a i)) →
      ‖b‖ < ε → (∀ i j, Cap q (strength A i j) B) → ‖w‖ ≤ K * B := by
  have hp : 1 < (q : ℝ≥0∞) := by exact_mod_cast (show (1 : ℝ≥0) < q by linarith)
  obtain ⟨C,hC,H⟩ := matrixEstimate (r := r) m hp ENNReal.coe_lt_top
  obtain ⟨L,hL,hl⟩ := mixedProduct (r := r) q (by linarith) h4
  obtain ⟨M,hM,hm⟩ := groupCap S
  let N := mulK r * (mulK r * M) * M
  have hk : 0 ≤ mulK r := mulK_nonneg
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨1 / (2 * (C*(2*L)+1)), 2*C*(N+1), by positivity, by positivity, ?_⟩
  intro t A a g b w B hB hg ha hc hb hw hs hF
  have hprod (i j : D) : Cap q (fun x => value (a i) x * value (a j) x) (L * ‖b‖ * ‖w‖) :=
    (hl w b i j).congr ((hb i).mul (hw j))
  have hcurl (i j : D) : Cap q
      (curlRhs (strength A) (value g) (fun i => value (a i)) i j)
      (N * B + 2*L*‖b‖*‖w‖) := by
    have h := ((((hm g hg).2.mul (s := (q : ℝ≥0∞)) (hF i j)).mul
      (s := (q : ℝ≥0∞)) (hm g hg).1).sub ((hprod i j).sub (hprod j i)))
    rw [show N*B + 2*L*‖b‖*‖w‖ = mulK r * (mulK r * M * B) * M +
      (L*‖b‖*‖w‖ + L*‖b‖*‖w‖) by unfold N; ring]
    exact h
  have he := GaugeBounds.eqOfStrength hc (GaugeBounds.covariance hg ha)
  have hh := H t _ _ w _ (by positivity : 0 ≤ N * B + 2*L*‖b‖*‖w‖) he hw hcurl
  have h := GaugeBounds.absorb (norm_nonneg w) (norm_nonneg b) hC
    (by positivity : 0 ≤ 2*L) hs hh
  linarith [mul_nonneg hC.le hB]

theorem pathBounds {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {A : Interval → Forms r q} (hA : Continuous A) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s, ‖A s‖ ≤ B) ∧
      (∀ s i j, Cap q (strength (A s) i j) B) ∧
      ∀ ε : ℝ, 0 < ε → ∀ s, CurvatureSmall (A s) ε →
        ∀ i j, Cap 2 (strength (A s) i j) ε := by
  obtain ⟨e,h⟩ := GaugeBallGeometry.ballGeometry 0 1 one_pos
  obtain ⟨F,hF,he⟩ := IndexGeometry.GEO12.GaugeSpaces.smoothCurvature e ball h q hq.le h4 r
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨N,hN⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hF.continuous.comp hA).continuousOn
  refine ⟨max 0 (max M N), le_max_left _ _,fun s => (hM s (mem_univ s)).trans
    ((le_max_left _ _).trans (le_max_right _ _)),?_,?_⟩
  · intro s i j u v
    exact ⟨_,he (A s) i j u v,(norm_le_pi_norm _ v).trans ((norm_le_pi_norm _ u).trans
      ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
        ((hN s (mem_univ s)).trans ((le_max_right _ _).trans (le_max_right _ _))))))⟩
  · intro ε hε s hs i j u v
    have H := hs i j u v
    have hmem : MemLp (fun x => strength (A s) i j x u v) 2 μ :=
      H.trans ENNReal.ofReal_lt_top
    refine ⟨_,hmem.coeFn_toLp,?_⟩
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne H.le).trans
      (ENNReal.toReal_ofReal hε.le).le

theorem closedPath : Specs.IndexGeometry.GEO12.GaugeClosed.closedPath := by
  intro T _ _ m q _ hq h4 r S
  let : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨d,K,hd,hK,hp⟩ := formBound (p := (q : ℝ≥0∞)) m S q hq.le h4
  let P (z : ℝ≥0∞) [Fact (1 ≤ z)] : Prop := ∃ e L : ℝ, 0 < e ∧ 0 < L ∧
      ∀ (t : T) (A a : Forms r q) (g : Coeff ball q r 2) (b : Forms r 2)
        (w : Forms r z) (B : ℝ), 0 ≤ B →
        GaugeMap S g → Acts A g a → Coulomb m t a →
        (∀ i, value (b i) =ᵐ[μ] value (a i)) → (∀ i, value (w i) =ᵐ[μ] value (a i)) →
        ‖b‖ < e → (∀ i j, Cap z (strength A i j) B) → ‖w‖ ≤ L * B
  have cast (z : ℝ≥0∞) [Fact (1 ≤ z)] (hz : z = 2) (h : P z) : P 2 := by
    subst z
    exact h
  have htwo := cast ((2 : ℝ≥0) : ℝ≥0∞) (by norm_num)
    (formBound (p := (q : ℝ≥0∞)) m S 2 le_rfl (by norm_num))
  obtain ⟨e,L,he,hL,h2⟩ := htwo
  refine ⟨min d e,lt_min hd he,?_⟩
  intro η hη hδ
  let ε := η / 2 / L
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  intro t A hA hc hs hF
  obtain ⟨B,hB,ha,hb,hc'⟩ := pathBounds hq h4 hA
  obtain ⟨R,hR,hr⟩ := gaugeBound q hq.le h4 S (max B (K*B)) (hB.trans (le_max_left _ _))
  apply closedOfBounds hq h4 hη hA hc hs (hR.trans (le_max_left R (K*B)))
  intro s g a b hg hact hco hba hbs
  have h1 := hp t (A s) a g b a B hB hg hact hco hba (fun _ => EventuallyEq.rfl)
    (hbs.trans_le (hδ.trans (min_le_left _ _))) (hb s)
  have h0 := h2 t (A s) a g b b ε hε.le hg hact hco hba hba
    (hbs.trans_le (hδ.trans (min_le_right _ _))) (hc' ε hε s (hF s))
  have hg' := hr (A s) a g ((ha s).trans (le_max_left _ _))
    (h1.trans (le_max_right _ _)) hg hact
  exact ⟨h1.trans (le_max_right _ _),hg'.trans (le_max_left _ _),
    h0.trans (by unfold ε; rw [mul_div_cancel₀ _ hL.ne'])⟩

end IndexGeometry.GEO12.Support.GaugeClosed
