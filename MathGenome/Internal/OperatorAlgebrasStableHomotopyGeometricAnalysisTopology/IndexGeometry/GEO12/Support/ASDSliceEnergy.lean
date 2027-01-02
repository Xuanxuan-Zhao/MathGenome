import Mathlib.Analysis.Matrix.Order
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceEnergy
noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : Presentation B p)
open Set
open private smooth_test extend_smooth test_lie matEntry cov_algebra dTest_eq
  perturbation_lie value_add_ae from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
open private allInGroup from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

private lemma conjugateTest {f φ : X → Mat r} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : MapsTo f (Ω : Set X) G.carrier) (ht : GaugeSpaces.Test Ω G φ) :
    ∃ ψ, GaugeSpaces.Test Ω G ψ ∧ ∀ x ∈ Ω, φ x * f x = f x * ψ x := by
  let L : Mat r →L[ℝ] Mat r := LinearMap.toContinuousLinearMap
    { toFun := fun m => mᴴ
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have sm : ContDiffOn ℝ ∞ (fun x => (f x)ᴴ * φ x * f x) Ω :=
    ((L.contDiff.comp_contDiffOn hf).mul (smooth_test ht).contDiffOn).mul hf
  obtain ⟨ψ,sψ,kψ,tψ,eψ⟩ := extend_smooth Ω.isOpen ht.1 ht.2.1 sm (by
    intro x _ hn
    simp [image_eq_zero_of_notMem_tsupport hn])
  refine ⟨ψ,⟨kψ,tψ.trans ht.2.1,?_,fun s t => (matEntry s t).contDiff.comp sψ⟩,?_⟩
  · intro x
    by_cases hx : x ∈ (Ω : Set X)
    · rw [eψ hx]
      exact conjugate_mem G (hg hx) (ht.2.2.1 x)
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from
      fun e => hx (ht.2.1 (tψ e)))]
    exact G.lie.zero_mem
  · intro x hx
    rw [eψ hx,← mul_assoc,← mul_assoc,(G.unitary _ (hg hx)).2,one_mul]

private lemma zeroData (i : Fin P.n) :
    ∀ᵐ x ∂μ, readData P 0 i x = 0 := by
  filter_upwards [ae_all_iff.mpr fun _ : Fin r => ae_all_iff.mpr fun _ : Fin r =>
    (Lp.coeFn_zero ℂ p μ)] with x hx
  exact Matrix.ext hx

private lemma fixedParallel (a : Forms P) (w : Maps P) (hw : Transports P a a w) :
    Parallel P a w := by
  intro i k
  filter_upwards [hw.1.1 i,hw.2 i] with x hx ht
  have e := congrArg (fun m => value (w i) x * m) (ht k)
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc,(G.unitary _ hx).2,one_mul,one_mul] at e
  unfold cov
  rw [e]
  abel

theorem stabilizer_invariant : stabilizer_invariantStatement := by
  intro M hcM r G B g o dim A hA q _ hq h4 P a ha hm hp C Y _ _ hC hY S hs w hw b c hbc hsc
  have hc := hs c
  rw [hsc] at hc
  apply Subtype.ext
  apply adjoint_unique P g hm hp a b.val _ _ ((hY _).mp (S b).property)
    ((hY _).mp Y.zero_mem) (hs b)
  intro i φ ht
  obtain ⟨f,hf,ef,hder⟩ := parallelSmooth hcM B g o dim A hA q hq h4 P a ha w
    (fixedParallel P a w hw) i
  have hg := allInGroup G Ω.isOpen f hf.continuousOn (by
    filter_upwards [ef, hw.1.1 i] with x ex hx
    rwa [ex])
  obtain ⟨ψ,hψ,he⟩ := conjugateTest hf hg ht
  have hv := hc i ψ hψ
  let F := fun (b : Forms P) (φ : X → Mat r) (x : X) =>
    Real.sqrt (metric P g i x).det *
      ((∑ j, ∑ k, (metric P g i x)⁻¹ j k * G.inner (value (b i j) x) (covTest (a i) φ k x)) -
        G.inner (readData P 0 i x) (φ x))
  have eq : F c.val ψ =ᵐ[μ] F b.val φ := by
    filter_upwards [ef,ae_restrict_mem Ω.isOpen.measurableSet,ae_all_iff.mpr (ha.2 i),
      ha.1.1 i,hw.2 i,hbc.2 i,zeroData P i,
      ae_all_iff.mpr (perturbation_lie P a b.val ha.1 ((hC _).mp b.property) i),
      ae_all_iff.mpr fun k => value_add_ae (a i k) (b.val i k),
      ae_all_iff.mpr fun k => value_add_ae (a i k) (c.val i k)] with x ex hx ax al stab tr z bl eb ec
    have un := G.unitary _ (hg hx)
    have tc (j) : value (c.val i j) x = (f x)ᴴ * value (b.val i j) x * f x := by
      have t := tr j
      change value (a i j + c.val i j) x = _ * value (a i j + b.val i j) x * _ + _ at t
      rw [ec j,eb j,mul_add,add_mul,add_right_comm,← stab j] at t
      rw [ex]
      exact add_left_cancel t
    have dt := (hf.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have e : (fun y => φ y * f y) =ᶠ[𝓝 x] fun y => f y * ψ y :=
      (Ω.isOpen.eventually_mem hx).mono fun y hy => he y hy
    have de := e.fderiv_eq (𝕜 := ℝ)
    erw [fderiv_fun_mul' ((smooth_test ht).differentiable (by simp) x) dt,
      fderiv_fun_mul' dt ((smooth_test hψ).differentiable (by simp) x)] at de
    have covEq (k) : covTest (a i) ψ k x = (f x)ᴴ * covTest (a i) φ k x * f x := by
      apply cov_algebra (dt := fderiv ℝ f x (coordinateVector 4 k)) un (he x hx)
      · rw [dTest_eq φ (smooth_test ht),dTest_eq ψ (smooth_test hψ)]
        exact DFunLike.congr_fun de (coordinateVector 4 k)
      · have d := hder x hx k
        have ak : value (a i k) x = localCoefficient A (P.patch i) k x := ax k
        rw [← ak] at d
        rw [eq_neg_of_add_eq_zero_left d,neg_sub,mul_sub,← mul_assoc,← mul_assoc,un.1,one_mul]
        abel
    simp only [F,z,map_zero,LinearMap.zero_apply,sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [tc j,covEq k,G.invariant _ (hg hx) _ (bl j) _ (test_lie (a i) ht al k)]
  exact ⟨hv.1.congr eq,(integral_congr_ae eq.symm).trans hv.2⟩


set_option backward.isDefEq.respectTransparency false
open private vanishes_sum from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint

private structure ScalarJet (k : I) (f d : X → ℝ) : Prop where
  val : MemLp f 2 μ
  der : MemLp d 2 μ
  acl : ACL.HasRepresentative Ω k f d

private lemma sumJetReal {ι : Type} (k : I) (s : Finset ι) (f d : ι → X → ℝ)
    (h : ∀ i, ScalarJet k (f i) (d i)) :
    ScalarJet k (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, d i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨MemLp.zero,MemLp.zero,fun _ => 0,EventuallyEq.rfl,?_⟩
    filter_upwards with z
    exact ⟨fun a b _ => (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      Eventually.of_forall fun t => hasDerivAt_const t _⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    obtain ⟨u,eu,hu⟩ := (h i).acl
    obtain ⟨v,ev,hv⟩ := ih.acl
    refine ⟨(h i).val.add ih.val,(h i).der.add ih.der,_,eu.add ev,?_⟩
    filter_upwards [hu,hv] with z hz h'z
    refine ⟨fun a b hab => (hz.1 a b hab).add (h'z.1 a b hab),?_⟩
    filter_upwards [hz.2,h'z.2] with t ht ht' using ht.add ht'

private lemma entryJetReal (hp : 2 ≤ p) {m : ℕ} (k : I) (hk : 1 ≤ m)
    (u : P102.U4.Sobolev ℂ Ω m p) (L : ℂ →L[ℝ] ℝ) :
    ScalarJet k (fun x => L (sobolevUnderlying u x))
      (fun x => L (sobolevDerivative u (⟨{k},by simpa⟩ : SobolevIndex 4 m) x)) := by
  let α : SobolevIndex 4 m := ⟨{k},by simpa⟩
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have h (v : DomainLp ℂ Ω p) : MemLp (fun x => L (v x)) 2 μ :=
    (L.comp_memLp v).mono_exponent hp
  obtain ⟨f,ef,hf⟩ := (acl_characterization 4 (by decide) ℂ Ω k (sobolevUnderlying u)
    (sobolevDerivative u α) (domainLp_locallyIntegrable Ω p _)
    (domainLp_locallyIntegrable Ω p _)).mp (sobolev_derivative_distribution Ω m p u α)
  refine ⟨h _,h _,L ∘ f,ef.fun_comp L,?_⟩
  filter_upwards [hf] with z hz
  refine ⟨fun a b hab => L.lipschitzWith.comp_absolutelyContinuousOnInterval (hz.1 a b hab),?_⟩
  filter_upwards [hz.2] with t ht
  exact L.hasFDerivAt.comp_hasDerivAt t ht

private def entryMap (s t : Fin r) : ℂ →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Matrix.single s t z
      map_add' := by intros; ext; simp [Matrix.single_apply,ite_and]; split_ifs <;> simp
      map_smul' := by intros; simp }

private lemma matrixJetReal (hp : 2 ≤ p) {m : ℕ} (k : I) (hk : 1 ≤ m)
    (u : Coeff Ω p r m) (L : Mat r →L[ℝ] ℝ) :
    ScalarJet k (fun x => L (value u x))
      (fun x => L (Matrix.of fun s t =>
        sobolevDerivative (u s t) (⟨{k},by simpa⟩ : SobolevIndex 4 m) x)) := by
  have h := sumJetReal k Finset.univ _ _ fun s => sumJetReal k Finset.univ _ _ fun t =>
    entryJetReal hp k hk (u s t) (L.comp (entryMap s t))
  have exp (v : Mat r) : ∑ s, ∑ t, L (entryMap s t (v s t)) = L v := by
    simp only [← map_sum]
    congr 1
    ext i j
    simp [entryMap,Matrix.sum_apply,Matrix.single_apply,ite_and]
  simp only [ContinuousLinearMap.comp_apply] at h
  have ex (v : Fin r → Fin r → ℂ) : ∑ s, ∑ t, L (entryMap s t (v s t)) = L (Matrix.of v) :=
    exp (Matrix.of v)
  simp_rw [ex] at h
  exact h

private lemma productIBP {k : I} {f d g e : X → ℝ} (hf : ScalarJet k f d)
    (hg : ScalarJet k g e) (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ (Ω : Set X)) :
    vanishes Ω (fun x => (d x * g x + f x * e x) * c x +
      f x * g x * fderiv ℝ c x (coordinateVector 4 k)) := by
  have hi := hf.val.integrable_mul hg.val
  have hd := (hf.der.integrable_mul hg.val).add (hf.val.integrable_mul hg.der)
  have li : LocallyIntegrableOn (f*g) Ω volume := IntegrableOn.locallyIntegrableOn hi
  have ld : LocallyIntegrableOn (d*g+f*e) Ω volume := IntegrableOn.locallyIntegrableOn hd
  have h : ACL.HasRepresentative Ω k (f*g) (d*g+f*e) := by
    obtain ⟨u,eu,hu⟩ := hf.acl
    obtain ⟨v,ev,hv⟩ := hg.acl
    refine ⟨u*v,eu.mul ev,?_⟩
    filter_upwards [hu,hv,ACL.ae_on_fibers k eu,ACL.ae_on_fibers k ev] with z hz h'z ez e'z
    refine ⟨fun a b hab => (hz.1 a b hab).mul (h'z.1 a b hab),?_⟩
    filter_upwards [hz.2,h'z.2,ez,e'z] with t ht ht' et et'
    simp only [Pi.add_apply,Pi.mul_apply,et,et']
    exact ht.mul ht'
  let φ : TestSpace ℝ Ω := ⟨c,hc,hk,hs⟩
  have eq := DFunLike.congr_fun (acl_converse 4 (by decide) ℝ Ω k _ _ li ld h) φ
  simp only [distributionPartial,Multiset.card_singleton,pow_one,Multiset.sort_singleton,
    smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,neg_one_mul,
    regular_pairing 4 ℝ Ω _ li,regular_pairing 4 ℝ Ω _ ld,testPartialWord_coe,partialWord] at eq
  let dc := fun x => fderiv ℝ c x (coordinateVector 4 k)
  have cd : Continuous dc := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable ((d*g+f*e)*c) μ := hd.mul_of_top_left (hc.continuous.memLp_of_hasCompactSupport hk)
  have h2 : Integrable ((f*g)*dc) μ := hi.mul_of_top_left (cd.memLp_of_hasCompactSupport (hk.fderiv_apply ℝ _))
  refine ⟨h1.add h2,?_⟩
  exact (integral_add h1 h2).trans (eq_neg_iff_add_eq_zero.mp eq.symm)
private def du (u : Coeff Ω p r 2) (k : I) (x : X) : Mat r :=
  Matrix.of fun s t => sobolevDerivative (u s t) (⟨{k},by simp⟩ : SobolevIndex 4 2) x

private lemma weakProduct (hp : 2 ≤ p) (k : I) (G : StructureGroup r)
    (b : Coeff Ω p r 1) (u : Coeff Ω p r 2)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ (Ω : Set X)) :
    vanishes Ω (fun x => (G.inner (partialAt b k x) (value u x) +
      G.inner (value b x) (du u k x)) * c x +
      G.inner (value b x) (value u x) * fderiv ℝ c x (coordinateVector 4 k)) := by
  let e := Module.finBasis ℝ (Mat r)
  let L := fun i => (G.inner.flip (e i)).toContinuousLinearMap
  let R := fun i => (e.coord i).toContinuousLinearMap
  have exp (v w : Mat r) : (∑ i, L i v * R i w) = G.inner v w := by
    change (∑ i, G.inner v (e i) * e.repr w i) = _
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg (G.inner v) (e.sum_repr w)
  have h := vanishes_sum _ fun i => productIBP
    (matrixJetReal hp k le_rfl b (L i)) (matrixJetReal hp k (by decide) u (R i)) c hc hk hs
  simp only [Finset.sum_add_distrib,← Finset.sum_mul] at h
  simp only [exp] at h
  exact h

open scoped MatrixOrder in
private lemma positivePair {m : Matrix I I ℝ} (hm : m.PosDef)
    (v : I → Mat r) (hv : ∀ i, v i ∈ G.lie) :
    0 ≤ ∑ j, ∑ k, m j k * G.inner (v j) (v k) ∧
    ((∑ j, ∑ k, m j k * G.inner (v j) (v k)) = 0 → ∀ j, v j = 0) := by
  let R := CFC.sqrt m
  have hR : Rᴴ * R = m := by
    have h : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg m)
    rw [h.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self m (Matrix.nonneg_iff_posSemidef.mpr hm.posSemidef)
  let w := fun i => ∑ j, R i j • v j
  have hw (i) : w i ∈ G.lie := G.lie.sum_mem fun j _ => G.lie.smul_mem _ (hv j)
  have eq : (∑ j, ∑ k, m j k * G.inner (v j) (v k)) = ∑ i, G.inner (w i) (w i) := by
    rw [← hR]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,Finset.sum_mul,w,
      map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm (f := fun i j => ∑ k, R i j * (R i k * G.inner (v k) (v j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [G.symm _ (hv k) _ (hv j)]
  rw [eq]
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ G.inner (w i) (w i) := by
    by_cases h : w i = 0
    · simp [h]
    exact (G.positive _ (hw i) h).le
  refine ⟨Finset.sum_nonneg hn,fun hz j => ?_⟩
  have zw (i) : w i = 0 := by
    by_contra h
    exact (G.positive _ (hw i) h).ne' ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i))
  let e := Module.finBasis ℝ (Mat r)
  apply e.ext_elem
  intro l
  let x := fun k => e.coord l (v k)
  have rx : R *ᵥ x = 0 := by
    funext i
    simpa only [w,map_sum,map_smul,smul_eq_mul,map_zero,Matrix.mulVec,dotProduct,x,Pi.zero_apply]
      using congrArg (e.coord l) (zw i)
  have hx : x = 0 := by
    by_contra h
    have a := hm.dotProduct_mulVec_pos h
    rw [← hR,← Matrix.mulVec_mulVec,rx,Matrix.mulVec_zero,dotProduct_zero] at a
    exact lt_irrefl _ a
  simp only [map_zero,Finsupp.zero_apply]
  exact congrFun hx j

open private flux localScalar pairingAt det_regular inverse_regular vanishes_neg_congr
  skew_pair flux_sum flux_zero flux_change cutoff_exists move_piece sum_pieces pieceSet
  piece_meas piece_union piece_image transfer_density pairing_transform
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
open private inside region_sub dom_open from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas

private def square (g : RiemannianMetric M) (b : Forms P) (i : Fin P.n) :=
  pairingAt P g b i (fun k => value (b i k))

private def current (g : RiemannianMetric M) (b : Forms P) (u : Maps P)
    (i : Fin P.n) (c : X → ℝ) (x : X) :=
  flux P g b 0 u i c x + c x * square P g b i x

private lemma localEnergy (hq : 2 ≤ p) (g : RiemannianMetric M)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (u : Maps P) (hu : LogSection P u)
    (hd : ∀ i k, ∀ᵐ x ∂μ, value (b i k) x = cov P a u i k x)
    (i : Fin P.n) (hz : readData P 0 i =ᵐ[μ] localAdjoint P g a b i)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hs : tsupport c ⊆ (Ω : Set X)) :
    vanishes Ω (fun x => Real.sqrt (metric P g i x).det * current P g b u i c x) := by
  let w := fun j k x => Real.sqrt (metric P g i x).det * principalWeight P g i j k x
  have hw (j k) : ContDiffOn ℝ ∞ (w j k) Ω := by
    have hh := (det_regular _ (hm i)).sqrt (fun x hx => (hp i hx).det_pos.ne')
    exact (hh.mul (inverse_regular _ (hm i) (fun _ hx => hp i hx) j k).neg).mono
      (Metric.ball_subset_closedBall.trans (P.patch i).large)
  have sm (j k) : ContDiff ℝ ∞ (fun x => w j k x * c x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ (Ω : Set X)
    · exact ((hw j k).contDiffAt (Ω.isOpen.mem_nhds h)).mul hc.contDiffAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds
      (show x ∉ tsupport c from fun hx => h (hs hx))] with y hy
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport c from hy),mul_zero]
  have h := vanishes_sum _ fun j => vanishes_sum _ fun k =>
    weakProduct hq k G (b i j) (u i) _ (sm j k) (HasCompactSupport.mul_left (f := w j k) hk) (tsupport_mul_subset_right.trans hs)
  apply vanishes_neg_congr h
  filter_upwards [hz,ha.1 i,hu.1 i,ae_all_iff.mpr (perturbation_lie P a b ha hb i),
    ae_all_iff.mpr (hd i),ae_restrict_mem Ω.isOpen.measurableSet] with x ex hax ux hbx dx hx
  have hn := (Real.sqrt_pos.mpr (hp i (inside _ hx)).det_pos).ne'
  simp only [current,flux,square,pairingAt,ex,localAdjoint,divergenceExpression,map_sum,
    LinearMap.sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have de : fderiv ℝ (fun y => w j k y * c y) x (coordinateVector 4 k) =
      w j k x * fderiv ℝ c x (coordinateVector 4 k) +
      fderiv ℝ (w j k) x (coordinateVector 4 k) * c x := by
    erw [fderiv_fun_mul' (((hw j k).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
      (by simp)) (hc.differentiable (by simp) x)]
    rfl
  rw [de]
  have ed : G.inner (value (b i j) x) (value (b i k) x) =
      G.inner (value (b i j) x) (du (u i) k x) -
      G.inner (value (a i k) x * value (b i j) x - value (b i j) x * value (a i k) x)
        (value (u i) x) := by
    rw [dx k,cov,map_add,skew_pair (hax k) (hbx j) ux,sub_eq_add_neg]
    rfl
  rw [ed]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    w,lowerWeight,principalWeight]
  field_simp
  ring

private lemma squareChange (g : RiemannianMetric M)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (i j : Fin P.n) :
    ∀ᵐ x ∂volume.restrict (domain (P.patch i) (P.patch j)),
      square P g b j x = square P g b i ((P.patch i).coord ((P.patch j).param x)) := by
  apply ae_restrict_of_ae_restrict_of_subset
    (show domain (P.patch i) (P.patch j) ⊆ ⋃ d ∈ P.pieces i j, (d.V : Set X)
      from fun x hx => by
        obtain ⟨d,hd,hx⟩ := P.covers i j x hx
        exact mem_iUnion₂.mpr ⟨d,hd,hx⟩)
  apply (ae_restrict_biUnion_iff _ (P.countable i j) _).mpr
  intro d hd
  have h := pairing_transform P g hp a b ha hb i j d hd
    (fun k => value (b i k)) (fun k => value (b j k))
    (ae_all_iff.mpr (perturbation_lie P a b ha hb i)) (perturbation_overlap P a b ha hb i j d hd)
  filter_upwards [h,ae_restrict_mem d.V.isOpen.measurableSet] with x hx hv
  have ex : d.c.toFun x = (P.patch i).coord ((P.patch j).param x) := (P.valid i j d hd).2.1 hv
  rw [← ex]
  exact hx

private lemma squarePos (g : RiemannianMetric M)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (i : Fin P.n) :
    ∀ᵐ x ∂μ, 0 ≤ Real.sqrt (metric P g i x).det * square P g b i x ∧
      (Real.sqrt (metric P g i x).det * square P g b i x = 0 → ∀ k, value (b i k) x = 0) := by
  filter_upwards [ae_all_iff.mpr (perturbation_lie P a b ha hb i),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx h
  have m := hp i (inside _ h)
  have e := positivePair (G := G) m.inv (fun k => value (b i k) x) hx
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) e.1,fun hz =>
    e.2 ((mul_eq_zero.mp hz).resolve_left (Real.sqrt_pos.mpr m.det_pos).ne')⟩

private lemma energyPieces (g : RiemannianMetric M)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (u : Maps P) (hu : LogSection P u) (ht : Target P g a 0)
    (χ : SmoothPartitionOfUnity (Fin P.n) M.model M univ)
    (hχ : χ.IsSubordinate (fun i => (P.patch i).region))
    (hv : ∀ i, vanishes Ω (fun x => Real.sqrt (metric P g i x).det *
      current P g b u i (localScalar P i (χ i)) x)) :
    ∀ j, ∀ᵐ x ∂volume.restrict (pieceSet P j j),
      Real.sqrt (metric P g j x).det * square P g b j x = 0 := by
  let H := fun i j x => Real.sqrt (metric P g j x).det *
    current P g b u j (localScalar P j (χ i)) x
  let E := fun j x => Real.sqrt (metric P g j x).det * square P g b j x
  have move (i j) : IntegrableOn (H i j) (pieceSet P j j) ∧
      (∫ x in pieceSet P i j, H i i x) = ∫ x in pieceSet P j j, H i j x := by
    apply move_piece P g i j (current P g b u i (localScalar P i (χ i)))
      (current P g b u j (localScalar P j (χ i))) (hv i).1
    · filter_upwards [flux_change P g hp a b ha hb 0 ht.2.1 ht.1 u hu (χ i).contMDiff i j,
        squareChange P g hp a b ha hb i j,ae_restrict_mem (dom_open _ _).measurableSet]
        with x hf he hx
      unfold current
      rw [hf,he]
      simp only [localScalar,Function.comp_apply,(P.patch i).right (region_sub _ hx.2)]
    · intro x hx hn
      have hz : χ i ((P.patch j).param x) = 0 :=
        image_eq_zero_of_notMem_tsupport (show (P.patch j).param x ∉ tsupport (χ i) from
          fun h => hn (hχ i h))
      rw [current,flux_zero P g b 0 u i j (hχ i) x hx hn,localScalar,Function.comp_apply,hz,zero_mul,add_zero]
  have row (i) : (∑ j, ∫ x in pieceSet P j j, H i j x) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => (move i j).2.symm) ?_
    exact (sum_pieces P i (H i i) (hv i).1).symm.trans (hv i).2
  have col (j) : (fun x => ∑ i, H i j x) =ᵐ[μ] E j := by
    filter_upwards [zeroData P j,ae_restrict_mem Ω.isOpen.measurableSet] with x hz hx
    have eq : ∑ i, localScalar P j (χ i) x = 1 := by
      simpa only [localScalar,Function.comp_apply,finsum_eq_sum_of_fintype] using χ.sum_eq_one
        (show (P.patch j).param x ∈ univ from trivial)
    simp only [H,E,← Finset.mul_sum,current,Finset.sum_add_distrib,flux_sum P g b 0 u χ j x hx,
      ← Finset.sum_mul,eq,hz,map_zero,LinearMap.zero_apply,neg_zero,zero_add,one_mul]
  have sub (j) : pieceSet P j j ⊆ (Ω : Set X) := fun _ h => h.1.1
  have ec (j) : (fun x => ∑ i, H i j x) =ᵐ[volume.restrict (pieceSet P j j)] E j := ae_restrict_of_ae_restrict_of_subset (sub j) (col j)
  have hi (j) : IntegrableOn (E j) (pieceSet P j j) :=
    (integrable_finsetSum _ (fun i _ => (move i j).1)).congr (ec j)
  have hn (j) : 0 ≤ᵐ[volume.restrict (pieceSet P j j)] E j :=
    ae_restrict_of_ae_restrict_of_subset (sub j) ((squarePos P g hp a b ha hb j).mono fun _ h => h.1)
  have eq : (∑ j, ∫ x in pieceSet P j j, E j x) = 0 := by
    have e (j) : (∫ x in pieceSet P j j, E j x) = ∑ i, ∫ x in pieceSet P j j, H i j x :=
      (integral_congr_ae (ec j).symm).trans (integral_finsetSum _ (fun i _ => (move i j).1))
    simp_rw [e]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => row i
  intro j
  exact (integral_eq_zero_iff_of_nonneg_ae (hn j) (hi j)).mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => integral_nonneg_of_ae (hn i))).mp eq j
      (Finset.mem_univ j))

private lemma energyZero (g : RiemannianMetric M)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (a b : Forms P) (ha : Connections P.pieces a) (hb : Connections P.pieces (a+b))
    (hz : ∀ j, ∀ᵐ x ∂volume.restrict (pieceSet P j j),
      Real.sqrt (metric P g j x).det * square P g b j x = 0) :
    b = 0 := by
  funext i k
  apply coeff_ext
  have piece (j) : ∀ᵐ x ∂volume.restrict (pieceSet P i j), value (b i k) x = 0 := by
    let D := pieceSet P j j ∩ domain (P.patch i) (P.patch j)
    let f := (P.patch i).coord ∘ (P.patch j).param
    have hd : MeasurableSet D := (piece_meas P j j).inter (dom_open _ _).measurableSet
    have sub : D ⊆ domain (P.patch i) (P.patch j) := inter_subset_right
    have z : (fun x => Real.sqrt (metric P g j x).det * square P g b i (f x))
        =ᵐ[volume.restrict D] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (squareChange P g hp a b ha hb i j),
        ae_restrict_of_ae_restrict_of_subset (show D ⊆ pieceSet P j j from inter_subset_left)
          (hz j)] with x hx h
      exact (congrArg (Real.sqrt (metric P g j x).det * ·) hx.symm).trans h
    have hi := (transfer_density P g i j hd sub (square P g b i)).mpr
      ((integrable_congr z).mpr (integrable_zero _ _ _))
    have he := (overlap_integral P g i j hd sub (square P g b i)).trans
      ((integral_congr_ae z).trans (integral_zero _ _))
    change IntegrableOn _ (f '' D) at hi
    have ep : f '' D = pieceSet P i j := piece_image P i j
    rw [ep] at hi
    have he' : (∫ x in pieceSet P i j, Real.sqrt (metric P g i x).det * square P g b i x) = 0 := by
      rw [← ep]
      exact he
    have h := ae_restrict_of_ae_restrict_of_subset
      (show pieceSet P i j ⊆ (Ω : Set X) from fun _ h => h.1.1) (squarePos P g hp a b ha hb i)
    have eq := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ h => h.1) hi).mp he'
    filter_upwards [h,eq] with x hx ex using hx.2 ex k
  have h : ∀ᵐ x ∂μ, value (b i k) x = 0 := by
    unfold μ
    rw [← piece_union P i]
    exact (ae_restrict_iUnion_iff _ _).mpr piece
  filter_upwards [h,Lp.coeFn_zero ℂ p μ] with x hx hz
  rw [hx]
  exact Eq.symm (Matrix.ext fun _ _ => hz)

theorem adjoint_energy : adjoint_energyStatement := by
  intro M hM r G B g o dim A hA q _ hq h4 P a ha hm hp C Y _ _ hC hY S hs u hu b hd hs0
  have hb := (hC _).mp b.property
  have ht : Target P g a 0 := (hY _).mp Y.zero_mem
  have hz : Adjoint P g a b.val 0 := by
    have h := hs b
    rw [hs0] at h
    exact h
  obtain ⟨T,hT⟩ := adjoint_on_charts P g hm hp A hA.1 a ha C hC
  obtain ⟨htb,he,hl⟩ := hT b
  have tt : Target P g a (T b) :=
    ⟨hl,adjoint_overlap P g hp a b.val ha.1 hb _ htb hl,
      adjoint_perp hM g o dim A hA hq h4 P hp a b.val ha hb _ htb hl⟩
  rw [adjoint_unique P g hm hp a b.val _ _ tt ht htb hz] at he
  let := hM.1
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun i => (P.patch i).region) P.opened (fun x _ => mem_iUnion.mpr (P.cover x))
  refine Subtype.ext (energyZero P g hp a b.val ha.1 hb
    (energyPieces P g hp a b.val ha.1 hb u hu ht χ hχ ?_))
  intro i
  obtain ⟨w,hw,kw,sw,ew⟩ := cutoff_exists P hM i (χ i).contMDiff (hχ i)
  have hq' : 2 ≤ (q : ℝ≥0∞) := by exact_mod_cast hq.le
  have h := localEnergy P hq' g hm hp a b.val ha.1 hb u hu hd i (he i) w hw kw sw
  have eq : (fun x => Real.sqrt (metric P g i x).det * current P g b.val u i w x) =ᵐ[μ]
      (fun x => Real.sqrt (metric P g i x).det * current P g b.val u i (localScalar P i (χ i)) x) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have e := ew.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)
    simp only [current,flux,e.eq_of_nhds,e.fderiv_eq]
  exact ⟨h.1.congr eq,(integral_congr_ae eq.symm).trans h.2⟩

end IndexGeometry.GEO12.ASDSlice
