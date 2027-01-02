import Mathlib.Analysis.Normed.Lp.SmoothApprox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDComplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceDensity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas ASD
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}
  {A : ASD.Loc M r 1}

/-- Work in the ambient data space so approximants need not satisfy moment
conditions. Adding the finite-dimensional harmonic image preserves closedness. -/
theorem denseRange_of_smooth_split {E F U : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [AddCommGroup U] [Module ℝ U] (Y : Submodule ℝ F) (hY : IsClosed (Y : Set F))
    (T : E →L[ℝ] Y) (R : U →ₗ[ℝ] F) (H : Submodule ℝ U) [FiniteDimensional ℝ H]
    (approx : ∀ y : Y, y.val ∈ closure (Set.range R))
    (split : ∀ u, ∃ v : E, ∃ h ∈ H, (T v).val + R h = R u)
    (sep : ∀ h ∈ H, R h ∈ Y → R h = 0) : DenseRange T := by
  let J := Y.subtype.comp T.toLinearMap
  let K := (LinearMap.range J).topologicalClosure
  have sub : K ≤ Y := (LinearMap.range J).topologicalClosure_minimal
    (by rintro _ ⟨v,rfl⟩; exact (T v).property) hY
  have cl := K.isClosed_sup_finiteDimensional (H.map R)
    (LinearMap.range J).isClosed_topologicalClosure
  intro y
  have mem : y.val ∈ K ⊔ H.map R := by
    refine closure_minimal ?_ cl (approx y)
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,h,hh,e⟩ := split u
    exact Submodule.mem_sup.mpr ⟨_,(LinearMap.range J).le_topologicalClosure
      ⟨v,rfl⟩,_,⟨h,hh,rfl⟩,e⟩
  obtain ⟨z,hz,_,⟨h,hh,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  have hy : R h ∈ Y := by
    rw [← add_sub_cancel_left z (R h),e]
    exact Y.sub_mem y.property (sub hz)
  rw [sep h hh hy,add_zero] at e
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    Set.mem_preimage,← Set.range_comp]
  exact (show y.val ∈ K from e ▸ hz)

def smoothLaplace (g : RiemannianMetric M) (h : PrincipalConnection B A) :=
  (codiff g h).comp (grad h)

theorem smooth_decomposition (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (f : forms B 0) : ∃ u h : forms B 0, grad asd.1 h = 0 ∧
      smoothLaplace g asd.1 u + h = f := by
  have split := combined_splitting hc asd
  have mem : (f,0) ∈ LinearMap.ker (combinedAdjoint g o dim asd.1) ⊔
      LinearMap.range (combined g o dim asd.1) := by
    rw [split.2.2.2]
    exact Submodule.mem_top
  obtain ⟨⟨h,w⟩,hw,_,⟨b,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  change grad asd.1 h + plusAdjoint g o dim asd.1 w = 0 at hw
  have hq := congrArg (dPlus g o dim asd.1) hw
  rw [map_add,dPlus_grad asd,zero_add,map_zero] at hq
  rw [coexact_closed hc g o dim asd.1 w hq,add_zero] at hw
  have ew : w + dPlus g o dim asd.1 b = 0 := congrArg Prod.snd e
  have hb : dPlus g o dim asd.1 b = 0 := by
    apply exact_plus_coclosed g hc o dim asd.1 b
    rw [show dPlus g o dim asd.1 b = -w from eq_neg_of_add_eq_zero_right ew,
      map_neg,coexact_closed hc g o dim asd.1 w hq,neg_zero]
  obtain ⟨v,⟨u,hu⟩,_⟩ := (descent_middle hc asd split).2.2.2.2.2 b hb
  refine ⟨u,h,hw,?_⟩
  change grad asd.1 u = b - v.val at hu
  change codiff g asd.1 (grad asd.1 u) + h = f
  rw [hu,map_sub,LinearMap.mem_ker.mp v.property.2,sub_zero,add_comm]
  exact congrArg Prod.fst e

/-- A second splitting makes the potential itself a smooth Laplacian. -/
theorem smooth_decomposition_twice (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    (f : forms B 0) : ∃ v h : forms B 0, grad asd.1 h = 0 ∧
      smoothLaplace g asd.1 (smoothLaplace g asd.1 v) + h = f := by
  obtain ⟨u,h,hh,rfl⟩ := smooth_decomposition hc asd f
  obtain ⟨v,k,hk,rfl⟩ := smooth_decomposition hc asd u
  refine ⟨v,h,hh,?_⟩
  rw [map_add,show smoothLaplace g asd.1 k = 0 from
    (congrArg (codiff g asd.1) hk).trans (map_zero _),add_zero]

open private smoothSecond from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
open private scalar frames region_sub inside from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : Presentation B p)

def sample (u : forms B 0) (i : Fin P.n) (x : X) :=
  val0 (u.val (P.patch i).frame) ((P.patch i).param x)

lemma sample_smooth (u : forms B 0) (i : Fin P.n) (s t : Fin r) :
    ContDiffOn ℝ ∞ (fun x => sample P u i x s t) (P.patch i).D := by
  let b := P.patch i
  have h := (u.property.1.1 b.frame).1 b.W b.openW b.sub Fin.elim0
    (fun j => Fin.elim0 j) s t
  simp only [zero_eval] at h
  exact (h.comp b.smooth b.forward).contDiffOn

lemma sample_lift (u : forms B 0) :
    ∃ w : Maps P, (∀ i, value (w i) =ᵐ[μ] sample P u i) ∧
      ∀ i k s t, ∀ᵐ x ∂μ, sobolevDerivative (w i s t)
        (⟨{k},by simp⟩ : SobolevIndex 4 2) x =
        fderiv ℝ (fun y => sample P u i y s t) x (coordinateVector 4 k) := by
  choose w hw using fun i s t => smoothSecond p Ω
    (U := ⟨(P.patch i).D,(P.patch i).openD⟩)
    (isCompact_closedBall 0 1) Metric.ball_subset_closedBall (P.patch i).large _
    (sample_smooth P u i s t)
  refine ⟨w,fun i => ?_,?_⟩
  · filter_upwards [ae_all_iff.mpr fun s => ae_all_iff.mpr (hw i s)] with x hx
    exact Matrix.ext fun s t => hx s t
  intro i k s t
  obtain ⟨v,hv⟩ := scalar p Ω (P.patch i).openD (isCompact_closedBall 0 1)
    Metric.ball_subset_closedBall (P.patch i).large _ (sample_smooth P u i s t)
  have e : sobolevUnderlying (w i s t) = sobolevUnderlying v :=
    Lp.ext ((hw i s t).trans (hv.mono fun _ h => h.1.symm))
  have he : sobolevDerivative v (firstIndex k) =
      sobolevDerivative (w i s t) (⟨{k},by simp⟩ : SobolevIndex 4 2) := by
    apply sobolev_derivative_unique
    change distributionPartial {k} (regularDistribution Ω (sobolevUnderlying (w i s t))) = _
    rw [e]
    exact sobolev_derivative_distribution Ω 1 p v (firstIndex k)
  rw [← he]
  exact hv.mono fun _ h => h.2 k

def smoothData (u : forms B 0) : Data P :=
  fun i s t => sobolevUnderlying ((sample_lift P u).choose i s t)

lemma read_smoothData (u : forms B 0) (i : Fin P.n) :
    readData P (smoothData P u) i =ᵐ[μ] sample P u i :=
  (sample_lift P u).choose_spec.1 i

def restriction : forms B 0 →ₗ[ℝ] Data P where
  toFun := smoothData P
  map_add' := by
    intro u v
    funext i s t
    apply Lp.ext
    filter_upwards [read_smoothData P (u+v) i,read_smoothData P u i,read_smoothData P v i,
      Lp.coeFn_add (smoothData P u i s t) (smoothData P v i s t)] with x ha hu hv he
    exact (congrArg (fun z : Mat r => z s t) (ha.trans
      (show sample P (u+v) i x = readData P (smoothData P u) i x +
        readData P (smoothData P v) i x by rw [hu,hv]; rfl))).trans he.symm
  map_smul' := by
    intro c u
    funext i s t
    apply Lp.ext
    filter_upwards [read_smoothData P (c • u) i,read_smoothData P u i,
      Lp.coeFn_smul c (smoothData P u i s t)] with x ha hu he
    exact (congrArg (fun z : Mat r => z s t) (ha.trans
      (show sample P (c • u) i x = c • readData P (smoothData P u) i x by
        rw [hu]; rfl))).trans he.symm

lemma sample_lie (u : forms B 0) (i : Fin P.n) {x : X} (hx : x ∈ (P.patch i).D) :
    sample P u i x ∈ G.lie :=
  (u.property.1.1 _).2 _ ((P.patch i).sub ((P.patch i).forward hx)) _

lemma sample_intertwines (u : forms B 0) (i j : Fin P.n)
    (d : Overlap Ω p G) (hd : d ∈ P.pieces i j) :
    ∀ᵐ x ∂volume.restrict (d.V : Set X),
      sample P u i (d.c.toFun x) * value d.t x = value d.t x * sample P u j x := by
  have h := P.valid i j d hd
  filter_upwards [ae_restrict_mem d.V.isOpen.measurableSet,h.2.2] with x hx tx
  let a := P.patch i
  let b := P.patch j
  have hh := frames a b (h.1 hx)
  have he : a.param (d.c.toFun x) = b.param x :=
    (congrArg a.param (h.2.1 hx)).trans (a.right (region_sub a (h.1 hx).2))
  change val0 (u.val a.frame) (a.param (d.c.toFun x)) * value d.t x =
    value d.t x * val0 (u.val b.frame) (b.param x)
  rw [he,tx.1]
  change _ * B.t a.frame b.frame (b.param x) =
    B.t a.frame b.frame (b.param x) * _
  unfold val0
  rw [u.property.1.2 _ _ _ hh,← mul_assoc,← mul_assoc,
    (G.unitary _ (B.group _ _ _ hh)).2,one_mul]

lemma sample_log (u : forms B 0) {w : Maps P}
    (e : ∀ i, value (w i) =ᵐ[μ] sample P u i) : LogSection P w := by
  constructor
  · intro i
    filter_upwards [e i,ae_restrict_mem Ω.isOpen.measurableSet] with x he hx
    rw [he]
    exact sample_lie P u i (inside _ hx)
  intro i j d hd
  filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (e i)),
    ae_restrict_of_ae_restrict_of_subset d.subV (e j),sample_intertwines P u i j d hd]
    with x hi hj he
  exact (congrArg (· * value d.t x) hi).trans (he.trans (congrArg (value d.t x * ·) hj.symm))

def lifted (u : forms B 0) : Maps P := (sample_lift P u).choose

lemma lifted_value (u : forms B 0) (i : Fin P.n) :
    value (lifted P u i) =ᵐ[μ] sample P u i := (sample_lift P u).choose_spec.1 i

lemma lifted_cov {a : Forms P} (ha : Background P A a) (hA : PrincipalConnection B A)
    (u : forms B 0) (i : Fin P.n) (k : I) :
    ∀ᵐ x ∂μ, cov P a (lifted P u) i k x =
      localCoefficient (grad hA u).val (P.patch i) k x := by
  filter_upwards [lifted_value P u i,ha.2 i k,ae_restrict_mem Ω.isOpen.measurableSet,
    ae_all_iff.mpr fun s => ae_all_iff.mpr ((sample_lift P u).choose_spec.2 i k s)]
    with x he hax hx hj
  let b := P.patch i
  have hd := inside b hx
  have hy := b.sub (b.forward hd)
  let v := mfderiv 𝓘(ℝ,X) M.model b.param x (coordinateVector 4 k)
  have e : Matrix.of (fun s t => sobolevDerivative (lifted P u i s t)
      (⟨{k},by simp⟩ : SobolevIndex 4 2) x) =
      diff (val0 (u.val b.frame)) (b.param x) v := by
    ext s t
    have hf := (val_smooth (B.opened _) hy (u.property.1.1 _).1 s t).mdifferentiableAt (by simp)
    have H := mfderiv_comp x hf
      ((b.smooth.contMDiffAt (b.openD.mem_nhds hd)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at H
    exact (hj s t).trans (DFunLike.congr_fun H (coordinateVector 4 k))
  unfold cov
  rw [e,hax,he]
  change _ = part ((grad hA u).val b.frame) (b.param x) v
  simp only [part,grad,LinearMap.coe_mk,AddHom.coe_mk,ASD.normalize,hy,↓reduceIte]
  rfl

lemma lifted_parallel {a : Forms P} (ha : Background P A a) (hA : PrincipalConnection B A)
    (u : forms B 0) (hu : grad hA u = 0) : Parallel P a (lifted P u) := by
  intro i k
  filter_upwards [lifted_cov P ha hA u i k] with x hx
  rw [hx,hu]
  rfl

open private det_regular pieceSet piece_meas piece_self from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
open private matrixContinuousOn from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

/-- The first-patch convention detects every smooth section. Induct through
the patches, extending the zero integral to each entire ball. -/
lemma sample_separates (u : forms B 0)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (hz : (∑ i, ∫ x in pieceSet P i i, Real.sqrt (metric P g i x).det *
      G.inner (sample P u i x) (sample P u i x)) = 0) :
    ∀ i x, x ∈ Ω → sample P u i x = 0 := by
  let F (i : Fin P.n) (x : X) := Real.sqrt (metric P g i x).det *
    G.inner (sample P u i x) (sample P u i x)
  have nn (i) (x : X) (hx : x ∈ Ω) : 0 ≤ F i x := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    by_cases h : sample P u i x = 0
    · simp [h]
    exact (G.positive _ (sample_lie P u i (inside _ hx)) h).le
  have iz (i) : (∫ x in pieceSet P i i, F i x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => ∫ x in pieceSet P j j, F j x)
      (fun j _ => integral_nonneg_of_ae ((ae_restrict_mem (piece_meas P j j)).mono
        (fun x hx => nn j x hx.1.1)))).mp hz i (Finset.mem_univ i)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have cs : ContinuousOn (sample P u i) (P.patch i).D :=
      matrixContinuousOn fun s t => (sample_smooth P u i s t).continuousOn
    let L : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
      (LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner).toContinuousLinearMap
    have cf : ContinuousOn (F i) (P.patch i).D :=
      (det_regular _ (hm i)).continuousOn.sqrt.mul
        ((L.continuous.comp_continuousOn cs).clm_apply cs)
    have integ : IntegrableOn (F i) Ω :=
      ((cf.mono (P.patch i).large).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    have eq : (∫ x in pieceSet P i i, F i x ∂μ) = ∫ x, F i x ∂μ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx h
      rw [piece_self] at h
      have hn : ¬ ∀ j < i, (P.patch i).param x ∉ (P.patch j).region :=
        fun hh => h ⟨hx,hh⟩
      push Not at hn
      obtain ⟨j,hj,y,hy,he⟩ := hn
      have hj' := (P.patch j).sub ((P.patch j).forward (inside _ hy))
      rw [he] at hj'
      have H := u.property.1.2 (P.patch j).frame (P.patch i).frame _
        ⟨hj',(P.patch i).sub ((P.patch i).forward (inside _ hx))⟩ Fin.elim0
      have e : val0 (u.val (P.patch j).frame) ((P.patch i).param x) = 0 :=
        he ▸ ih j hj y hy
      change sample P u i x = _ at H
      unfold val0 at e
      simp [F,H,e]
    rw [Measure.restrict_restrict_of_subset (show pieceSet P i i ⊆ (Ω : Set X)
      from fun _ hx => hx.1.1),iz] at eq
    have ae := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono (nn i)) integ).mp eq.symm
    intro x hx
    have h : F i x = 0 := Measure.eqOn_open_of_ae_eq ae Ω.isOpen
      (cf.mono (inside _)) continuousOn_const hx
    by_contra ne
    exact (mul_pos (Real.sqrt_pos.mpr (hp i (inside _ hx)).det_pos)
      (G.positive _ (sample_lie P u i (inside _ hx)) ne)).ne' h

lemma parallel_separation {a : Forms P} (ha : Background P A a) (hA : PrincipalConnection B A)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (u : forms B 0) (hu : grad hA u = 0) (ht : Target P g a (restriction P u)) :
    restriction P u = 0 := by
  have e := ht.2.2 (lifted P u) (sample_log P u (lifted_value P u))
    (lifted_parallel P ha hA u hu)
  have h : ∀ i x, x ∈ Ω → sample P u i x = 0 := by
    apply sample_separates P u hm hp
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    rw [piece_self]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.sep_subset _ _)
      (lifted_value P u i)] with x he
    change _ = Real.sqrt _ * G.inner (value (lifted P u i) x) (value (lifted P u i) x)
    rw [he]
  funext i s t
  apply Lp.ext
  filter_upwards [read_smoothData P u i,ae_restrict_mem Ω.isOpen.measurableSet,
    Lp.coeFn_zero ℂ p μ] with x he hx hz
  exact (congrArg (fun m : Mat r => m s t) (he.trans (h i x hx))).trans hz.symm

open private inModel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
open private value_add_ae from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint

lemma smooth_perturbation {a : Forms P} (ha : Background P A a)
    (hA : PrincipalConnection B A) (v : forms B 1) :
    ∃ b : Forms P, Connections P.pieces (a+b) ∧
      ∀ i k, value (b i k) =ᵐ[μ] localCoefficient v.val (P.patch i) k := by
  have hc : PrincipalConnection B (A + v.val) := by
    refine ⟨fun i => ⟨?_,fun x hx w => G.lie.add_mem ((hA.1 i).2 x hx w)
      ((v.property.1.1 i).2 x hx _)⟩,?_⟩
    · intro W hw sub X h s t
      exact ((hA.1 i).1 W hw sub X h s t).add ((v.property.1.1 i).1 W hw sub X h s t)
    intro i j x hx w
    change part (A j) x w + v.val j x (fun _ => w) =
      _ * (part (A i) x w + v.val i x (fun _ => w)) * _ + _
    rw [hA.2 i j x hx w,v.property.1.2 i j x hx,mul_add,add_mul]
    unfold transform
    abel
  obtain ⟨c,hc',ec⟩ := inModel (A + v.val) P hc
  refine ⟨c-a,by rwa [add_sub_cancel],?_⟩
  intro i k
  filter_upwards [ec i k,ha.2 i k,value_add_ae (a i k) ((c-a) i k)] with x hx hy he
  change value ((a+(c-a)) i k) x = _ at he
  rw [add_sub_cancel,hx,hy] at he
  exact (add_left_cancel he).symm

/-- The smooth codifferential, in the chosen coordinates, satisfies the
distributional test identity. -/
def SmoothWeak (g : RiemannianMetric M) (hA : PrincipalConnection B A) (a : Forms P) :=
  ∀ (u : forms B 0) (b : Forms P),
    (∀ i k, value (b i k) =ᵐ[μ] localCoefficient (grad hA u).val (P.patch i) k) →
    Adjoint P g a b (restriction P (smoothLaplace g hA u))

theorem density_of_smooth_bridges (hc : Closed M) (asd : AntiSelfDual B g o dim A)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    (P : Presentation B q) (a : Forms P) (ha : Background P A a)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef)
    (C : Submodule ℝ (Forms P)) (Y : Submodule ℝ (Data P))
    (cy : IsClosed (Y : Set (Data P)))
    (hy : ∀ z, z ∈ Y ↔ Target P g a z)
    (L : Submodule ℝ (Maps P))
    (hl : ∀ u, u ∈ L ↔ LogSection P u ∧ Perp P g a (fun i => value (u i)))
    (S : C →L[ℝ] Y) (hs : ∀ b : C, Adjoint P g a b.val (S b).val)
    (D : L →L[ℝ] C)
    (hd : ∀ u i k, ∀ᵐ x ∂μ, value ((D u).val i k) x = cov P a u.val i k x)
    (approx : ∀ z, Target P g a z → z ∈ closure (Set.range (restriction P)))
    (weak : SmoothWeak P g asd.1 a) : DenseRange (S.comp D) := by
  let := finite_parallel hc g asd.1
  apply denseRange_of_smooth_split Y cy (S.comp D) (restriction P) (LinearMap.ker (grad asd.1))
    (fun y => approx y.val ((hy _).mp y.property)) _
    (fun u hu ht => parallel_separation P ha asd.1 hm hp u hu ((hy _).mp ht))
  have target (v : forms B 0) : Target P g a (restriction P (smoothLaplace g asd.1 v)) := by
    obtain ⟨b,hb,eb⟩ := smooth_perturbation P ha asd.1 (grad asd.1 v)
    have hw := weak v b eb
    have hlie : ∀ i, ∀ᵐ x ∂μ, readData P (restriction P (smoothLaplace g asd.1 v)) i x ∈ G.lie :=
      (sample_log P _ (lifted_value P (smoothLaplace g asd.1 v))).1
    exact ⟨hlie,adjoint_overlap P g hp a b ha.1 hb _ hw hlie,
      adjoint_perp hc g o dim A asd hq h4 P hp a b ha hb _ hw hlie⟩
  intro f
  obtain ⟨v,h,hh,e⟩ := smooth_decomposition_twice hc asd f
  let w := smoothLaplace g asd.1 v
  let l : L := ⟨lifted P w,(hl _).mpr ⟨sample_log P w (lifted_value P w),(target v).2.2⟩⟩
  have hw := weak w (D l).val (fun i k => (show value ((D l).val i k) =ᵐ[μ] cov P a l.val i k from hd l i k).trans (lifted_cov P ha asd.1 w i k))
  have eq := adjoint_unique P g hm hp a (D l).val _ _ ((hy _).mp (S (D l)).property)
    (target w) (hs _) hw
  refine ⟨l,h,hh,?_⟩
  change (S (D l)).val + _ = _
  rw [eq,← map_add,e]

open Classical in
def testFamily (i : Fin P.n) (φ : X → Mat r) : Loc M r 0 :=
  fun a y => AlternatingMap.constOfIsEmpty ℝ _ _
    (if y ∈ (P.patch i).region then
      let t := B.t (P.patch i).frame a y
      tᴴ * φ ((P.patch i).coord y) * t
    else 0)

lemma testFamily_adjoint (i : Fin P.n) {φ : X → Mat r}
    (ht : GaugeSpaces.Test Ω G φ) : AdjointForm B (testFamily P i φ) := by
  classical
  let b := P.patch i
  have sub : b.region ⊆ B.patch b.frame := (region_sub b).trans b.sub
  refine ⟨fun a => ⟨?_,?_⟩,?_⟩
  · intro V hv hV _ _ s t x hx
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : x ∈ b.region
    · have hs : C601.S x (B.t b.frame a) := fun l m =>
        (B.smooth b.frame a l m).contMDiffAt
          (((B.opened _).inter (B.opened _)).mem_nhds ⟨sub h,hV hx⟩)
      have hf : C601.S x (φ ∘ b.coord) := fun l m =>
        (ht.2.2.2 l m).contMDiff.contMDiffAt.comp x
          (b.inverse.contMDiffAt (b.openW.mem_nhds (region_sub _ h)))
      apply ((hs.star.times hf).times hs s t).congr_of_eventuallyEq
      filter_upwards [(P.opened i).mem_nhds h] with y hy
      simp [testFamily,hy,b]
    · have kc : IsCompact (b.param '' tsupport φ) :=
        ht.1.image_of_continuousOn (b.smooth.continuousOn.mono (ht.2.1.trans (inside b)))
      have hn : x ∉ b.param '' tsupport φ := fun hh => h (Set.image_mono ht.2.1 hh)
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [kc.isClosed.isOpen_compl.mem_nhds hn] with y hy
      by_cases he : y ∈ (P.patch i).region
      · have hz : φ (b.coord y) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hh => hy ⟨_,hh,b.right (region_sub _ he)⟩)
        simp [testFamily,he,show φ ((P.patch i).coord y) = 0 from hz]
      simp [testFamily,he]
  · intro y hy v
    by_cases h : y ∈ (P.patch i).region
    · simp only [testFamily,AlternatingMap.constOfIsEmpty_apply,h,↓reduceIte]
      exact BundleConstruction.conjugate_mem (ht.2.2.1 _) (B.group _ _ _ ⟨sub h,hy⟩)
    simp [testFamily,h]
  intro a c y hy v
  by_cases h : y ∈ (P.patch i).region
  · simp only [testFamily,AlternatingMap.constOfIsEmpty_apply,h,↓reduceIte]
    rw [← B.cocycle _ a c y ⟨⟨sub h,hy.1⟩,hy.2⟩,Matrix.conjTranspose_mul]
    simp only [Function.const_apply,mul_assoc,b]
  simp [testFamily,h]

def testSection (i : Fin P.n) {φ : X → Mat r} (ht : GaugeSpaces.Test Ω G φ) :
    forms B 0 := ⟨_,normalized_mem (testFamily_adjoint P i ht)⟩

lemma testSection_value (i : Fin P.n) {φ : X → Mat r} (ht : GaugeSpaces.Test Ω G φ)
    (x : X) (hx : x ∈ Ω) : sample P (testSection P i ht) i x = φ x := by
  have h : (P.patch i).param x ∈ (P.patch i).region := ⟨x,hx,rfl⟩
  have hy := (P.patch i).sub ((P.patch i).forward (inside _ hx))
  simp [sample,val0,testSection,ASD.normalize,hy,testFamily,h,B.diagonal _ _ hy,
    (P.patch i).left (inside _ hx)]

/-- A common approximant for all chart norms, obtained by adding the
pushforwards of the measures on the different source domains. -/
lemma simultaneous_approximation {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hp : p ≠ ⊤) (ν : ι → Measure X) [∀ j, IsFiniteMeasure (ν j)]
    (T : ι → X → X) (hT : ∀ j, AEMeasurable (T j) (ν j))
    (f : X → E) (hf : StronglyMeasurable f)
    (hf' : ∀ j, MemLp (f ∘ T j) p (ν j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : X → E, ContDiff ℝ ∞ u ∧
      ∀ j, eLpNorm ((f - u) ∘ T j) p (ν j) ≤ ENNReal.ofReal ε := by
  classical
  let ρ := fun j => (ν j).map (T j)
  have h (s : Finset ι) : MemLp f p (∑ j ∈ s, ρ j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact MemLp.add_measure ((memLp_map_measure_iff hf.aestronglyMeasurable
        (hT j)).mpr (hf' j)) ih
  have hi : MemLp f p (Measure.sum ρ) := by rw [Measure.sum_fintype]; exact h _
  have : IsFiniteMeasure (Measure.sum ρ) := by
    rw [Measure.sum_fintype]
    unfold ρ
    infer_instance
  obtain ⟨u,_,hu,he⟩ := hi.exist_eLpNorm_sub_le hp Fact.out hε
  refine ⟨u,hu,fun j => ?_⟩
  rw [← eLpNorm_map_measure (hf.sub hu.continuous.stronglyMeasurable).aestronglyMeasurable (hT j)]
  exact (eLpNorm_mono_measure _ (Measure.le_sum ρ j)).trans he

lemma read_regular (z : Data P) (i : Fin P.n) :
    StronglyMeasurable (readData P z i) ∧ MemLp (readData P z i) p μ := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  let f : X → Fin r → Fin r → ℂ := fun x s t => z i s t x
  have h : StronglyMeasurable f := by
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval fun s => Measurable.of_eval fun t =>
      (Lp.stronglyMeasurable (z i s t)).measurable
  have hf : MemLp f p μ := MemLp.of_eval fun s => MemLp.of_eval fun t => Lp.memLp (z i s t)
  have hs := L.continuous.comp_stronglyMeasurable h
  exact ⟨hs,hf.of_le_mul hs.aestronglyMeasurable
    (Eventually.of_forall fun x => L.toContinuousLinearMap.le_opNorm (f x))⟩

lemma lieProjection (G : StructureGroup r) :
    ∃ R : Mat r →L[ℝ] G.lie, ∀ v ∈ G.lie, (R v).val = v := by
  obtain ⟨R,hR⟩ := G.lie.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr G.lie.subtype_injective)
  exact ⟨R.toContinuousLinearMap,fun v hv => congrArg Subtype.val (LinearMap.congr_fun hR ⟨v,hv⟩)⟩

lemma group_bound (G : StructureGroup r) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ G.carrier, ∀ v : Mat r, ‖tᴴ * v * t‖ ≤ K * ‖v‖ := by
  obtain ⟨C,hC⟩ := G.compact.exists_bound_of_continuousOn
    (continuous_id (X := Mat r)).continuousOn
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC _ G.one)
  refine ⟨C * C + 1,by positivity,fun t ht v => ?_⟩
  have e : ‖t‖ ≤ C := hC _ ht
  have e' : ‖tᴴ‖ ≤ C := hC _ (G.inv _ ht)
  calc
    _ ≤ ‖tᴴ * v‖ * ‖t‖ := norm_mul_le _ _
    _ ≤ (‖tᴴ‖ * ‖v‖) * ‖t‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (C * ‖v‖) * C := by gcongr
    _ ≤ _ := by nlinarith [norm_nonneg v]

lemma uniform_entry_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Mat r, ∀ s t, ‖v s t‖ ≤ C * ‖v‖ := by
  let L : Mat r ≃L[ℝ] (Fin r → Fin r → ℂ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  refine ⟨‖L.toContinuousLinearMap‖ + 1,by positivity,fun v s t => ?_⟩
  exact (norm_le_pi_norm (L v s) t).trans ((norm_le_pi_norm (L v) s).trans
    ((L.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))))

omit [Fact (1 ≤ p)] in
lemma entry_distance {D : Set X} (hd : MeasurableSet D) (hD : D ⊆ Ω)
    (u v : DomainLp ℂ Ω p) {E : Type} [NormedAddCommGroup E] (e : X → E)
    {K ε : ℝ} (hk : 0 < K) (hε : 0 < ε)
    (he : eLpNorm e p (volume.restrict D) ≤ ENNReal.ofReal (ε / K))
    (bound : ∀ᵐ x ∂volume.restrict D, ‖u x - v x‖ ≤ K * ‖e x‖)
    (off : ∀ᵐ x ∂μ, x ∉ D → u x = v x) :
    dist u v ≤ ε := by
  have hb : ∀ᵐ x ∂μ, ‖((u : X → ℂ) - (v : X → ℂ)) x‖ ≤ K * ‖D.indicator e x‖ := by
    have ht : ∀ᵐ x ∂μ, x ∈ D → ‖u x - v x‖ ≤ K * ‖e x‖ := by
      rw [← ae_restrict_iff' hd, Measure.restrict_restrict_of_subset hD]
      exact bound
    filter_upwards [ht,off] with x hx ho
    by_cases h : x ∈ D
    · simpa only [Pi.sub_apply,Set.indicator_of_mem h] using hx h
    simp [h,ho h]
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((Lp.stronglyMeasurable u).sub (Lp.stronglyMeasurable v)).aestronglyMeasurable hb p
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hd.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hD] at h
  rw [Lp.dist_def]
  apply (ENNReal.le_ofReal_iff_toReal_le ((Lp.memLp u).sub (Lp.memLp v)).eLpNorm_ne_top hε.le).mp
  refine h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  rw [← ENNReal.ofReal_mul hk.le,mul_div_cancel₀ _ hk.ne']

open private change_smooth changeMap dom_open coord_mem from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBundleAtlas
open private cutoff_exists localScalar from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint

lemma data_transport {a : Forms P} {z : Data P} (ht : Target P g a z) (i j : Fin P.n) :
    ∀ᵐ x ∂volume.restrict (domain (P.patch i) (P.patch j)),
      let t := transition (P.patch i) (P.patch j) x
      let y := changeMap (P.patch i) (P.patch j) x
      t ∈ G.carrier ∧ readData P z i y ∈ G.lie ∧
        readData P z i y = t * readData P z j x * tᴴ ∧
        readData P z j x = tᴴ * readData P z i y * t := by
  apply ae_restrict_of_ae_restrict_of_subset
    (show domain (P.patch i) (P.patch j) ⊆ ⋃ d ∈ P.pieces i j, (d.V : Set X)
      from fun x hx => by
        obtain ⟨d,hd,hx⟩ := P.covers i j x hx
        exact Set.mem_iUnion₂.mpr ⟨d,hd,hx⟩)
  apply (ae_restrict_biUnion_iff _ (P.countable i j) _).mpr
  intro d hd
  have rep := P.valid i j d hd
  filter_upwards [rep.2.2,ht.2.1 i j d hd,d.group,ae_restrict_mem d.V.isOpen.measurableSet,
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (ht.1 i))] with x he h hx hv hl
  dsimp only
  rw [← he.1,show changeMap (P.patch i) (P.patch j) x = d.c.toFun x from (rep.2.1 hv).symm]
  refine ⟨hx,hl,?_,?_⟩
  · rw [← h,mul_assoc,(G.unitary _ hx).2,mul_one]
  rw [mul_assoc,h,← mul_assoc,(G.unitary _ hx).1,one_mul]

lemma approx_chart (hp : p ≠ ⊤) {a : Forms P} {z : Data P} (ht : Target P g a z)
    (i : Fin P.n) {ε : ℝ} (he : 0 < ε) :
    ∃ u : X → G.lie, ContDiff ℝ ∞ u ∧ ∀ j,
      eLpNorm ((readData P z i - fun y => (u y).val) ∘ changeMap (P.patch i) (P.patch j)) p
        (volume.restrict (domain (P.patch i) (P.patch j))) ≤ ENNReal.ofReal ε := by
  let ν := fun j => volume.restrict (domain (P.patch i) (P.patch j))
  let T := fun j => changeMap (P.patch i) (P.patch j)
  have hn (j) : IsFiniteMeasure (ν j) := isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono (Set.inter_subset_left))
      (Metric.isBounded_ball (x := (0 : X)) (r := 1)).measure_lt_top).ne
  have hT (j) : AEMeasurable (T j) (ν j) :=
    (change_smooth _ _).continuousOn.aemeasurable (dom_open _ _).measurableSet
  obtain ⟨R,hR⟩ := lieProjection G
  obtain ⟨K,_,hK⟩ := group_bound G
  let f := R ∘ readData P z i
  have hf : StronglyMeasurable f := R.continuous.comp_stronglyMeasurable (read_regular P z i).1
  have h (j) : MemLp (f ∘ T j) p (ν j) := by
    have hj : MemLp (readData P z j) p (ν j) :=
      (read_regular P z j).2.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    apply hj.of_le_mul (c := ‖R‖ * K) (hf.aestronglyMeasurable.comp_aemeasurable (hT j))
    filter_upwards [data_transport P ht i j] with x hx
    rw [mul_assoc]
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    let t := transition (P.patch i) (P.patch j) x
    change ‖readData P z i (changeMap _ _ _)‖ ≤ _
    rw [hx.2.2.1]
    simpa only [Matrix.conjTranspose_conjTranspose] using hK tᴴ (G.inv t hx.1) (readData P z j x)
  obtain ⟨u,hu,eu⟩ := simultaneous_approximation hp ν T hT f hf h he
  refine ⟨u,hu,fun j => ?_⟩
  refine le_trans (le_of_eq ?_) (eu j)
  refine eLpNorm_congr_norm_ae ?_ ?_ ?_
  · exact ((read_regular P z i).1.sub (G.lie.subtypeL.continuous.comp hu.continuous).stronglyMeasurable).aestronglyMeasurable.comp_aemeasurable (hT j)
  · exact (hf.sub hu.continuous.stronglyMeasurable).aestronglyMeasurable.comp_aemeasurable (hT j)
  filter_upwards [data_transport P ht i j] with x hx
  change ‖readData P z i (T j x) - (u (T j x)).val‖ =
    ‖(R (readData P z i (T j x))).val - (u (T j x)).val‖
  rw [hR _ hx.2.1]

lemma localized_section (hc : Closed M) (i : Fin P.n)
    {c : M → ℝ} (h : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ c) (hs : tsupport c ⊆ (P.patch i).region)
    (u : X → G.lie) (hu : ContDiff ℝ ∞ u) :
    ∃ v : forms B 0, ∀ j x, x ∈ Ω →
      let t := transition (P.patch i) (P.patch j) x
      let y := changeMap (P.patch i) (P.patch j) x
      sample P v j x = c ((P.patch j).param x) • (tᴴ * (u y).val * t) := by
  obtain ⟨w,hw,kw,sw,ew⟩ := cutoff_exists P hc i h hs
  let φ : X → Mat r := fun x => w x • (u x).val
  have sub : tsupport φ ⊆ tsupport w := by
    apply closure_mono
    intro x hx he
    exact hx (by simp [φ,he])
  have ht : GaugeSpaces.Test Ω G φ := by
    refine ⟨kw.mono ?_,sub.trans sw,fun x => G.lie.smul_mem _ (u x).property,fun s t => ?_⟩
    · intro x hx he
      exact hx (by simp [φ,he])
    exact hw.smul (((Matrix.entryLinearMap ℝ ℂ s t).toContinuousLinearMap.contDiff.comp
      G.lie.subtypeL.contDiff).comp hu)
  refine ⟨testSection P i ht,fun j x hx => ?_⟩
  have hy := (P.patch j).sub ((P.patch j).forward (inside _ hx))
  simp only [sample,val0,testSection,ASD.normalize,hy,↓reduceIte,testFamily,
    AlternatingMap.constOfIsEmpty_apply,Function.const_apply,transition,changeMap,Function.comp_apply]
  split
  · next hmem =>
      have e : w ((P.patch i).coord ((P.patch j).param x)) = c ((P.patch j).param x) := by
        rw [ew (coord_mem _ hmem)]
        exact congrArg c ((P.patch i).right (region_sub _ hmem))
      simp [φ,e]
  · next hn =>
      rw [image_eq_zero_of_notMem_tsupport (show (P.patch j).param x ∉ tsupport c from
        fun ht => hn (hs ht)),zero_smul]

lemma localized_data (z : Data P) {c : M → ℝ}
    (h : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ c) (hc : ∀ x, ‖c x‖ ≤ 1) :
    ∃ w : Data P, ∀ j s t, ∀ᵐ x ∂μ,
      w j s t x = c ((P.patch j).param x) • z j s t x := by
  have hmem (j : Fin P.n) (s t : Fin r) :
      MemLp (fun x => c ((P.patch j).param x) • z j s t x) p μ := by
    have he : AEStronglyMeasurable (c ∘ (P.patch j).param) μ := (h.continuous.comp_continuousOn ((P.patch j).smooth.continuousOn.mono
      (inside _))).aestronglyMeasurable Ω.isOpen.measurableSet
    refine (Lp.memLp (z j s t)).of_le (he.smul (Lp.stronglyMeasurable (z j s t)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc _)
  exact ⟨fun j s t => (hmem j s t).toLp _,fun j s t => (hmem j s t).coeFn_toLp⟩

lemma localized_approximation (hc : Closed M) (hp : p ≠ ⊤)
    {a : Forms P} {z : Data P} (ht : Target P g a z)
    (i : Fin P.n) {c : M → ℝ} (h : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ c)
    (hs : tsupport c ⊆ (P.patch i).region) (hb : ∀ x, ‖c x‖ ≤ 1)
    (w : Data P) (hw : ∀ j s t, ∀ᵐ x ∂μ, w j s t x = c ((P.patch j).param x) • z j s t x) :
    w ∈ closure (Set.range (restriction P)) := by
  apply (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2
  intro ε he
  obtain ⟨C,hC,bC⟩ := uniform_entry_bound r
  obtain ⟨K,hK,bK⟩ := group_bound G
  obtain ⟨u,hu,eu⟩ := approx_chart P hp ht i (show 0 < ε / (C * K) by positivity)
  obtain ⟨v,hv⟩ := localized_section P hc i h hs u hu
  refine ⟨_,⟨v,rfl⟩,?_⟩
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg he.le).mpr fun j =>
    (pi_norm_le_iff_of_nonneg he.le).mpr fun s =>
    (pi_norm_le_iff_of_nonneg he.le).mpr fun t => ?_
  change ‖w j s t - restriction P v j s t‖ ≤ ε
  rw [← dist_eq_norm]
  apply entry_distance (dom_open _ _).measurableSet Set.inter_subset_left _ _ _
    (mul_pos hC hK) he (eu j)
  · filter_upwards [data_transport P ht i j,
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hw j s t),
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (read_smoothData P v j),
      ae_restrict_mem (dom_open (P.patch i) (P.patch j)).measurableSet] with x hx hwx hvx hd
    let T := transition (P.patch i) (P.patch j) x
    let y := changeMap (P.patch i) (P.patch j) x
    let m := readData P z i y - (u y).val
    have e : w j s t x - restriction P v j s t x =
        (c ((P.patch j).param x) • (Tᴴ * m * T)) s t := by
      have eq := congrArg (fun M : Mat r => M s t) (hvx.trans (hv j x hd.1))
      change restriction P v j s t x = (c ((P.patch j).param x) • (Tᴴ * (u y).val * T)) s t at eq
      rw [eq,hwx]
      change c _ • (readData P z j x s t) - _ = _
      rw [hx.2.2.2]
      simp only [m,T,y,mul_sub,sub_mul,smul_sub,Matrix.sub_apply,Matrix.smul_apply]
    rw [e, mul_assoc C K]
    refine (bC _ s t).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (bK T hx.1 m)
  · filter_upwards [hw j s t,read_smoothData P v j,ae_restrict_mem Ω.isOpen.measurableSet]
      with x ew ev hx hn
    have hz : c ((P.patch j).param x) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn ⟨hx,hs h⟩)
    have eq := congrArg (fun M : Mat r => M s t) (ev.trans (hv j x hx))
    rw [ew,hz,zero_smul]
    simp only [hz,zero_smul] at eq
    exact eq.symm

theorem smooth_dense (hc : Closed M) (hp : p ≠ ⊤)
    {a : Forms P} {z : Data P} (ht : Target P g a z) :
    z ∈ closure (Set.range (restriction P)) := by
  let := hc.1
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun i => (P.patch i).region) P.opened (fun x _ => Set.mem_iUnion.mpr (P.cover x))
  have hb (i) (x) : ‖χ i x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (χ.nonneg i x)]
    exact χ.le_one i x
  choose w hw using fun i => localized_data P z (χ i).contMDiff (hb i)
  have e : ∑ i, w i = z := by
    funext j s t
    simp only [Finset.sum_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => w i j s t),
      ae_all_iff.mpr fun i => hw i j s t] with x he hx
    have eq : ∑ i, χ i ((P.patch j).param x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one
        (Set.mem_univ ((P.patch j).param x))
    simp only [he,hx,← Finset.sum_smul,eq,one_smul]
  rw [← e]
  exact (LinearMap.range (restriction P)).topologicalClosure.sum_mem fun i _ =>
    localized_approximation P hc hp ht i (χ i).contMDiff (hχ i) (hb i) (w i) (hw i)

open Geometry

def chartJac {n : ℕ} (T : X →L[ℝ] (Fin n → ℝ)) : Matrix (Fin n) I ℝ :=
  Matrix.of fun s t => T (coordinateVector 4 t) s

lemma chartChange {n : ℕ} (dim : n = 4) {U : Set X} (hu : MeasurableSet U)
    (f : X → Fin n → ℝ) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (inj : Set.InjOn f U)
    (m : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (F : (Fin n → ℝ) → ℝ) :
    (∫ y in f '' U, F y * Real.sqrt (m y).det) =
      ∫ x in U, F (f x) * Real.sqrt
        ((chartJac (fderiv ℝ f x))ᵀ * m (f x) * chartJac (fderiv ℝ f x)).det := by
  subst n
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  let k := e ∘ f
  have h (x) (hx : x ∈ U) : HasFDerivWithinAt k (e.toContinuousLinearMap.comp (fderiv ℝ f x)) U x :=
    (e.hasFDerivAt.comp x (hf x hx).hasFDerivAt).hasFDerivWithinAt
  have hi : Set.InjOn k U := fun _ hx _ hy he => inj hx hy (e.injective he)
  let r := (MeasurableEquiv.toLp 2 (I → ℝ)).symm
  have eq : f '' U = r '' (k '' U) := by rw [Set.image_image]; rfl
  rw [eq,(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp I).setIntegral_image_emb
    r.measurableEmbedding,integral_image_eq_integral_abs_det_fderiv_smul volume hu h hi]
  apply setIntegral_congr_fun hu
  intro x _
  have he : chartJac (fderiv ℝ f x) =
      LinearMap.toMatrix (EuclideanSpace.basisFun I ℝ).toBasis
        (EuclideanSpace.basisFun I ℝ).toBasis (e.toContinuousLinearMap.comp (fderiv ℝ f x)).toLinearMap := by
    ext s t
    simp [chartJac,LinearMap.toMatrix_apply,coordinateVector,e]
  change _ * (F (f x) * Real.sqrt (m (f x)).det) = _
  dsimp only
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm,← sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,he,LinearMap.det_toMatrix]
  ring

lemma metricExpansion {y : M} (g : RiemannianMetric M)
    (b : Fin M.dim → Tangent M y) (v : I → Tangent M y)
    (J : Matrix (Fin M.dim) I ℝ) (h : ∀ k, v k = ∑ l, J l k • b l) :
    Matrix.of (fun j k => g.g y (v j) (v k)) =
      Jᵀ * Matrix.of (fun j k => g.g y (b j) (b k)) * J := by
  ext i j
  simp only [Matrix.of_apply,h,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma chart_expansion (b : Patch B) (a : M) (x : X) (hx : x ∈ b.D)
    (ha : b.param x ∈ (extChartAt M.model a).source) :
    let f := (extChartAt M.model a) ∘ b.param
    DifferentiableAt ℝ f x ∧ ∀ k,
      mfderiv 𝓘(ℝ,X) M.model b.param x (coordinateVector 4 k) =
      ∑ l, chartJac (fderiv ℝ f x) l k • chartFrame a (b.param x) l := by
  have hd := (b.smooth.contMDiffAt (b.openD.mem_nhds hx)).mdifferentiableAt (by simp)
  have he := ha
  rw [extChartAt_source] at he
  have hf := mdifferentiableAt_extChartAt (I := M.model) he
  refine ⟨(hf.comp x hd).differentiableAt,fun k => ?_⟩
  have h := mfderiv_comp x hf hd
  rw [mfderiv_eq_fderiv] at h
  simp only [chartFrame,Geometry.extend,components,mfderiv_extChartAt_self,
    ← map_smul,← map_sum]
  symm
  apply (isInvertible_mfderiv_extChartAt ha).inverse_apply_eq.mpr
  refine Eq.trans ?_ (DFunLike.congr_fun h (coordinateVector 4 k))
  exact (Pi.basisFun ℝ (Fin M.dim)).sum_repr
    (fderiv ℝ ((extChartAt M.model a) ∘ b.param) x (coordinateVector 4 k))

private lemma inter_preimage {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
    {s : Set E} {t : Set F} {f : E → F}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hf : ContinuousOn f s) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨x,_⟩ := h
    have hm := hs.inter ((hf.measurable_piecewise
      (continuousOn_const (c := f x)) hs) ht)
    convert hm using 1
    ext y
    by_cases hy : y ∈ s <;> simp [hy]
  simp [Set.not_nonempty_iff_eq_empty.mp h]

lemma patch_integral (dim : M.dim = 4) (g : RiemannianMetric M) (R : ChartPartition M)
    (i : Fin P.n) (F : M → ℝ) (hs : ∀ y, y ∉ (P.patch i).region → F y = 0)
    (hi : IntegrableOn (fun x => F ((P.patch i).param x) * Real.sqrt (metric P g i x).det) Ω) :
    Gauge.integral g R F =
      ∫ x in (Ω : Set X), F ((P.patch i).param x) * Real.sqrt (metric P g i x).det := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let b := P.patch i
  let U (j : R.indices) := (Ω : Set X) ∩ b.param ⁻¹' R.piece j
  have hin : (Ω : Set X) ⊆ b.D := Metric.ball_subset_closedBall.trans b.large
  have hm (j) : MeasurableSet (U j) :=
    inter_preimage Ω.isOpen.measurableSet (R.borel j) (b.smooth.continuousOn.mono hin)
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro j k h
    exact Set.disjoint_left.mpr fun _ hj hk => Set.disjoint_left.mp (R.disjoint h) hj.2 hk.2
  have hc : ⋃ j, U j = (Ω : Set X) := by
    simp only [U,← Set.inter_iUnion,← Set.preimage_iUnion,R.covers,Set.preimage_univ,Set.inter_univ]
  have sum := integral_iUnion hm hd (show IntegrableOn
      (fun x => F (b.param x) * Real.sqrt (metric P g i x).det) (⋃ j, U j) by rwa [hc])
  rw [hc] at sum
  refine Eq.trans ?_ sum.symm
  unfold Gauge.integral
  apply tsum_congr
  intro j
  let a := R.center j
  let e := extChartAt M.model a
  let f : X → Geometry.Model M := e ∘ b.param
  let m (y : Geometry.Model M) := Matrix.of fun l k => g.g (e.symm y)
    (chartFrame a (e.symm y) l) (chartFrame a (e.symm y) k)
  let H := fun y => F (e.symm y) * Real.sqrt (m y).det
  have hu : f '' U j ⊆ e '' R.piece j := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hx.2,rfl⟩
  have eq : (∫ y in f '' U j, H y) = ∫ y in e '' R.piece j, H y := by
    have mb : MeasurableSet (e '' R.piece j) := by
      rw [e.image_eq_target_inter_inv_preimage (R.subordinate j)]
      refine inter_preimage ?_ (R.borel j) (continuousOn_extChartAt_symm a)
      unfold e
      rw [extChartAt_target]
      exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
        M.model.isClosed_range.measurableSet
    have h : ∀ᵐ y ∂volume.restrict (e '' R.piece j), y ∉ f '' U j → H y = 0 := by
      filter_upwards [ae_restrict_mem mb] with y hy hn
      obtain ⟨z,hz,rfl⟩ := hy
      have hnr : z ∉ b.region := by
        rintro ⟨x,hx,rfl⟩
        exact hn ⟨x,⟨hx,hz⟩,rfl⟩
      unfold H
      rw [e.left_inv (R.subordinate j hz),hs z hnr,zero_mul]
    simpa only [Measure.restrict_restrict_of_subset hu] using
      setIntegral_eq_integral_of_ae_compl_eq_zero h
  have inj : Set.InjOn f (U j) := fun _ hx _ hy h =>
    b.left.injOn (hin hx.1) (hin hy.1)
      (e.injOn (R.subordinate j hx.2) (R.subordinate j hy.2) h)
  have h (x) (hx : x ∈ U j) := chart_expansion b a x (hin hx.1) (R.subordinate j hx.2)
  refine eq.symm.trans ((chartChange dim (hm j) f (fun x hx => (h x hx).1) inj m
    (F ∘ e.symm)).trans ?_)
  apply setIntegral_congr_fun (hm j)
  intro x hx
  have he : e.symm (f x) = b.param x := e.left_inv (R.subordinate j hx.2)
  dsimp only [Function.comp_apply,m]
  rw [he,← metricExpansion g _ _ _ (h x hx).2]
  rfl

lemma contraction_in_dim {n : ℕ} (dim : n = 4) (G : StructureGroup r)
    (m : Matrix (Fin n) (Fin n) ℝ) (N : Matrix I I ℝ) (J : Matrix (Fin n) I ℝ)
    (hn : N.PosDef) (he : N = Jᵀ * m * J) (v w : Fin n → Mat r) :
    (∑ j, ∑ k, N⁻¹ j k * G.inner (∑ l, J l j • v l) (∑ t, J t k • w t)) =
    ∑ l, ∑ t, m⁻¹ l t * G.inner (v l) (w t) := by
  subst n
  exact contraction_change G hn he v w

def paired {k : ℕ} (g : RiemannianMetric M) (u v : forms B k) (x : M) : ℝ :=
  formPair g (fun a b => G.inner a b) (u.val x) (v.val x) x

lemma pair_in_patch (dim : M.dim = 4) (u v : forms B 1) (i : Fin P.n)
    (x : X) (hx : x ∈ Ω) (hp : (metric P g i x).PosDef) :
    paired g u v ((P.patch i).param x) =
      ∑ j, ∑ k, (metric P g i x)⁻¹ j k *
        G.inner (localCoefficient v.val (P.patch i) j x)
          (localCoefficient u.val (P.patch i) k x) := by
  let b := P.patch i
  let y := b.param x
  let w := fun j => mfderiv 𝓘(ℝ,X) M.model b.param x (coordinateVector 4 j)
  let J := chartJac (fderiv ℝ ((extChartAt M.model y) ∘ b.param) x)
  have hw (k) : w k = ∑ l, J l k • basis y l := by
    simpa only [y,chartFrame,C601.ext_self] using
      (chart_expansion b y x (inside _ hx) (mem_extChartAt_source y)).2 k
  have h := b.sub (b.forward (inside b hx))
  have ht (s t : Tangent M y) :
      G.inner (part (u.val y) y t) (part (v.val y) y s) =
      G.inner (part (v.val b.frame) y s) (part (u.val b.frame) y t) := by
    unfold part
    rw [u.property.1.2 b.frame y y ⟨h,B.covers y⟩,v.property.1.2 b.frame y y ⟨h,B.covers y⟩,
      G.invariant _ (B.group _ _ _ ⟨h,B.covers y⟩) _ ((u.property.1.1 _).2 _ h _)
        _ ((v.property.1.1 _).2 _ h _)]
    exact G.symm _ ((u.property.1.1 _).2 _ h _) _ ((v.property.1.1 _).2 _ h _)
  unfold paired
  rw [pair1_eq,← TensorCalculus.trace_swap]
  let L := C601.L (v.val b.frame) y
  let H := C601.L (u.val b.frame) y
  have eq : metric P g i x = Jᵀ * gram g y (basis y) * J :=
    metricExpansion g (basis y) w J hw
  refine Eq.trans ?_ (Eq.trans (contraction_in_dim dim G _ _ J hp eq
    (fun l => L (basis y l)) (fun l => H (basis y l))).symm ?_)
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      congrArg (_ * ·) (ht (basis y j) (basis y k))
  · change _ = ∑ j, ∑ k, (metric P g i x)⁻¹ j k * G.inner (L (w j)) (H (w k))
    simp only [hw,map_sum,map_smul]

lemma pair_zero_patch (u v : forms B 0) (i : Fin P.n) (x : X) (hx : x ∈ Ω) :
    paired g u v ((P.patch i).param x) =
      G.inner (sample P v i x) (sample P u i x) := by
  let b := P.patch i
  let y := b.param x
  have h := b.sub (b.forward (inside b hx))
  unfold paired
  rw [pair0_eq,val0_change u b.frame y h,val0_change v b.frame y h]
  have hu := (u.property.1.1 b.frame).2 y h Fin.elim0
  have hv := (v.property.1.1 b.frame).2 y h Fin.elim0
  exact (G.invariant _ (B.group b.frame y y ⟨h,B.covers y⟩) _ hu _ hv).trans (G.symm _ hu _ hv)

lemma test_vanishes (hA : PrincipalConnection B A) (i : Fin P.n)
    {φ : X → Mat r} (ht : GaugeSpaces.Test Ω G φ)
    (y : M) (hy : y ∉ (P.patch i).region) :
    (testSection P i ht).val y y = 0 ∧ (grad hA (testSection P i ht)).val y y = 0 := by
  let b := P.patch i
  let u := testSection P i ht
  have kc : IsCompact (b.param '' tsupport φ) :=
    ht.1.image_of_continuousOn (b.smooth.continuousOn.mono (ht.2.1.trans (inside b)))
  have hn : y ∉ b.param '' tsupport φ := fun hh => hy (Set.image_mono ht.2.1 hh)
  have h : val0 (u.val y) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [kc.isClosed.isOpen_compl.mem_nhds hn,
      (B.opened y).mem_nhds (B.covers y)] with z hz hzy
    by_cases he : z ∈ (P.patch i).region
    · have hz' : φ (b.coord z) = 0 := image_eq_zero_of_notMem_tsupport
        (fun hh => hz ⟨_,hh,b.right (region_sub _ he)⟩)
      simp [u,val0,testSection,ASD.normalize,hzy,testFamily,he,
        show φ ((P.patch i).coord z) = 0 from hz']
    simp [u,val0,testSection,ASD.normalize,hzy,testFamily,he]
  have e : val0 (u.val y) y = 0 := h.eq_of_nhds
  have hd (v : Tangent M y) : diff (val0 (u.val y)) y v = 0 := by
    ext s t
    have eh : (fun z => val0 (u.val y) z s t) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      h.mono fun _ eq => congrArg (fun m : Mat r => m s t) eq
    simp only [diff,Matrix.of_apply,eh.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℂ)),
      mfderiv_const,ContinuousLinearMap.comp_apply,zero_apply,map_zero,id_eq,Matrix.zero_apply]
  constructor
  · exact AlternatingMap.ext fun v => (zero_eval (u.val y) v).trans e
  apply AlternatingMap.ext
  intro v
  change (grad hA u).val y y v = _
  simp only [grad,LinearMap.coe_mk,AddHom.coe_mk,ASD.normalize,B.covers y,↓reduceIte]
  change diff (val0 (u.val y)) y (v 0) +
    (part (A y) y (v 0) * val0 (u.val y) y - val0 (u.val y) y * part (A y) y (v 0)) = 0
  simp [hd,e]

lemma test_cov {a : Forms P} (ha : Background P A a) (hA : PrincipalConnection B A)
    (i : Fin P.n) {φ : X → Mat r} (ht : GaugeSpaces.Test Ω G φ) (k : I) :
    ∀ᵐ x ∂μ, localCoefficient (grad hA (testSection P i ht)).val (P.patch i) k x =
      covTest (a i) φ k x := by
  let u := testSection P i ht
  filter_upwards [lifted_cov P ha hA u i k,lifted_value P u i,
    ae_all_iff.mpr fun s => ae_all_iff.mpr ((sample_lift P u).choose_spec.2 i k s),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hc hv hd hx
  rw [← hc]
  unfold cov covTest
  rw [hv,testSection_value P i ht x hx]
  congr 1
  ext s t
  have he : (fun z => sample P u i z s t) =ᶠ[𝓝 x] fun z => φ z s t := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with z hz
    exact congrArg (fun m : Mat r => m s t) (testSection_value P i ht z hz)
  refine (hd s t).trans ?_
  rw [he.fderiv_eq]
  simp [dTest,coordinateVector]

open private partition from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDVolume

lemma smooth_weak (hc : Closed M) (dim : M.dim = 4) (hA : PrincipalConnection B A)
    {a : Forms P} (ha : Background P A a)
    (hm : ∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D)
    (hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef) :
    SmoothWeak P g hA a := by
  intro v b hb i φ ht
  obtain ⟨R⟩ := partition hc
  let u := testSection P i ht
  let w := grad hA v
  let z := codiff g hA w
  let F := paired g (grad hA u) w
  let H := paired g u z
  let J (f : M → ℝ) := fun x => f ((P.patch i).param x) * Real.sqrt (metric P g i x).det
  have integ (f : M → ℝ) (hf : Continuous f) : IntegrableOn (J f) Ω :=
    ((((hf.comp_continuousOn (P.patch i).smooth.continuousOn).mul
      (det_regular _ (hm i)).continuousOn.sqrt).mono (P.patch i).large).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hi := integ F (contMDiffOn_univ.mp (pair1_smooth g (grad hA u) w)).continuous
  have hj := integ H (contMDiffOn_univ.mp (pair0_smooth g u z)).continuous
  have hf (y : M) (hy : y ∉ (P.patch i).region) : F y = 0 := by
    have e : (grad hA u).val y y = 0 := (test_vanishes P hA i ht y hy).2
    simp [F,paired,formPair,e]
  have hh (y : M) (hy : y ∉ (P.patch i).region) : H y = 0 := by
    have e : u.val y y = 0 := (test_vanishes P hA i ht y hy).1
    simp [H,paired,formPair,e]
  have eq : (∫ x, J F x ∂μ) = ∫ x, J H x ∂μ :=
    (patch_integral P dim g R i F hf hi).symm.trans
      ((grad_adjoint hc g hA R u w).trans (patch_integral P dim g R i H hh hj))
  suffices aux : ∀ f : X → ℝ, (∀ᵐ x ∂μ, f x = J F x - J H x) → vanishes Ω f by
    apply aux
    filter_upwards [ae_all_iff.mpr (hb i),ae_all_iff.mpr (test_cov P ha hA i ht),
      read_smoothData P z i,ae_restrict_mem Ω.isOpen.measurableSet] with x eb ec ez hx
    change Real.sqrt (metric P g i x).det * ((∑ j, ∑ k, (metric P g i x)⁻¹ j k *
      G.inner (value (b i j) x) (covTest (a i) φ k x)) - G.inner (readData P (smoothData P z) i x) (φ x)) = _
    dsimp only [J,F,H]
    rw [pair_in_patch P dim _ _ i x hx (hp i (inside _ hx)),pair_zero_patch P _ _ i x hx,ez]
    simp only [u,w,ec,eb,testSection_value P i ht x hx]
    ring
  intro f he
  refine ⟨(hi.sub hj).congr (Filter.EventuallyEq.symm he),?_⟩
  exact (integral_congr_ae he).trans ((integral_sub hi hj).trans (sub_eq_zero.mpr eq))

theorem laplacian_dense : laplacianDenseStatement := by
  intro M hc r G B g o dim A asd q hq1 hq h4 P a ha hm hp C Y _ cy _ hy L _ hl S hs D hd
  exact density_of_smooth_bridges hc asd hq h4 P a ha hm hp C Y cy hy L hl S hs D hd
    (fun _ ht => smooth_dense P hc ENNReal.coe_ne_top ht)
    (smooth_weak P hc dim asd.1 ha hm hp)

end IndexGeometry.GEO12.ASDSlice
