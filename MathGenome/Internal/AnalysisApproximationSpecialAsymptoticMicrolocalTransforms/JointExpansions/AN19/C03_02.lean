import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateAmplitude
import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import Mathlib.Data.Matrix.Block
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseRecursion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseClassicalLocal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseTensorTests
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InverseProductExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseProductExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MicroIdeal
noncomputable section
open Filter Topology
namespace JointExpansions.AN19.MicrolocalInverse
open BundleCalculus Bookkeeping InverseRecursion

variable {n q : ℕ} {A : SmoothAtlas n} {D : FrameBundle A q}

/-- The ideal estimate applies to every product witness of the right type,
independently of the construction of the product. -/
theorem smoothProduct {r s : ℕ} {B : FrameBundle A r} {R : FrameBundle A s}
    (prod : MicroIdeal.Expected.product) (smooth : MicroIdeal.Expected.smoothing)
    {K : BundleKernel B R} {L : BundleKernel D B} {M : BundleKernel D R}
    {m l t : ℝ} (hk : Proper m K) (hl : Proper l L)
    (hm : Product K L M) (hp : IsBundlePsi t M)
    (h : ∀ w, BundleRapidAt K w ∨ BundleRapidAt L w) : Smooth M := by
  refine smooth hp (Set.eq_empty_iff_forall_notMem.mpr ?_)
  intro w hw
  obtain ⟨h₁,h₂⟩ := prod hk hl hm hw
  exact (h w).elim h₁ h₂

theorem smoothingProducts_of_rapid
    (prod : MicroIdeal.Expected.product) (smooth : MicroIdeal.Expected.smoothing)
    {G : Set (PuncturedCotangent A)} {K : BundleKernel D D} {m : ℝ}
    (hk : Proper m K) (hr : ∀ w ∈ G, BundleRapidAt K w)
    (left : ∀ {r : ℕ} {F : FrameBundle A r} {l : ℝ} (T : BundleKernel D F),
      Proper l T → ∃ M, Product T K M ∧ IsBundlePsi (l+m) M)
    (right : ∀ {r : ℕ} {F : FrameBundle A r} {l : ℝ} (T : BundleKernel F D),
      Proper l T → ∃ M, Product K T M ∧ IsBundlePsi (m+l) M) :
    SmoothingProducts G K := by
  intro r F l
  constructor
  · intro T ht hG
    obtain ⟨M,hm,hp⟩ := left T ht
    refine ⟨M,hm,smoothProduct prod smooth ht hk hm hp ?_⟩
    intro w
    exact or_iff_not_imp_left.mpr (fun h => hr w (hG h))
  · intro T ht hG
    obtain ⟨M,hm,hp⟩ := right T ht
    refine ⟨M,hm,smoothProduct prod smooth hk ht hm hp ?_⟩
    intro w
    exact or_iff_not_imp_right.mpr (fun h => hr w (hG h))

variable {U : Set (E n)} {m : ℝ} {a b : Mat n q q} {z : E n × E n}

def direction (z : E n × E n) := (z.1, ‖z.2‖⁻¹ • z.2)

lemma direction_unit (hz : z.2 ≠ 0) : ‖(direction z).2‖ = 1 := by
  simp [direction, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

lemma direction_scale (z : E n × E n) {t : ℝ} (ht : 0 < t) :
    direction (z.1, t • z.2) = direction z := by
  simp [direction, norm_smul, abs_of_pos ht, smul_smul, ht.ne']

theorem ellipticPatch (hu : IsOpen U) (he : MatrixEllipticAt U m a z) :
    ∃ G S, ConicNeighborhood U z G ∧ Patch U m a S ∧ ∀ w ∈ G, direction w ∈ S := by
  obtain ⟨ha,H,⟨hH,hz⟩,hc⟩ := he
  obtain ⟨_,hn,hs⟩ := hH.2 z hz
  have hd : direction z ∈ H := hs _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hH.1.mem_nhds hd)
  let S := Metric.closedBall (direction z) r ∩ {w : E n × E n | ‖w.2‖ = 1}
  let G := H ∩ direction ⁻¹' Metric.ball (direction z) r
  have ho : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hne := (hH.2 w hw.1).2.1
    have hdw : ContinuousAt direction w :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀
        (norm_ne_zero_iff.mpr hne)).smul continuousAt_snd)
    exact inter_mem (hH.1.mem_nhds hw.1) (hdw (Metric.isOpen_ball.mem_nhds hw.2))
  refine ⟨G,S,⟨⟨ho,?_⟩,hz,Metric.mem_ball_self hr⟩,?_,?_⟩
  · intro w hw
    obtain ⟨hu',hn',hs'⟩ := hH.2 w hw.1
    refine ⟨hu',hn',fun t ht => ⟨hs' t ht,?_⟩⟩
    exact Set.mem_preimage.mpr (by rw [direction_scale w ht]; exact hw.2)
  · exact ⟨hu,ha,(isCompact_closedBall _ _).inter_right
      (isClosed_eq continuous_snd.norm continuous_const),fun _ hw => hw.2,
      H,hH,fun _ hw => hsub hw.1,hc⟩
  · exact fun w hw => ⟨Metric.ball_subset_closedBall hw.2,
      direction_unit (hH.2 w hw.1).2.1⟩

open private addBd congrBd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

/-- A true composition error differs from the truncated error by an
order -N symbol. Transfer the germ estimates to all conic seminorms. -/
theorem rapidError {G S : Set (E n × E n)} (hg : OpenCone U G)
    (hs : ∀ w ∈ G, direction w ∈ S) (hp : ProductEstimate U S a b)
    (i j : Fin q) {f : Sym n} (hf : IsSymbol U 0 f)
    (hr : ∀ N : ℕ, 1 ≤ N → IsSymbol U (-(N : ℝ))
      (f - fun w => (productSum a b N - 1) w i j)) :
    RapidOnCone U G f := by
  refine ⟨⟨0,hf⟩,hg,?_⟩
  intro s _ K D hK _ hD hsub α β
  rcases D.eq_empty_or_nonempty with h|⟨ω₀,hω₀⟩
  · subst D
    exact ⟨0,le_rfl,fun _ _ _ h => False.elim h⟩
  have hku : K ⊆ U := fun x hx => (hg.2 (x,ω₀) (hsub ⟨hx,hω₀⟩)).1
  obtain ⟨k,hk⟩ := exists_nat_gt (-s)
  let N := k + 1
  have hn : 1 ≤ N := Nat.succ_pos _
  have hns : -(N : ℝ) ≤ s := by unfold N; push_cast; linarith
  obtain ⟨e,he,R,hR⟩ := hp N hn
  let d := degree α + degree β
  obtain ⟨C,hc,bc⟩ := C01_02.finite_bounds ((he i j).2.2 K hku hK) d
  obtain ⟨B,hb,bb⟩ := C01_02.finite_bounds ((hr N hn).2.2 K hku hK) d
  let L := K ×ˢ Metric.closedBall (0 : E n) R
  let W := fun w : E n × E n => rho w.2 ^ (s - degree β)
  have hw : Continuous W := by
    unfold W rho
    apply Continuous.rpow_const (by fun_prop)
    intro w
    left
    positivity
  have hwpos (w) : 0 < W w := by unfold W rho; positivity
  have hm : ContinuousOn (mixed α β f) L :=
    ((C01_02.symbol_rules hf).1 α β).2.1.continuousOn.mono
      (Set.prod_mono hku (Set.subset_univ _))
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_closedBall (0 : E n) R)).bddAbove_image
    (hm.norm.div hw.continuousOn (fun w _ => (hwpos w).ne'))
  refine ⟨max (B+C) M,le_max_of_le_left (add_nonneg hb hc),?_⟩
  intro x hx ω hω t ht
  let y := (x,t • ω)
  change ‖mixed α β f y‖ ≤ max (B+C) M * W y
  by_cases htR : R < t
  · have hdir : (x,ω) ∈ S := by
      simpa [direction,hD ω hω] using hs (x,ω) (hsub ⟨hx,hω⟩)
    have heq : (f - (fun w => (productSum a b N - 1) w i j)) +
        (fun w => e w i j) =ᶠ[𝓝 y] f := by
      filter_upwards [hR (x,ω) hdir t htR] with w hw'
      simp only [Pi.add_apply, Pi.sub_apply] at hw' ⊢
      rw [← hw', sub_add_cancel]
    have hd := congrBd (addBd (hf.1.prod isOpen_univ)
      (show y ∈ U ×ˢ Set.univ from ⟨hku hx,trivial⟩) (hr N hn).2.1 (he i j).2.1
      (bb x hx y.2) (bc x hx y.2)) heq
    have hρ : 1 ≤ rho y.2 := by
      unfold rho
      exact Real.one_le_sqrt.mpr (by simp)
    exact (hd α β le_rfl).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hρ (by linarith))
      (Real.rpow_nonneg (zero_le_one.trans hρ) _) (le_max_of_le_left (add_nonneg hb hc)))
  · have hy : y ∈ L := ⟨hx,by simpa [y,Metric.mem_closedBall,norm_smul,abs_of_pos ht, hD ω hω] using le_of_not_gt htR⟩
    exact (div_le_iff₀ (hwpos y)).mp ((hM ⟨y,hy,rfl⟩).trans (le_max_right _ _))

def LocalInverse (U : Set (E n)) (m : ℝ) (G : Set (E n × E n))
    (a b : Mat n q q) : Prop :=
  EntrywiseSym (IsSymbol U (-m)) b ∧
    ∀ p, InverseRecursion.Principal U m a p →
      ∃ d, InverseRecursion.Principal U (-m) b d ∧
        ∀ w ∈ G, d w * p w = 1 ∧ p w * d w = 1

lemma onCone {G S : Set (E n × E n)} (hg : OpenCone U G)
    (hs : ∀ w ∈ G, direction w ∈ S) (hi : InverseSymbol U m S a b) :
    LocalInverse U m G a b := by
  refine ⟨hi.1,?_⟩
  intro p hp
  obtain ⟨d,hd,h⟩ := hi.2 p hp
  refine ⟨d,hd,?_⟩
  intro w hw
  have hn := norm_pos_iff.mpr (hg.2 w hw).2.1
  simpa [direction,smul_smul,mul_inv_cancel₀ hn.ne'] using h _ (hs w hw) _ hn

def RapidRemainders (U : Set (E n)) (G : Set (E n × E n)) (a b : Mat n q q) : Prop :=
  ∀ (i j : Fin q) (f : Sym n), IsSymbol U 0 f →
    (∀ N : ℕ, 1 ≤ N → IsSymbol U (-(N : ℝ))
      (f - fun w => (productSum a b N - 1) w i j)) → RapidOnCone U G f

theorem localInverses (inv : InverseRecursion.Expected.inverses)
    (hu : IsOpen U) (he : MatrixEllipticAt U m a z) :
    ∃ G, ConicNeighborhood U z G ∧ ∃ b c,
      LocalInverse U m G a b ∧ LocalInverse U m G a c ∧
      RapidRemainders U G b a ∧ RapidRemainders U G a c := by
  obtain ⟨G,S,hg,hp,hs⟩ := ellipticPatch hu he
  obtain ⟨b,c,hb,hc,hl,hr⟩ := inv hp
  exact ⟨G,hg,b,c,onCone hg.1 hs hb,onCone hg.1 hs hc,
    fun i j _ => rapidError hg.1 hs hl i j,
    fun i j _ => rapidError hg.1 hs hr i j⟩

/-- Read the order estimates in the form of matrixComposition, before
subtracting the identity. -/
theorem rapidAt_of_expansion {G : Set (E n × E n)} {V : TopologicalSpace.Opens (E n)}
    {K : BundleKernel D D} (i : A.Index) (w : PuncturedCotangent A)
    (h : w.val.1 ∈ (A.chart i).source)
    (hw : (A.chart i w.val.1, w.val.2.coord i h) ∈ G)
    (hr : RapidRemainders V G a b)
    {c : Mat n q q} (hc : Composition.LocalMatrixSymbol V 0 (diagonalKernel K i) (c - 1))
    (hexp : ∀ j k, ∀ N : ℕ, 1 ≤ N → IsSymbol V (-(N : ℝ))
      ((fun z => c z j k) - ∑ l, CompactComposition.expansion
        (fun z => a z j l) (fun z => b z l k) N)) :
    BundleRapidAt K w := by
  refine ⟨i,h,?_⟩
  intro j k
  have hloc := hc j k
  refine ⟨V,0,_,G,hloc,hw,hr j k _ hloc.choose_spec.2.1 ?_⟩
  intro N hn
  convert hexp j k N hn using 1
  funext y
  simp only [Pi.sub_apply, Matrix.sub_apply, productSum, Finset.sum_apply]
  abel

theorem chartInverses (inv : InverseRecursion.Expected.inverses)
    {R : FrameBundle A q} {P : BundleKernel D R} {w : PuncturedCotangent A}
    (he : BundleEllipticAt m P w) :
    ∃ i, ∃ h : w.val.1 ∈ (A.chart i).source, ∃ V : TopologicalSpace.Opens (E n),
      V ≤ patch A i ∧ ∃ a : Mat n q q,
      Composition.LocalMatrixSymbol V m (diagonalKernel P i) a ∧
      ∃ G, ConicNeighborhood V (A.chart i w.val.1, w.val.2.coord i h) G ∧
        ∃ b c, LocalInverse V m G a b ∧ LocalInverse V m G a c ∧
          RapidRemainders V G b a ∧ RapidRemainders V G a c := by
  obtain ⟨i,h,V,a,hv,ha,hell⟩ := he
  exact ⟨i,h,V,hv,a,ha,localInverses inv V.isOpen hell⟩

section Atlas
open scoped ContDiff
variable {i j k : A.Index} {x : A.Base}

lemma overlapOpen (A : SmoothAtlas n) (i j : A.Index) : IsOpen (overlap A i j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  exact inter_mem ((A.chart j).open_target.mem_nhds ht.1)
    ((A.chart j).continuousAt_symm ht.1 ((A.chart i).open_source.mem_nhds ht.2))

lemma memOverlap (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    A.chart j x ∈ overlap A i j :=
  ⟨(A.chart j).map_source hj, by rw [Set.mem_preimage,(A.chart j).left_inv hj]; exact hi⟩

lemma changeCoord (i : A.Index) (hj : x ∈ (A.chart j).source) :
    transition A i j (A.chart j x) = A.chart i x := by
  simp only [transition,(A.chart j).left_inv hj]

lemma transSmooth (A : SmoothAtlas n) (i j : A.Index) :
    ContDiffOn ℝ ∞ (transition A i j) (overlap A i j) := A.smooth i j

lemma transDiff (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    DifferentiableAt ℝ (transition A i j) (A.chart j x) :=
  ((transSmooth A i j).contDiffAt ((overlapOpen A i j).mem_nhds
    (memOverlap hi hj))).differentiableAt (by simp)

lemma covectorCocycle (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source)
    (hk : x ∈ (A.chart k).source) (ξ : E n) :
    cotangentTransition A i j (A.chart j x)
      (cotangentTransition A j k (A.chart k x) ξ) =
      cotangentTransition A i k (A.chart k x) ξ := by
  have he : transition A k j ∘ transition A j i =ᶠ[𝓝 (A.chart i x)]
      transition A k i := by
    filter_upwards [(overlapOpen A j i).mem_nhds (memOverlap hj hi)] with t ht
    simp only [Function.comp_apply,transition,(A.chart j).left_inv ht.2]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [changeCoord j hi]; exact transDiff hk hj)
    (transDiff hj hi), changeCoord j hi] at hd
  unfold cotangentTransition
  rw [changeCoord i hj,changeCoord j hk,changeCoord i hk,← hd,
    ContinuousLinearMap.adjoint_comp]
  rfl

lemma covectorSelf (hi : x ∈ (A.chart i).source) (ξ : E n) :
    cotangentTransition A i i (A.chart i x) ξ = ξ := by
  have he : transition A i i =ᶠ[𝓝 (A.chart i x)] id := by
    filter_upwards [(A.chart i).open_target.mem_nhds ((A.chart i).map_source hi)]
      with t ht using (A.chart i).right_inv ht
  unfold cotangentTransition
  rw [changeCoord i hi,he.fderiv_eq]
  simp [ContinuousLinearMap.adjoint_id]

lemma realizeCoord (hi : x ∈ (A.chart i).source) {ξ : E n} (hξ : ξ ≠ 0) :
    ∃ w : PuncturedCotangent A, ∃ h : w.val.1 ∈ (A.chart i).source,
      w.val.1 = x ∧ w.val.2.coord i h = ξ := by
  let p : AtlasCovector A x := {
    coord := fun j _ => cotangentTransition A j i (A.chart i x) ξ
    glue := fun _ _ hj hk => (covectorCocycle hj hk hi ξ).symm }
  have hn (j) (hj : x ∈ (A.chart j).source) : p.coord j hj ≠ 0 := by
    intro h
    have he := p.glue i j hi hj
    rw [h] at he
    change cotangentTransition A i i (A.chart i x) ξ = _ at he
    rw [covectorSelf hi] at he
    exact hξ (he.trans (map_zero _))
  exact ⟨⟨⟨x,p⟩,hn⟩,hi,rfl,covectorSelf hi ξ⟩

def liftCone (A : SmoothAtlas n) (i : A.Index) (G : Set (E n × E n)) :
    Set (PuncturedCotangent A) :=
  {w | ∃ h : w.val.1 ∈ (A.chart i).source,
    (A.chart i w.val.1,w.val.2.coord i h) ∈ G}

def cotMap (A : SmoothAtlas n) (i j : A.Index) (w : E n × E n) :=
  (transition A i j w.1,cotangentTransition A i j w.1 w.2)

lemma memLiftChart {G : Set (E n × E n)} :
    z ∈ coneChart A (liftCone A i G) j ↔
      z.1 ∈ overlap A i j ∧ z.2 ≠ 0 ∧ cotMap A i j z ∈ G := by
  constructor
  · rintro ⟨w,⟨hi,hw⟩,hj,rfl⟩
    refine ⟨memOverlap hi hj,w.property j hj,?_⟩
    simpa only [cotMap,changeCoord i hj,← w.val.2.glue i j hi hj] using hw
  · rintro ⟨ho,hn,hg⟩
    obtain ⟨w,hj,hx,hξ⟩ := realizeCoord ((A.chart j).map_target ho.1) hn
    have hi : w.val.1 ∈ (A.chart i).source := hx.symm ▸ ho.2
    refine ⟨w,⟨hi,?_⟩,hj,?_⟩
    · rw [w.val.2.glue i j hi hj,hξ,hx,(A.chart j).right_inv ho.1]
      exact hg
    · rw [hξ,hx,(A.chart j).right_inv ho.1]

lemma cotMapContinuous (h : z.1 ∈ overlap A i j) : ContinuousAt (cotMap A i j) z := by
  have ht := ((transSmooth A i j).continuousOn.continuousAt
    ((overlapOpen A i j).mem_nhds h)).comp_of_eq
      (continuousAt_fst (p := z)) rfl
  have ho : transition A i j z.1 ∈ overlap A j i :=
    memOverlap ((A.chart j).map_target h.1) h.2
  have hd := ((transSmooth A j i).fderiv_of_isOpen (m := ∞)
    (overlapOpen A j i) (by simp)).continuousOn.continuousAt
      ((overlapOpen A j i).mem_nhds ho)
  have hder : ContinuousAt (fun w : E n × E n => fderiv ℝ (transition A j i)
      (transition A i j w.1)) z := hd.comp_of_eq ht rfl
  have hadj : ContinuousAt (fun w : E n × E n => ContinuousLinearMap.adjoint
      (fderiv ℝ (transition A j i) (transition A i j w.1))) z :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp_of_eq hder rfl
  exact ht.prodMk (hadj.clm_apply continuousAt_snd)

theorem liftCone_open {G : Set (E n × E n)} (i : A.Index) (hg : OpenCone U G) :
    BundleOpenCone A (liftCone A i G) := by
  intro j
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro w hw
    obtain ⟨ho,hn,ht⟩ := memLiftChart.mp hw
    filter_upwards [continuousAt_fst ((overlapOpen A i j).mem_nhds ho),
      continuousAt_snd (isOpen_ne.mem_nhds hn),
      cotMapContinuous ho (hg.1.mem_nhds ht)] with y hy hy' hy''
    exact memLiftChart.mpr ⟨hy,hy',hy''⟩
  · intro w hw
    obtain ⟨ho,hn,ht⟩ := memLiftChart.mp hw
    refine ⟨ho.1,hn,fun t h => memLiftChart.mpr ⟨ho,smul_ne_zero h.ne' hn,?_⟩⟩
    simpa only [cotMap,cotangentTransition,map_smul] using (hg.2 _ ht).2.2 t h

lemma frameLeftInverse (D : FrameBundle A q) {t : E n} (ht : t ∈ overlap A i j) :
    D.S j i (transition A i j t) * D.S i j t = 1 := by
  exact (D.cocycle j i j t ht ⟨ht.1,(A.chart j).map_target ht.1⟩).trans
    (D.unit j t ht.1)

lemma transportIdentity {R : FrameBundle A q} {p b : BundleCalculus.Field A q q}
    {l : ℝ} (hp : Symbol D R m p) (hb : Symbol R D l b)
    (ht : z.1 ∈ overlap A i j) (hn : z.2 ≠ 0)
    (he : b i (cotMap A i j z) * p i (cotMap A i j z) = 1) :
    b j z * p j z = 1 := by
  unfold cotMap at he
  have e : D.S i j z.1 * (b j z * p j z) = D.S i j z.1 := by
    rw [← mul_assoc,← hb.2 i j z.1 ht z.2 hn,mul_assoc,← hp.2 i j z.1 ht z.2 hn,
      ← mul_assoc,he,one_mul]
  have h := congrArg (D.S j i (transition A i j z.1) * ·) e
  rwa [← mul_assoc,frameLeftInverse D ht,one_mul] at h

theorem inverseInAllFrames {R : FrameBundle A q} {p b : BundleCalculus.Field A q q}
    {G : Set (E n × E n)} (hp : Symbol D R m p) (hb : Symbol R D (-m) b)
    (he : ∀ z ∈ G, b i z * p i z = 1 ∧ p i z * b i z = 1) :
    ∀ j z, z ∈ coneChart A (liftCone A i G) j →
      b j z * p j z = 1 ∧ p j z * b j z = 1 := by
  intro j z hz
  obtain ⟨ho,hn,hg⟩ := memLiftChart.mp hz
  exact ⟨transportIdentity hp hb ho hn (he _ hg).1,
    transportIdentity hb hp ho hn (he _ hg).2⟩

lemma principalRestrict {R : FrameBundle A q} {P : BundleKernel D R}
    {p : BundleCalculus.Field A q q} {V : TopologicalSpace.Opens (E n)}
    (hv : V ≤ patch A i) (hp : BundleCalculus.Principal m P p)
    (ha : Composition.LocalMatrixSymbol V m (diagonalKernel P i) a)
    {d : Mat n q q} (hd : InverseRecursion.Principal V m a d)
    (hz : z.1 ∈ V) (hn : z.2 ≠ 0) :
    d z = p i z := by
  ext u v
  exact (hp.2 i z.1 (hv hz) z.2 hn u v _).mp
    ⟨V,_,fun w => d w u v,hz,ha u v,hd u v,rfl⟩

theorem principalInverse {R : FrameBundle A q} {P : BundleKernel D R}
    {B : BundleKernel R D} {p r : BundleCalculus.Field A q q}
    {G : Set (E n × E n)} {V : TopologicalSpace.Opens (E n)}
    (hv : V ≤ patch A i) (hg : OpenCone V G)
    (hp : BundleCalculus.Principal m P p) (hb : BundleCalculus.Principal (-m) B r)
    (ha : Composition.LocalMatrixSymbol V m (diagonalKernel P i) a)
    (hc : Composition.LocalMatrixSymbol V (-m) (diagonalKernel B i) b)
    (hi : LocalInverse V m G a b)
    {d : Mat n q q} (hd : InverseRecursion.Principal V m a d) :
    ∀ j z, z ∈ coneChart A (liftCone A i G) j →
      r j z * p j z = 1 ∧ p j z * r j z = 1 := by
  obtain ⟨e,he,hei⟩ := hi.2 d hd
  apply inverseInAllFrames hp.1 hb.1
  intro y hy
  obtain ⟨hx,hn,_⟩ := hg.2 y hy
  rw [← principalRestrict hv hp ha hd (z := y) hx hn,
      ← principalRestrict hv hb hc he (z := y) hx hn]
  exact hei y hy

end Atlas

open TopologicalSpace
variable {V : Opens (E n)}

def ChartQuantization (V : Opens (E n)) (m : ℝ) (b : Mat n q q)
    (K : MatrixKernel V q q) : Prop :=
  EntrywiseKernel (IsProperPsi m) K ∧ Composition.LocalMatrixSymbol V m K b ∧
    (EntrywiseSym (ClassicalSymbol V m) b → EntrywiseKernel (IsClassicalPsi m) K)

theorem quantizeEntries (hb : EntrywiseSym (IsSymbol V m) b) :
    ∃ K, ChartQuantization V m b K := by
  obtain ⟨χ,hχ⟩ := ProperAction.cutoff V
  choose K hK using fun i j => ProperAction.quantize (hb i j) χ hχ
  have hl : Composition.LocalMatrixSymbol V m K b := by
    intro i j
    exact ⟨K i j,⟨le_rfl,fun _ => rfl⟩,(hK i j).2.2⟩
  refine ⟨K,fun i j => (hK i j).2.1,hl,?_⟩
  intro hc i j
  exact ⟨(hK i j).2.1.1,fun _ hx => ⟨V,hx,_,hl i j,hc i j⟩⟩

theorem quantizedInverses (inv : InverseRecursion.Expected.inverses)
    {R : FrameBundle A q} {P : BundleKernel D R} {w : PuncturedCotangent A}
    (he : BundleEllipticAt m P w) :
    ∃ i, ∃ V : Opens (E n), V ≤ patch A i ∧
      ∃ a : Mat n q q, Composition.LocalMatrixSymbol V m (diagonalKernel P i) a ∧
      ∃ G, OpenCone V G ∧ BundleOpenCone A (liftCone A i G) ∧ w ∈ liftCone A i G ∧
        ∃ b c, LocalInverse V m G a b ∧ LocalInverse V m G a c ∧
          RapidRemainders V G b a ∧ RapidRemainders V G a c ∧
          ∃ K L, ChartQuantization V (-m) b K ∧ ChartQuantization V (-m) c L := by
  obtain ⟨i,h,V,hv,a,ha,G,hg,b,c,hb,hc,hl,hr⟩ := chartInverses inv he
  obtain ⟨K,hK⟩ := quantizeEntries hb.1
  obtain ⟨L,hL⟩ := quantizeEntries hc.1
  exact ⟨i,V,hv,a,ha,G,hg.1,liftCone_open i hg.1,⟨h,hg.2⟩,b,c,hb,hc,hl,hr,K,L,hK,hL⟩

section Products
open MeasureTheory
variable {i j : A.Index}

lemma componentContinuous (u : Tests A j q) (a : Fin q) {x : E n}
    (hx : x ∈ patch A i) :
    ContinuousAt (fun t => components D i j u t a) x := by
  by_cases h : x ∈ overlap A j i
  · have ht := (transSmooth A j i).continuousOn.continuousAt
      ((overlapOpen A j i).mem_nhds h)
    have hy : transition A j i x ∈ overlap A i j :=
      memOverlap ((A.chart i).map_target h.1) h.2
    have hc : ContinuousAt (fun t => ∑ b, D.S i j (transition A j i t) a b *
        u b (transition A j i t)) x := by
      apply tendsto_finsetSum
      intro b _
      exact (((D.smooth i j a b).continuousOn.continuousAt
        ((overlapOpen A i j).mem_nhds hy)).comp_of_eq ht rfl).mul
          ((u b).contDiff.continuous.continuousAt.comp_of_eq ht rfl)
    apply hc.congr_of_eventuallyEq
    filter_upwards [(overlapOpen A j i).mem_nhds h] with t ht'
    simp [components,Set.indicator_of_mem ht',Matrix.mulVec,dotProduct]
  · let C := ⋃ b, tsupport (u b)
    have hc : IsCompact C := isCompact_iUnion fun b => (u b).hasCompactSupport
    have hs : C ⊆ (A.chart j).target := Set.iUnion_subset fun b => (u b).tsupport_subset
    have hi := hc.image_of_continuousOn ((A.chart j).symm.continuousOn.mono hs)
    have hn : (A.chart i).symm x ∉ (A.chart j).symm '' C := by
      rintro ⟨y,hy,e⟩
      exact h ⟨hx,by rw [Set.mem_preimage,← e]; exact (A.chart j).map_target (hs hy)⟩
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(A.chart i).continuousAt_symm hx (hi.isClosed.isOpen_compl.mem_nhds hn)]
      with t ht
    by_cases ho : t ∈ overlap A j i
    · have hz (b : Fin q) : u b (transition A j i t) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact ht ⟨_,Set.mem_iUnion.mpr ⟨b,hmem⟩,(A.chart j).left_inv ho.2⟩
      simp [components,Set.indicator_of_mem ho,hz,Matrix.mulVec,dotProduct]
    · simp [components,Set.indicator_of_notMem ho]

lemma componentIntegrable (u : Tests A j q) (a : Fin q) (v : TestSpace (patch A i)) :
    Integrable (fun x => components D i j u x a * v x) (euclideanVolume n) := by
  unfold euclideanVolume
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ tsupport v
    · exact (componentContinuous u a (v.tsupport_subset h)).mul v.contDiff.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds h] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · exact v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right

def identityPair (D : FrameBundle A q) (i j : A.Index) (u : Tests A j q)
    (v : Tests A i q) := ∑ a, testPairing (fun x => components D i j u x a) (v a)

lemma output_iff {r : ℕ} {B : FrameBundle A r} {K : BundleKernel B D}
    {u : Tests A j r} {N : ℕ} {s : Fin N → A.Index} {w : (k : Fin N) → Tests A (s k) q} :
    Output K j u N s w ↔ ∀ i v, bundleKernelAction K i j u v =
      ∑ k, identityPair D i (s k) (w k) v := by
  unfold Output identityPair testPairing
  refine forall_congr' fun i => forall_congr' fun v => ?_
  apply iff_of_eq
  apply congrArg (bundleKernelAction K i j u v = ·)
  rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ fun k _ => componentIntegrable (D := D) (w k) a (v a)

/-- Associativity at the level of all chart test pairings. Flatten the two
finite decompositions of an output to a single Fin-indexed family. -/
theorem productAssociative {p r s : ℕ} {B : FrameBundle A p}
    {R : FrameBundle A r} {F : FrameBundle A s}
    {K : BundleKernel R F} {L : BundleKernel B R} {M : BundleKernel D B}
    {KL : BundleKernel B F} {LM : BundleKernel D R} {X Y : BundleKernel D F}
    (hkl : Product K L KL) (hlm : Product L M LM)
    (hx : Product KL M X) (hy : Product K LM Y)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i s) :
    bundleKernelAction X i j u v = bundleKernelAction Y i j u v := by
  obtain ⟨N,t,w,hw⟩ := (hlm j u).1
  choose n' t' w' hw' using fun a => (hkl (t a) (w a)).1
  let I := Σ a : Fin N, Fin (n' a)
  let e := (Fintype.equivFin I).symm
  let T := fun a : I => t' a.1 a.2
  let W := fun a : I => w' a.1 a.2
  have ho : Output LM j u (Fintype.card I) (T ∘ e) (fun k => W (e k)) := by
    apply output_iff.mpr
    intro l f
    rw [(hlm j u).2 N t w hw l f]
    refine Eq.trans ?_ (e.sum_comp (fun a => identityPair R l (T a) (W a) f)).symm
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ => output_iff.mp (hw' a) l f
  rw [(hx j u).2 N t w hw i v,(hy j u).2 _ _ _ ho i v]
  refine Eq.trans ?_ (e.sum_comp (fun a => bundleKernelAction K i (T a) (W a) v)).symm
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => (hkl (t a) (w a)).2 _ _ _ (hw' a) i v

lemma rightSubtractIdentity {r : ℕ} {R : FrameBundle A r}
    {K X Y : BundleKernel D R} {L F : BundleKernel D D}
    (hx : Product K L X) (hy : Product K F Y)
    (hf : ∀ i j u v, bundleKernelAction F i j u v =
      bundleKernelAction L i j u v - identityPair D i j u v)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i r) :
    bundleKernelAction Y i j u v =
      bundleKernelAction X i j u v - bundleKernelAction K i j u v := by
  obtain ⟨N,s,w,hw⟩ := (hy j u).1
  let f : Fin (N+1) → Σ a, Tests A a q :=
    Fin.cons ⟨j,u⟩ (fun k => ⟨s k,w k⟩)
  have fz : f 0 = ⟨j,u⟩ := rfl
  have fs (k : Fin N) : f k.succ = ⟨s k,w k⟩ := Fin.cons_succ _ _ _
  have splitSum (g : (Σ a, Tests A a q) → ℂ) :
      ∑ k, g (f k) = g ⟨j,u⟩ + ∑ k, g ⟨s k,w k⟩ := by
    rw [Fin.sum_univ_succ,fz]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => congrArg g (fs k))
  have ho : Output L j u (N+1) (fun k => (f k).1) (fun k => (f k).2) := by
    apply output_iff.mpr
    intro a b
    refine Eq.trans ?_ (splitSum (fun t => identityPair D a t.1 t.2 b)).symm
    change _ = identityPair D a j u b + ∑ k, identityPair D a (s k) (w k) b
    rw [← output_iff.mp hw a b,hf]
    abel
  rw [(hx j u).2 _ _ _ ho i v,(hy j u).2 _ _ _ hw i v]
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact (splitSum (fun t => bundleKernelAction K i t.1 t.2 v)).symm

lemma leftSubtractIdentity {r : ℕ} {R : FrameBundle A r}
    {K X Y : BundleKernel R D} {L F : BundleKernel D D}
    (hx : Product L K X) (hy : Product F K Y)
    (hf : ∀ i j u v, bundleKernelAction F i j u v =
      bundleKernelAction L i j u v - identityPair D i j u v)
    (i j : A.Index) (u : Tests A j r) (v : Tests A i q) :
    bundleKernelAction Y i j u v =
      bundleKernelAction X i j u v - bundleKernelAction K i j u v := by
  obtain ⟨N,s,w,hw⟩ := (hy j u).1
  rw [(hx j u).2 _ _ _ hw i v,(hy j u).2 _ _ _ hw i v,output_iff.mp hw i v,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => hf i _ _ v

theorem inverseDifference {R : FrameBundle A q}
    {P : BundleKernel D R} {B C X Y BF EC : BundleKernel R D}
    {BP E₁ : BundleKernel D D} {PC F : BundleKernel R R}
    (hl : Product B P BP) (hr : Product P C PC)
    (he : ∀ i j u v, bundleKernelAction E₁ i j u v =
      bundleKernelAction BP i j u v - identityPair D i j u v)
    (hf : ∀ i j u v, bundleKernelAction F i j u v =
      bundleKernelAction PC i j u v - identityPair R i j u v)
    (hx : Product BP C X) (hy : Product B PC Y)
    (hbf : Product B F BF) (hec : Product E₁ C EC)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction C i j u v - bundleKernelAction B i j u v =
      bundleKernelAction BF i j u v - bundleKernelAction EC i j u v := by
  rw [rightSubtractIdentity hy hbf hf,leftSubtractIdentity hx hec he,
    productAssociative hl hr hx hy]
  abel

variable {r p : ℕ} {R : FrameBundle A r} {H : FrameBundle A p}

/-- Subtraction of bundle kernels, using the same transported test for both. -/
def difference (K L : BundleKernel D R) : BundleKernel D R where
  val i j a b := K.val i j a b - L.val i j a b
  glue := by
    intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,e⟩ := K.glue i j k l a b φ hφ
    obtain ⟨χ,hχ,f⟩ := L.glue i j k l a b φ hφ
    have h : χ = ψ := by
      funext c d
      exact DFunLike.ext' ((hχ c d).trans (hψ c d).symm)
    subst χ
    refine ⟨ψ,hψ,?_⟩
    simp only [sub_apply,e,f,Finset.sum_sub_distrib]

lemma difference_action (K L : BundleKernel D R) (i j : A.Index)
    (u : Tests A j q) (v : Tests A i r) :
    bundleKernelAction (difference K L) i j u v =
      bundleKernelAction K i j u v - bundleKernelAction L i j u v := by
  simp only [bundleKernelAction,difference,sub_apply,
    Finset.sum_sub_distrib]

theorem productRightAdd {P : BundleKernel R H} {K L M : BundleKernel D R}
    {X Y Z : BundleKernel D H} (hx : Product P K X) (hy : Product P L Y)
    (hz : Product P M Z)
    (h : ∀ i j u v, bundleKernelAction M i j u v =
      bundleKernelAction K i j u v + bundleKernelAction L i j u v)
    (i j : A.Index) (u : Tests A j q) (v : Tests A i p) :
    bundleKernelAction Z i j u v =
      bundleKernelAction X i j u v + bundleKernelAction Y i j u v := by
  obtain ⟨N,s,w,hw⟩ := (hx j u).1
  obtain ⟨M',t,y,hy'⟩ := (hy j u).1
  let I := Fin N ⊕ Fin M'
  let e := (Fintype.equivFin I).symm
  let f : I → Σ a, Tests A a r :=
    Sum.elim (fun k => ⟨s k,w k⟩) (fun k => ⟨t k,y k⟩)
  have hsum (g : (Σ a, Tests A a r) → ℂ) :
      ∑ k, g (f (e k)) = (∑ k, g ⟨s k,w k⟩) + ∑ k, g ⟨t k,y k⟩ := by
    exact (e.sum_comp (fun a => g (f a))).trans (Fintype.sum_sum_type _)
  have ho : Output M j u _ (fun k => (f (e k)).1) (fun k => (f (e k)).2) := by
    apply output_iff.mpr
    intro a b
    rw [h,output_iff.mp hw,output_iff.mp hy']
    exact (hsum (fun c => identityPair R a c.1 c.2 b)).symm
  rw [(hz j u).2 _ _ _ ho i v,(hx j u).2 _ _ _ hw i v,(hy j u).2 _ _ _ hy' i v]
  exact hsum (fun c => bundleKernelAction P i c.1 c.2 v)

theorem rightError {T : FrameBundle A q}
    {P : BundleKernel D T} {B C BF EC : BundleKernel T D}
    {F PB PD : BundleKernel T T}
    (hc : Error P C F) (hb : Product P B PB)
    (hd : Product P (difference BF EC) PD)
    (he : ∀ i j u v, bundleKernelAction C i j u v - bundleKernelAction B i j u v =
      bundleKernelAction BF i j u v - bundleKernelAction EC i j u v) :
    Error P B (difference F PD) := by
  obtain ⟨PC,hpc,hf⟩ := hc
  have add (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
      bundleKernelAction C i j u v = bundleKernelAction B i j u v +
        bundleKernelAction (difference BF EC) i j u v := by
    rw [difference_action,← he]
    abel
  refine ⟨PB,hb,?_⟩
  intro i j u v
  rw [difference_action,hf,productRightAdd hb hd hpc add]
  abel


lemma rapidProduct (prod : MicroIdeal.Expected.product)
    {K : BundleKernel R H} {L : BundleKernel D R} {M : BundleKernel D H}
    {l : ℝ} (hk : Proper m K) (hl : Proper l L) (hm : Product K L M)
    {w : PuncturedCotangent A} (h : BundleRapidAt K w ∨ BundleRapidAt L w) :
    BundleRapidAt M w := by
  by_contra he
  obtain ⟨h₁,h₂⟩ := prod hk hl hm (show w ∈ bundleMicrosupport M from he)
  exact h.elim h₁ h₂

/-- Algebraic comparison for two one-sided parametrices. Products are
explicit witnesses. Only the two subtractions require additive closure. -/
theorem compareParametrices (prod : MicroIdeal.Expected.product)
    {T : FrameBundle A q} {P : BundleKernel D T} {B C BF EC X Y : BundleKernel T D}
    {F PC PB PD : BundleKernel T T} {E₁ BP : BundleKernel D D}
    (hp : Proper m P) (hb : Proper (-m) B) (hc : Proper (-m) C)
    (he : Proper 0 E₁) (hf : Proper 0 F)
    (hl : Product B P BP) (hr : Product P C PC)
    (heq : ∀ i j u v, bundleKernelAction E₁ i j u v =
      bundleKernelAction BP i j u v - identityPair D i j u v)
    (hfeq : ∀ i j u v, bundleKernelAction F i j u v =
      bundleKernelAction PC i j u v - identityPair T i j u v)
    (hx : Product BP C X) (hy : Product B PC Y)
    (hbf : Product B F BF) (hec : Product E₁ C EC)
    (hpb : Product P B PB) (hd : Product P (difference BF EC) PD)
    (hproper : Proper (-m) (difference BF EC))
    (hsub : ∀ w, BundleRapidAt BF w → BundleRapidAt EC w →
      BundleRapidAt (difference BF EC) w)
    (hsub' : ∀ w, BundleRapidAt F w → BundleRapidAt PD w →
      BundleRapidAt (difference F PD) w) :
    Error B P E₁ ∧ Error P B (difference F PD) ∧
      ∀ w, BundleRapidAt E₁ w → BundleRapidAt F w → BundleRapidAt (difference F PD) w := by
  have hdif := inverseDifference hl hr heq hfeq hx hy hbf hec
  refine ⟨⟨BP,hl,heq⟩, rightError ⟨PC,hr,hfeq⟩ hpb hd hdif,?_⟩
  intro w hw hw'
  have h₁ := rapidProduct prod hb hf hbf (w := w) (.inr hw')
  have h₂ := rapidProduct prod he hc hec (w := w) (.inl hw)
  exact hsub' w hw' (rapidProduct prod hp hproper hd (.inr (hsub w h₁ h₂)))

end Products
section Subtraction
open MeasureTheory KernelLimit AmplitudeReduction
open scoped ContDiff
variable {O W : Opens (E n)} {K L : Kernel O}

def restrictKernel (W : Opens (E n)) (K : Kernel O) : Kernel W :=
  K.comp (TestFunction.monoCLM ℂ)

lemma restrictApply (h : W ≤ O) (K : Kernel O) (φ : KernelTest W) :
    restrictKernel W K φ = K (extendKernelTest h φ) := by
  have ho : kernelDomain W ≤ kernelDomain O := Set.prod_mono h h
  apply congrArg K
  apply DFunLike.ext'
  change ⇑(TestFunction.monoCLM ℂ φ : KernelTest O) = ⇑(extendKernelTest h φ)
  rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,ho⟩]
  rfl

lemma restrictAmp {p : E n × E n × E n → ℂ} (h : W ≤ O) (hp : IsAmplitude O m p) :
    IsAmplitude W m p :=
  ⟨W.isOpen,hp.2.1.mono (Set.prod_mono h (Set.prod_mono h le_rfl)),
    fun X hx cx Y hy cy => hp.2.2 X (hx.trans h) cx Y (hy.trans h) cy⟩

lemma restrictAmpKernel {p : E n × E n × E n → ℂ} (h : W ≤ O) (hk : IsAmplitudeKernel p K) :
    IsAmplitudeKernel p (restrictKernel W K) := by
  intro χ hχ φ
  rw [restrictApply h]
  exact hk χ hχ (extendKernelTest h φ)

lemma restrictSymbol {a : Sym n} (h : W ≤ O) (ha : IsSymbol O m a) : IsSymbol W m a :=
  ⟨W.isOpen,ha.2.1.mono (Set.prod_mono h le_rfl),fun X hx => ha.2.2 X (hx.trans h)⟩

lemma restrictLeft {a : Sym n} (h : W ≤ V) (ha : HasLocalLeftSymbol V m K a) :
    HasLocalLeftSymbol W m K a := by
  obtain ⟨M,⟨hv,e⟩,hs,N,hn,f,hf,he⟩ := ha
  refine ⟨restrictKernel W M,⟨h.trans hv,?_⟩,restrictSymbol h hs,
    restrictKernel W N,restrictAmpKernel h hn,f,hf.mono (Set.prod_mono h h),?_⟩
  · intro φ
    rw [restrictApply h]
    exact e (extendKernelTest h φ)
  · intro φ
    rw [sub_apply,restrictApply h,restrictApply h]
    exact he (extendKernelTest h φ)

lemma leftSub {a b : Sym n} {l : ℝ} (ha : HasLocalLeftSymbol V m K a)
    (hb : HasLocalLeftSymbol V l L b) :
    HasLocalLeftSymbol V (max m l) (K - L) (a-b) := by
  obtain ⟨M,⟨h,e⟩,hs,N,hn,ht⟩ := ha
  obtain ⟨M',⟨_,e'⟩,hs',N',hn',ht'⟩ := hb
  refine ⟨M-M',⟨h,fun φ => by rw [sub_apply,e,e',sub_apply]⟩,
    ProperCalculus.symbol_sub hs hs' (le_max_left _ _) (le_max_right _ _),N-N',
    kernel_sub (leftAmplitude hs) (leftAmplitude hs') hn hn',?_⟩
  rw [show M - M' - (N - N') = (M - N) - (M' - N') by abel]
  exact ProperCalculus.smoothing_sub ht ht'

open private mixed_sub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01 in
lemma rapidSub {a b : Sym n} {G H : Set (E n × E n)}
    (ha : RapidOnCone O G a) (hb : RapidOnCone V H b) :
    RapidOnCone (↑(O ⊓ V) : Set (E n)) (G ∩ H) (a-b) := by
  obtain ⟨⟨s,hs⟩,hg,ea⟩ := ha
  obtain ⟨⟨t,ht⟩,hh,eb⟩ := hb
  have sa := restrictSymbol (W := O ⊓ V) inf_le_left hs
  have sb := restrictSymbol (W := O ⊓ V) inf_le_right ht
  refine ⟨⟨max s t,ProperCalculus.symbol_sub sa sb (le_max_left _ _) (le_max_right _ _)⟩,
    ⟨hg.1.inter hh.1,?_⟩,?_⟩
  · intro w hw
    obtain ⟨hx,hn,hd⟩ := hg.2 w hw.1
    obtain ⟨hy,_,he⟩ := hh.2 w hw.2
    exact ⟨⟨hx,hy⟩,hn,fun r hr => ⟨hd r hr,he r hr⟩⟩
  intro r hr X Y cx cy hy hxy α β
  obtain ⟨C,hc,bc⟩ := ea r hr X Y cx cy hy (hxy.trans Set.inter_subset_left) α β
  obtain ⟨B,hb,bb⟩ := eb r hr X Y cx cy hy (hxy.trans Set.inter_subset_right) α β
  refine ⟨C+B,add_nonneg hc hb,?_⟩
  intro x hx y hy' u hu
  have hz := hxy (show (x,y) ∈ X ×ˢ Y from ⟨hx,hy'⟩)
  have hm : x ∈ O ⊓ V := ⟨(hg.2 _ hz.1).1,(hh.2 _ hz.2).1⟩
  unfold mixed
  rw [mixed_sub sa.1 sa.2.1 sb.2.1 _ (show (x,u • y) ∈ _ from ⟨hm,trivial⟩),
    Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (bc x hx y hy' u hu) (bb x hx y hy' u hu))

theorem kernelRapidSub (hk : KernelRapidAt K z) (hl : KernelRapidAt L z) :
    KernelRapidAt (K-L) z := by
  obtain ⟨V,m,a,G,ha,hg,hra⟩ := hk
  obtain ⟨W,l,b,H,hb,hh,hrb⟩ := hl
  exact ⟨V ⊓ W,max m l,a-b,G ∩ H,
    leftSub (restrictLeft inf_le_left ha) (restrictLeft inf_le_right hb),
    ⟨hg,hh⟩,rapidSub hra hrb⟩


lemma pairIntegrable {f : E n × E n → ℂ} {S : Set (E n × E n)}
    (hf : ContDiffOn ℝ ∞ f S) (φ : RectangleTest O V) (hφ : tsupport φ ⊆ S) :
    Integrable (fun z => f z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
  unfold euclideanVolume
  apply (integrableOn_iff_integrable_of_support_subset
    (show Function.support (fun z => f z * φ z) ⊆ tsupport φ from
      fun _ h => subset_tsupport φ (right_ne_zero_of_mul h))).mp
  exact ((hf.continuousOn.mono hφ).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
    φ.hasCompactSupport

open private add_amp from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction in
lemma psiSub (hk : IsPsi m K) (hl : IsPsi m L) : IsPsi m (K-L) := by
  constructor
  · obtain ⟨f,hf,ef⟩ := hk.1
    obtain ⟨g,hg,eg⟩ := hl.1
    refine ⟨f-g,hf.sub hg,fun φ hφ => ?_⟩
    rw [sub_apply,ef φ hφ,eg φ hφ]
    unfold kernelPairing
    simp only [Pi.sub_apply,sub_mul]
    exact (integral_sub (pairIntegrable hf φ hφ) (pairIntegrable hg φ hφ)).symm
  intro x hx
  obtain ⟨V,hv,M,⟨h,e⟩,p,hp,ep⟩ := hk.2 x hx
  obtain ⟨W,hw,N,⟨h',e'⟩,r,hr,er⟩ := hl.2 x hx
  have h₁ : V ⊓ W ≤ V := inf_le_left
  have h₂ : V ⊓ W ≤ W := inf_le_right
  have hp' := restrictAmp h₁ hp
  have hr' := restrictAmp h₂ hr
  refine ⟨V ⊓ W,⟨hv,hw⟩,restrictKernel (V ⊓ W) M - restrictKernel (V ⊓ W) N,
    ⟨h₁.trans h,?_⟩,p-r,?_,kernel_sub hp' hr' (restrictAmpKernel h₁ ep)
      (restrictAmpKernel h₂ er)⟩
  · intro φ
    rw [sub_apply,sub_apply,restrictApply h₁,restrictApply h₂]
    exact congrArg₂ (· - ·) (e (extendKernelTest h₁ φ)) (e' (extendKernelTest h₂ φ))
  · have hn : -r = scaleBase (fun _ => -1) r := by funext w; simp [scaleBase]
    rw [sub_eq_add_neg,hn]
    exact add_amp hp' (scale_amp contDiff_const hr')

variable {r : ℕ} {R : FrameBundle A r} {B C : BundleKernel D R}
lemma bundlePsiDifference (hb : IsBundlePsi m B) (hc : IsBundlePsi m C) :
    IsBundlePsi m (difference B C) := by
  refine ⟨?_,fun i a b => psiSub (hb.2 i a b) (hc.2 i a b)⟩
  intro i j a b
  obtain ⟨f,hf,ef⟩ := hb.1 i j a b
  obtain ⟨g,hg,eg⟩ := hc.1 i j a b
  refine ⟨f-g,hf.sub hg,fun φ hφ => ?_⟩
  simp only [difference,sub_apply,ef φ hφ,eg φ hφ,Pi.sub_apply,sub_mul,
    integral_sub (pairIntegrable hf φ hφ) (pairIntegrable hg φ hφ)]

lemma rapidDifferenceInChart {w : PuncturedCotangent A} (i : A.Index)
    (h : w.val.1 ∈ (A.chart i).source)
    (hb : ∀ j k, KernelRapidAt (diagonalKernel B i j k)
      (A.chart i w.val.1,w.val.2.coord i h))
    (hc : ∀ j k, KernelRapidAt (diagonalKernel C i j k)
      (A.chart i w.val.1,w.val.2.coord i h)) :
    BundleRapidAt (difference B C) w :=
  ⟨i,h,fun j k => kernelRapidSub (hb j k) (hc j k)⟩


lemma supportClosed (B : BundleKernel D R) : IsClosed (bundleKernelSupport B) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,h⟩ := not_not.mp hz
  have ht : ContinuousAt (fun p : A.Base × A.Base => (A.chart i p.1,A.chart j p.2)) z :=
    ((A.chart i).continuousAt hi |>.comp_of_eq continuousAt_fst rfl).prodMk
      ((A.chart j).continuousAt hj |>.comp_of_eq continuousAt_snd rfl)
  filter_upwards [continuousAt_fst ((A.chart i).open_source.mem_nhds hi),
    continuousAt_snd ((A.chart j).open_source.mem_nhds hj),ht (ho.mem_nhds hw)]
    with y hy hy' hy''
  exact fun hm => hm ⟨i,j,W,hy,hy',ho,hy'',hs,h⟩

lemma reverseTransition {i j : A.Index} {t : E n} (ht : t ∈ overlap A i j) :
    transition A j i (transition A i j t) = t := by
  unfold transition
  rw [(A.chart i).left_inv ht.2,(A.chart j).right_inv ht.1]

/-- A vanishing test neighborhood can be taken in any requested pair of
charts. The support of each transported test lies in a compact image. -/
lemma vanishesInCharts {z : A.Base × A.Base} (hz : z ∉ bundleKernelSupport B)
    {i j : A.Index} (hi : z.1 ∈ (A.chart i).source) (hj : z.2 ∈ (A.chart j).source) :
    ∃ W ∈ 𝓝 (A.chart i z.1,A.chart j z.2),
      ∀ a b (φ : RectangleTest (patch A i) (patch A j)), tsupport φ ⊆ W →
        B.val i j a b φ = 0 := by
  obtain ⟨k,l,W,hk,hl,ho,hw,_,h⟩ := not_not.mp hz
  let S := overlap A k i ×ˢ overlap A l j
  let F := fun t : E n × E n => (transition A k i t.1,transition A l j t.2)
  have hs : S ∈ 𝓝 (A.chart i z.1,A.chart j z.2) :=
    ((overlapOpen A k i).prod (overlapOpen A l j)).mem_nhds
      ⟨memOverlap hk hi,memOverlap hl hj⟩
  have hf : ContinuousOn F S :=
    ((transSmooth A k i).continuousOn.comp continuous_fst.continuousOn
      (fun _ ht => ht.1)).prodMk ((transSmooth A l j).continuousOn.comp
      continuous_snd.continuousOn (fun _ ht => ht.2))
  have hm : F (A.chart i z.1,A.chart j z.2) ∈ W := by
    simpa only [F,changeCoord k hi,changeCoord l hj] using hw
  refine ⟨S ∩ F ⁻¹' W,inter_mem hs (hf.continuousAt hs (ho.mem_nhds hm)),?_⟩
  intro a b φ hφ
  have hsub : tsupport φ ⊆ S := hφ.trans Set.inter_subset_left
  obtain ⟨ψ,hψ,e⟩ := B.glue i j k l a b φ hsub
  have hc : IsCompact (F '' tsupport φ) :=
    φ.hasCompactSupport.image_of_continuousOn (hf.mono hsub)
  rw [e]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => h c d _ ?_
  apply Set.Subset.trans _ (show F '' tsupport φ ⊆ W from
    Set.image_subset_iff.mpr (hφ.trans Set.inter_subset_right))
  apply closure_minimal _ hc.isClosed
  intro t ht
  change ψ c d t ≠ 0 at ht
  rw [hψ c d] at ht
  by_cases hu : t ∈ overlap A i k ×ˢ overlap A j l
  · rw [Set.indicator_of_mem hu] at ht
    exact ⟨_,subset_tsupport φ (right_ne_zero_of_mul (left_ne_zero_of_mul ht)),
      Prod.ext (reverseTransition hu.1) (reverseTransition hu.2)⟩
  · exact False.elim (ht (Set.indicator_of_notMem hu _))

lemma supportDifference (B C : BundleKernel D R) :
    bundleKernelSupport (difference B C) ⊆ bundleKernelSupport B ∪ bundleKernelSupport C := by
  intro z hz
  by_contra h
  obtain ⟨i,hi⟩ := A.cover z.1
  obtain ⟨j,hj⟩ := A.cover z.2
  obtain ⟨V,hv,ev⟩ := vanishesInCharts (B := B) (fun e => h (.inl e)) hi hj
  obtain ⟨W,hw,ew⟩ := vanishesInCharts (B := C) (fun e => h (.inr e)) hi hj
  have hr := (rectangle (patch A i) (patch A j)).isOpen.mem_nhds
    (show (A.chart i z.1,A.chart j z.2) ∈ rectangle (patch A i) (patch A j) from
      ⟨(A.chart i).map_source hi,(A.chart j).map_source hj⟩)
  obtain ⟨S,hs,ho,hm⟩ := mem_nhds_iff.mp (inter_mem hr (inter_mem hv hw))
  apply hz
  refine ⟨i,j,S,hi,hj,ho,hm,hs.trans Set.inter_subset_left,?_⟩
  intro a b φ hφ
  have h' := (hφ.trans hs).trans Set.inter_subset_right
  exact sub_eq_zero.mpr ((ev a b φ (h'.trans Set.inter_subset_left)).trans
    (ew a b φ (h'.trans Set.inter_subset_right)).symm)

lemma properSupportDifference (hb : BundleProperlySupported B) (hc : BundleProperlySupported C) :
    BundleProperlySupported (difference B C) := by
  have aux (f : A.Base × A.Base → A.Base) (hf : Continuous f)
      (S : Set A.Base) (hs : IsCompact S)
      (h : IsCompact (bundleKernelSupport B ∩ f ⁻¹' S))
      (h' : IsCompact (bundleKernelSupport C ∩ f ⁻¹' S)) :
      IsCompact (bundleKernelSupport (difference B C) ∩ f ⁻¹' S) := by
    apply (h.union h').of_isClosed_subset ((supportClosed _).inter (hs.isClosed.preimage hf))
    rw [← Set.union_inter_distrib_right]
    exact fun _ hz => ⟨supportDifference B C hz.1,hz.2⟩
  exact ⟨fun s h => aux _ continuous_fst s h (hb.1 s h) (hc.1 s h),
    fun s h => aux _ continuous_snd s h (hb.2 s h) (hc.2 s h)⟩

theorem properDifference (hb : Proper m B) (hc : Proper m C) :
    Proper m (difference B C) :=
  ⟨properSupportDifference hb.1 hc.1,bundlePsiDifference hb.2 hc.2⟩

end Subtraction

section Classical
variable {O W : Opens (E n)} {K : Kernel O}

lemma restrictClassical {s : Sym n} (h : W ≤ V) (hs : ClassicalSymbol V m s) :
    ClassicalSymbol W m s := by
  obtain ⟨χ,b,ha,hχ,hb,he⟩ := hs
  exact ⟨χ,b,restrictSymbol h ha,hχ,fun j =>
    ⟨fun x hx => (hb j).1 x (h hx),(hb j).2.mono (Set.prod_mono h le_rfl)⟩,
    fun j hj => restrictSymbol h (he j hj)⟩

lemma classicalRepresentative {s t : Sym n} (hs : HasLocalLeftSymbol V m K s)
    (ht : HasLocalLeftSymbol V m K t) (hc : ClassicalSymbol V m t) :
    ClassicalSymbol V m s := by
  obtain ⟨M,⟨h,e⟩,hm⟩ := hs
  obtain ⟨N,⟨_,e'⟩,hn⟩ := ht
  have hz : IsSmoothingKernel (N-M) := by
    have hnm : N = M := by
      apply ContinuousLinearMap.ext
      intro φ
      exact (e' φ).symm.trans (e φ)
    rw [hnm,sub_self]
    exact ⟨0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  have hsm := ProperCalculus.uniqueSymbol hn hm hz
  obtain ⟨χ,b,_,hχ,hb,he⟩ := hc
  refine ⟨χ,b,hm.1,hχ,hb,?_⟩
  intro j hj
  have eq : remainderSym s χ b j = remainderSym t χ b j - (t-s) := by
    funext w
    simp only [remainderSym,Pi.sub_apply]
    abel
  rw [eq]
  exact ProperCalculus.symbol_sub (he j hj) (hsm _) le_rfl le_rfl

lemma localClassicalMatrix {P : MatrixKernel O q q}
    (hp : EntrywiseKernel (IsClassicalPsi m) P) (hv : V ≤ O)
    (ha : Composition.LocalMatrixSymbol V m P a) {x : E n} (hx : x ∈ V) :
    ∃ W : Opens (E n), W ≤ V ∧ x ∈ W ∧ EntrywiseSym (ClassicalSymbol W m) a := by
  choose S hS t ht hc using fun i j => (hp i j).2 x (hv hx)
  have hm : (V : Set _) ∩ (⋂ i, ⋂ j, (S i j : Set _)) ∈ 𝓝 x :=
    inter_mem (V.isOpen.mem_nhds hx) (iInter_mem.mpr fun i =>
      iInter_mem.mpr fun j => (S i j).isOpen.mem_nhds (hS i j))
  obtain ⟨W,hW,ho,hx'⟩ := mem_nhds_iff.mp hm
  let D : Opens (E n) := ⟨W,ho⟩
  have hd : D ≤ V := hW.trans Set.inter_subset_left
  refine ⟨D,hd,hx',?_⟩
  intro i j
  have h : D ≤ S i j := fun y hy => Set.mem_iInter.mp (Set.mem_iInter.mp (hW hy).2 i) j
  exact classicalRepresentative (restrictLeft hd (ha i j))
    (restrictLeft h (ht i j)) (restrictClassical h (hc i j))

lemma restrictElliptic (h : W ≤ V) (hz : z.1 ∈ W) (ha : MatrixEllipticAt V m a z) :
    MatrixEllipticAt W m a z := by
  obtain ⟨hs,G,⟨hg,hm⟩,c,R,hc,hr,he⟩ := ha
  refine ⟨fun i j => restrictSymbol h (hs i j),G ∩ Prod.fst ⁻¹' (W : Set _),
    ⟨⟨hg.1.inter (W.isOpen.preimage continuous_fst),?_⟩,hm,Set.mem_preimage.mpr hz⟩,
    c,R,hc,hr,fun w hw => he w hw.1⟩
  intro w hw
  exact ⟨Set.mem_preimage.mp hw.2,(hg.2 w hw.1).2.1,fun t ht => ⟨(hg.2 w hw.1).2.2 t ht,hw.2⟩⟩

lemma principalOfClassical (ha : EntrywiseSym (ClassicalSymbol V m) a) :
    ∃ p, InverseRecursion.Principal V m a p := by
  choose χ b hb using ha
  exact ⟨fun w i j => b i j 0 w,fun i j => ⟨χ i j,b i j,hb i j,fun _ _ _ _ => rfl⟩⟩

lemma classicalOfPrincipal {p : Mat n q q} (hp : InverseRecursion.Principal V m a p) :
    EntrywiseSym (ClassicalSymbol V m) a := by
  intro i j
  obtain ⟨χ,b,hb,_⟩ := hp i j
  exact ⟨χ,b,hb⟩

lemma ellipticRepresentative {R : FrameBundle A q} {P : BundleKernel D R}
    {w : PuncturedCotangent A} (he : BundleEllipticAt m P w) :
    ∃ i, ∃ h : w.val.1 ∈ (A.chart i).source, ∃ V : Opens (E n),
      V ≤ patch A i ∧ ∃ a : Mat n q q,
      Composition.LocalMatrixSymbol V m (diagonalKernel P i) a ∧
      MatrixEllipticAt V m a (A.chart i w.val.1,w.val.2.coord i h) ∧
      (IsClassicalBundlePsi m P → ∃ p, InverseRecursion.Principal V m a p) := by
  obtain ⟨i,h,V,a,hv,ha,hell⟩ := he
  by_cases hp : IsClassicalBundlePsi m P
  · have hx : A.chart i w.val.1 ∈ V := by
      obtain ⟨_,G,⟨hg,hw⟩,_⟩ := hell
      exact (hg.2 _ hw).1
    obtain ⟨W,hw,hx',hc⟩ := localClassicalMatrix (hp.2 i) hv ha hx
    exact ⟨i,h,W,hw.trans hv,a,fun j k => restrictLeft hw (ha j k),
      restrictElliptic hw hx' hell,fun _ => principalOfClassical hc⟩
  exact ⟨i,h,V,hv,a,ha,hell,fun h' => (hp h').elim⟩

end Classical

section CompactQuantization
open KernelLimit AmplitudeReduction ProperAction
open scoped ContDiff
variable {s : Sym n}

lemma baseSymbol (χ : TestSpace V) : IsSymbol V 0 (fun w => χ w.1) := by
  let L := ContinuousLinearMap.fst ℝ (E n) (E n)
  refine ⟨V.isOpen,(χ.contDiff.comp contDiff_fst).contDiffOn,?_⟩
  intro X _ hx α β
  have hc := smooth_partials isOpen_univ χ.contDiff.contDiffOn (coords α)
  obtain ⟨C,hC⟩ := hx.exists_bound_of_continuousOn
    (hc.continuousOn.mono (Set.subset_univ X))
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x hx' ξ
  change ‖mixed α β (χ ∘ L) (x,ξ)‖ ≤ _
  unfold mixed
  rw [pull_partials isOpen_univ χ.contDiff.contDiffOn L _ _ trivial]
  simp only [List.map_append,List.map_map]
  by_cases hb : β = 0
  · subst β
    have he : coords (0 : MI n) = [] := by simp [coords]
    rw [he,List.map_nil,List.append_nil]
    rw [show (⇑L ∘ fun v : E n => (v, 0)) = id from rfl,List.map_id]
    simpa [L] using (show ‖partials (coords α) χ x‖ ≤ max 0 C from
      (hC x hx').trans (le_max_right _ _))
  · have hne : coords β ≠ [] := by
      intro he
      apply hb
      funext i
      have hi : List.replicate (β i) (EuclideanSpace.single i (1 : ℝ)) = [] :=
        List.flatMap_eq_nil_iff.mp he i (List.mem_finRange i)
      simpa using congrArg List.length hi
    obtain ⟨v,l,he⟩ := List.exists_cons_of_ne_nil hne
    rw [he,List.map_cons,partials_zero_dir _ _ (by exact List.mem_append_right _ (List.mem_cons.mpr (.inl rfl))),
      Pi.zero_apply,norm_zero]
    exact mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

lemma localizeSymbol (χ : TestSpace V) (hs : IsSymbol V m s) :
    IsSymbol V m (fun w => χ w.1 * s w) := by
  have hh := (C01_02.symbol_rules (baseSymbol χ)).2.1 hs
  rw [zero_add] at hh
  exact hh

lemma localizeClassical (χ : TestSpace V) (hs : ClassicalSymbol V m s) :
    ClassicalSymbol V m (fun w => χ w.1 * s w) := by
  obtain ⟨η,b,ha,hη,hb,he⟩ := hs
  refine ⟨η,fun j w => χ w.1 * b j w,localizeSymbol χ ha,hη,?_,?_⟩
  · intro j
    refine ⟨?_,(χ.contDiff.comp contDiff_fst).contDiffOn.mul (hb j).2⟩
    intro x hx ξ hn t ht
    dsimp only
    rw [(hb j).1 x hx ξ hn t ht,mul_smul_comm]
  · intro N hn
    convert localizeSymbol χ (he N hn) using 1
    funext w
    simp only [remainderSym,mul_sub,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _


lemma leftOnSmaller {W : Opens (E n)} (h : W ≤ V) {K : Kernel V} {t : Sym n}
    (hs : IsSymbol V m s) (ht : HasLeftSymbol m K t)
    (he : ∀ z : E n × E n, z.1 ∈ W → t z = s z) :
    HasLocalLeftSymbol W m K s := by
  obtain ⟨M,hr,_,N,hn,hsm⟩ := restrictLeft h
    (show HasLocalLeftSymbol V m K t from ⟨K,⟨le_rfl,fun _ => rfl⟩,ht⟩)
  refine ⟨M,hr,restrictSymbol h hs,N,?_,hsm⟩
  intro χ hχ φ
  apply (hn χ hχ φ).congr'
  filter_upwards with ε
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · have hx := (φ.tsupport_subset hz).1
    have eq (ξ : E n) : t (z.1,ξ) = s (z.1,ξ) := he _ hx
    simp only [cutoffKernel,eq]
  · simp [image_eq_zero_of_notMem_tsupport hz]

namespace Extension
/-- Full cutoff representation retained for transporting oscillatory limits. -/
def ChartEntry (V : Opens (E n)) (m : ℝ) (K : Kernel V) (cl : Prop) : Prop :=
  ∃ (b : E n × E n → ℂ) (s : Sym n), ContDiffOn ℝ ∞ b (kernelDomain V) ∧
    IsSymbol V m s ∧ (cl → ClassicalSymbol V m s) ∧
    IsAmplitudeKernel (ProperAction.cut b s) K
end Extension

lemma compactEntry {W : Opens (E n)} (h : W ≤ V) (χ : TestSpace V)
    (hχ : ∀ x ∈ W, χ x = 1) (hs : IsSymbol V m s) :
    ∃ K : Kernel V, IsProperPsi m K ∧ IsCompact (kernelSupport K) ∧
      HasLocalLeftSymbol W m K s ∧ (ClassicalSymbol V m s → IsClassicalPsi m K) ∧
      Extension.ChartEntry V m K (ClassicalSymbol V m s) := by
  obtain ⟨b,hb⟩ := ProperAction.cutoff V
  obtain ⟨K,hk,hp,ht⟩ := ProperAction.quantize (localizeSymbol χ hs) b hb
  have he : ProperAction.cut b (fun w => χ w.1 * s w) = ProperAction.cut (fun z => b z * χ z.1) s := by
    funext w
    simp [ProperAction.cut,mul_assoc]
  refine ⟨K,hp,?_,leftOnSmaller h hs ht (fun w hw => by rw [hχ _ hw,one_mul]),?_,
    b,_,hb.1,localizeSymbol χ hs,localizeClassical χ,hk⟩
  · rw [he] at hk
    have sub : kernelSupport K ⊆ Prod.fst ⁻¹' tsupport χ := by
      intro z hz
      by_contra hne
      obtain ⟨w,hw,_,hn⟩ := support_meets hk hz
        ((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst) hne
      exact hw (subset_tsupport χ (right_ne_zero_of_mul hn))
    simpa only [Set.inter_eq_self_of_subset_left sub] using
      (hp.2 _ χ.tsupport_subset χ.hasCompactSupport).1
  · intro hc
    exact ⟨hp.1,fun x hx => ⟨V,hx,_,⟨K,⟨le_rfl,fun _ => rfl⟩,ht⟩,localizeClassical χ hc⟩⟩

def CompactModel (V W : Opens (E n)) (m : ℝ) (b : Mat n q q) (K : MatrixKernel V q q) :=
  EntrywiseKernel (IsProperPsi m) K ∧
  EntrywiseKernel (fun L => IsCompact (kernelSupport L)) K ∧
  Composition.LocalMatrixSymbol W m K b ∧
  (EntrywiseSym (ClassicalSymbol V m) b → EntrywiseKernel (IsClassicalPsi m) K) ∧
  EntrywiseSym (IsSymbol V m) b ∧
  ∀ i j, Extension.ChartEntry V m (K i j) (ClassicalSymbol V m (fun z => b z i j))

theorem compactModel {W : Opens (E n)} (h : W ≤ V) (χ : TestSpace V)
    (hχ : ∀ x ∈ W, χ x = 1) (hb : EntrywiseSym (IsSymbol V m) b) :
    ∃ K, CompactModel V W m b K := by
  choose K hK using fun i j => compactEntry h χ hχ (hb i j)
  exact ⟨K,fun i j => (hK i j).1,fun i j => (hK i j).2.1,
    fun i j => (hK i j).2.2.1,fun hc i j => (hK i j).2.2.2.1 (hc i j),
    hb,fun i j => (hK i j).2.2.2.2⟩

lemma shrinkRemainders {W : Opens (E n)} {S G : Set (E n × E n)}
    (h : W ≤ V) (hg : OpenCone W G) (hs : ∀ w ∈ G, direction w ∈ S)
    (hp : ProductEstimate V S a b) : RapidRemainders W G a b := by
  have h' : ProductEstimate W S a b := by
    intro N hn
    obtain ⟨e,he,hr⟩ := hp N hn
    exact ⟨e,fun i j => restrictSymbol h (he i j),hr⟩
  exact fun i j _ => rapidError hg hs h' i j

theorem compactInverses (inv : InverseRecursion.Expected.inverses)
    {R : FrameBundle A q} {P : BundleKernel D R} {w : PuncturedCotangent A}
    (he : BundleEllipticAt m P w) :
    ∃ i, ∃ V W : Opens (E n), W ≤ V ∧ V ≤ patch A i ∧
      ∃ a : Mat n q q, Composition.LocalMatrixSymbol V m (diagonalKernel P i) a ∧
      ∃ G, OpenCone W G ∧ BundleOpenCone A (liftCone A i G) ∧ w ∈ liftCone A i G ∧
        ∃ b c K L, CompactModel V W (-m) b K ∧ CompactModel V W (-m) c L ∧
          RapidRemainders W G b a ∧ RapidRemainders W G a c ∧
          (IsClassicalBundlePsi m P →
            EntrywiseKernel (IsClassicalPsi (-m)) K ∧ EntrywiseKernel (IsClassicalPsi (-m)) L ∧
          EntrywiseSym (ClassicalSymbol V (-m)) b ∧ EntrywiseSym (ClassicalSymbol V (-m)) c ∧
            ∃ p d, InverseRecursion.Principal V m a p ∧ InverseRecursion.Principal V (-m) b d ∧
              ∀ z ∈ G, d z * p z = 1 ∧ p z * d z = 1) := by
  obtain ⟨i,h,V,hv,a,ha,hell,hclass⟩ := ellipticRepresentative he
  obtain ⟨G,S,⟨hg,hw⟩,hpatch,hs⟩ := ellipticPatch V.isOpen hell
  obtain ⟨b,c,hb,hc,hl,hr⟩ := inv hpatch
  have hx : A.chart i w.val.1 ∈ V := (hg.2 _ hw).1
  obtain ⟨χ,hχ⟩ := compact_cutoff isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨U,hu,ho,hx'⟩ := mem_nhds_iff.mp
    (inter_mem (V.isOpen.mem_nhds hx) (hχ _ rfl))
  let W : Opens (E n) := ⟨U,ho⟩
  have hW : W ≤ V := hu.trans Set.inter_subset_left
  have hu' : ∀ x ∈ W, χ x = 1 := fun _ hy => (hu hy).2
  let H := G ∩ Prod.fst ⁻¹' (W : Set _)
  have hH : OpenCone W H := by
    refine ⟨hg.1.inter (W.isOpen.preimage continuous_fst),?_⟩
    intro z hz
    exact ⟨hz.2,(hg.2 _ hz.1).2.1,fun t ht => ⟨(hg.2 _ hz.1).2.2 t ht,hz.2⟩⟩
  have hs' : ∀ z ∈ H, direction z ∈ S := fun z hz => hs z hz.1
  obtain ⟨K,hK⟩ := compactModel hW χ hu' hb.1
  obtain ⟨L,hL⟩ := compactModel hW χ hu' hc.1
  refine ⟨i,V,W,hW,hv,a,ha,H,hH,liftCone_open i hH,⟨h,hw,hx'⟩,b,c,K,L,hK,hL,
    shrinkRemainders hW hH hs' hl,shrinkRemainders hW hH hs' hr,?_⟩
  intro hp
  obtain ⟨p,hp'⟩ := hclass hp
  obtain ⟨d,hd,hi⟩ := (onCone hg hs hb).2 p hp'
  obtain ⟨e,he',_⟩ := hc.2 p hp'
  exact ⟨hK.2.2.2.1 (classicalOfPrincipal hd),hL.2.2.2.1 (classicalOfPrincipal he'),
    classicalOfPrincipal hd,classicalOfPrincipal he',
    p,d,hp',hd,fun z hz => hi z hz.1⟩

end CompactQuantization

section Assembly
variable {W : Opens (E n)} {R : FrameBundle A q}

lemma restrictPrincipal (hw : W ≤ V) {d : Mat n q q}
    (hd : InverseRecursion.Principal V m a d) :
    InverseRecursion.Principal W m a d := by
  intro i j
  obtain ⟨χ,c,⟨ha,hχ,hc,he⟩,hd'⟩ := hd i j
  exact ⟨χ,c,⟨restrictSymbol hw ha,hχ,fun k =>
    ⟨fun x hx => (hc k).1 x (hw hx),(hc k).2.mono (Set.prod_mono hw le_rfl)⟩,
    fun k hk => restrictSymbol hw (he k hk)⟩,fun x hx => hd' x (hw hx)⟩

lemma modelLocalSymbol {i : A.Index} {K : MatrixKernel V q q} {B : BundleKernel R D}
    (hK : CompactModel V W m b K)
    (hB : ∀ j k, KernelRestriction (diagonalKernel B i j k) (K j k)) :
    Composition.LocalMatrixSymbol W m (diagonalKernel B i) b := by
  intro j k
  obtain ⟨h,e⟩ := hB j k
  obtain ⟨M,⟨h',e'⟩,hm⟩ := hK.2.2.1 j k
  exact ⟨M,⟨h'.trans h,fun φ => (e (extendKernelTest h' φ)).trans (e' φ)⟩,hm⟩

lemma modelPrincipalInverse {i : A.Index} {P : BundleKernel D R}
    {B : BundleKernel R D} {p r : BundleCalculus.Field A q q}
    {K : MatrixKernel V q q} {G : Set (E n × E n)}
    (hv : V ≤ patch A i) (hw : W ≤ V) (hg : OpenCone W G)
    (hp : BundleCalculus.Principal m P p) (hb : BundleCalculus.Principal (-m) B r)
    (ha : Composition.LocalMatrixSymbol V m (diagonalKernel P i) a)
    (hK : CompactModel V W (-m) b K)
    (hB : ∀ j k, KernelRestriction (diagonalKernel B i j k) (K j k))
    {d e : Mat n q q} (hd : InverseRecursion.Principal V m a d)
    (he : InverseRecursion.Principal V (-m) b e)
    (hi : ∀ z ∈ G, e z * d z = 1 ∧ d z * e z = 1) :
    ∀ j z, z ∈ coneChart A (liftCone A i G) j →
      r j z * p j z = 1 ∧ p j z * r j z = 1 := by
  apply inverseInAllFrames hp.1 hb.1
  intro y hy
  obtain ⟨hx,hn,_⟩ := hg.2 y hy
  rw [← principalRestrict hv hp ha hd (z := y) (hw hx) hn,
    ← principalRestrict (hw.trans hv) hb (modelLocalSymbol hK hB)
      (restrictPrincipal hw he) (z := y) hx hn]
  exact hi y hy

/-- An extension supported inside its chart square has compact support:
over that square the finite union of the compact entry supports suffices. -/
lemma modelSupport {i : A.Index} {K : MatrixKernel V q q} {B : BundleKernel R D}
    (hv : V ≤ patch A i) (hK : CompactModel V W m b K)
    (hB : ∀ j k, KernelRestriction (diagonalKernel B i j k) (K j k))
    (hs : ∀ z ∈ bundleKernelSupport B, z.1 ∈ (A.chart i).source ∧
      z.2 ∈ (A.chart i).source ∧ (A.chart i z.1,A.chart i z.2) ∈ kernelDomain V) :
    IsCompact (bundleKernelSupport B) := by
  let S := ⋃ j, ⋃ k, kernelSupport (K j k)
  have hc : IsCompact S := isCompact_iUnion fun j => isCompact_iUnion fun k => hK.2.1 j k
  have hu : S ⊆ kernelDomain V := by
    refine Set.iUnion_subset fun j => Set.iUnion_subset fun k => ?_
    exact fun _ h => h.1
  let F := fun z : E n × E n => ((A.chart i).symm z.1,(A.chart i).symm z.2)
  have hf : ContinuousOn F S :=
    ((A.chart i).symm.continuousOn.comp continuous_fst.continuousOn
      (fun _ h => hv (hu h).1)).prodMk ((A.chart i).symm.continuousOn.comp
        continuous_snd.continuousOn (fun _ h => hv (hu h).2))
  apply (hc.image_of_continuousOn hf).of_isClosed_subset (supportClosed _)
  intro z hz
  obtain ⟨hx,hy,hm⟩ := hs z hz
  let y := (A.chart i z.1,A.chart i z.2)
  refine ⟨y,?_,Prod.ext ((A.chart i).left_inv hx) ((A.chart i).left_inv hy)⟩
  by_contra hn
  have ex (j k : Fin q) : ∃ T : Set (E n × E n), IsOpen T ∧ y ∈ T ∧
      T ⊆ kernelDomain V ∧ ∀ φ : KernelTest V, tsupport φ ⊆ T → K j k φ = 0 := by
    have h : y ∉ kernelSupport (K j k) :=
      fun h => hn (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨k,h⟩⟩)
    obtain ⟨T,⟨ho,ht,e⟩,hy'⟩ := Set.mem_sUnion.mp (show y ∈ _ from
      not_not.mp (fun h' => h ⟨hm,h'⟩))
    exact ⟨T,ho,hy',ht,e⟩
  choose T ho ht _ e using ex
  let U := (kernelDomain V : Set _) ∩ ⋂ j, ⋂ k, T j k
  apply hz
  refine ⟨i,i,U,hx,hy,(kernelDomain V).isOpen.inter
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => ho j k),
    ⟨hm,Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun k => ht j k⟩,
    fun _ h => ⟨hv h.1.1,hv h.1.2⟩,?_⟩
  intro j k φ hφ
  let ψ : KernelTest V := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ.trans Set.inter_subset_left⟩
  obtain ⟨h,eq⟩ := hB j k
  exact (eq ψ).trans (e j k ψ fun t h' => Set.mem_iInter.mp
    (Set.mem_iInter.mp (hφ h').2 j) k)


/-- The chart-independent version of subtraction only uses the rapidity
part of the chart-change law. -/
lemma rapidDifference (charts : Conic.Expected.bundle)
    {B C : BundleKernel D R} (hb : Proper m B) (hc : Proper m C)
    (w : PuncturedCotangent A) (hr : BundleRapidAt B w) (hs : BundleRapidAt C w) :
    BundleRapidAt (difference B C) w := by
  obtain ⟨i,h⟩ := A.cover w.val.1
  exact rapidDifferenceInChart i h ((charts.1 hb.2 w i h).mp hr) ((charts.1 hc.2 w i h).mp hs)

/-- Isolate the product-existence part of the ordinary bundle calculus
from the wavefront estimate. -/
lemma smoothingFromCalculus (comp : BundleCalculus.Expected.composition)
    (prod : MicroIdeal.Expected.product) (smooth : MicroIdeal.Expected.smoothing)
    {G : Set (PuncturedCotangent A)} {K : BundleKernel D D}
    (hk : Proper m K) (hr : ∀ w ∈ G, BundleRapidAt K w) :
    SmoothingProducts G K := by
  apply smoothingProducts_of_rapid prod smooth hk hr
  · intro r F l T ht
    obtain ⟨⟨M,h⟩,law⟩ := comp ht hk
    exact ⟨M,h,(law M h).1.2⟩
  · intro r F l T ht
    obtain ⟨⟨M,h⟩,law⟩ := comp hk ht
    exact ⟨M,h,(law M h).1.2⟩

/-- Comparison of independently realized left and right inverses in the
ordinary bundle calculus. This intermediate result still requires the
global composition and coordinate theorems. -/
theorem compareRealizations (comp : BundleCalculus.Expected.composition)
    (charts : Conic.Expected.bundle)
    (prod : MicroIdeal.Expected.product) (smooth : MicroIdeal.Expected.smoothing)
    {P : BundleKernel D R} {B C : BundleKernel R D}
    {E₁ : BundleKernel D D} {F : BundleKernel R R} {G : Set (PuncturedCotangent A)}
    (hp : Proper m P) (hb : Proper (-m) B) (hc : Proper (-m) C)
    (he : Proper 0 E₁) (hf : Proper 0 F)
    (hl : Error B P E₁) (hr : Error P C F)
    (hG : ∀ w ∈ G, BundleRapidAt E₁ w ∧ BundleRapidAt F w) :
    ∃ E F', Error B P E ∧ Error P B F' ∧
      (∀ w ∈ G, BundleRapidAt E w ∧ BundleRapidAt F' w) ∧
      SmoothingProducts G E ∧ SmoothingProducts G F' := by
  obtain ⟨BP,hbp,heq⟩ := hl
  obtain ⟨PC,hpc,hfeq⟩ := hr
  obtain ⟨X,hx⟩ := (comp ((comp hb hp).2 BP hbp).1 hc).1
  obtain ⟨Y,hy⟩ := (comp hb ((comp hp hc).2 PC hpc).1).1
  obtain ⟨⟨BF,hbf⟩,lbf⟩ := comp hb hf
  obtain ⟨⟨EC,hec⟩,lec⟩ := comp he hc
  have pbf : Proper (-m) BF := by simpa only [add_zero] using (lbf BF hbf).1
  have pec : Proper (-m) EC := by simpa only [zero_add] using (lec EC hec).1
  have pd := properDifference pbf pec
  obtain ⟨PB,hpb⟩ := (comp hp hb).1
  obtain ⟨⟨PD,hd⟩,ld⟩ := comp hp pd
  have ppd : Proper 0 PD := by simpa only [add_neg_cancel] using (ld PD hd).1
  obtain ⟨h₁,h₂,hh⟩ := compareParametrices prod hp hb hc he hf hbp hpc heq hfeq
    hx hy hbf hec hpb hd pd (rapidDifference charts pbf pec) (rapidDifference charts hf ppd)
  have h' : ∀ w ∈ G, BundleRapidAt (difference F PD) w :=
    fun w hw => hh w (hG w hw).1 (hG w hw).2
  exact ⟨_,_,h₁,h₂,fun w hw => ⟨(hG w hw).1,h' w hw⟩,
    smoothingFromCalculus comp prod smooth he (fun w hw => (hG w hw).1),
    smoothingFromCalculus comp prod smooth (properDifference hf ppd) h'⟩

end Assembly

namespace Extension
open scoped ContDiff Distributions
open TopologicalSpace

section Weighted
variable {S : Set (E n × E n)} {g : (E n × E n) → ℂ} {F : (E n × E n) → (E n × E n)}
    {U W : Opens (E n × E n)}

def weighted (S : Set (E n × E n)) (g : (E n × E n) → ℂ) (F : (E n × E n) → (E n × E n)) (φ : (E n × E n) → ℂ) :=
  S.indicator fun z => g z * φ (F z)

lemma smoothZero {f : (E n × E n) → ℂ} (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hs : tsupport f ⊆ S) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ tsupport f
  · exact hf.contDiffAt (ho.mem_nhds (hs h))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with z hz
    exact image_eq_zero_of_notMem_tsupport hz

lemma weightedSmooth (ho : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    (hf : ContDiffOn ℝ ∞ F S) {φ : (E n × E n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport (weighted S g F φ) ⊆ S) : ContDiff ℝ ∞ (weighted S g F φ) :=
  smoothZero ho ((hg.mul (hφ.comp_contDiffOn hf)).congr
    (fun _ h => by simp [weighted,h])) hs

lemma weightedBound (ho : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    (hf : ContDiffOn ℝ ∞ F S) (K J : Compacts (E n × E n)) (hj : (J : Set (E n × E n)) ⊆ S)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓓_{K}((E n × E n), ℂ)) (z : (E n × E n)), z ∈ J →
      ‖iteratedFDeriv ℝ m (weighted S g F φ) z‖ ≤
        C * ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℂ (E n × E n) ℂ ⊤ K)) φ := by
  have b (i : Fin (m+1)) : ∃ D : ℝ, 1 ≤ D ∧ ∀ z ∈ J,
      ‖iteratedFDerivWithin ℝ i.val F S z‖ ≤ D ∧
      ‖iteratedFDerivWithin ℝ i.val g S z‖ ≤ D := by
    obtain ⟨a,ha⟩ := J.isCompact.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (by simp) ho.uniqueDiffOn).mono hj)
    obtain ⟨c,hc⟩ := J.isCompact.exists_bound_of_continuousOn
      ((hg.continuousOn_iteratedFDerivWithin (by simp) ho.uniqueDiffOn).mono hj)
    exact ⟨max 1 (max a c),le_max_left _ _,fun z hz =>
      ⟨le_max_of_le_right (le_max_of_le_left (ha z hz)),
       le_max_of_le_right (le_max_of_le_right (hc z hz))⟩⟩
  choose d hd hb using b
  let D := ∑ i, d i
  have hl (i) : d i ≤ D :=
    Finset.single_le_sum (s := Finset.univ) (fun j _ => zero_le_one.trans (hd j))
      (Finset.mem_univ i)
  have hD := (hd 0).trans (hl 0)
  let C : ℝ := ∑ i ∈ Finset.range (m+1),
    (m.choose i : ℝ) * D * (m-i).factorial * D ^ (m-i)
  refine ⟨C,Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
  intro φ z hz
  let B := ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℂ (E n × E n) ℂ ⊤ K)) φ
  have he : Set.EqOn (weighted S g F φ) (fun y => g y * φ (F y)) S :=
    fun _ h => by simp [weighted,h]
  rw [← iteratedFDerivWithin_of_isOpen m ho (hj hz),iteratedFDerivWithin_congr he (hj hz) m]
  have hcomp (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDerivWithin ℝ k (φ ∘ F) S z‖ ≤ k.factorial * B * D ^ k := by
    apply norm_iteratedFDerivWithin_comp_le φ.contDiff.contDiffOn hf (by simp)
      uniqueDiffOn_univ ho.uniqueDiffOn (Set.mapsTo_univ _ _) (hj hz)
    · intro i hi
      rw [iteratedFDerivWithin_univ]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
        ((Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ (E n × E n) ℂ ⊤ K)
          (Finset.mem_Iic.mpr (hi.trans hk))) φ)
    · intro i hi hik
      let j : Fin (m+1) := ⟨i,by omega⟩
      exact (((hb j z hz).1).trans (hl j)).trans (by simpa using pow_le_pow_right₀ hD hi)
  apply (norm_iteratedFDerivWithin_mul_le hg (φ.contDiff.comp_contDiffOn hf)
    ho.uniqueDiffOn (hj hz) (by simp : (m : ℕ∞ω) ≤ ∞)).trans
  unfold C
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  let j : Fin (m+1) := ⟨i,Finset.mem_range.mp hi⟩
  have h₁ : ‖iteratedFDerivWithin ℝ i g S z‖ ≤ D := ((hb j z hz).2).trans (hl j)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
    (hcomp (m-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)) ?_
  change _ ≤ _ * B
  exact le_of_eq (by ring)


lemma weightedCLM (ho : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    (hf : ContDiffOn ℝ ∞ F S)
    (hs : ∀ K : Compacts (E n × E n), (K : Set (E n × E n)) ⊆ U →
      ∃ J : Compacts (E n × E n), (J : Set (E n × E n)) ⊆ S ∧ (J : Set (E n × E n)) ⊆ W ∧
        ∀ φ : (E n × E n) → ℂ, tsupport φ ⊆ (K : Set (E n × E n)) →
          Function.support (weighted S g F φ) ⊆ (J : Set (E n × E n))) :
    ∃ T : 𝓓(U, ℂ) →L[ℂ] 𝓓(W, ℂ), ∀ φ, ⇑(T φ) = weighted S g F φ := by
  choose J hj hw hb using hs
  have stage (K : Compacts (E n × E n)) (h : (K : Set (E n × E n)) ⊆ U) :
      ∃ L : 𝓓_{K}(E n × E n, ℂ) →L[ℂ] 𝓓(W, ℂ), ∀ φ, ⇑(L φ) = weighted S g F φ := by
    let R : 𝓓_{K}(E n × E n, ℂ) →L[ℂ] 𝓓_{J K h}(E n × E n, ℂ) :=
      ContDiffMapSupportedIn.mkCLM ℂ (fun φ => weighted S g F φ)
        (by intro φ ψ x; by_cases hx : x ∈ S <;> simp [weighted,hx,mul_add])
        (by intro c φ x; by_cases hx : x ∈ S <;> simp [weighted,hx,mul_left_comm])
        (fun φ => weightedSmooth ho hg hf φ.contDiff
          ((closure_minimal (hb K h φ φ.tsupport_subset)
            (J K h).isCompact.isClosed).trans (hj K h)))
        (fun φ _ hx => by exact not_ne_iff.mp fun hn => hx (hb K h φ φ.tsupport_subset hn))
        (fun m _ => ⟨Finset.Iic m,weightedBound ho hg hf K (J K h) (hj K h) m⟩)
    exact ⟨(TestFunction.ofSupportedInCLM ℂ (hw K h)).comp R,fun _ => rfl⟩
  choose L hL using stage
  let T (φ : 𝓓(U, ℂ)) := L ⟨tsupport φ,φ.hasCompactSupport⟩ φ.tsupport_subset
    (ContDiffMapSupportedIn.of_support_subset φ.contDiff subset_closure)
  have he (φ : 𝓓(U, ℂ)) : ⇑(T φ) = weighted S g F φ :=
    hL ⟨tsupport φ,φ.hasCompactSupport⟩ φ.tsupport_subset _
  refine ⟨TestFunction.limitCLM ℂ T L ?_,he⟩
  intro K h φ
  apply DFunLike.ext'
  rw [he,hL]
  rfl

end Weighted

section Transport
variable (D R : FrameBundle A q) (i j k l : A.Index)

lemma transitionMaps : Set.MapsTo (transition A i k) (overlap A i k) (overlap A k i) :=
  fun _ h => memOverlap ((A.chart k).map_target h.1) h.2

lemma jacSmooth : ContDiffOn ℝ ∞ (fun x => (absJacobian (transition A i k) x : ℂ))
    (overlap A i k) := by
  let e : P102.U4.SmoothChart (d := n) ⟨overlap A i k,overlapOpen A i k⟩
      ⟨overlap A k i,overlapOpen A k i⟩ :=
    ⟨transition A k i,transition A i k,transitionMaps k i,transitionMaps i k,
     fun _ h => reverseTransition h,fun _ h => reverseTransition h,
     transSmooth A k i,transSmooth A i k⟩
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn e.inverseJacobian_smooth

def domain := overlap A i k ×ˢ overlap A j l

def coord (z : E n × E n) := (transition A i k z.1, transition A j l z.2)

def weight (a b c d : Fin q) (z : E n × E n) :=
  R.S i k z.1 a c * D.S l j (transition A j l z.2) d b *
    (absJacobian (transition A i k) z.1 : ℂ)

lemma coordSmooth : ContDiffOn ℝ ∞ (coord i j k l) (domain i j k l) :=
  ((transSmooth A i k).comp contDiffOn_fst (fun _ h => h.1)).prodMk
    ((transSmooth A j l).comp contDiffOn_snd (fun _ h => h.2))

lemma weightSmooth (a b c d : Fin q) :
    ContDiffOn ℝ ∞ (weight D R i j k l a b c d) (domain i j k l) :=
  (((R.smooth i k a c).comp contDiffOn_fst (fun _ h => h.1)).mul
    (((D.smooth l j d b).comp (transSmooth A j l) (transitionMaps j l)).comp
      contDiffOn_snd (fun _ h => h.2))).mul
    ((jacSmooth i k).comp contDiffOn_fst (fun _ h => h.1))

def basePair (z : E n × E n) := ((A.chart i).symm z.1,(A.chart j).symm z.2)

lemma baseCont : ContinuousOn (basePair i j) (rectangle (patch A i) (patch A j)) :=
  ((A.chart i).continuousOn_symm.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
    ((A.chart j).continuousOn_symm.comp continuous_snd.continuousOn (fun _ h => h.2))

lemma baseCoord {z : E n × E n} (h : z ∈ domain i j k l) :
    basePair i j (coord i j k l z) = basePair k l z := by
  simp only [basePair,coord,transition,(A.chart i).left_inv h.1.2,(A.chart j).left_inv h.2.2]

lemma transport {V : Opens (E n)} (hv : V ≤ patch A k) (χ : KernelTest V)
    (a b c d : Fin q) :
    ∃ T : RectangleTest (patch A i) (patch A j) →L[ℂ] KernelTest V, ∀ φ,
      ⇑(T φ) = weighted (domain i j k k) (fun z => χ z * weight D R i j k k a b c d z)
        (coord i j k k) φ := by
  apply weightedCLM ((overlapOpen A i k).prod (overlapOpen A j k))
    (χ.contDiff.contDiffOn.mul (weightSmooth D R i j k k a b c d)) (coordSmooth i j k k)
  intro K hk
  have hc := K.isCompact.image_of_continuousOn ((baseCont i j).mono hk)
  have ht : tsupport χ ⊆ rectangle (patch A k) (patch A k) :=
    χ.tsupport_subset.trans (Set.prod_mono hv hv)
  have hcl := ((baseCont k k).mono ht).preimage_isClosed_of_isClosed
    (isClosed_tsupport χ) hc.isClosed
  refine ⟨⟨_,IsCompact.of_isClosed_subset χ.hasCompactSupport hcl Set.inter_subset_left⟩,
    ?_,Set.inter_subset_left.trans χ.tsupport_subset,?_⟩
  · rintro z ⟨hz,y,hy,he⟩
    have he' : basePair k k z ∈ (A.chart i).source ×ˢ (A.chart j).source := by
      rw [← he]
      exact ⟨(A.chart i).map_target (hk hy).1,(A.chart j).map_target (hk hy).2⟩
    exact ⟨⟨(ht hz).1,he'.1⟩,⟨(ht hz).2,he'.2⟩⟩
  · intro φ hφ z hz
    rw [Function.mem_support,weighted] at hz
    by_cases h : z ∈ overlap A i k ×ˢ overlap A j k
    · rw [Set.indicator_of_mem h] at hz
      exact ⟨subset_tsupport χ (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
        _,hφ (subset_tsupport φ (right_ne_zero_of_mul hz)),baseCoord i j k k h⟩
    · exact False.elim (hz (Set.indicator_of_notMem h _))

lemma uncut (a b c d : Fin q) (φ : RectangleTest (patch A i) (patch A j))
    (hφ : tsupport φ ⊆ domain k l i j) :
    ∃ ψ : RectangleTest (patch A k) (patch A l),
      ⇑ψ = weighted (domain i j k l) (weight D R i j k l a b c d) (coord i j k l) φ := by
  let f := weighted (domain i j k l) (weight D R i j k l a b c d) (coord i j k l) φ
  have hc := IsCompact.image_of_continuousOn φ.hasCompactSupport
    ((coordSmooth k l i j).continuousOn.mono hφ)
  have hs : tsupport f ⊆ coord k l i j '' tsupport φ := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    rw [Function.mem_support] at hz
    by_cases h : z ∈ domain i j k l
    · simp only [f,weighted,Set.indicator_of_mem h] at hz
      exact ⟨_,subset_tsupport φ (right_ne_zero_of_mul hz),
        Prod.ext (reverseTransition h.1) (reverseTransition h.2)⟩
    · exact False.elim (hz (Set.indicator_of_notMem h _))
  have ht : tsupport f ⊆ domain i j k l := by
    apply hs.trans
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨transitionMaps k i (hφ hz).1,transitionMaps l j (hφ hz).2⟩
  exact ⟨⟨f,weightedSmooth ((overlapOpen A i k).prod (overlapOpen A j l))
    (weightSmooth D R i j k l a b c d) (coordSmooth i j k l) φ.contDiff ht,
    hc.of_isClosed_subset (isClosed_tsupport _) hs,fun _ h => ⟨(ht h).1.1,(ht h).2.1⟩⟩,rfl⟩

lemma jacChain {t : E n} (hk : t ∈ overlap A k l) (hi : t ∈ overlap A i l) :
    absJacobian (transition A i l) t =
      absJacobian (transition A i k) (transition A k l t) *
      absJacobian (transition A k l) t := by
  have h : transition A i l =ᶠ[𝓝 t] transition A i k ∘ transition A k l := by
    filter_upwards [(overlapOpen A k l).mem_nhds hk] with x hx
    simp only [Function.comp_apply,transition,(A.chart k).left_inv hx.2]
  have hi' : transition A k l t ∈ overlap A i k := memOverlap hi.2 hk.2
  have hd := ((transSmooth A i k).contDiffAt
    ((overlapOpen A i k).mem_nhds hi')).differentiableAt (by simp)
  have hd' := ((transSmooth A k l).contDiffAt
    ((overlapOpen A k l).mem_nhds hk)).differentiableAt (by simp)
  unfold absJacobian
  rw [h.fderiv_eq, fderiv_comp t hd hd']
  change |LinearMap.det ((fderiv ℝ (transition A i k) (transition A k l t)).toLinearMap.comp
    (fderiv ℝ (transition A k l) t).toLinearMap)| = _
  rw [LinearMap.det_comp,abs_mul]

variable (p : A.Index)

lemma through {z : E n × E n} (h : z ∈ domain k l p p) :
    coord k l p p z ∈ domain i j k l ↔ z ∈ domain i j p p := by
  have e := baseCoord k l p p h
  have ht : coord k l p p z ∈ rectangle (patch A k) (patch A l) :=
    ⟨(A.chart k).map_source h.1.2,(A.chart l).map_source h.2.2⟩
  have aux {u v : A.Index} {x : E n × E n}
      (hx : x ∈ rectangle (patch A u) (patch A v)) :
      x ∈ domain i j u v ↔ basePair u v x ∈ (A.chart i).source ×ˢ (A.chart j).source :=
    ⟨fun a => ⟨a.1.2,a.2.2⟩,fun a => ⟨⟨hx.1,a.1⟩,⟨hx.2,a.2⟩⟩⟩
  rw [aux ht,e,aux (u := p) (v := p) (x := z) ⟨h.1.1,h.2.1⟩]

lemma coordChain {z : E n × E n} (h : z ∈ domain k l p p) :
    coord i j k l (coord k l p p z) = coord i j p p z := by
  simp only [coord,transition,(A.chart k).left_inv h.1.2,(A.chart l).left_inv h.2.2]

lemma weightChain {z : E n × E n} (h : z ∈ domain k l p p) (h' : z ∈ domain i j p p)
    (a b e f : Fin q) :
    weight D R i j p p a b e f z =
      ∑ c, ∑ d, weight D R k l p p c d e f z *
        weight D R i j k l a b c d (coord k l p p z) := by
  have hd := D.cocycle p l j (transition A j p z.2)
    (memOverlap h.2.2 h'.2.2) (transitionMaps j p h'.2)
  have ht : transition A l j (transition A j p z.2) = transition A l p z.2 := by
    simp only [transition,(A.chart j).left_inv h'.2.2]
  have ht' : transition A j l (transition A l p z.2) = transition A j p z.2 := by
    simp only [transition,(A.chart l).left_inv h.2.2]
  rw [ht] at hd
  simp only [weight,coord,ht']
  rw [← R.cocycle i k p _ h.1 h'.1,← hd,jacChain i k p h.1 h'.1,
    Complex.ofReal_mul,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

def cut (χ : E n × E n → ℂ) (a b e f : Fin q) (φ : E n × E n → ℂ) :=
  weighted (domain i j p p) (fun z => χ z * weight D R i j p p a b e f z)
    (coord i j p p) φ

lemma cutChain (χ : E n × E n → ℂ) (a b e f : Fin q) (φ : E n × E n → ℂ)
    (hφ : tsupport φ ⊆ domain k l i j) (z : E n × E n) :
    cut D R i j p χ a b e f φ z =
    ∑ c, ∑ d, cut D R k l p χ c d e f
      (weighted (domain i j k l) (weight D R i j k l a b c d) (coord i j k l) φ) z := by
  unfold cut weighted
  by_cases h : z ∈ domain k l p p
  · by_cases h' : z ∈ domain i j p p
    · simp only [Set.indicator_of_mem h,Set.indicator_of_mem h',
        Set.indicator_of_mem ((through i j k l p h).mpr h'),coordChain i j k l p h,
        weightChain D R i j k l p h h' a b e f,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    · simp [h,h',mt (through i j k l p h).mp h']
  · have he : (domain i j p p).indicator
        (fun z => χ z * weight D R i j p p a b e f z * φ (coord i j p p z)) z = 0 := by
      by_cases h' : z ∈ domain i j p p
      · rw [Set.indicator_of_mem h',image_eq_zero_of_notMem_tsupport
          (mt (fun hx => (through k l i j p h').mp (hφ hx)) h),mul_zero]
      · exact Set.indicator_of_notMem h' _
    simp [he,h]

variable {V : Opens (E n)}

lemma sumSwap (g : Fin q → Fin q → Fin q → Fin q → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, g a b c d := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (x y : Fin q × Fin q) => g x.1 x.2 y.1 y.2))

def evalAdd (z : E n × E n) : KernelTest V →+ ℂ where
  toFun φ := φ z
  map_add' _ _ := rfl
  map_zero' := rfl

lemma extension (hv : V ≤ patch A p) (χ : KernelTest V) (K : MatrixKernel V q q) :
    ∃ B : BundleKernel D R, ∀ i j a b (φ : RectangleTest (patch A i) (patch A j)),
      ∃ ψ : Fin q → Fin q → KernelTest V,
        (∀ e f, ⇑(ψ e f) = cut D R i j p χ a b e f φ) ∧
        B.val i j a b φ = ∑ e, ∑ f, K e f (ψ e f) := by
  choose T ht using fun i j a b e f => transport D R i j p hv χ a b e f
  let L (i j : A.Index) (a b : Fin q) :=
    ∑ e, ∑ f, (K e f).comp (T i j a b e f)
  have hl (i j : A.Index) (a b : Fin q) (φ : RectangleTest (patch A i) (patch A j)) :
      L i j a b φ = ∑ e, ∑ f, K e f (T i j a b e f φ) := by
    simp only [L,sum_apply,ContinuousLinearMap.comp_apply]
  refine ⟨⟨L,?_⟩,fun i j a b φ => ⟨fun e f => T i j a b e f φ,
    fun e f => ht i j a b e f φ,hl i j a b φ⟩⟩
  intro i j k l a b φ hφ
  choose ψ hψ using fun c d => uncut D R i j k l a b c d φ hφ
  refine ⟨ψ,?_,?_⟩
  · intro c d
    rw [hψ]
    unfold weighted domain
    congr 1
    funext z
    unfold weight coord
    ring
  · have he (e f : Fin q) :
        T i j a b e f φ = ∑ c, ∑ d, T k l c d e f (ψ c d) := by
      ext z
      change (T i j a b e f φ) z = evalAdd z _
      simp only [map_sum]
      change (T i j a b e f φ) z = ∑ c, ∑ d, (T k l c d e f (ψ c d)) z
      simp only [ht,hψ]
      exact cutChain D R i j k l p χ a b e f φ hφ z
    simp only [hl,he,map_sum]
    exact sumSwap fun e f c d => K e f (T k l c d e f (ψ c d))

lemma jacSelf {t : E n} (ht : t ∈ patch A p) :
    absJacobian (transition A p p) t = 1 := by
  have h : transition A p p =ᶠ[𝓝 t] id := by
    filter_upwards [(patch A p).isOpen.mem_nhds ht] with z hz
    exact (A.chart p).right_inv hz
  simp [absJacobian,h.fderiv_eq,fderiv_id]

lemma cutSelf (χ : KernelTest V) (a b e f : Fin q)
    (φ : RectangleTest (patch A p) (patch A p)) {z : E n × E n}
    (h : z ∈ rectangle (patch A p) (patch A p)) :
    cut D R p p p χ a b e f φ z =
      χ z * (if a = e then 1 else 0) * (if f = b then 1 else 0) * φ z := by
  have hz : z ∈ domain p p p p :=
    ⟨⟨h.1,(A.chart p).map_target h.1⟩,⟨h.2,(A.chart p).map_target h.2⟩⟩
  unfold cut weighted
  rw [Set.indicator_of_mem hz]
  simp only [weight,coord,jacSelf p h.1,transition,(A.chart p).right_inv h.1,
    (A.chart p).right_inv h.2,R.unit p _ h.1,D.unit p _ h.2,Matrix.one_apply,
    Complex.ofReal_one,mul_one,mul_assoc]

/-- The explicit test formula is retained for off-diagonal and symbol calculations. -/
def FromChart (K : MatrixKernel V q q) (B : BundleKernel D R) :=
  ∃ α β : TestSpace V,
    ∀ i j a b (φ : RectangleTest (patch A i) (patch A j)),
      ∃ ψ : Fin q → Fin q → KernelTest V,
        (∀ e f, ⇑(ψ e f) = cut D R i j p (productTest α β) a b e f φ) ∧
        B.val i j a b φ = ∑ e, ∑ f, K e f (ψ e f)

/-- Extension by zero of a compactly supported chart kernel, with the
input density and the two changes of frame prescribed by BundleKernel. -/
theorem extendCompact (hv : V ≤ patch A p) (K : MatrixKernel V q q)
    (hc : ∀ a b, IsCompact (kernelSupport (K a b))) :
    ∃ B : BundleKernel D R, FromChart D R p K B ∧ IsCompact (bundleKernelSupport B) ∧
      ∀ a b, KernelRestriction (diagonalKernel B p a b) (K a b) := by
  let S := ⋃ a, ⋃ b, kernelSupport (K a b)
  have hs : IsCompact S := isCompact_iUnion fun a => isCompact_iUnion fun b => hc a b
  have hu : S ⊆ kernelDomain V :=
    Set.iUnion_subset fun _ => Set.iUnion_subset fun _ => fun _ h => h.1
  obtain ⟨α,hα⟩ := ProperAction.compact_cutoff (U := V) (hs.image continuous_fst)
    (Set.image_subset_iff.mpr fun _ h => (hu h).1)
  obtain ⟨β,hβ⟩ := ProperAction.compact_cutoff (U := V) (hs.image continuous_snd)
    (Set.image_subset_iff.mpr fun _ h => (hu h).2)
  let χ : KernelTest V := productTest α β
  have hχ (z) (hz : z ∈ S) : ∀ᶠ y in 𝓝 z, χ y = 1 := by
    filter_upwards [continuousAt_fst (hα _ ⟨z,hz,rfl⟩),
      continuousAt_snd (hβ _ ⟨z,hz,rfl⟩)] with y hy hy'
    change α y.1 * β y.2 = 1
    rw [hy,hy',one_mul]
  obtain ⟨B,hB⟩ := extension D R p hv χ K
  refine ⟨B,⟨α,β,hB⟩,?_,?_⟩
  · have ht : tsupport χ ⊆ rectangle (patch A p) (patch A p) :=
      χ.tsupport_subset.trans (Set.prod_mono hv hv)
    have him := IsCompact.image_of_continuousOn χ.hasCompactSupport ((baseCont p p).mono ht)
    apply him.of_isClosed_subset (supportClosed B)
    intro z hz
    by_contra hn
    obtain ⟨i,hi⟩ := A.cover z.1
    obtain ⟨j,hj⟩ := A.cover z.2
    let W := (rectangle (patch A i) (patch A j) : Set (E n × E n)) ∩
      basePair i j ⁻¹' (basePair p p '' tsupport χ)ᶜ
    have hw : IsOpen W := (baseCont i j).isOpen_inter_preimage
      (rectangle (patch A i) (patch A j)).isOpen him.isClosed.isOpen_compl
    apply hz
    refine ⟨i,j,W,hi,hj,hw,⟨⟨(A.chart i).map_source hi,(A.chart j).map_source hj⟩,?_⟩,
      Set.inter_subset_left,?_⟩
    · simpa only [Set.mem_preimage,basePair,(A.chart i).left_inv hi,(A.chart j).left_inv hj,
        Prod.mk.eta,Set.mem_compl_iff] using hn
    intro a b φ hφ
    obtain ⟨ψ,hψ,e⟩ := hB i j a b φ
    rw [e]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    have he : ψ c d = 0 := by
      ext x
      rw [hψ]
      unfold cut weighted
      by_cases h : x ∈ domain i j p p
      · rw [Set.indicator_of_mem h]
        by_cases hx : x ∈ tsupport χ
        · have h0 : coord i j p p x ∉ tsupport φ :=
            fun h' => (hφ h').2 ⟨x,hx,(baseCoord i j p p h).symm⟩
          rw [image_eq_zero_of_notMem_tsupport h0,mul_zero]
          rfl
        · simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]
          rfl
      · exact Set.indicator_of_notMem h _
    rw [he,map_zero]
  · intro a b
    refine ⟨hv,fun φ => ?_⟩
    obtain ⟨ψ,hψ,e⟩ := hB p p a b (extendKernelTest hv φ)
    change B.val p p a b _ = _
    rw [e]
    have he (c d : Fin q) :
        K c d (ψ c d) = if a = c then (if d = b then K c d φ else 0) else 0 := by
      let θ : KernelTest V := if a = c then (if d = b then φ else 0) else 0
      have h0 : K c d (ψ c d - θ) = 0 := by
        apply ProperAction.vanish
        intro z hz
        have hz' : z ∈ S := Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨d,hz⟩⟩
        filter_upwards [hχ z hz',(kernelDomain V).isOpen.mem_nhds (hu hz')] with x hx hx'
        change ψ c d x - θ x = 0
        rw [hψ,cutSelf D R p χ a b c d (extendKernelTest hv φ) (z := x) ⟨hv hx'.1,hv hx'.2⟩,hx]
        by_cases ha : a = c <;> by_cases hb : d = b <;> simp [θ,ha,hb,extendKernelTest]
        exact sub_self (φ x)
      rw [map_sub,sub_eq_zero] at h0
      rw [h0]
      by_cases ha : a = c <;> by_cases hb : d = b <;> simp [θ,ha,hb]
    simp [he]

theorem extendModel {W : Opens (E n)} {m : ℝ} {b : Mat n q q} {K : MatrixKernel V q q}
    (hv : V ≤ patch A p) (hK : CompactModel V W m b K) :
    ∃ B : BundleKernel D R, FromChart D R p K B ∧ BundleProperlySupported B ∧
      (∀ a c, KernelRestriction (diagonalKernel B p a c) (K a c)) ∧
      Composition.LocalMatrixSymbol W m (diagonalKernel B p) b := by
  obtain ⟨B,ht,hc,hB⟩ := extendCompact D R p hv K hK.2.1
  exact ⟨B,ht,⟨fun _ h => hc.inter_right (h.isClosed.preimage continuous_fst),
    fun _ h => hc.inter_right (h.isClosed.preimage continuous_snd)⟩,hB,modelLocalSymbol hK hB⟩

/-- Realize the two recursive symbols on a common cone and retain their
two-sided principal identities for any global principal representatives. -/
theorem bundleModels (inv : InverseRecursion.Expected.inverses)
    {m : ℝ} {P : BundleKernel D R} {w : PuncturedCotangent A}
    (he : BundleEllipticAt m P w) :
    ∃ i, ∃ V W : Opens (E n), W ≤ V ∧ V ≤ patch A i ∧
      ∃ a : Mat n q q, Composition.LocalMatrixSymbol V m (diagonalKernel P i) a ∧
      ∃ G, OpenCone W G ∧ BundleOpenCone A (liftCone A i G) ∧ w ∈ liftCone A i G ∧
      ∃ b c K L, CompactModel V W (-m) b K ∧ CompactModel V W (-m) c L ∧
        RapidRemainders W G b a ∧ RapidRemainders W G a c ∧
      ∃ B C : BundleKernel R D, FromChart R D i K B ∧ FromChart R D i L C ∧
        BundleProperlySupported B ∧ BundleProperlySupported C ∧
        Composition.LocalMatrixSymbol W (-m) (diagonalKernel B i) b ∧
        Composition.LocalMatrixSymbol W (-m) (diagonalKernel C i) c ∧
        (IsClassicalBundlePsi m P →
          EntrywiseKernel (IsClassicalPsi (-m)) K ∧ EntrywiseKernel (IsClassicalPsi (-m)) L ∧
          EntrywiseSym (ClassicalSymbol V (-m)) b ∧ EntrywiseSym (ClassicalSymbol V (-m)) c ∧
          ∀ p r, BundleCalculus.Principal m P p → BundleCalculus.Principal (-m) B r →
            ∀ j z, z ∈ coneChart A (liftCone A i G) j →
              r j z * p j z = 1 ∧ p j z * r j z = 1) := by
  obtain ⟨i,V,W,hw,hv,a,ha,G,hg,ho,hm,b,c,K,L,hK,hL,hl,hr,hcl⟩ :=
    compactInverses inv he
  obtain ⟨B,eb,pb,hB,sb⟩ := extendModel R D i hv hK
  obtain ⟨C,ec,pc,_,sc⟩ := extendModel R D i hv hL
  refine ⟨i,V,W,hw,hv,a,ha,G,hg,ho,hm,b,c,K,L,hK,hL,hl,hr,B,C,eb,ec,pb,pc,sb,sc,?_⟩
  intro hp
  obtain ⟨hk,hl',hcb,hcc,d,e,hd,he',hi⟩ := hcl hp
  exact ⟨hk,hl',hcb,hcc,fun _ _ pp pr => modelPrincipalInverse hv hw hg pp pr ha hK hB hd he' hi⟩

open MeasureTheory

def away (i j : A.Index) : Set (E n × E n) :=
  {z | z ∈ rectangle (patch A i) (patch A j) ∧
    (A.chart i).symm z.1 ≠ (A.chart j).symm z.2}

lemma coordMaps : Set.MapsTo (coord i j k l) (domain i j k l) (domain k l i j) :=
  fun _ h => ⟨transitionMaps i k h.1,transitionMaps j l h.2⟩

lemma coordInv {x} (hx : x ∈ domain i j k l) :
    coord k l i j (coord i j k l x) = x :=
  Prod.ext (reverseTransition hx.1) (reverseTransition hx.2)

lemma domainOpen : IsOpen (domain i j k l) :=
  (overlapOpen A i k).prod (overlapOpen A j l)

lemma integralCoord (g : E n × E n → ℂ) :
    (∫ z in domain k l i j, g z ∂(euclideanVolume n).prod (euclideanVolume n)) =
    ∫ x in domain i j k l, (absJacobian (transition A i k) x.1 : ℂ) *
      (absJacobian (transition A j l) x.2 : ℂ) * g (coord i j k l x)
      ∂(euclideanVolume n).prod (euclideanVolume n) := by
  have e : coord i j k l '' domain i j k l = domain k l i j :=
    Set.Subset.antisymm (Set.image_subset_iff.mpr (coordMaps i j k l))
      (fun x h => ⟨_,coordMaps k l i j h,coordInv k l i j h⟩)
  let L := fun x : E n × E n => (fderiv ℝ (transition A i k) x.1).prodMap
    (fderiv ℝ (transition A j l) x.2)
  have hd (x) (hx : x ∈ domain i j k l) :
      HasFDerivWithinAt (coord i j k l) (L x) (domain i j k l) x := by
    have h₁ := ((transSmooth A i k).contDiffAt
      ((overlapOpen A i k).mem_nhds hx.1)).differentiableAt (by simp)
    have h₂ := ((transSmooth A j l).contDiffAt
      ((overlapOpen A j l).mem_nhds hx.2)).differentiableAt (by simp)
    exact (HasFDerivAt.prodMap (p := x) h₁.hasFDerivAt h₂.hasFDerivAt).hasFDerivWithinAt
  have hi : Set.InjOn (coord i j k l) (domain i j k l) := by
    intro x hx y hy h
    rw [← coordInv i j k l hx,h,coordInv i j k l hy]
  unfold euclideanVolume
  rw [← e,integral_image_eq_integral_abs_det_fderiv_smul _ (domainOpen i j k l).measurableSet hd hi]
  apply setIntegral_congr_fun (domainOpen i j k l).measurableSet
  intro x _
  change |LinearMap.det ((fderiv ℝ (transition A i k) x.1).toLinearMap.prodMap
    (fderiv ℝ (transition A j l) x.2).toLinearMap)| • g _ = _
  rw [LinearMap.det_prodMap,abs_mul,Complex.real_smul,Complex.ofReal_mul]
  rfl

def density (χ g : E n × E n → ℂ) (a b c d : Fin q) :=
  (domain p p i j).indicator fun y =>
    (absJacobian (transition A p i) y.1 : ℂ) *
    (absJacobian (transition A p j) y.2 : ℂ) *
    (g (coord p p i j y) * (χ (coord p p i j y) *
      weight D R i j p p a b c d (coord p p i j y)))

lemma cutIntegral (χ g : E n × E n → ℂ) (a b c d : Fin q)
    (φ : RectangleTest (patch A i) (patch A j)) (ψ : KernelTest V)
    (he : ⇑ψ = cut D R i j p χ a b c d φ) :
    kernelPairing g ψ =
      ∫ y, density D R i j p χ g a b c d y * φ y
        ∂(euclideanVolume n).prod (euclideanVolume n) := by
  unfold kernelPairing
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := domain i j p p)
      (f := fun z => g z * ψ z) (by intro x hx; simp [he,cut,weighted,hx]),
    integralCoord p p i j,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := domain p p i j)
      (f := fun y => density D R i j p χ g a b c d y * φ y)
      (by intro x hx; simp [density,hx])]
  apply setIntegral_congr_fun (domainOpen p p i j).measurableSet
  intro x hx
  simp only [density,Set.indicator_of_mem hx,he,cut,weighted,
    Set.indicator_of_mem (coordMaps p p i j hx),coordInv p p i j hx,mul_assoc]

lemma cutSupport (χ : KernelTest V) (a b c d : Fin q)
    (φ : RectangleTest (patch A i) (patch A j)) (ψ : KernelTest V)
    (he : ⇑ψ = cut D R i j p χ a b c d φ) (hv : V ≤ patch A p) :
    tsupport ψ ⊆ tsupport χ ∩ basePair p p ⁻¹' (basePair i j '' tsupport φ) := by
  have ht : tsupport χ ⊆ rectangle (patch A p) (patch A p) :=
    χ.tsupport_subset.trans (Set.prod_mono hv hv)
  have hc := IsCompact.image_of_continuousOn φ.hasCompactSupport
    ((baseCont i j).mono φ.tsupport_subset)
  apply closure_minimal _ (((baseCont p p).mono ht).preimage_isClosed_of_isClosed
    (isClosed_tsupport χ) hc.isClosed)
  intro x hx
  rw [Function.mem_support,he,cut,weighted] at hx
  by_cases h : x ∈ domain i j p p
  · simp only [Set.indicator_of_mem h] at hx
    exact ⟨subset_tsupport χ (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      _,subset_tsupport φ (right_ne_zero_of_mul hx),baseCoord i j p p h⟩
  · exact False.elim (hx (Set.indicator_of_notMem h _))

lemma awayOpen : IsOpen (away i j) := by
  exact (baseCont i j).isOpen_inter_preimage (rectangle (patch A i) (patch A j)).isOpen
    isClosed_diagonal.isOpen_compl

lemma densitySmooth (χ : KernelTest V) (g : E n × E n → ℂ) (a b c d : Fin q)
    (hv : V ≤ patch A p)
    (hg : ContDiffOn ℝ ∞ g {z | z ∈ kernelDomain V ∧ z.1 ≠ z.2}) :
    ContDiffOn ℝ ∞ (density D R i j p χ g a b c d) (away i j) := by
  have ht : tsupport χ ⊆ rectangle (patch A p) (patch A p) :=
    χ.tsupport_subset.trans (Set.prod_mono hv hv)
  have hc := IsCompact.image_of_continuousOn χ.hasCompactSupport ((baseCont p p).mono ht)
  let H := basePair p p '' tsupport χ
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  by_cases h : basePair i j y ∈ H
  · obtain ⟨x,hx,he⟩ := h
    have hm : basePair i j y ∈ (A.chart p).source ×ˢ (A.chart p).source := by
      rw [← he]
      exact ⟨(A.chart p).map_target (ht hx).1,(A.chart p).map_target (ht hx).2⟩
    have hd : y ∈ domain p p i j := ⟨⟨hy.1.1,hm.1⟩,⟨hy.1.2,hm.2⟩⟩
    have hxy : coord p p i j y = x := by
      change (A.chart p (basePair i j y).1,A.chart p (basePair i j y).2) = x
      rw [← he]
      exact Prod.ext ((A.chart p).right_inv (ht hx).1) ((A.chart p).right_inv (ht hx).2)
    have hne : x.1 ≠ x.2 := by
      intro e
      apply hy.2
      change (basePair i j y).1 = (basePair i j y).2
      rw [← he]
      exact congrArg (A.chart p).symm e
    have ho : IsOpen {z : E n × E n | z ∈ kernelDomain V ∧ z.1 ≠ z.2} :=
      (kernelDomain V).isOpen.inter isClosed_diagonal.isOpen_compl
    have hgc : ContDiffAt ℝ ∞ g (coord p p i j y) := by
      rw [hxy]
      exact hg.contDiffAt (ho.mem_nhds ⟨χ.tsupport_subset hx,hne⟩)
    have hn := (domainOpen p p i j).mem_nhds hd
    have hf := (coordSmooth p p i j).contDiffAt hn
    have hw := (weightSmooth D R i j p p a b c d).contDiffAt
      ((domainOpen i j p p).mem_nhds (coordMaps p p i j hd))
    have hj : ContDiffOn ℝ ∞ (fun z : E n × E n =>
        (absJacobian (transition A p i) z.1 : ℂ) *
        (absJacobian (transition A p j) z.2 : ℂ)) (domain p p i j) :=
      ((jacSmooth p i).comp contDiffOn_fst (fun _ h => h.1)).mul
        ((jacSmooth p j).comp contDiffOn_snd (fun _ h => h.2))
    apply ((hj.contDiffAt hn).mul ((hgc.mul (χ.contDiff.contDiffAt.mul hw)).comp y hf)).congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    simp only [density,Set.indicator_of_mem hz,Function.comp_apply]
  · have hb := (baseCont i j).continuousAt
      ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds hy.1)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hb (hc.isClosed.isOpen_compl.mem_nhds h)] with z hz
    by_cases hd : z ∈ domain p p i j
    · have hz' : coord p p i j z ∉ tsupport χ :=
        fun h' => hz ⟨_,h',baseCoord p p i j hd⟩
      simp [density,hd,image_eq_zero_of_notMem_tsupport hz']
    · simp [density,hd]

lemma awayIntegrable {g : E n × E n → ℂ} (hg : ContDiffOn ℝ ∞ g (away i j))
    (φ : RectangleTest (patch A i) (patch A j)) (hφ : tsupport φ ⊆ away i j) :
    Integrable (fun y => g y * φ y) ((euclideanVolume n).prod (euclideanVolume n)) := by
  have h : tsupport (fun y => g y * φ y) ⊆ tsupport φ :=
    closure_mono fun _ hx => right_ne_zero_of_mul hx
  unfold euclideanVolume
  exact (smoothZero (awayOpen i j) (hg.mul φ.contDiff.contDiffOn)
    (h.trans hφ)).continuous.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) h)

theorem smoothOff {K : MatrixKernel V q q} {B : BundleKernel D R}
    (hv : V ≤ patch A p) (hk : EntrywiseKernel SmoothOffDiagonal K)
    (hb : FromChart D R p K B) : BundleSmoothOffDiagonal B := by
  obtain ⟨α,β,hb⟩ := hb
  let χ : KernelTest V := productTest α β
  choose g hg he using fun c d => hk c d
  intro i j a b
  let G := fun c d => density D R i j p χ (g c d) a b c d
  have hs (c d) : ContDiffOn ℝ ∞ (G c d) (away i j) :=
    densitySmooth D R i j p χ _ a b c d hv (hg c d)
  refine ⟨fun z => ∑ c, ∑ d, G c d z,
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => hs c d,?_⟩
  intro φ hφ
  obtain ⟨ψ,hψ,e⟩ := hb i j a b φ
  have hi (c d) := awayIntegrable i j (hs c d) φ hφ
  rw [e]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun d _ => hi c d)]
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_finsetSum _ (fun d _ => hi c d)]
  apply Finset.sum_congr rfl
  intro d _
  rw [he c d (ψ c d) ?_]
  · exact cutIntegral D R i j p χ _ a b c d φ _ (hψ c d)
  intro x hx
  obtain ⟨_,y,hy,hyx⟩ := cutSupport D R i j p χ a b c d φ _ (hψ c d) hv hx
  refine ⟨(ψ c d).tsupport_subset hx,fun h => (hφ hy).2 ?_⟩
  change (basePair i j y).1 = (basePair i j y).2
  rw [hyx]
  exact congrArg (A.chart p).symm h

section Local
open AmplitudeReduction CompactSymbolTransform
variable {W : Opens (E n)} {m : ℝ}

def factor (χ b : E n × E n → ℂ) (a t c d : Fin q) (z : E n × E n) :=
  (absJacobian (transition A p i) z.1 : ℂ) *
    (absJacobian (transition A p i) z.2 : ℂ) *
    (b (coord p p i i z) * (χ (coord p p i i z) *
      weight D R i i p p a t c d (coord p p i i z)))

lemma factorSmooth (χ : KernelTest V) {b : E n × E n → ℂ} (a t c d : Fin q)
    (hb : ContDiffOn ℝ ∞ b (kernelDomain V))
    (hw : (W : Set (E n)) ⊆ overlap A p i) (hf : Set.MapsTo (transition A p i) W V) :
    ContDiffOn ℝ ∞ (factor D R i p χ b a t c d) (kernelDomain W) := by
  have hs : (kernelDomain W : Set (E n × E n)) ⊆ domain p p i i := Set.prod_mono hw hw
  have ho := (coordSmooth p p i i).mono hs
  have hj : ContDiffOn ℝ ∞ (fun z : E n × E n =>
      (absJacobian (transition A p i) z.1 : ℂ) *
      (absJacobian (transition A p i) z.2 : ℂ)) (kernelDomain W) :=
    ((jacSmooth p i).comp contDiffOn_fst (fun _ h => hw h.1)).mul
      ((jacSmooth p i).comp contDiffOn_snd (fun _ h => hw h.2))
  exact hj.mul ((hb.comp ho (fun _ h => ⟨hf h.1,hf h.2⟩)).mul
    ((χ.contDiff.comp_contDiffOn ho).mul ((weightSmooth D R i i p p a t c d).comp ho
      (fun _ h => coordMaps p p i i (hs h)))))

def originalAmp (F : E n → E n) (r : E n × E n → ℂ) (s : Sym n) (z : E n × E n) (ξ : E n) :=
  r z * s (F z.1,ξ)

lemma transportOrder {F : E n → E n} {r : E n × E n → ℂ} {s : Sym n}
    (hp : Coordinate.Patch W F) (hf : Set.MapsTo F W V)
    (hr : ContDiffOn ℝ ∞ r (kernelDomain W)) (hs : IsSymbol V m s) :
    Coordinate.Order W F m (Coordinate.transport F (originalAmp F r s)) ∧
    (ClassicalSymbol V m s →
      Coordinate.Expansion W F m (Coordinate.transport F (originalAmp F r s))) := by
  let u := fun z => r z / (|(Coordinate.meanDF F z).det| : ℝ)
  have hu : ContDiffOn ℝ ∞ u (kernelDomain W) := by
    have hh := ((Coordinate.det_smooth (Coordinate.mean_smooth hp)).abs hp.2.2).inv
      (fun z hz => abs_ne_zero.mpr (hp.2.2 z hz))
    simpa only [u,div_eq_mul_inv,Pi.inv_apply,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_inv]
      using hr.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hh)
  rw [show Coordinate.transport F (originalAmp F r s) = Coordinate.weighted F u s by
    funext w
    simp only [Coordinate.transport,originalAmp,Coordinate.weighted,Coordinate.coord,
      Coordinate.base,u]
    ring]
  exact ⟨Coordinate.weighted_order hf hu hs,Coordinate.weighted_expansion hp hf hu⟩

lemma inverseConst (a : ℂ) (s : E n → ℂ) (y : E n) :
    inverseFourier (fun ξ => a * s ξ) y = a * inverseFourier s y := by
  unfold inverseFourier
  simp_rw [mul_left_comm _ a (s _)]
  rw [integral_const_mul]
  ring

lemma cutPair (χ : KernelTest V) (b : E n × E n → ℂ) (s : Sym n)
    (a t c d : Fin q) (hw : (W : Set (E n)) ⊆ overlap A p i)
    (hwi : W ≤ patch A i) (φ : KernelTest W) (ψ : KernelTest V)
    (he : ⇑ψ = cut D R i i p χ a t c d (extendKernelTest hwi φ))
    (ρ : E n → ℂ) (ε : ℝ) :
    kernelPairing (cutoffKernel (ProperAction.cut b s) ρ ε) ψ =
    kernelPairing (Coordinate.original (transition A p i)
      (originalAmp (transition A p i) (factor D R i p χ b a t c d) s) ρ ε) φ := by
  rw [cutIntegral D R i i p χ _ a t c d (extendKernelTest hwi φ) ψ he]
  apply integral_congr_ae
  filter_upwards with z
  change density _ _ _ _ _ _ _ _ _ _ _ z * φ z = _
  by_cases h : z ∈ tsupport φ
  · have hz : z ∈ domain p p i i := ⟨hw (φ.tsupport_subset h).1,hw (φ.tsupport_subset h).2⟩
    simp only [density,Set.indicator_of_mem hz,cutoffKernel,ProperAction.cut,
      Coordinate.original,originalAmp,← mul_assoc]
    simp only [mul_assoc,inverseConst,factor,coord]
    ring
  · simp [image_eq_zero_of_notMem_tsupport h]

open KernelLimit

lemma kernelSum {ι : Type} (u : Finset ι) (P : ι → Amplitude n) (L : ι → Kernel W)
    {F : E n → E n} (hp : Coordinate.Patch W F)
    (ho : ∀ e, Coordinate.Order W F m (P e)) (hl : ∀ e, IsAmplitudeKernel (P e) (L e)) :
    IsAmplitudeKernel (∑ e ∈ u, P e) (∑ e ∈ u, L e) := by
  classical
  have hz := (Coordinate.Order.zero (V := W) (F := F) m).amplitude hp
  have ez : IsAmplitudeKernel (0 : Amplitude n) (0 : Kernel W) := by
    obtain ⟨K,hK,_⟩ := distributionLimit hz
    simpa using kernel_sub hz hz hK hK
  induction u using Finset.induction_on with
  | empty => simpa using ez
  | @insert e u h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    have he := (ho e).amplitude hp
    have hn : IsAmplitude W m (-P e) := by
      rw [show -P e = scaleBase (fun _ => -1) (P e) by funext z; simp [scaleBase]]
      exact scale_amp contDiff_const he
    have en : IsAmplitudeKernel (-P e) (-L e) := by simpa using kernel_sub hz he ez (hl e)
    simpa only [sub_neg_eq_add,add_comm] using
      kernel_sub ((Coordinate.Order.sum u ho).amplitude hp) hn ih en

lemma localTerm {cl : Prop} {K : Kernel V} (hk : ChartEntry V m K cl)
    (χ : KernelTest V) (a t c d : Fin q)
    (hw : (W : Set (E n)) ⊆ overlap A p i) (hf : Set.MapsTo (transition A p i) W V)
    (hp : Coordinate.Patch W (transition A p i)) (hwi : W ≤ patch A i) :
    ∃ (P : Amplitude n) (L : Kernel W),
      Coordinate.Order W (transition A p i) m P ∧
      (cl → Coordinate.Expansion W (transition A p i) m P) ∧ IsAmplitudeKernel P L ∧
      ∀ (φ : KernelTest W) (ψ : KernelTest V),
        ⇑ψ = cut D R i i p χ a t c d (extendKernelTest hwi φ) → K ψ = L φ := by
  obtain ⟨b,s,hb,hs,hc,he⟩ := hk
  obtain ⟨ho,hx⟩ := transportOrder hp hf (factorSmooth D R i p χ a t c d hb hw hf) hs
  obtain ⟨L,hl,hl'⟩ := Coordinate.controlled_limit hp (ho.amplitude hp)
  refine ⟨_,L,ho,fun h => hx (hc h),hl,?_⟩
  intro φ ψ hψ
  obtain ⟨ρ,hρ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (he ρ hρ ψ)
  exact (hl' ρ hρ φ).1.congr' (Eventually.of_forall fun ε =>
    (cutPair D R i p χ b s a t c d hw hwi φ ψ hψ ρ ε).symm)

def LocalForm (m : ℝ) (cl : Prop) {O : Opens (E n)} (M : Kernel O) (x : E n) :=
  ∃ (W : Opens (E n)), x ∈ W ∧ ∃ (L : Kernel W), KernelRestriction M L ∧
    ∃ P, IsAmplitude W m P ∧ IsAmplitudeKernel P L ∧ (cl → ClassicalAmplitude W m P)

variable {cl : Prop} {K : MatrixKernel V q q} {B : BundleKernel D R}

lemma inside (hk : EntrywiseKernel (fun L => ChartEntry V m L cl) K)
    (hb : FromChart D R p K B) (a t : Fin q) {x : E n} (hx : x ∈ W)
    (hw : (W : Set (E n)) ⊆ overlap A p i) (hf : Set.MapsTo (transition A p i) W V)
    (hp : Coordinate.Patch W (transition A p i)) :
    LocalForm m cl (diagonalKernel B i a t) x := by
  obtain ⟨α,β,hb⟩ := hb
  have hwi : W ≤ patch A i := fun _ h => (hw h).1
  choose P L ho he hl eq using fun c d =>
    localTerm D R i p (hk c d) (productTest α β) a t c d hw hf hp hwi
  have hs := Coordinate.Order.sum Finset.univ fun c => Coordinate.Order.sum Finset.univ (ho c)
  have ha := hs.amplitude hp
  refine ⟨W,hx,∑ c, ∑ d, L c d,⟨hwi,?_⟩,_,ha,?_,?_⟩
  · intro φ
    obtain ⟨ψ,hψ,h⟩ := hb i i a t (extendKernelTest hwi φ)
    change B.val i i a t _ = _
    rw [h]
    simp only [sum_apply]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => eq c d φ _ (hψ c d)
  · exact kernelSum _ _ _ hp (fun c => Coordinate.Order.sum _ (ho c))
      (fun c => kernelSum _ _ _ hp (ho c) (hl c))
  · intro hc
    exact (Coordinate.Expansion.sum _ fun c =>
      Coordinate.Expansion.sum _ fun d => he c d hc).classical hp ha

open private freq_compact_amp from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction in
lemma zeroForm {O : Opens (E n)} {M : Kernel O} {x : E n} (hx : x ∈ W)
    (h : KernelRestriction M (0 : Kernel W)) : LocalForm m cl M x := by
  have hz : IsAmplitude W m (0 : Amplitude n) :=
    freq_compact_amp contDiff_const (isCompact_empty (X := E n)) (fun _ _ => rfl)
  obtain ⟨L,hl,_⟩ := distributionLimit hz
  refine ⟨W,hx,0,h,0,hz,by simpa using kernel_sub hz hz hl hl,?_⟩
  intro _
  obtain ⟨ρ,hρ⟩ := exists_cutoff n
  obtain ⟨r,hr⟩ := hρ.2.1.isBounded.subset_closedBall (0 : E n)
  refine ⟨hz,fun ξ => 1 - ρ ξ,fun _ => 0,
    ⟨contDiff_const.sub hρ.1,hρ.2.2.mono (fun _ h => sub_eq_zero.mpr h.symm),r,?_⟩,
    fun _ => ⟨contDiffOn_const,by simp⟩,?_⟩
  · intro ξ h
    have h' : ξ ∉ tsupport ρ := fun ht => h.not_ge (by
      simpa [Metric.mem_closedBall] using hr ht)
    simp [image_eq_zero_of_notMem_tsupport h']
  · intro N _
    simpa using! (freq_compact_amp (U := W) (m := m-N) (p := 0) contDiff_const
      (isCompact_empty (X := E n)) (fun _ _ => rfl))

lemma localForm (hv : V ≤ patch A p)
    (hk : EntrywiseKernel (fun L => ChartEntry V m L cl) K)
    (hb : FromChart D R p K B) (a t : Fin q) {x : E n} (hx : x ∈ patch A i) :
    LocalForm m cl (diagonalKernel B i a t) x := by
  obtain ⟨α,β,he⟩ := hb
  have ht : tsupport α ⊆ (A.chart p).target := α.tsupport_subset.trans hv
  let S := (A.chart p).symm '' tsupport α
  by_cases h : (A.chart i).symm x ∈ S
  · obtain ⟨u,hu,heq⟩ := h
    have ho : x ∈ overlap A p i := ⟨hx,by
      rw [Set.mem_preimage,← heq]; exact (A.chart p).map_target (ht hu)⟩
    have hx' : transition A p i x ∈ V := by
      rw [transition,← heq,(A.chart p).right_inv (ht hu)]
      exact α.tsupport_subset hu
    have hu' := (transSmooth A p i).continuousOn.isOpen_inter_preimage (overlapOpen A p i) V.isOpen
    let e : P102.U4.SmoothChart (d := n) ⟨overlap A p i,overlapOpen A p i⟩
        ⟨overlap A i p,overlapOpen A i p⟩ :=
      ⟨transition A i p,transition A p i,transitionMaps i p,transitionMaps p i,
       fun _ h => reverseTransition h,fun _ h => reverseTransition h,
       transSmooth A i p,transSmooth A p i⟩
    obtain ⟨W,hw,hs,hp⟩ := Coordinate.patches hu'
      ((transSmooth A p i).mono Set.inter_subset_left) x ⟨ho,hx'⟩ (e.inv_det_ne_zero ho)
    exact inside D R i p hk ⟨α,β,he⟩ a t hw (hs.trans Set.inter_subset_left)
      (fun _ h => (hs h).2) hp
  · have hc : IsCompact S := IsCompact.image_of_continuousOn α.hasCompactSupport
      ((A.chart p).continuousOn_symm.mono ht)
    let W : Opens (E n) := ⟨_,(A.chart i).continuousOn_symm.isOpen_inter_preimage
      (A.chart i).open_target hc.isClosed.isOpen_compl⟩
    have hw : W ≤ patch A i := Set.inter_subset_left
    refine zeroForm (W := W) ⟨hx,h⟩ ⟨hw,?_⟩
    intro φ
    obtain ⟨ψ,hψ,eq⟩ := he i i a t (extendKernelTest hw φ)
    change B.val i i a t _ = 0
    rw [eq]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    have ez : ψ c d = 0 := by
      ext z
      rw [hψ]
      unfold cut weighted
      by_cases hz : z ∈ domain i i p p
      · by_cases hy : coord i i p p z ∈ tsupport φ
        · have hz' : z.1 ∉ tsupport α := fun hn =>
            (φ.tsupport_subset hy).1.2 ⟨_,hn,((A.chart i).left_inv hz.1.2).symm⟩
          have h0 : productTest α β z = 0 := by
            change α z.1 * β z.2 = 0
            rw [image_eq_zero_of_notMem_tsupport hz',zero_mul]
          simp [hz,h0]
        · have h0 : extendKernelTest hw φ (coord i i p p z) = 0 :=
            image_eq_zero_of_notMem_tsupport hy
          simp [hz]; exact Or.inr h0
      · exact Set.indicator_of_notMem hz _
    rw [ez,map_zero]

lemma globalOrder (hv : V ≤ patch A p)
    (hk : EntrywiseKernel (fun L => ChartEntry V m L cl) K)
    (hs : EntrywiseKernel SmoothOffDiagonal K)
    (hb : FromChart D R p K B) : IsBundlePsi m B := by
  have ho := smoothOff D R p hv hs hb
  refine ⟨ho,?_⟩
  intro i a b
  constructor
  · have e : away i i = {z | z ∈ kernelDomain (patch A i) ∧ z.1 ≠ z.2} := by
      ext z
      exact ⟨fun h => ⟨h.1,fun hn => h.2 (congrArg (A.chart i).symm hn)⟩,
        fun h => ⟨h.1,fun hn => h.2 ((A.chart i).symm.injOn h.1.1 h.1.2 hn)⟩⟩
    obtain ⟨g,hg,eg⟩ := ho i i a b
    refine ⟨g,?_,fun φ hφ => eg φ ?_⟩
    · rw [← e]; exact hg
    · rw [← e] at hφ; exact hφ
  intro x hx
  obtain ⟨W,hw,L,hr,P,hp,he,_⟩ := localForm D R i p hv hk hb a b hx
  exact ⟨W,hw,L,hr,P,hp,he⟩

/-- The cutoff formula gives genuine local left symbols in every frame
when its chart symbol is classical. -/
theorem orderOfModel {b : Mat n q q} (hv : V ≤ patch A p)
    (hk : CompactModel V W m b K) (hb : FromChart D R p K B) :
    IsBundlePsi m B ∧ (EntrywiseSym (ClassicalSymbol V m) b → IsClassicalBundlePsi m B) := by
  let cl := EntrywiseSym (ClassicalSymbol V m) b
  have hq : EntrywiseKernel (fun L => ChartEntry V m L cl) K := by
    intro i j
    obtain ⟨χ,s,hχ,hs,hc,he⟩ := hk.2.2.2.2.2 i j
    exact ⟨χ,s,hχ,hs,fun h => hc (h i j),he⟩
  have hB := globalOrder D R p hv hq (fun i j => (hk.1 i j).1.1) hb
  refine ⟨hB,fun hc => ⟨hB.1,fun i j k => ⟨hB.2 i j k,?_⟩⟩⟩
  intro x hx
  obtain ⟨X,hx',L,hr,P,_,he,hcl⟩ := localForm D R i p hv hq hb j k hx
  obtain ⟨Y,hy,_,ha⟩ := InverseClassicalLocal.left hx' hr (hcl hc) he
  exact ⟨Y,hy,ha⟩

end Local
end Transport
end Extension

section PrincipalFields
open scoped ContDiff
open Change

/-- A classical entry determines a smooth homogeneous function on its
punctured coordinate domain. Values outside that domain are immaterial. -/
lemma principalEntry {K : Kernel V} (hk : IsClassicalPsi m K) :
    ∃ f : Sym n, HomogeneousOn V m f ∧
      ContDiffOn ℝ ∞ f ((V : Set _) ×ˢ {ξ | ξ ≠ 0}) ∧
      ∀ x ∈ V, ∀ ξ, ξ ≠ 0 → ∀ c, PrincipalAt K m x ξ c ↔ c = f (x,ξ) := by
  classical
  have hex (z : E n × E n) : ∃ c, z.1 ∈ V → PrincipalAt K m z.1 z.2 c := by
    by_cases hx : z.1 ∈ V
    · obtain ⟨c,hc⟩ := principal_exists hk hx z.2
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using hex
  refine ⟨f,?_,?_,fun x hx ξ hn c =>
    ⟨fun h => h.unique (hf (x,ξ) hx) hn, fun h => h.symm ▸ hf (x,ξ) hx⟩⟩
  · intro x hx ξ hn r hr
    exact (hf (x,r • ξ) hx).unique ((hf (x,ξ) hx).scale hn hr) (smul_ne_zero hr.ne' hn)
  · apply contDiffOn_of_locally_contDiffOn
    rintro ⟨x,ξ⟩ ⟨hx,_⟩
    obtain ⟨W,hw,a,ha,χ,b,hb⟩ := hk.2 x hx
    refine ⟨(W : Set _) ×ˢ Set.univ,W.isOpen.prod isOpen_univ,⟨hw,trivial⟩,
      (hb.2.2.1 0).2.congr_mono ?_ (fun _ h => ⟨h.2.1,h.1.2⟩)⟩
    intro z hz
    exact (hf z hz.1.1).unique
      ⟨W,a,b 0,hz.2.1,ha,⟨χ,b,hb,fun _ _ _ _ => rfl⟩,rfl⟩ hz.1.2

lemma transitionNonzero {i j : A.Index} {t ξ : E n} (ht : t ∈ overlap A i j)
    (hn : ξ ≠ 0) : cotangentTransition A i j t ξ ≠ 0 := by
  obtain ⟨w,hj,hx,hξ⟩ := realizeCoord ((A.chart j).map_target ht.1) hn
  have hi : w.val.1 ∈ (A.chart i).source := hx.symm ▸ ht.2
  have e := w.2 i hi
  rw [w.val.2.glue i j hi hj,hξ,hx,(A.chart j).right_inv ht.1] at e
  exact e

/-- Use the actual matrix frame change, including the cotangent change,
to glue the entrywise representatives for a square system. -/
theorem principalField {R : FrameBundle A q} {P : BundleKernel D R}
    (hp : IsClassicalBundlePsi m P) : ∃ f, BundleCalculus.Principal m P f := by
  choose g hg hs he using fun i a b => principalEntry (hp.2 i a b)
  let f : BundleCalculus.Field A q q := fun i z a b => g i a b z
  refine ⟨f,⟨fun i => ⟨hg i,hs i⟩,?_⟩,fun i x hx ξ hn a b => he i a b x hx ξ hn⟩
  intro i j t ht ξ hn
  let F := Conic.atlasChange A i j
  have ht' : t ∈ Conic.overlapOpen A i j := ht
  have hu := F.mapsTo ht'
  have hc : EntrywiseKernel (IsClassicalPsi m) (Conic.overlapKernel P i j) :=
    fun a b => classical_restrict (hp.2 i a b) (Conic.overlapLe A j i)
  obtain ⟨M,hM⟩ := framePrincipal F (Conic.frameValid R i j) (Conic.frameValid D i j)
    false m _ _ hc (Conic.atlasConjugate P i j) t ht' ξ hn
  have h₁ : f i (transition A i j t,cotangentTransition A i j t ξ) = M := by
    ext a b
    have e := (hM a b).1
    rw [Conic.dualFormula F ht'] at e
    apply (e _).mp
    exact principal_restrict ((he i a b _ hu.1 _ (transitionNonzero ht hn) _).mpr rfl)
      (Conic.overlapLe A j i) hu
  have h₂ : f j (t,ξ) = (R.S i j t)⁻¹ * M * D.S i j t := by
    ext a b
    exact ((hM a b).2 _).mp (principal_restrict ((he j a b t ht.1 ξ hn _).mpr rfl)
      (Conic.overlapLe A i j) ht')
  rw [h₁,h₂,← mul_assoc,← mul_assoc,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr ((Conic.frameValid R i j).2 t ht')),one_mul]
end PrincipalFields

section Realization
variable {R : FrameBundle A q} {P : BundleKernel D R} {w : PuncturedCotangent A}

/-- Turn the localized asymptotic expansion into an actual, proper, rapid
error for one order of multiplication. -/
lemma realizeError (expand : InverseProductExpansion.Expected.error)
    {K : BundleKernel R D} {L : BundleKernel D R} {i : A.Index}
    {G : Set (E n × E n)} (hk : Proper m K) (hl : Proper (-m) L)
    (hv : V ≤ patch A i)
    (ha : Composition.LocalMatrixSymbol V m (diagonalKernel K i) a)
    (hb : Composition.LocalMatrixSymbol V (-m) (diagonalKernel L i) b)
    (hr : RapidRemainders V G a b) :
    ∃ F, Proper 0 F ∧ Error K L F ∧ ∀ y ∈ liftCone A i G, BundleRapidAt F y := by
  obtain ⟨F,hF,he,⟨c,hc,hrem⟩,_⟩ := expand hk hl i V a b hv ha hb
  refine ⟨F,hF,he,?_⟩
  rintro y ⟨h,hy⟩
  exact rapidAt_of_expansion i y h hy hr hc hrem

end Realization
end JointExpansions.AN19.MicrolocalInverse
end

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.MicrolocalInverse
open BundleCalculus
namespace LocalProduct

variable {n q r s : ℕ} {A : SmoothAtlas n} {D : FrameBundle A q}
  {R : FrameBundle A r} {B : FrameBundle A s} {m l : ℝ} {p i j : A.Index}

lemma properSub {K L : BundleKernel D R} (h : Proper m K) (g : Proper m L) :
    Proper m (difference K L) :=
  ⟨properSupportDifference h.1 g.1,bundlePsiDifference h.2 g.2⟩

lemma supportMono {u v : ℕ} {X : FrameBundle A u} {Y : FrameBundle A v} {K : BundleKernel D R} {L : BundleKernel X Y} (h : BundleProperlySupported K)
    (hs : bundleKernelSupport L ⊆ bundleKernelSupport K) : BundleProperlySupported L :=
  ⟨fun C hc => (h.1 C hc).of_isClosed_subset
    ((supportClosed L).inter (hc.isClosed.preimage continuous_fst)) (fun _ e => ⟨hs e.1,e.2⟩),
   fun C hc => (h.2 C hc).of_isClosed_subset
    ((supportClosed L).inter (hc.isClosed.preimage continuous_snd)) (fun _ e => ⟨hs e.1,e.2⟩)⟩

def null (D : FrameBundle A q) : BundleKernel D D where
  val _ _ _ _ := 0
  glue := by
    intro i j k l a b φ hφ
    choose ψ hψ using fun c d => Extension.uncut D D i j k l a b c d φ hφ
    refine ⟨ψ,?_,by simp⟩
    intro c d
    rw [hψ]
    unfold Extension.weighted Extension.domain
    congr 1
    funext z
    unfold Extension.weight Extension.coord
    ring

lemma nullAct (i j : A.Index) (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction (null D) i j u v = 0 := by simp [bundleKernelAction,null]

lemma nullProper (m : ℝ) (D : FrameBundle A q) : Proper m (null D) := by
  have h : bundleKernelSupport (null D) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨i,hi⟩ := A.cover z.1
    obtain ⟨j,hj⟩ := A.cover z.2
    exact hz ⟨i,j,_,hi,hj,(rectangle (patch A i) (patch A j)).isOpen,
      ⟨(A.chart i).map_source hi,(A.chart j).map_source hj⟩,Set.Subset.rfl,fun _ _ _ _ => rfl⟩
  exact ⟨⟨by simp [h],by simp [h]⟩,
    (fun _ _ _ _ => ⟨0,contDiffOn_const,fun _ _ => by simp [null]⟩),
    fun _ _ _ => Composition.psi_zero⟩

def HasOutputs (K : BundleKernel D R) :=
  ∀ j u, ∃ N s w, Output K j u N s w

/-- An error for the zero pair realizes minus the identity. Subtracting
it recovers actual products without needing any higher symbol laws. -/
lemma balanced (expand : InverseProductExpansion.Expected.error) (p : A.Index)
    {R : FrameBundle A q} {K : BundleKernel R D} {L : BundleKernel D R}
    (hk : Proper m K) (hl : Proper (-m) L) :
    ∃ M, Product K L M ∧ Proper 0 M := by
  have localEmpty {t : ℝ} {D R : FrameBundle A q} {F : BundleKernel D R} (h : Proper t F) :
      ∃ a, Composition.LocalMatrixSymbol ⊥ t (diagonalKernel F p) a := by
    by_cases hn : (patch A p : Set (E n)).Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨W,_,a,ha⟩ := Conic.componentExists Change.reduction (h.2.2 p) hx
      exact ⟨a,fun u v => restrictLeft bot_le (ha u v)⟩
    · have eq : ∀ a b, diagonalKernel F p a b = 0 := by
        intro a b
        apply ContinuousLinearMap.ext
        intro φ
        have ez : φ = 0 := by
          ext z
          exact image_eq_zero_of_notMem_tsupport (fun h => hn ⟨_,(φ.tsupport_subset h).1⟩)
        rw [ez,map_zero,map_zero]
      exact ⟨0,fun a b => by rw [eq]; exact Composition.local_zero bot_le⟩
  obtain ⟨a,ha⟩ := localEmpty hk
  obtain ⟨b,hb⟩ := localEmpty hl
  obtain ⟨E,hE,⟨M,hm,he⟩,_⟩ := expand hk hl p ⊥ a b bot_le ha hb
  have hz := nullProper 0 D
  obtain ⟨z,hz'⟩ := localEmpty hz
  obtain ⟨Z,hZ,⟨N,hN,eN⟩,_⟩ := expand hz (by simpa using hz : Proper (-0) (null D))
    p ⊥ z z bot_le hz' (by simpa using hz')
  refine ⟨difference E Z,?_,properSub hE hZ⟩
  intro j u
  refine ⟨(hm j u).1,fun m s w hw i v => ?_⟩
  obtain ⟨t,a,b,hout⟩ := (hN j u).1
  rw [difference_action,he,eN,(hN j u).2 _ _ _ hout,(hm j u).2 _ _ _ hw]
  simp [nullAct]

lemma outputs (expand : InverseProductExpansion.Expected.error) (p : A.Index)
    {K : BundleKernel D D} (hk : Proper m K) : HasOutputs K := by
  obtain ⟨M,hM,_⟩ := balanced expand p (nullProper (-m) D) (by rwa [neg_neg] : Proper (- -m) K)
  exact fun j u => (hM j u).1

lemma productSubLeft {K L : BundleKernel B R} {T : BundleKernel D B}
    {M N : BundleKernel D R} (h : Product K T M) (g : Product L T N) :
    Product (difference K L) T (difference M N) := by
  intro j u
  refine ⟨(h j u).1,fun t a b hb i v => ?_⟩
  simp only [difference_action,(h j u).2 t a b hb,(g j u).2 t a b hb,Finset.sum_sub_distrib]

lemma productSubRight {K : BundleKernel B R} {L T U : BundleKernel D B}
    {M N : BundleKernel D R} (h : Product K L M) (g : Product K T N)
    (hu : HasOutputs U) (e : ∀ i j u v, bundleKernelAction U i j u v =
      bundleKernelAction L i j u v - bundleKernelAction T i j u v) :
    Product K U (difference M N) := by
  intro j u
  refine ⟨hu j u,?_⟩
  intro n s w hw i v
  obtain ⟨m,t,y,hy⟩ := (g j u).1
  let I := Fin n ⊕ Fin m
  let d := (Fintype.equivFin I).symm
  let f : I → Σ a, Tests A a _ :=
    Sum.elim (fun k => ⟨s k,w k⟩) (fun k => ⟨t k,y k⟩)
  have eq (a : (Σ a, Tests A a _) → ℂ) :
      ∑ k, a (f (d k)) = (∑ k, a ⟨s k,w k⟩) + ∑ k, a ⟨t k,y k⟩ :=
    (d.sum_comp (fun k => a (f k))).trans (Fintype.sum_sum_type _)
  have hout : Output L j u _ (fun k => (f (d k)).1) (fun k => (f (d k)).2) := by
    apply output_iff.mpr
    intro a b
    refine Eq.trans ?_ (eq (fun c => identityPair B a c.1 c.2 b)).symm
    rw [← output_iff.mp hw,← output_iff.mp hy,e,sub_add_cancel]
  rw [difference_action,(h j u).2 _ _ _ hout,(g j u).2 _ _ _ hy,sub_eq_iff_eq_add]
  exact eq (fun c => bundleKernelAction K i c.1 c.2 v)


structure Window (A : SmoothAtlas n) where
  val : A.Base → ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (val ∘ (A.chart i).symm) (patch A i)

def Window.atChart (f : Window A) (i : A.Index) := f.val ∘ (A.chart i).symm

def unitWin (A : SmoothAtlas n) : Window A := ⟨fun _ => 1, fun _ => contDiffOn_const⟩

def window (χ : TestSpace (patch A p)) : Window A where
  val := liftCut A p χ
  smooth := by
    intro i x hx
    have hb : (A.chart i).symm x ∈ (A.chart i).source := (A.chart i).map_target hx
    by_cases ht : (A.chart i).symm x ∈ (A.chart p).source
    · have h : x ∈ overlap A p i := ⟨hx,ht⟩
      have e : liftCut A p χ ∘ (A.chart i).symm =ᶠ[𝓝 x] χ ∘ transition A p i := by
        filter_upwards [(overlapOpen A p i).mem_nhds h] with y hy
        exact Set.indicator_of_mem (show (A.chart i).symm y ∈ (A.chart p).source from hy.2) (fun a => χ (A.chart p a))
      exact ((χ.contDiff.contDiffAt.comp x ((transSmooth A p i).contDiffAt
        ((overlapOpen A p i).mem_nhds h))).congr_of_eventuallyEq e).contDiffWithinAt
    · have hc := IsCompact.image_of_continuousOn χ.hasCompactSupport
        ((A.chart p).continuousOn_symm.mono χ.tsupport_subset)
      have hn : (A.chart i).symm x ∉ (A.chart p).symm '' tsupport χ := by
        rintro ⟨y,hy,e⟩
        exact ht (e ▸ (A.chart p).map_target (χ.tsupport_subset hy))
      apply ContDiffAt.contDiffWithinAt
      apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
      filter_upwards [(A.chart i).continuousAt_symm hx (hc.isClosed.isOpen_compl.mem_nhds hn)]
        with y hy
      change liftCut A p χ ((A.chart i).symm y) = 0
      by_cases h : (A.chart i).symm y ∈ (A.chart p).source
      · rw [liftCut,Set.indicator_of_mem h]
        exact image_eq_zero_of_notMem_tsupport fun e => hy ⟨_,e,(A.chart p).left_inv h⟩
      · exact Set.indicator_of_notMem h (fun a => χ (A.chart p a))

lemma winSelf (χ : TestSpace (patch A p)) {x} (hx : x ∈ patch A p) :
    (window χ).atChart p x = χ x := by
  change liftCut A p χ ((A.chart p).symm x) = _
  rw [liftCut,Set.indicator_of_mem ((A.chart p).map_target hx),(A.chart p).right_inv hx]

def times (f : Window A) (u : Tests A j q) : Tests A j q :=
  fun b => P102.U4.coefficientTestProduct ⟨f.atChart j,f.smooth j⟩ (u b)

lemma times_eval (f : Window A) (u : Tests A j q) (b x) :
    times f u b x = f.atChart j x * u b x := rfl

lemma times_one (u : Tests A j q) : times (unitWin A) u = u := by
  ext a x
  exact one_mul _

lemma shift (f : Window A) (u : Tests A j q) (v : Tests A i q) :
    identityPair D i j (times f u) v = identityPair D i j u (times f v) := by
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ overlap A j i
  · have e : f.atChart j (transition A j i x) = f.atChart i x := by
      simp only [Window.atChart,Function.comp_apply,transition,(A.chart j).left_inv h.2]
    simp only [components,Set.indicator_of_mem h,Matrix.mulVec,dotProduct,times_eval,e]
    rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp [components,Set.indicator_of_notMem h]

def coeff (f g : Window A) (i j : A.Index) (z : E n × E n) :=
  f.atChart i z.1 * g.atChart j z.2

lemma coeffSmooth (f g : Window A) (i j : A.Index) :
    ContDiffOn ℝ ∞ (coeff f g i j) (rectangle (patch A i) (patch A j)) :=
  ((f.smooth i).comp contDiffOn_fst fun _ h => h.1).mul
    ((g.smooth j).comp contDiffOn_snd fun _ h => h.2)

lemma multExists {W : Opens (E n × E n)} {b : E n × E n → ℂ}
    (hb : ContDiffOn ℝ ∞ b W) :
    ∃ T : TestFunction W ℂ ⊤ →L[ℂ] TestFunction W ℂ ⊤,
      ∀ φ x, T φ x = b x * φ x := by
  obtain ⟨T,hT⟩ := Extension.weightedCLM (U := W) (W := W) W.isOpen hb contDiffOn_id
    (fun K h => ⟨K,h,h,fun φ hs z hz => hs (subset_tsupport φ (by
      by_contra he
      apply hz
      simp [Extension.weighted,show φ z = 0 from not_not.mp he]) : z ∈ tsupport φ)⟩)
  refine ⟨T,fun φ z => ?_⟩
  rw [hT]
  by_cases h : z ∈ W
  · exact Set.indicator_of_mem h _
  · rw [Extension.weighted,Set.indicator_of_notMem h,image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from fun e => h (φ.tsupport_subset e)),mul_zero]

def mult {W : Opens (E n × E n)} {b : E n × E n → ℂ} (hb : ContDiffOn ℝ ∞ b W) :=
  (multExists hb).choose

lemma mult_eval {W : Opens (E n × E n)} {b : E n × E n → ℂ} (hb : ContDiffOn ℝ ∞ b W)
    (φ : TestFunction W ℂ ⊤) (z) : mult hb φ z = b z * φ z :=
  (multExists hb).choose_spec φ z

lemma mult_sub {W : Opens (E n × E n)} {b : E n × E n → ℂ} (hb : ContDiffOn ℝ ∞ b W)
    (φ : TestFunction W ℂ ⊤) : tsupport (mult hb φ) ⊆ tsupport φ :=
  closure_mono (fun z h => right_ne_zero_of_mul
    (show b z * φ z ≠ 0 by rw [← mult_eval hb]; exact h))

def trim (f g : Window A) (K : BundleKernel D R) : BundleKernel D R where
  val i j a b := (K.val i j a b).comp (mult (coeffSmooth f g i j))
  glue := by
    intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,e⟩ := K.glue i j k l a b φ hφ
    obtain ⟨θ,hθ,t⟩ := K.glue i j k l a b (mult (coeffSmooth f g i j) φ)
      ((mult_sub _ _).trans hφ)
    refine ⟨ψ,hψ,t.trans ?_⟩
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    apply congrArg (K.val k l c d)
    ext z
    change θ c d z = mult (coeffSmooth f g k l) (ψ c d) z
    rw [hθ,mult_eval,hψ]
    by_cases h : z ∈ overlap A i k ×ˢ overlap A j l
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,mult_eval]
      simp only [coeff,Window.atChart,Function.comp_apply,transition,
        (A.chart i).left_inv h.1.2,(A.chart j).left_inv h.2.2]
      ring
    · simp [Set.indicator_of_notMem h]

lemma trimAct (f g : Window A) (K : BundleKernel D R)
    (u : Tests A j q) (v : Tests A i r) :
    bundleKernelAction (trim f g K) i j u v =
      bundleKernelAction K i j (times g u) (times f v) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  apply congrArg (K.val i j a b)
  ext z
  change mult (coeffSmooth f g i j) (productTest (v a) (u b)) z = _
  rw [mult_eval]
  change (f.atChart i z.1 * g.atChart j z.2) * (v a z.1 * u b z.2) =
    (f.atChart i z.1 * v a z.1) * (g.atChart j z.2 * u b z.2)
  ring

lemma trimSupport (f g : Window A) (K : BundleKernel D R) :
    bundleKernelSupport (trim f g K) ⊆ bundleKernelSupport K := by
  intro z hz h
  obtain ⟨i,j,W,hi,hj,ho,hm,hs,hv⟩ := h
  exact hz ⟨i,j,W,hi,hj,ho,hm,hs,fun a b φ hφ => hv a b _ ((mult_sub _ _).trans hφ)⟩


open private Patch patch_cover weighted_patch Realized weightedTest from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open KernelLimit

lemma psiWeight {V : Opens (E n)} {K : Kernel V} (hk : IsPsi m K)
    {b : E n × E n → ℂ} (hb : ContDiffOn ℝ ∞ b (kernelDomain V)) :
    IsPsi m (K.comp (mult hb)) := by
  constructor
  · obtain ⟨k,hk,he⟩ := hk.1
    refine ⟨k*b,hk.mul (hb.mono fun _ h => h.1),fun φ hφ => ?_⟩
    rw [ContinuousLinearMap.comp_apply,he _ ((mult_sub _ _).trans hφ)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [mult_eval,Pi.mul_apply,mul_assoc]
  intro x hx
  obtain ⟨O,hO,ho⟩ := patch_cover hk (x,x) ⟨hx,hx⟩
  obtain ⟨S,hS,hxS,hsub⟩ := exists_compact_between (isCompact_singleton (x := (x,x)))
    (hO.1.inter (kernelDomain V).isOpen) (Set.singleton_subset_iff.mpr ⟨ho,hx,hx⟩)
  obtain ⟨T,hT,hxT,hTS⟩ := exists_compact_between (isCompact_singleton (x := (x,x)))
    isOpen_interior hxS
  obtain ⟨c,hc,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hT.isClosed hTS
  let d := fun z => (c z : ℂ) * b z
  have hd : tsupport d ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro z hz
    apply interior_subset
    rw [← hs]
    exact fun e => hz (by simp [d,e])
  have hdc : ContDiff ℝ ∞ d :=
    Extension.smoothZero (kernelDomain V).isOpen
      ((Complex.ofRealCLM.contDiff.comp hc).contDiffOn.mul hb)
      (hd.trans (hsub.trans Set.inter_subset_right))
  obtain ⟨L,⟨p,hp,hl⟩,e⟩ := weighted_patch hO d hdc (hd.trans (hsub.trans Set.inter_subset_left))
  obtain ⟨X,Y,hX,hx',hY,hy',h⟩ := mem_nhds_prod_iff'.mp
    (isOpen_interior.mem_nhds (hxT rfl))
  let U : Opens (E n) := ⟨(V : Set _) ∩ (X ∩ Y),V.isOpen.inter (hX.inter hY)⟩
  have hu : U ≤ V := Set.inter_subset_left
  refine ⟨U,⟨hx,hx',hy'⟩,restrictKernel U L,⟨hu,fun φ => ?_⟩,p,restrictAmp hu hp,
    restrictAmpKernel hu hl⟩
  rw [restrictApply hu,e,ContinuousLinearMap.comp_apply]
  apply congrArg K
  apply TestFunction.ext
  intro z
  rw [mult_eval]
  change b z * φ z = d z * φ z
  by_cases hz : z ∈ tsupport φ
  · have hh := φ.tsupport_subset hz
    simp [d,(he z).mp (interior_subset (h ⟨hh.1.2.1,hh.2.2.2⟩))]
  · simp [image_eq_zero_of_notMem_tsupport hz]

lemma trimOff (f g : Window A) {K : BundleKernel D R} (hk : BundleSmoothOffDiagonal K) :
    BundleSmoothOffDiagonal (trim f g K) := by
  intro i j a b
  obtain ⟨k,hk,he⟩ := hk i j a b
  refine ⟨k * coeff f g i j,hk.mul ((coeffSmooth f g i j).mono (fun _ h => h.1)),
    fun φ hφ => ?_⟩
  change K.val i j a b (mult (coeffSmooth f g i j) φ) = _
  rw [he _ ((mult_sub _ _).trans hφ)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [mult_eval,Pi.mul_apply,mul_assoc]

lemma trimProper (f g : Window A) {K : BundleKernel D R} (hk : Proper m K) :
    Proper m (trim f g K) :=
  ⟨supportMono hk.1 (trimSupport f g K),trimOff f g hk.2.1,
    fun i a b => psiWeight (hk.2.2 i a b) (coeffSmooth f g i i)⟩

lemma restrictTrim {V : Opens (E n)} (hv : V ≤ patch A i) (f g : Window A)
    (K : BundleKernel D R) (a b) :
    restrictKernel V (diagonalKernel (trim f g K) i a b) =
    (restrictKernel V (diagonalKernel K i a b)).comp
      (mult (W := kernelDomain V) ((coeffSmooth f g i i).mono (Set.prod_mono hv hv))) := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [restrictApply hv,ContinuousLinearMap.comp_apply,restrictApply hv]
  apply congrArg (K.val i i a b)
  apply TestFunction.ext
  intro z
  erw [mult_eval,mult_eval]
  rfl

lemma trimRegular {K : BundleKernel D R} (hk : Proper m K) (f g f' g' : Window A)
    (h : ∀ i x, x ∈ patch A i →
      (∃ V : Opens (E n), x ∈ V ∧ V ≤ patch A i ∧
        ∀ a b, IsSmoothingKernel (restrictKernel V (diagonalKernel K i a b))) ∨
      ∀ᶠ y in 𝓝 (x,x), coeff f g i i y = coeff f' g' i i y) (s : ℝ) :
    Proper s (difference (trim f g K) (trim f' g' K)) := by
  have H := properSub (trimProper f g hk) (trimProper f' g' hk)
  refine ⟨H.1,H.2.1,fun i a b => ⟨(H.2.2 i a b).1,?_⟩⟩
  let M := diagonalKernel (difference (trim f g K) (trim f' g' K)) i a b
  intro x hx
  suffices ∃ V : Opens (E n), x ∈ V ∧ V ≤ patch A i ∧ IsPsi s (restrictKernel V M) by
    obtain ⟨V,hm,hv,hp⟩ := this
    obtain ⟨W,hw,L,⟨hwv,e⟩,ha⟩ := hp.2 x hm
    refine ⟨W,hw,L,⟨hwv.trans hv,fun φ => ?_⟩,ha⟩
    rw [← e,restrictApply hv]
    rfl
  rcases h i x hx with ⟨V,hx',hv,he⟩|he
  · refine ⟨V,hx',hv,?_⟩
    have hm : restrictKernel V M =
        restrictKernel V (diagonalKernel (trim f g K) i a b) -
        restrictKernel V (diagonalKernel (trim f' g' K) i a b) := rfl
    rw [hm,restrictTrim hv,restrictTrim hv]
    exact psiSub (psiWeight (ProperCalculus.psi_of_smooth (he a b) s) _)
      (psiWeight (ProperCalculus.psi_of_smooth (he a b) s) _)
  · obtain ⟨X,Y,hX,hx',hY,hy',hs⟩ := mem_nhds_prod_iff'.mp he
    let V : Opens (E n) := ⟨(patch A i : Set _) ∩ (X ∩ Y),(patch A i).isOpen.inter (hX.inter hY)⟩
    have hv : V ≤ patch A i := Set.inter_subset_left
    refine ⟨V,⟨hx,hx',hy'⟩,hv,?_⟩
    have h0 : restrictKernel V M = 0 := by
      apply ContinuousLinearMap.ext
      intro φ
      rw [restrictApply hv]
      change K.val i i a b (mult (coeffSmooth f g i i) (extendKernelTest hv φ)) -
        K.val i i a b (mult (coeffSmooth f' g' i i) (extendKernelTest hv φ)) = 0
      apply sub_eq_zero.mpr
      apply congrArg (K.val i i a b)
      apply TestFunction.ext
      intro z
      erw [mult_eval,mult_eval]
      by_cases hz : z ∈ tsupport φ
      · have hh := φ.tsupport_subset hz
        rw [show coeff f g i i z = coeff f' g' i i z from hs ⟨hh.1.2.1,hh.2.2.2⟩]
      · change _ * φ z = _ * φ z
        rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
    rw [h0]
    exact Composition.psi_zero


def Small (p : A.Index) (K : BundleKernel D R) : Prop :=
  ∃ S : Set A.Base, IsCompact S ∧ S ⊆ (A.chart p).source ∧
    ∀ w ∈ bundleMicrosupport K, w.val.1 ∈ S

lemma nearWindow (χ : TestSpace (patch A p)) (x : A.Base) :
    (∀ᶠ y in 𝓝 x, (window χ).val y = 0) ∨
      x ∈ (A.chart p).symm '' tsupport χ := by
  refine or_iff_not_imp_right.mpr fun hn => ?_
  have hc := IsCompact.image_of_continuousOn χ.hasCompactSupport
    ((A.chart p).continuousOn_symm.mono χ.tsupport_subset)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy
  change liftCut A p χ y = 0
  by_cases h : y ∈ (A.chart p).source
  · rw [liftCut,Set.indicator_of_mem h]
    exact image_eq_zero_of_notMem_tsupport fun e => hy ⟨_,e,(A.chart p).left_inv h⟩
  · exact Set.indicator_of_notMem h (fun a => χ (A.chart p a))

def Covers (χ ψ : TestSpace (patch A p)) :=
  ∀ t ∈ tsupport χ, ∀ᶠ y in 𝓝 t, ψ y = 1

lemma Covers.aux {χ ψ : TestSpace (patch A p)} (h : Covers χ ψ) (x : A.Base) :
    (∀ᶠ y in 𝓝 x, (window χ).val y = 0) ∨
      (∀ᶠ y in 𝓝 x, (window ψ).val y = 1) := by
  rcases nearWindow χ x with e|⟨y,hy,rfl⟩
  · exact Or.inl e
  right
  have hx := (A.chart p).map_target (χ.tsupport_subset hy)
  have hh := h y hy
  rw [← (A.chart p).right_inv (χ.tsupport_subset hy)] at hh
  filter_upwards [(A.chart p).open_source.mem_nhds hx,(A.chart p).continuousAt hx hh]
    with t ht h'
  exact (Set.indicator_of_mem ht (fun a => ψ (A.chart p a))).trans h'

lemma Covers.times {χ ψ : TestSpace (patch A p)} (h : Covers χ ψ) (u : Tests A i q) :
    LocalProduct.times (window χ) (LocalProduct.times (window ψ) u) =
      LocalProduct.times (window χ) u := by
  ext b x
  simp only [times_eval,Window.atChart,Function.comp_apply]
  rcases h.aux ((A.chart i).symm x) with h|h <;> simp [h.self_of_nhds]

lemma windowFor {S : Set A.Base} (hs : IsCompact S) (hp : S ⊆ (A.chart p).source) :
    ∃ χ : TestSpace (patch A p), ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (window χ).val y = 1 := by
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := patch A p)
    (hs.image_of_continuousOn ((A.chart p).continuousOn.mono hp))
    (Set.image_subset_iff.mpr (fun _ h => (A.chart p).map_source (hp h)))
  refine ⟨χ,fun x hx => ?_⟩
  filter_upwards [(A.chart p).open_source.mem_nhds (hp hx),
    (A.chart p).continuousAt (hp hx) (hχ _ ⟨x,hx,rfl⟩)] with t ht h
  exact (Set.indicator_of_mem ht (fun a => χ (A.chart p a))).trans h

lemma trimUnit (K : BundleKernel D R) : trim (unitWin A) (unitWin A) K = K := by
  have e : ∀ i j a b, (trim (unitWin A) (unitWin A) K).val i j a b = K.val i j a b := by
    intro i j a b
    apply ContinuousLinearMap.ext
    intro φ
    apply congrArg (K.val i j a b)
    apply TestFunction.ext
    intro z
    change mult (coeffSmooth (unitWin A) (unitWin A) i j) φ z = φ z
    rw [mult_eval]
    exact show 1 * 1 * φ z = φ z by ring
  have extK (K L : BundleKernel D R) (h : K.val = L.val) : K = L := by
    cases K; cases L; congr
  exact extK _ _ (funext fun i => funext fun j => funext fun a => funext (e i j a))

lemma reduceSmall (loc : MicroIdeal.Expected.localSmoothing)
    {K : BundleKernel D R} (hk : Proper m K) (ht : Small p K) :
    ∃ χ : TestSpace (patch A p), ∀ s : ℝ,
      Proper s (difference (trim (window χ) (window χ) K) K) := by
  obtain ⟨S,hs,hp,hkS⟩ := ht
  obtain ⟨χ,hχ⟩ := windowFor hs hp
  refine ⟨χ,fun s => ?_⟩
  suffices Proper s (difference (trim (window χ) (window χ) K)
      (trim (unitWin A) (unitWin A) K)) by rwa [trimUnit] at this
  apply trimRegular hk
  intro i x hx
  by_cases h : (A.chart i).symm x ∈ S
  · right
    have e := (A.chart i).continuousAt_symm hx (hχ _ h)
    filter_upwards [continuousAt_fst e,continuousAt_snd e] with z h₁ h₂
    exact congrArg₂ (· * ·) (show (window χ).atChart i z.1 = 1 from h₁)
      (show (window χ).atChart i z.2 = 1 from h₂)
  left
  let V : Opens (E n) := ⟨_,(A.chart i).continuousOn_symm.isOpen_inter_preimage
    (A.chart i).open_target hs.isClosed.isOpen_compl⟩
  have hv : V ≤ patch A i := Set.inter_subset_left
  refine ⟨V,⟨hx,h⟩,hv,fun a b => loc (hk.2.2 i a b)
    ⟨hv,fun φ => (restrictApply hv _ φ).symm⟩ ?_⟩
  intro z hz hy
  obtain ⟨w,hi,hx,hξ⟩ := realizeCoord ((A.chart i).map_target hz.1) hz.2.1
  have hr : BundleRapidAt K w := by
    by_contra hn
    have hw := hkS w hn
    rw [hx] at hw
    exact hy.2 hw
  have he := (Conic.bundle.1 hk.2 w i hi).mp hr a b
  rw [hξ,hx,(A.chart i).right_inv hz.1] at he
  exact hz.2.2 he

lemma sides {χ ψ : TestSpace (patch A p)} (h : Covers χ ψ)
    {K : BundleKernel D R} (hk : Proper m K) (t : ℝ) :
    Proper t (difference (trim (window χ) (window ψ) K) (trim (window χ) (unitWin A) K)) ∧
    Proper t (difference (trim (window ψ) (window χ) K) (trim (unitWin A) (window χ) K)) := by
  constructor <;> apply trimRegular hk <;> intro i x hx <;> right <;>
    rcases h.aux ((A.chart i).symm x) with e|e <;>
    have a := (A.chart i).continuousAt_symm hx e <;>
    filter_upwards [continuousAt_fst a,continuousAt_snd a] with z h₁ h₂ <;>
    simp only [Set.mem_preimage,Set.mem_ofPred_eq] at h₁ h₂ <;>
    simp only [coeff,Window.atChart,Function.comp_apply,h₁,h₂,unitWin,zero_mul,mul_zero]


section Chart
open Extension
variable {K : BundleKernel D D} {χ ψ η : TestSpace (patch A p)}

def pull (M : E n → Fin q → Fin q → ℂ) (u : Tests A i q) (a : Fin q) :=
  (overlap A i p).indicator fun x => ∑ b, M x a b * u b (transition A i p x)

lemma pullSmooth {M : E n → Fin q → Fin q → ℂ}
    (hM : ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) (overlap A i p))
    (u : Tests A i q) (a : Fin q) :
    ContDiffOn ℝ ∞ (pull (p := p) M u a) (patch A p) := by
  intro x hx
  by_cases h : x ∈ overlap A i p
  · have ht : ContDiffOn ℝ ∞ (fun t => ∑ b, M t a b * u b (transition A i p t))
        (overlap A i p) := by
      apply ContDiffOn.sum
      intro b _
      exact (hM a b).mul ((u b).contDiff.comp_contDiffOn (transSmooth A i p))
    apply ContDiffAt.contDiffWithinAt
    apply (ht.contDiffAt ((overlapOpen A i p).mem_nhds h)).congr_of_eventuallyEq
    filter_upwards [(overlapOpen A i p).mem_nhds h] with t ht
    rw [pull,Set.indicator_of_mem ht]
  · let C := ⋃ b, tsupport (u b)
    have hc : IsCompact C := isCompact_iUnion fun b => (u b).hasCompactSupport
    have hs : C ⊆ (A.chart i).target := Set.iUnion_subset fun b => (u b).tsupport_subset
    have hi := hc.image_of_continuousOn ((A.chart i).symm.continuousOn.mono hs)
    have hn : (A.chart p).symm x ∉ (A.chart i).symm '' C := by
      rintro ⟨y,hy,e⟩
      exact h ⟨hx,by rw [Set.mem_preimage,← e]; exact (A.chart i).map_target (hs hy)⟩
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [(A.chart p).continuousAt_symm hx (hi.isClosed.isOpen_compl.mem_nhds hn)]
      with t ht
    by_cases ho : t ∈ overlap A i p
    · have hz (b : Fin q) : u b (transition A i p t) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact ht ⟨_,Set.mem_iUnion.mpr ⟨b,hmem⟩,(A.chart i).left_inv ho.2⟩
      simp [pull,Set.indicator_of_mem ho,hz]
    · simp [pull,Set.indicator_of_notMem ho]

def input (D : FrameBundle A q) (η : TestSpace (patch A p)) (u : Tests A j q) :
    Tests A p q := fun b =>
  P102.U4.coefficientTestProduct ⟨_,pullSmooth
    (M := fun x c d => D.S p j (transition A j p x) c d)
    (fun c d => (D.smooth p j c d).comp (transSmooth A j p) (transitionMaps j p)) u b⟩ η

def dualMat (D : FrameBundle A q) (i p : A.Index) (x : E n) (a b : Fin q) :=
  D.S i p x b a * (absJacobian (transition A i p) x : ℂ)

def outputTest (D : FrameBundle A q) (η : TestSpace (patch A p)) (v : Tests A i q) :
    Tests A p q := fun a =>
  P102.U4.coefficientTestProduct ⟨_,pullSmooth (M := dualMat D i p)
    (fun c d => (D.smooth i p d c).mul (jacSmooth i p)) v a⟩ η

lemma input_eval (D : FrameBundle A q) (η : TestSpace (patch A p))
    (u : Tests A j q) (b x) :
    input D η u b x = components D p j u x b * η x := by
  change pull (p := p) (fun x c d => D.S p j (transition A j p x) c d) u b x * η x = _
  by_cases h : x ∈ overlap A j p <;> simp [pull,components,h,Matrix.mulVec,dotProduct]

lemma outSelf (D : FrameBundle A q) (η : TestSpace (patch A p)) (v : Tests A p q) :
    outputTest D η v = times (window η) v := by
  ext a x
  change pull (p := p) (dualMat D p p) v a x * η x = (window η).atChart p x * v a x
  by_cases hx : x ∈ patch A p
  · have h : x ∈ overlap A p p := ⟨hx,(A.chart p).map_target hx⟩
    simp [pull,Set.indicator_of_mem h,dualMat,jacSelf p hx,transition,D.unit p _ hx,
      (A.chart p).right_inv hx,Matrix.one_apply,winSelf η hx,mul_comm]
  · have hz (u : TestSpace (patch A p)) : u x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (u.tsupport_subset h)
    rw [hz η,hz (v a),mul_zero,mul_zero]

def Lift (η : TestSpace (patch A p)) (M : MatrixKernel (patch A p) q q)
    (K : BundleKernel D D) :=
  ∀ i j a b (φ : RectangleTest (patch A i) (patch A j)),
    ∃ θ : Fin q → Fin q → KernelTest (patch A p),
      (∀ c d, ⇑(θ c d) = cut D D i j p (productTest η η) a b c d φ) ∧
      K.val i j a b φ = ∑ c, ∑ d, M c d (θ c d)

lemma product_eval {V W : Opens (E n)} (v : TestSpace V) (u : TestSpace W) (z) :
    productTest v u z = v z.1 * u z.2 := rfl

lemma liftAct {M : MatrixKernel (patch A p) q q} (h : Lift η M K)
    (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction K i j u v = matrixKernelAction M (input D η u) (outputTest D η v) := by
  choose θ hθ e using fun a b => h i j a b (productTest (v a) (u b))
  unfold bundleKernelAction matrixKernelAction kernelAction
  simp only [e]
  rw [sumSwap]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [← map_sum]
  apply congrArg (M c d)
  apply TestFunction.ext
  intro z
  change evalAdd z _ = outputTest D η v c z.1 * input D η u d z.2
  simp only [map_sum]
  change (∑ a, ∑ b, θ a b c d z) =
    (pull (p := p) (dualMat D i p) v c z.1 * η z.1) * (input D η u d z.2)
  simp only [hθ,input_eval,Extension.cut,weighted,domain]
  by_cases hx : z.1 ∈ overlap A i p
  · by_cases hy : z.2 ∈ overlap A j p
    · have hz : z ∈ overlap A i p ×ˢ overlap A j p := ⟨hx,hy⟩
      simp only [Set.indicator_of_mem hz,pull,Set.indicator_of_mem hx,components,
        Set.indicator_of_mem hy,Matrix.mulVec,dotProduct,Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [weight,coord,dualMat,product_eval]
      ring
    · have hz : z ∉ overlap A i p ×ˢ overlap A j p := fun h => hy h.2
      simp [components,hy]
  · have hz : z ∉ overlap A i p ×ˢ overlap A j p := fun h => hx h.1
    simp [pull,hx]

lemma supportWindow (η : TestSpace (patch A p)) (i : A.Index) (x)
    (hx : x ∈ patch A i) (hm : x ∈ tsupport ((window η).atChart i)) :
    x ∈ overlap A p i := by
  rcases nearWindow η ((A.chart i).symm x) with h|⟨t,ht,he⟩
  · have e : ∀ᶠ t in 𝓝 x, (window η).atChart i t = 0 := (A.chart i).continuousAt_symm hx h
    obtain ⟨y,hy,hz⟩ := mem_closure_iff_nhds.mp hm _ e
    exact (hz hy).elim
  · exact ⟨hx,by rw [Set.mem_preimage,← he]; exact (A.chart p).map_target (η.tsupport_subset ht)⟩

lemma liftTrim (η : TestSpace (patch A p)) (K : BundleKernel D D) :
    Lift η (diagonalKernel K p) (trim (window η) (window η) K) := by
  intro i j a b φ
  let W := window η
  let θ := mult (coeffSmooth W W i j) φ
  have hs : tsupport θ ⊆ overlap A p i ×ˢ overlap A p j := by
    have h : tsupport θ ⊆ tsupport (W.atChart i) ×ˢ tsupport (W.atChart j) := by
      apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
      intro z hz
      change θ z ≠ 0 at hz
      rw [show θ z = W.atChart i z.1 * W.atChart j z.2 * φ z from mult_eval _ _ _] at hz
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
        subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz))⟩
    intro z hz
    have hh := θ.tsupport_subset hz
    exact ⟨supportWindow η i _ hh.1 (h hz).1,supportWindow η j _ hh.2 (h hz).2⟩
  obtain ⟨ψ,hψ,e⟩ := K.glue i j p p a b θ hs
  refine ⟨ψ,fun c d => ?_,e⟩
  refine (hψ c d).trans ?_
  apply Set.indicator_congr
  intro z hz
  change _ * θ (transition A i p z.1,transition A j p z.2) * _ = _
  dsimp only [θ]
  rw [mult_eval]
  have H (l : A.Index) {x : E n} (hx : x ∈ overlap A l p) :
      W.atChart l (transition A l p x) = η x := by
    simp only [Window.atChart,Function.comp_apply,transition,(A.chart l).left_inv hx.2]
    exact winSelf η hx.1
  simp only [coeff,H i hz.1,H j hz.2,weight,coord,product_eval]
  ring


lemma liftMain {M : MatrixKernel (patch A p) q q} (h : Lift η M K) (a b : Fin q) :
    diagonalKernel K p a b =
    (M a b).comp (mult (W := kernelDomain (patch A p)) (productTest η η).contDiff.contDiffOn) := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ψ,hψ,e⟩ := h p p a b φ
  refine e.trans ?_
  let θ := mult (W := kernelDomain (patch A p)) (productTest η η).contDiff.contDiffOn φ
  have he (c d) : ψ c d = if a = c then (if d = b then θ else 0) else 0 := by
    apply TestFunction.ext
    intro z
    by_cases hz : z ∈ kernelDomain (patch A p)
    · erw [hψ,cutSelf D D p (productTest η η) a b c d φ hz]
      by_cases ha : a = c <;> by_cases hb : d = b <;> simp [ha,hb,θ,mult_eval]
      rfl
    · exact (image_eq_zero_of_notMem_tsupport (fun hx => hz ((ψ c d).tsupport_subset hx))).trans
        (image_eq_zero_of_notMem_tsupport (fun hx => hz (TestFunction.tsupport_subset _ hx))).symm
  have he' (c d) : M c d (ψ c d) =
      if a = c then (if d = b then M c d θ else 0) else 0 := by
    rw [he]
    by_cases ha : a = c <;> by_cases hb : d = b <;> simp [ha,hb]
  simp [he',θ]

lemma liftVanish {V : Opens (E n)} {R : FrameBundle A q} {K : BundleKernel D R}
    {M : MatrixKernel V q q} {η β : TestSpace V} (hv : V ≤ patch A p)
    (h : ∀ i j a b (φ : RectangleTest (patch A i) (patch A j)),
      ∃ θ : Fin q → Fin q → KernelTest V,
        (∀ c d, ⇑(θ c d) = Extension.cut D R i j p (productTest η β) a b c d φ) ∧
        K.val i j a b φ = ∑ c, ∑ d, M c d (θ c d))
    (a b : Fin q) {x : E n} (hx : x ∈ patch A i)
    (hn : (A.chart i).symm x ∉ (A.chart p).symm '' tsupport η) :
    ∃ V : Opens (E n), x ∈ V ∧ KernelRestriction (diagonalKernel K i a b) (0 : Kernel V) := by
  have hc := IsCompact.image_of_continuousOn η.hasCompactSupport
    ((A.chart p).continuousOn_symm.mono (η.tsupport_subset.trans hv))
  let W : Opens (E n) := ⟨_,(A.chart i).continuousOn_symm.isOpen_inter_preimage
    (A.chart i).open_target hc.isClosed.isOpen_compl⟩
  have hw : W ≤ patch A i := Set.inter_subset_left
  refine ⟨W,⟨hx,hn⟩,hw,?_⟩
  intro φ
  obtain ⟨ψ,hψ,eq⟩ := h i i a b (extendKernelTest hw φ)
  refine eq.trans ?_
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  have ez : ψ c d = 0 := by
    ext z
    change ψ c d z = 0
    rw [hψ]
    by_cases hz : z ∈ domain i i p p
    · by_cases hy : coord i i p p z ∈ tsupport φ
      · have hz' : z.1 ∉ tsupport η := fun hh =>
          (φ.tsupport_subset hy).1.2 ⟨_,hh,((A.chart i).left_inv hz.1.2).symm⟩
        simp [Extension.cut,weighted,hz,product_eval,image_eq_zero_of_notMem_tsupport hz']
      · have h0 : extendKernelTest hw φ (coord i i p p z) = 0 :=
          image_eq_zero_of_notMem_tsupport hy
        simp [Extension.cut,weighted,hz]; exact Or.inr h0
    · simp [Extension.cut,weighted,hz]
  rw [ez,map_zero]

lemma liftOrder {M : MatrixKernel (patch A p) q q} (h : Lift η M K)
    (hm : EntrywiseKernel (IsPsi m) M) : IsBundlePsi m K := by
  have hp : EntrywiseKernel (IsPsi m) (diagonalKernel K p) := by
    intro a b
    rw [liftMain h]
    exact psiWeight (hm a b) _
  have ho := smoothOff D D p le_rfl (fun a b => (hm a b).1)
    (show FromChart D D p M K from ⟨η,η,h⟩)
  refine ⟨ho,fun i a b => ⟨?_,?_⟩⟩
  · have e : away i i = {z | z ∈ kernelDomain (patch A i) ∧ z.1 ≠ z.2} := by
      ext z
      exact ⟨fun h => ⟨h.1,fun hn => h.2 (congrArg (A.chart i).symm hn)⟩,
        fun h => ⟨h.1,fun hn => h.2 ((A.chart i).symm.injOn h.1.1 h.1.2 hn)⟩⟩
    obtain ⟨g,hg,eg⟩ := ho i i a b
    refine ⟨g,?_,fun φ hφ => eg φ ?_⟩
    · rw [← e]; exact hg
    · rw [← e] at hφ; exact hφ
  · intro x hx
    by_cases hi : (A.chart i).symm x ∈ (A.chart p).symm '' tsupport η
    · obtain ⟨y,hy,ey⟩ := hi
      have ht : x ∈ Conic.overlapOpen A p i :=
        ⟨hx,by rw [Set.mem_preimage,← ey]; exact (A.chart p).map_target (η.tsupport_subset hy)⟩
      have hr : EntrywiseKernel (IsPsi m) (Conic.overlapKernel K p i) :=
        fun c d => Conic.restrictPsi (Conic.overlapLe A i p) (hp c d)
      have hu := ((Change.conjugation (Conic.atlasChange A p i) (Conic.frameValid D p i)
        (Conic.frameValid D p i) false m _ hr).2 _ (Conic.atlasConjugate K p i)).1
      obtain ⟨W,hw,L,⟨hl,e⟩,he⟩ := (hu a b).2 x ht
      refine ⟨W,hw,L,⟨hl.trans (Conic.overlapLe A p i),fun φ => ?_⟩,he⟩
      rw [← e]
      exact (Conic.restrictApply (K := diagonalKernel K i a b) (Conic.overlapLe A p i) (extendKernelTest hl φ)).symm
    · obtain ⟨V,hx',hv⟩ := liftVanish (p := p) (η := η) (β := η) (M := M) le_rfl h a b hx hi
      obtain ⟨W,hw,L,hr,P,hp,he,_⟩ := zeroForm (m := m) (cl := False) hx' hv
      exact ⟨W,hw,L,hr,P,hp,he⟩


lemma properChart (hk : Proper m K) (χ ψ : TestSpace (patch A p)) :
    EntrywiseKernel (IsProperPsi m) (diagonalKernel (trim (window χ) (window ψ) K) p) := by
  intro a b
  let L := diagonalKernel (trim (window χ) (window ψ) K) p a b
  refine ⟨(trimProper _ _ hk).2.2 p a b,?_⟩
  have hs : kernelSupport L ⊆ tsupport χ ×ˢ tsupport ψ := by
    intro z hz
    by_contra hn
    let W := (kernelDomain (patch A p) : Set _) ∩ (tsupport χ ×ˢ tsupport ψ)ᶜ
    apply hz.2
    refine Set.mem_sUnion.mpr ⟨W,⟨(kernelDomain _).isOpen.inter
      ((isClosed_tsupport _).prod (isClosed_tsupport _)).isOpen_compl,Set.inter_subset_left,?_⟩,
      hz.1,hn⟩
    intro φ hφ
    have e : mult (coeffSmooth (window χ) (window ψ) p p) φ = 0 := by
      apply TestFunction.ext
      intro t
      erw [mult_eval]
      by_cases ht : t ∈ tsupport φ
      · have h := hφ ht
        simp only [coeff,winSelf χ h.1.1,winSelf ψ h.1.2]
        exact mul_eq_zero_of_left (by
          by_contra hne
          exact h.2 ⟨subset_tsupport χ (left_ne_zero_of_mul hne),
            subset_tsupport ψ (right_ne_zero_of_mul hne)⟩) _
      · erw [image_eq_zero_of_notMem_tsupport ht,mul_zero]; rfl
    exact (congrArg (K.val p p a b) e).trans (map_zero _)
  have hc : IsCompact (kernelSupport L) := by
    simpa only [Set.inter_eq_self_of_subset_left hs] using ProperAction.compact_support_piece
      (K := L) (IsCompact.prod χ.hasCompactSupport ψ.hasCompactSupport)
      (Set.prod_mono χ.tsupport_subset ψ.tsupport_subset)
  exact fun _ _ h => ⟨hc.inter_right (h.isClosed.preimage continuous_fst),
    hc.inter_right (h.isClosed.preimage continuous_snd)⟩

open private pairCLM pair_comm pair_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

lemma transposeMatrix {V : Opens (E n)} {X Y Z : MatrixKernel V q q}
    (hk : EntrywiseKernel (IsProperPsi m) X) (h : Composition.MatrixProduct X Y Z)
    (v : Fin q → TestSpace V) :
    ∃ w : Fin q → TestSpace V,
      (∀ u, matrixKernelAction X u v = ∑ b, testPairing (u b) (w b)) ∧
      ∀ u, matrixKernelAction Z u v = matrixKernelAction Y u w := by
  have hh (a b : Fin q) : ∃ t : TestSpace V, ∀ u,
      kernelAction (X a b) u (v a) = testPairing u t := by
    obtain ⟨_,_,_,S,_,hs,_⟩ := ProperAction.actions (hk a b)
    exact ⟨S (v a),fun u => (hs.1 (v a) u).trans ((pair_apply _ _).symm.trans
      ((pair_comm _ _).trans (pair_apply _ _)))⟩
  choose t ht using hh
  refine ⟨fun b => ∑ a, t a b,?_,?_⟩
  · intro u
    unfold matrixKernelAction
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← pair_apply,pair_comm,map_sum]
    exact Finset.sum_congr rfl fun a _ =>
      (ht a b _).trans ((pair_apply _ _).symm.trans (pair_comm _ _))
  · intro u
    unfold matrixKernelAction
    rw [Finset.sum_comm,Finset.sum_comm (f := fun k b =>
      kernelAction (Y k b) (u b) (∑ a, t a k))]
    apply Finset.sum_congr rfl
    intro b _
    have e (a k) (N : Kernel V) (hn : ProperCalculus.ProductKernel (X a k) (Y k b) N) :
        kernelAction N (u b) (v a) = kernelAction (Y k b) (u b) (t a k) := by
      obtain ⟨P,T,hT,he⟩ := hn
      rw [he,ht,hT.1]
    have ez (a) : kernelAction (Z a b) (u b) (v a) =
        ∑ k, kernelAction (Y k b) (u b) (t a k) := by
      obtain ⟨N,hN,en⟩ := h a b
      rw [en]
      simp only [kernelAction,sum_apply]
      exact Finset.sum_congr rfl fun k _ => e a k _ (hN k)
    simp_rw [ez]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have et : kernelTensor (∑ a, t a k) (u b) = ∑ a, kernelTensor (t a k) (u b) := by
      apply TestFunction.ext
      intro z
      change (FunLike.coeAddMonoidHom (TestSpace V) (E n) ℂ (∑ a, t a k)) z.1 * u b z.2 =
        evalAdd z _
      rw [map_sum,Finset.sum_apply,Finset.sum_mul,map_sum]
      rfl
    simp only [kernelAction,et,map_sum]

lemma inputPair (η : TestSpace (patch A p)) (u : Tests A j q) (v : Tests A p q) :
    (∑ b, testPairing (input D η u b) (v b)) = identityPair D p j u (times (window η) v) := by
  apply Finset.sum_congr rfl
  intro b _
  apply integral_congr_ae
  filter_upwards with x
  rw [input_eval,times_eval]
  by_cases h : x ∈ patch A p
  · rw [winSelf η h,mul_assoc]
  · have hz : v b x = 0 := image_eq_zero_of_notMem_tsupport fun hx => h ((v b).tsupport_subset hx)
    rw [hz,mul_zero,mul_zero,mul_zero]

lemma coveredAct (hχ : Covers χ η) (hψ : Covers ψ η) (K : BundleKernel D D)
    (u : Tests A j q) (v : Tests A i q) :
    let T := trim (window χ) (window ψ) K
    bundleKernelAction T i j u v =
      matrixKernelAction (diagonalKernel T p) (input D η u) (outputTest D η v) := by
  dsimp only
  rw [← liftAct (liftTrim η _),trimAct (window η),trimAct,trimAct,hχ.times,hψ.times]

/-- Multiplication inside one chart. The middle test is moved to the
transpose action, so every finite output representation gives the same value. -/
lemma localPair (expand : InverseProductExpansion.Expected.error)
    {L : BundleKernel D D} (hk : Proper m K) (hl : Proper l L)
    (a b c d : TestSpace (patch A p)) :
    let X := trim (window a) (window b) K
    let Y := trim (window c) (window d) L
    ∃ Z, Product X Y Z ∧ IsBundlePsi (m+l) Z := by
  intro X Y
  obtain ⟨η,hη⟩ := ProperAction.compact_cutoff (U := patch A p)
    (((IsCompact.union a.hasCompactSupport b.hasCompactSupport).union c.hasCompactSupport).union
      d.hasCompactSupport) (Set.union_subset (Set.union_subset (Set.union_subset
      a.tsupport_subset b.tsupport_subset) c.tsupport_subset) d.tsupport_subset)
  have ha : Covers a η := fun _ h => hη _ (.inl (.inl (.inl h)))
  have hb : Covers b η := fun _ h => hη _ (.inl (.inl (.inr h)))
  have hc : Covers c η := fun _ h => hη _ (.inl (.inr h))
  have hd : Covers d η := fun _ h => hη _ (.inr h)
  have hx := properChart hk a b
  obtain ⟨M,hm,hM,_⟩ := Composition.matrixComposition hx (properChart hl c d)
  obtain ⟨Z,hz⟩ := Extension.extension D D p le_rfl (productTest η η) M
  have H : Lift η M Z := hz
  refine ⟨Z,?_,liftOrder H (fun i j => (hM i j).1)⟩
  intro j u
  refine ⟨outputs expand p (trimProper _ _ hl) j u,?_⟩
  intro N s w hw i v
  obtain ⟨V,hV,eV⟩ := transposeMatrix hx hm (outputTest D η v)
  have ex (k) : bundleKernelAction X i (s k) (w k) v =
      identityPair D p (s k) (w k) (times (window η) V) :=
    (coveredAct ha hb K _ v).trans ((hV _).trans (inputPair η _ V))
  simp_rw [ex]
  rw [← output_iff.mp hw,liftAct H,eV,coveredAct hc hd L,outSelf]
  change bundleKernelAction Y p p (input D η u) V =
    bundleKernelAction Y p p (input D η u) (times (window η) (times (window η) V))
  unfold Y
  rw [trimAct,trimAct,hc.times,hc.times]
end Chart


lemma psiMono {V : Opens (E n)} {X : Kernel V} (h : IsPsi m X) (e : m ≤ l) :
    IsPsi l X := by
  refine ⟨h.1,fun x hx => ?_⟩
  obtain ⟨W,hw,L,hr,a,ha,he⟩ := h.2 x hx
  refine ⟨W,hw,L,hr,a,⟨ha.1,ha.2.1,?_⟩,he⟩
  intro X hX hx Y hY hy α γ β
  obtain ⟨C,hC,b⟩ := ha.2.2 X hX hx Y hY hy α γ β
  refine ⟨C,hC,fun x hx y hy ξ => (b x hx y hy ξ).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by unfold rho; exact Real.one_le_sqrt.mpr (by simp))
    (sub_le_sub e le_rfl)

lemma psiRaise {K : BundleKernel D R} (h : IsBundlePsi m K) (e : m ≤ l) :
    IsBundlePsi l K := ⟨h.1,fun i a b => psiMono (h.2 i a b) e⟩

def Composable (K : BundleKernel B R) (L : BundleKernel D B) :=
  ∃ M, Product K L M ∧ ∃ s, IsBundlePsi s M

lemma Composable.subLeft {K T : BundleKernel B R} {L : BundleKernel D B}
    (h : Composable K L) (g : Composable T L) : Composable (difference K T) L := by
  obtain ⟨M,hm,s,hM⟩ := h
  obtain ⟨N,hn,t,hN⟩ := g
  exact ⟨_,productSubLeft hm hn,max s t,bundlePsiDifference
    (psiRaise hM (le_max_left _ _)) (psiRaise hN (le_max_right _ _))⟩

lemma Composable.subRight {K : BundleKernel B R} {L T U : BundleKernel D B}
    (h : Composable K L) (g : Composable K T) (hu : HasOutputs U)
    (e : ∀ i j u v, bundleKernelAction U i j u v =
      bundleKernelAction L i j u v - bundleKernelAction T i j u v) : Composable K U := by
  obtain ⟨M,hm,s,hM⟩ := h
  obtain ⟨N,hn,t,hN⟩ := g
  exact ⟨_,productSubRight hm hn hu e,max s t,bundlePsiDifference
    (psiRaise hM (le_max_left _ _)) (psiRaise hN (le_max_right _ _))⟩

lemma cancelDiff (K L : BundleKernel D R) : difference K (difference K L) = L := by
  have h : (difference K (difference K L)).val = L.val := by
    funext i j a b
    exact sub_sub_cancel _ _
  generalize difference K (difference K L) = X at *
  cases X; cases L; congr

section Endo
variable {K L M : BundleKernel D D} {χ ψ : TestSpace (patch A p)}

lemma ofBalanced (expand : InverseProductExpansion.Expected.error) (p : A.Index)
    (hk : Proper m K) (hl : Proper (-m) L) : Composable K L := by
  obtain ⟨M,h,_,hM⟩ := balanced expand p hk hl
  exact ⟨M,h,0,hM⟩

lemma shiftOutput (f : Window A) {u : Tests A j q} {N : ℕ} {s : Fin N → A.Index}
    {w : (k : Fin N) → Tests A (s k) q} (h : Output L j u N s w) :
    Output (trim f (unitWin A) L) j u N s (fun k => times f (w k)) := by
  apply output_iff.mpr
  intro i v
  rw [trimAct,times_one,output_iff.mp h]
  exact Finset.sum_congr rfl fun k _ => (shift f (w k) v).symm

lemma restoreRight (expand : InverseProductExpansion.Expected.error)
    (hl : Proper l L) (h : Covers χ ψ)
    (e : Composable (trim (window χ) (window χ) K) (trim (window ψ) (unitWin A) L)) :
    Composable (trim (window χ) (window χ) K) L := by
  obtain ⟨M,hm,t,ht⟩ := e
  refine ⟨M,?_,t,ht⟩
  intro j u
  refine ⟨outputs expand p hl j u,fun N s w hw i v => ?_⟩
  rw [(hm j u).2 _ _ _ (shiftOutput _ hw)]
  exact Finset.sum_congr rfl fun k _ => by rw [trimAct,h.times,trimAct]

def complement (f : Window A) : Window A :=
  ⟨fun x => 1 - f.val x,fun i => contDiffOn_const.sub (f.smooth i)⟩

lemma complementAct (f : Window A) (K : BundleKernel D R) (u : Tests A j q)
    (v : Tests A i r) :
    bundleKernelAction K i j (times (complement f) u) v =
      bundleKernelAction K i j u v - bundleKernelAction K i j (times f u) v := by
  simp only [bundleKernelAction,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← map_sub]
  apply congrArg (K.val i j a b)
  apply TestFunction.ext
  intro z
  change v a z.1 * ((1 - f.atChart j z.2) * u b z.2) =
    v a z.1 * u b z.2 - v a z.1 * (f.atChart j z.2 * u b z.2)
  ring

lemma restoreLeft (expand : InverseProductExpansion.Expected.error)
    (hk : Proper m K) (h : Covers χ ψ)
    (e : Composable (trim (unitWin A) (window ψ) K) (trim (window χ) (window χ) L)) :
    Composable K (trim (window χ) (window χ) L) := by
  obtain ⟨M,hm,t,ht⟩ := e
  obtain ⟨Z,hz,_⟩ := balanced expand p hk (nullProper (-m) D)
  refine ⟨M,?_,t,ht⟩
  intro j u
  refine ⟨(hm j u).1,?_⟩
  intro N s w hw i v
  let f := complement (window ψ)
  have z : Output (null D) j u N s (fun k => times f (w k)) := by
    apply output_iff.mpr
    intro i v
    rw [nullAct]
    have e : times (window χ) (times f v) = 0 := by
      ext b x
      simp only [times_eval,f,complement,Window.atChart,Function.comp_apply]
      rcases h.aux ((A.chart i).symm x) with h|h <;> simp [h.self_of_nhds]
    have e' := output_iff.mp (shiftOutput f hw) i v
    rw [← e',trimAct,times_one,trimAct,e]
    simp [bundleKernelAction,show ∀ w : TestSpace (patch A j), productTest (0 : TestSpace (patch A i)) w = 0 from fun _ => by ext x; simp [product_eval]]
  have h0 : Output (null D) j u 0 (fun _ => j) (fun _ => u) :=
    output_iff.mpr fun i v => by simp [nullAct]
  have e0 := ((hz j u).2 _ _ _ z i v).symm.trans ((hz j u).2 _ _ _ h0 i v)
  simp only [f,complementAct,Finset.sum_sub_distrib,Finset.univ_eq_empty,Finset.sum_empty,
    sub_eq_zero] at e0
  rw [(hm j u).2 N s w hw,e0]
  exact Finset.sum_congr rfl fun _ _ => by rw [trimAct,times_one]

theorem endo (expand : InverseProductExpansion.Expected.error)
    (loc : MicroIdeal.Expected.localSmoothing) (hk : Proper m K) (hl : Proper l L)
    (h : Small p K ∨ Small p L) : Composable K L := by
  rcases h with h|h
  · obtain ⟨a,ha⟩ := reduceSmall loc hk h
    obtain ⟨b,hb⟩ := ProperAction.compact_cutoff a.hasCompactSupport a.tsupport_subset
    obtain ⟨d,hd⟩ := ProperAction.compact_cutoff b.hasCompactSupport b.tsupport_subset
    obtain ⟨Z,hZ,hz⟩ := localPair expand hk hl a a b d
    have h₁ := ofBalanced expand p (trimProper (window a) (window a) hk) (sides hd hl (-m)).1
    have h₂ := restoreRight (K := K) expand hl hb
      (Composable.subRight ⟨Z,hZ,m+l,hz⟩ h₁ (outputs expand p (trimProper _ _ hl))
        (fun _ _ _ _ => by rw [difference_action,sub_sub_cancel]))
    have h₃ := h₂.subLeft (ofBalanced expand p (ha (-l)) (by rwa [neg_neg] : Proper (- -l) L))
    rwa [cancelDiff] at h₃
  · obtain ⟨a,ha⟩ := reduceSmall loc hl h
    obtain ⟨b,hb⟩ := ProperAction.compact_cutoff a.hasCompactSupport a.tsupport_subset
    obtain ⟨d,hd⟩ := ProperAction.compact_cutoff b.hasCompactSupport b.tsupport_subset
    obtain ⟨Z,hZ,hz⟩ := localPair expand hk hl d b a a
    have h₁ := ofBalanced expand p (sides hd hk (-l)).2
      (by rw [neg_neg]; exact trimProper (window a) (window a) hl :
        Proper (- -l) (trim (window a) (window a) L))
    have h₂ := Composable.subLeft ⟨Z,hZ,m+l,hz⟩ h₁
    rw [cancelDiff] at h₂
    exact (restoreLeft expand hk hb h₂).subRight (ofBalanced expand p hk (ha (-m)))
      (outputs expand p hl) (fun _ _ _ _ => by rw [difference_action,sub_sub_cancel])
end Endo

section Blocks
variable {t : ℕ} {H : FrameBundle A t}

/-- An inclusion of a direct summand with its fixed set of frame indices. -/
structure Part (D : FrameBundle A q) (H : FrameBundle A t) where
  idx : Fin q ↪ Fin t
  inside : ∀ i j x a b, H.S i j x (idx a) (idx b) = D.S i j x a b
  outside : ∀ i j x a b, b ∉ Set.range idx →
    H.S i j x (idx a) b = 0 ∧ H.S i j x b (idx a) = 0

lemma directSum (D : FrameBundle A q) (R : FrameBundle A r) :
    ∃ (t : ℕ) (H : FrameBundle A t), Nonempty (Part D H) ∧ Nonempty (Part R H) := by
  let t := Fintype.card (Fin q ⊕ Fin r)
  let e : Fin q ⊕ Fin r ≃ Fin t := Fintype.equivFin _
  let M := fun i j x => Matrix.fromBlocks (D.S i j x) 0 0 (R.S i j x)
  let H : FrameBundle A t := {
    S := fun i j x => (M i j x).submatrix e.symm e.symm
    smooth := by
      intro i j a b
      simp only [Matrix.submatrix_apply,M]
      cases e.symm a <;> cases e.symm b
      · exact D.smooth i j _ _
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact R.smooth i j _ _
    unit := by
      intro i x hx
      simp only [M,D.unit _ _ hx,R.unit _ _ hx,Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]
    cocycle := by
      intro i j k x hj hi
      rw [Matrix.submatrix_mul_equiv]
      simp [M,Matrix.fromBlocks_multiply,D.cocycle i j k x hj hi,R.cocycle i j k x hj hi] }
  let f : Fin q ↪ Fin t := ⟨fun a => e (Sum.inl a),e.injective.comp Sum.inl_injective⟩
  let g : Fin r ↪ Fin t := ⟨fun a => e (Sum.inr a),e.injective.comp Sum.inr_injective⟩
  refine ⟨t,H,⟨f,?_,?_⟩,⟨g,?_,?_⟩⟩
  · intro i j x a b
    simp [H,M,f]
  · intro i j x a b hb
    obtain ⟨y,rfl⟩ := e.surjective b
    cases y with
    | inl c => exact (hb ⟨c,rfl⟩).elim
    | inr c => simp [H,M,f]
  · intro i j x a b
    simp [H,M,g]
  · intro i j x a b hb
    obtain ⟨y,rfl⟩ := e.surjective b
    cases y with
    | inl c => simp [H,M,g]
    | inr c => exact (hb ⟨c,rfl⟩).elim

variable (d : Part D H) (r' : Part R H) (b' : Part B H)

def Part.push {X : Type} [Zero X] (d : Part D H) (u : Fin q → X) : Fin t → X := by
  classical
  exact fun a => if h : a ∈ Set.range d.idx then u h.choose else 0

@[simp] lemma Part.push_in {X : Type} [Zero X] (d : Part D H) (u : Fin q → X) (a) :
    d.push u (d.idx a) = u a := by
  have h : d.idx a ∈ Set.range d.idx := ⟨a,rfl⟩
  rw [push,dite_eq_left h,d.idx.injective h.choose_spec]

lemma Part.push_out {X : Type} [Zero X] (d : Part D H) (u : Fin q → X) {a}
    (h : a ∉ Set.range d.idx) : d.push u a = 0 := by rw [push,dite_eq_right h]

lemma Part.sum (d : Part D H) (f : Fin t → ℂ) (h : ∀ a ∉ Set.range d.idx, f a = 0) :
    ∑ a, f a = ∑ a, f (d.idx a) :=
  (Fintype.sum_of_injective d.idx d.idx.injective _ _ h (fun _ => rfl)).symm

lemma doubleSum (f : Fin t → Fin t → ℂ)
    (h : ∀ a b, a ∉ Set.range r'.idx ∨ b ∉ Set.range d.idx → f a b = 0) :
    (∑ a, ∑ b, f a b) = ∑ a, ∑ b, f (r'.idx a) (d.idx b) := by
  rw [r'.sum (fun a => ∑ b, f a b) (fun a ha => Finset.sum_eq_zero fun b _ => h a b (.inl ha))]
  exact Finset.sum_congr rfl fun a _ => d.sum _ fun b hb => h _ b (.inr hb)

def padVal (K : BundleKernel D R) (i j : A.Index) (a b : Fin t) :=
  d.push (fun y => r'.push (fun x => K.val i j x y) a) b

lemma pad_in (K : BundleKernel D R) (i j : A.Index) (a b) :
    padVal d r' K i j (r'.idx a) (d.idx b) = K.val i j a b := by
  simp [padVal]

lemma pad_out (K : BundleKernel D R) (i j : A.Index) {a b}
    (h : a ∉ Set.range r'.idx ∨ b ∉ Set.range d.idx) : padVal d r' K i j a b = 0 := by
  by_cases hb : b ∈ Set.range d.idx
  · obtain ⟨c,rfl⟩ := hb
    rw [padVal,Part.push_in,Part.push_out _ _ (h.resolve_right (not_not.mpr ⟨c,rfl⟩))]
  exact d.push_out _ hb

def pad (K : BundleKernel D R) : BundleKernel H H where
  val := padVal d r' K
  glue := by
    intro i j k l a b φ hφ
    choose ψ hψ using fun c e => Extension.uncut H H i j k l a b c e φ hφ
    have eq (c e) : ⇑(ψ c e) = (overlap A i k ×ˢ overlap A j l).indicator (fun z =>
        H.S i k z.1 a c * H.S l j (transition A j l z.2) e b *
        φ (transition A i k z.1, transition A j l z.2) *
        (absJacobian (transition A i k) z.1 : ℂ)) := by
      rw [hψ]
      unfold Extension.weighted Extension.domain
      congr 1
      funext z
      unfold Extension.weight Extension.coord
      ring
    refine ⟨ψ,eq,?_⟩
    rw [doubleSum d r' _ (fun c e h => by rw [pad_out d r' K k l h]; rfl)]
    simp only [pad_in]
    by_cases h : a ∉ Set.range r'.idx ∨ b ∉ Set.range d.idx
    · rw [pad_out d r' K i j h]
      symm
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
      have ez : ψ (r'.idx c) (d.idx e) = 0 := by
        apply DFunLike.ext'
        rw [eq]
        funext z
        rcases h with h|h
        · simp [(r'.outside i k z.1 c a h).2]
        · simp [(d.outside l j (transition A j l z.2) e b h).1]
      rw [ez,map_zero]
    push Not at h
    obtain ⟨⟨c,rfl⟩,⟨e,rfl⟩⟩ := h
    rw [pad_in]
    obtain ⟨θ,hθ,he⟩ := K.glue i j k l c e φ hφ
    rw [he]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    apply congrArg (K.val k l u v)
    apply DFunLike.ext'
    simp only [hθ,eq,Part.inside]

def extract (K : BundleKernel H H) : BundleKernel D R where
  val i j a b := K.val i j (r'.idx a) (d.idx b)
  glue := by
    intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,e⟩ := K.glue i j k l (r'.idx a) (d.idx b) φ hφ
    refine ⟨fun c v => ψ (r'.idx c) (d.idx v),fun c v => ?_,e.trans ?_⟩
    · simp only [hψ,Part.inside]
    · apply doubleSum d r'
      intro c v h
      have ez : ψ c v = 0 := by
        apply DFunLike.ext'
        rw [hψ]
        funext z
        rcases h with h|h
        · simp [(r'.outside i k z.1 a c h).1]
        · simp [(d.outside l j (transition A j l z.2) b v h).2]
      rw [ez,map_zero]


lemma padProper {K : BundleKernel D R} (h : Proper m K) :
    Proper m (pad d r' K) := by
  refine ⟨supportMono h.1 ?_,?_,?_⟩
  · rintro z hz ⟨i,j,W,hi,hj,ho,hw,hs,he⟩
    refine hz ⟨i,j,W,hi,hj,ho,hw,hs,?_⟩
    intro a b φ hφ
    change padVal d r' K i j a b φ = 0
    by_cases e : a ∉ Set.range r'.idx ∨ b ∉ Set.range d.idx
    · rw [pad_out d r' K i j e]; rfl
    push Not at e
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := e
    rw [pad_in,he _ _ _ hφ]
  · intro i j a b
    unfold pad
    dsimp only
    by_cases e : a ∉ Set.range r'.idx ∨ b ∉ Set.range d.idx
    · simp only [pad_out d r' K i j e]
      exact ⟨0,contDiffOn_const,fun φ _ => by simp⟩
    push Not at e
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := e
    simp only [pad_in]
    exact h.2.1 i j x y
  · intro i a b
    change IsPsi m (padVal d r' K i i a b)
    by_cases e : a ∉ Set.range r'.idx ∨ b ∉ Set.range d.idx
    · rw [pad_out d r' K i i e]; exact Composition.psi_zero
    push Not at e
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := e
    rw [pad_in]
    exact h.2.2 i x y

lemma smoothRapidAt {U : Opens (E n)} {K : Kernel U} (h : IsSmoothingKernel K)
    {x ξ} (hx : x ∈ U) (hn : ξ ≠ 0) : KernelRapidAt K (x,ξ) := by
  by_contra he
  have e : (x,ξ) ∈ kernelMicrosupport K := ⟨hx,hn,he⟩
  rw [Conic.smoothEmpty h] at e
  exact e

lemma padSmall {K : BundleKernel D R} (h : Small p K) : Small p (pad d r' K) := by
  obtain ⟨S,hs,hp,he⟩ := h
  refine ⟨S,hs,hp,fun w hw => he w ?_⟩
  rintro ⟨i,hi,hk⟩
  refine hw ⟨i,hi,fun a b => ?_⟩
  change KernelRapidAt (padVal d r' K i i a b) _
  by_cases e : a ∉ Set.range r'.idx ∨ b ∉ Set.range d.idx
  · rw [pad_out d r' K i i e]
    exact smoothRapidAt ⟨0,contDiffOn_const,fun φ => by simp [kernelPairing]; rfl⟩
      ((A.chart i).map_source hi) (w.property i hi)
  push Not at e
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := e
  rw [pad_in]
  exact hk x y

def Part.proj {X : Type} (d : Part D H) (u : Fin t → X) (b : Fin q) := u (d.idx b)

@[simp] lemma Part.proj_push {X : Type} [Zero X] (d : Part D H) (u : Fin q → X) :
    d.proj (d.push u) = u := funext fun _ => Part.push_in _ _ _

lemma projComponents (i : A.Index) (u : Tests A j t) (x a) :
    components H i j u x (d.idx a) = components D i j (d.proj u) x a := by
  by_cases h : x ∈ overlap A j i
  · simp only [components,Set.indicator_of_mem h,Matrix.mulVec,dotProduct]
    rw [d.sum _ (fun b hb => by rw [(d.outside i j _ a b hb).1,zero_mul])]
    simp only [Part.inside,Part.proj]
  · simp [components,h]

lemma pushComponents (i : A.Index) (u : Tests A j q) (x a) (ha : a ∉ Set.range d.idx) :
    components H i j (d.push u) x a = 0 := by
  by_cases h : x ∈ overlap A j i
  · simp only [components,Set.indicator_of_mem h,Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b ∈ Set.range d.idx
    · obtain ⟨b,rfl⟩ := hb
      rw [(d.outside i j _ b a ha).2,zero_mul]
    · rw [d.push_out _ hb]; simp
  · simp [components,h]

lemma pairProj (u : Tests A j t) (v : Tests A i q) :
    identityPair H i j u (d.push v) = identityPair D i j (d.proj u) v := by
  unfold identityPair
  rw [d.sum _ (fun b hb => by rw [d.push_out _ hb]; simp [testPairing])]
  simp only [projComponents,Part.push_in]

lemma pairPush (u : Tests A j q) (v : Tests A i t) :
    identityPair H i j (d.push u) v = identityPair D i j u (d.proj v) := by
  unfold identityPair
  rw [d.sum _ (fun b hb => by simp [pushComponents d i u _ b hb,testPairing])]
  simp only [projComponents d,Part.proj_push,Part.proj]

lemma actPad (K : BundleKernel D R) (u : Tests A j t) (v : Tests A i t) :
    bundleKernelAction (pad d r' K) i j u v =
      bundleKernelAction K i j (d.proj u) (r'.proj v) := by
  unfold bundleKernelAction pad
  dsimp only
  rw [doubleSum d r' _ (fun a b h => by rw [pad_out d r' K i j h]; rfl)]
  simp only [pad_in,Part.proj]

lemma actExtract (K : BundleKernel H H) (u : Tests A j q) (v : Tests A i r) :
    bundleKernelAction K i j (d.push u) (r'.push v) =
      bundleKernelAction (extract d r' K) i j u v := by
  unfold bundleKernelAction
  rw [doubleSum d r']
  · simp only [Part.push_in,extract]
  · intro a b h
    have e : productTest (r'.push v a) (d.push u b) = 0 := by
      ext z
      rw [product_eval]
      rcases h with h|h
      · rw [r'.push_out v h]; simp
      · rw [d.push_out u h]; simp
    rw [e,map_zero]

lemma extractProduct {K : BundleKernel B R} {L : BundleKernel D B} {M : BundleKernel H H}
    (h : Product (pad b' r' K) (pad d b' L) M) : Product K L (extract d r' M) := by
  intro j u
  obtain ⟨N,a,w,hw⟩ := (h j (d.push u)).1
  constructor
  · refine ⟨N,a,fun k => b'.proj (w k),output_iff.mpr ?_⟩
    intro i v
    simpa only [actPad,Part.proj_push,pairProj b'] using output_iff.mp hw i (b'.push v)
  intro m a w hw i v
  have h' : Output (pad d b' L) j (d.push u) m a (fun k => b'.push (w k)) := by
    apply output_iff.mpr
    intro i v
    simp only [actPad,Part.proj_push,pairPush b',output_iff.mp hw]
  simpa only [actExtract d r',actPad,Part.proj_push] using
    (h j (d.push u)).2 _ _ _ h' i (r'.push v)

include d r' b' in
lemma fromBlocks (expand : InverseProductExpansion.Expected.error)
    (loc : MicroIdeal.Expected.localSmoothing)
    {K : BundleKernel B R} {L : BundleKernel D B} (hk : Proper m K) (hl : Proper l L)
    (h : Small p K ∨ Small p L) : Composable K L := by
  obtain ⟨M,hM,t,hp⟩ := endo expand loc (padProper b' r' hk) (padProper d b' hl)
    (h.imp (padSmall b' r') (padSmall d b'))
  refine ⟨_,extractProduct d r' b' hM,t,?_,fun i a b => hp.2 i (r'.idx a) (d.idx b)⟩
  exact fun i j a b => hp.1 i j (r'.idx a) (d.idx b)
end Blocks


lemma actEntry (K : BundleKernel D R) (i : A.Index) (a : Fin r) (b : Fin q)
    (u v : TestSpace (patch A i)) :
    bundleKernelAction K i i (Pi.single b u) (Pi.single a v) =
      kernelAction (diagonalKernel K i a b) u v := by
  unfold bundleKernelAction
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same]; rfl
    · intro j _ hj
      have h : productTest ((Pi.single a v : Tests A i r) a) ((Pi.single b u : Tests A i q) j) = 0 := by
        ext z
        simp [product_eval,Pi.single_eq_of_ne hj]
      rw [h,map_zero]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    have h : productTest ((Pi.single a v : Tests A i r) j) ((Pi.single b u : Tests A i q) k) = 0 := by
      ext z
      simp [product_eval,Pi.single_eq_of_ne hj]
    rw [h,map_zero]
  · simp

lemma diagEq {K L : BundleKernel D R}
    (h : ∀ i j u v, bundleKernelAction K i j u v = bundleKernelAction L i j u v)
    (i : A.Index) : diagonalKernel K i = diagonalKernel L i := by
  apply Matrix.ext
  intro a b
  apply InverseTensorTests.ext
  intro u v
  rw [← actEntry,← actEntry,h]

lemma rebind {R : FrameBundle A q} {K : BundleKernel R D} {L : BundleKernel D R}
    {E M : BundleKernel D D} (h : Error K L E) (g : Product K L M) :
    ∀ i j u v, bundleKernelAction E i j u v =
      bundleKernelAction M i j u v - identityPair D i j u v := by
  obtain ⟨N,hn,he⟩ := h
  intro i j u v
  obtain ⟨k,s,w,hw⟩ := (g j u).1
  rw [he,(hn j u).2 _ _ _ hw,(g j u).2 _ _ _ hw]
  rfl

/-- The cutoff in the output variable confines the singularities to
a compact part of the quantizing chart. -/
lemma smallRealization {V : Opens (E n)} {R : FrameBundle A q} {K : BundleKernel D R}
    {M : MatrixKernel V q q} (hv : V ≤ patch A p)
    (h : Extension.FromChart D R p M K) (hk : IsBundlePsi m K) : Small p K := by
  obtain ⟨η,β,h⟩ := h
  have ht : tsupport η ⊆ (A.chart p).target := η.tsupport_subset.trans hv
  refine ⟨(A.chart p).symm '' tsupport η,
    IsCompact.image_of_continuousOn η.hasCompactSupport ((A.chart p).continuousOn_symm.mono ht),
    Set.image_subset_iff.mpr (fun _ e => (A.chart p).map_target (ht e)),?_⟩
  intro w hw
  by_contra hn
  obtain ⟨i,hi⟩ := A.cover w.val.1
  apply hw
  refine ⟨i,hi,fun a b => ?_⟩
  obtain ⟨W,hw,hw',e⟩ := liftVanish (M := M) (K := K) (η := η) (β := β)
    hv h a b ((A.chart i).map_source hi) (by rwa [(A.chart i).left_inv hi])
  have ez : Conic.restrictTo W (diagonalKernel K i a b) = 0 := by
    apply ContinuousLinearMap.ext
    intro φ
    rw [Conic.restrictApply hw',e]
  apply (Conic.rapidRestrict ProperCalculus.uniqueSymbol Change.reduction
    (hk.2 i a b) hw' (z := (A.chart i w.val.1,w.val.2.coord i hi)) hw).mp
  rw [ez]
  exact smoothRapidAt ⟨0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩ hw (w.property i hi)

/-- Comparison needs four localizable products and the opposite-order pairs.
In particular no full bundle composition law is used. -/
theorem compare (expand : InverseProductExpansion.Expected.error)
    (loc : MicroIdeal.Expected.localSmoothing) (prod : MicroIdeal.Expected.product)
    {R : FrameBundle A q} {P : BundleKernel D R} {B C : BundleKernel R D}
    {E : BundleKernel D D} {F : BundleKernel R R} {G : Set (PuncturedCotangent A)}
    (hp : Proper m P) (hb : Proper (-m) B) (hc : Proper (-m) C)
    (sb : Small p B) (sc : Small p C)
    (he : Proper 0 E) (hf : Proper 0 F) (hl : Error B P E) (hr : Error P C F)
    (hg : ∀ w ∈ G, BundleRapidAt E w ∧ BundleRapidAt F w) :
    ∃ F', Proper 0 F' ∧ Error P B F' ∧ ∀ w ∈ G, BundleRapidAt F' w := by
  obtain ⟨t,H,⟨d⟩,⟨r⟩⟩ := directSum D R
  obtain ⟨BP,hbp,pbp⟩ := balanced expand p hb (by rwa [neg_neg] : Proper (- -m) P)
  obtain ⟨PC,hpc,ppc⟩ := balanced expand p hp hc
  obtain ⟨PB,hpb,_⟩ := balanced expand p hp hb
  obtain ⟨X,hx,_⟩ := fromBlocks r d d expand loc pbp hc (Or.inr sc)
  obtain ⟨Y,hy,_⟩ := fromBlocks r d r expand loc hb ppc (Or.inl sb)
  obtain ⟨BF,hbf,u,obf⟩ := fromBlocks r d r expand loc hb hf (Or.inl sb)
  obtain ⟨EC,hec,v,oec⟩ := fromBlocks r d d expand loc he hc (Or.inr sc)
  have eq := inverseDifference hbp hpc (rebind hl hbp) (rebind hr hpc) hx hy hbf hec
  have hd := properSub hc hb
  obtain ⟨PD,hpd,ppd⟩ := balanced expand p hp hd
  refine ⟨_,properSub hf ppd,rightError (BF := C) (EC := B) hr hpb hpd (fun _ _ _ _ => rfl),?_⟩
  intro w hw
  obtain ⟨hw₁,hw₂⟩ := hg w hw
  have e : ∀ i, diagonalKernel (difference C B) i = diagonalKernel (difference BF EC) i :=
    diagEq fun i j a b => by rw [difference_action,difference_action,eq]
  have hs : BundleRapidAt (difference C B) w := by
    obtain ⟨i,hi⟩ := A.cover w.val.1
    have hu := (Conic.bundle.1 obf w i hi).mp (rapidProduct prod hb hf hbf (.inr hw₂))
    have hv := (Conic.bundle.1 oec w i hi).mp (rapidProduct prod he hc hec (.inl hw₁))
    refine ⟨i,hi,?_⟩
    rw [e]
    exact fun a b => kernelRapidSub (hu a b) (hv a b)
  exact rapidDifference Conic.bundle hf ppd w hw₂ (rapidProduct prod hp hd hpd (.inr hs))

def SmallBase (p : A.Index) (G : Set (PuncturedCotangent A)) :=
  ∃ S : Set A.Base, IsCompact S ∧ S ⊆ (A.chart p).source ∧ ∀ w ∈ G, w.val.1 ∈ S

lemma smallCone {V : Opens (E n)} {G : Set (E n × E n)} (hg : OpenCone V G)
    {w : PuncturedCotangent A} (hw : w ∈ liftCone A p G) :
    ∃ U, U ⊆ liftCone A p G ∧ BundleOpenCone A U ∧ w ∈ U ∧ SmallBase p U := by
  obtain ⟨h,hy⟩ := hw
  obtain ⟨S,hs,hx,hp⟩ := exists_compact_between
    (isCompact_singleton (x := A.chart p w.val.1)) (A.chart p).open_target
    (Set.singleton_subset_iff.mpr ((A.chart p).map_source h))
  let H := G ∩ Prod.fst ⁻¹' interior S
  have hh : OpenCone V H := by
    refine ⟨hg.1.inter (isOpen_interior.preimage continuous_fst),fun z hz => ?_⟩
    exact ⟨(hg.2 z hz.1).1,(hg.2 z hz.1).2.1,fun t ht => ⟨(hg.2 z hz.1).2.2 t ht,hz.2⟩⟩
  refine ⟨liftCone A p H,?_,liftCone_open p hh,⟨h,hy,hx rfl⟩,(A.chart p).symm '' S,
    hs.image_of_continuousOn ((A.chart p).continuousOn_symm.mono hp),
    Set.image_subset_iff.mpr (fun _ e => (A.chart p).map_target (hp e)),?_⟩
  · rintro y ⟨e,k,_⟩
    exact ⟨e,k⟩
  · rintro y ⟨e,_,k⟩
    exact ⟨_,interior_subset k,(A.chart p).left_inv e⟩

theorem smoothBoth (expand : InverseProductExpansion.Expected.error)
    (loc : MicroIdeal.Expected.localSmoothing) (prod : MicroIdeal.Expected.product)
    (sm : MicroIdeal.Expected.smoothing) {G : Set (PuncturedCotangent A)}
    (hs : SmallBase p G) {K : BundleKernel D D} (hk : Proper 0 K)
    (hr : ∀ w ∈ G, BundleRapidAt K w) : SmoothingProducts G K := by
  obtain ⟨S,hS,hp,hg⟩ := hs
  intro r R l
  obtain ⟨t,H,⟨d⟩,⟨e⟩⟩ := directSum D R
  constructor
  · intro T ht hT
    have h : Small p T := ⟨S,hS,hp,fun w hw => hg w (hT hw)⟩
    obtain ⟨M,hM,s,hm⟩ := fromBlocks d e d expand loc ht hk (Or.inl h)
    exact ⟨M,hM,smoothProduct prod sm ht hk hM hm
      (fun w => or_iff_not_imp_left.mpr fun hn => hr w (hT hn))⟩
  · intro T ht hT
    have h : Small p T := ⟨S,hS,hp,fun w hw => hg w (hT hw)⟩
    obtain ⟨M,hM,s,hm⟩ := fromBlocks e d d expand loc hk ht (Or.inr h)
    exact ⟨M,hM,smoothProduct prod sm hk ht hM hm
      (fun w => or_iff_not_imp_right.mpr fun hn => hr w (hT hn))⟩
end LocalProduct


open LocalProduct

/-- Assemble the two-sided microlocal inverse. The product expansion
is needed for both recursive errors and for opposite-order products. -/
theorem twoSided_conditional (expand : InverseProductExpansion.Expected.error)
    (loc : MicroIdeal.Expected.localSmoothing) (prod : MicroIdeal.Expected.product)
    (sm : MicroIdeal.Expected.smoothing) : Expected.twoSided := by
  intro n q A D R m P w hp he
  obtain ⟨i,V,W,hw,hv,a,ha,G,hg,_,hm,b,c,K,L,hK,hL,hl,hr,B,C,eb,ec,pb,pc,sb,sc,hcl⟩ :=
    Extension.bundleModels D R InverseRecursion.inverses he
  obtain ⟨U,hu,ho,hz,hs⟩ := smallCone hg hm
  obtain ⟨ob,cb⟩ := Extension.orderOfModel R D i hv hK eb
  obtain ⟨oc,_⟩ := Extension.orderOfModel R D i hv hL ec
  have hb : Proper (-m) B := ⟨pb,ob⟩
  have hc : Proper (-m) C := ⟨pc,oc⟩
  have hA : Composition.LocalMatrixSymbol W m (diagonalKernel P i) a :=
    fun j k => restrictLeft hw (ha j k)
  obtain ⟨E,hE,hBE,rE⟩ := realizeError expand hb (by rwa [neg_neg] : Proper (- -m) P)
    (hw.trans hv) sb (by rwa [neg_neg] : Composition.LocalMatrixSymbol W (- -m)
      (diagonalKernel P i) a) hl
  obtain ⟨F,hF,hCF,rF⟩ := realizeError expand hp hc (hw.trans hv) hA sc hr
  have e : ∀ y ∈ U, BundleRapidAt E y := fun y hy => rE y (hu hy)
  obtain ⟨F',hF',hBF',f⟩ := LocalProduct.compare expand loc prod hp hb hc
    (smallRealization hv eb ob) (smallRealization hv ec oc) hE hF hBE hCF
    (G := U) (fun y hy => ⟨e y hy,rF y (hu hy)⟩)
  refine ⟨U,ho,hz,B,hb,?_,E,F',hBE,hBF',fun y hy => ⟨e y hy,f y hy⟩,
    smoothBoth expand loc prod sm hs hE e,smoothBoth expand loc prod sm hs hF' f⟩
  intro h
  obtain ⟨_,_,cl,_,hi⟩ := hcl h
  obtain ⟨p,pp⟩ := principalField h
  obtain ⟨d,pd⟩ := principalField (cb cl)
  refine ⟨cb cl,p,d,pp,pd,?_⟩
  rintro j z ⟨y,hy,hj,eq⟩
  exact hi p d pp pd j z ⟨y,hu hy,hj,eq⟩

end JointExpansions.AN19.MicrolocalInverse
end

theorem _root_.«JointExpansions».«AN19».«MicrolocalInverse».«twoSided» : _root_.«JointExpansions».«AN19».«MicrolocalInverse».«Expected».«twoSided» :=
  @_root_.«JointExpansions».«AN19».«MicrolocalInverse».«twoSided_conditional» (@_root_.«JointExpansions».«AN19».«InverseProductExpansion».«error») (@_root_.«JointExpansions».«AN19».«MicroIdeal».«localSmoothing») (@_root_.«JointExpansions».«AN19».«MicroIdeal».«product») (@_root_.«JointExpansions».«AN19».«MicroIdeal».«smoothing»)
