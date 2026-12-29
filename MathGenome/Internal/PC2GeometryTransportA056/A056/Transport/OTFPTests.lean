import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFPTests
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSeparatedTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff RealInnerProductSpace
namespace A056.OTFPTests
open Separated
open private jetCont jetZero zeroSpatial scaleSpace from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSeparatedTests
set_option maxHeartbeats 800000
variable {n : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

private lemma prim {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, g s) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private lemma weakConst {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ Ioi 0 →
      (∫ t, deriv a t * F t) = 0) :
    ∀ t : ℝ, 0 ≤ t → F t = F 0 := by
  have aux (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g)
      (sg : tsupport g ⊆ Ioi 0) (ig : (∫ t, g t) = 0) : (∫ t, g t * F t) = 0 := by
    let a := fun t => ∫ s in (0:ℝ)..t, g s
    have da : deriv a = g := funext fun x => (prim hg.continuous x).deriv
    have ca : ContDiff ℝ ∞ a := contDiff_infty_iff_deriv.mpr
      ⟨fun x => (prim hg.continuous x).differentiableAt, da.symm ▸ hg⟩
    obtain ⟨l,hl,ml⟩ := (cg.isCompact.insert 1).exists_isLeast (insert_nonempty _ _)
    obtain ⟨r,mr⟩ := cg.isCompact.bddAbove
    have lp : 0 < l := by rcases hl with e|e; exact e.symm ▸ zero_lt_one; exact sg e
    have sa : tsupport a ⊆ Icc l r := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      constructor
      · by_contra! xl
        apply hx
        refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans intervalIntegral.integral_zero
        intro y hy
        exact image_eq_zero_of_notMem_tsupport fun hh =>
          (max_lt lp xl).not_ge ((ml (mem_insert_of_mem _ hh)).trans hy.2)
      · by_contra! rx
        apply hx
        exact (intervalIntegral.integral_eq_integral_of_support_subset
          (fun y hy => ⟨sg (subset_tsupport g hy), (mr (subset_tsupport g hy)).trans rx.le⟩)).trans ig
    simpa only [da] using h a ca (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) sa)
      (fun x hx => lp.trans_le (sa hx).1)
  let b : ContDiffBump (2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let B := b.normed volume
  have cb : HasCompactSupport B := by
    unfold HasCompactSupport B
    rw [b.tsupport_normed_eq]
    exact isCompact_closedBall _ _
  have sb : tsupport B ⊆ Ioi 0 := by
    unfold B
    rw [b.tsupport_normed_eq]
    intro x hx
    have hx' : |x-2| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq,b] using hx
    exact show 0 < x by linarith [(abs_le.mp hx').1]
  let c := ∫ t, B t * F t
  have ae : ∀ᵐ x ∂volume, x ∈ Ioi (0:ℝ) → F x - c = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hF.sub continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    intro g hg cg sg
    let d := ∫ t, g t
    have i := hg.continuous.integrable_of_hasCompactSupport (μ := volume) cg
    have ib : Integrable B := b.integrable_normed
    have H := aux (g - (fun _ => d) * B) (hg.sub (contDiff_const.mul b.contDiff_normed))
      (cg.sub cb.mul_left) ((tsupport_sub _ _).trans (union_subset sg (tsupport_mul_subset_right.trans sb)))
      (by simp only [Pi.sub_apply, Pi.mul_apply, integral_sub i (ib.const_mul d),
          integral_const_mul, B, b.integral_normed, mul_one, d, sub_self])
    have i1 : Integrable (fun x => g x * F x) :=
      (hg.continuous.mul hF).integrable_of_hasCompactSupport cg.mul_right
    have i2 : Integrable (fun x => B x * F x) :=
      (b.continuous_normed.mul hF).integrable_of_hasCompactSupport cb.mul_right
    simp only [Pi.sub_apply, Pi.mul_apply, sub_mul, mul_assoc, integral_sub i1 (i2.const_mul d),
      integral_const_mul] at H
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    refine (integral_sub i1 (i.mul_const c)).trans ?_
    rw [integral_mul_const]
    exact H
  have eq : EqOn F (fun _ => c) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae.mono fun x hx hx' => sub_eq_zero.mp (hx hx'))) isOpen_Ioi hF.continuousOn continuousOn_const
  have e := eq.closure hF continuous_const
  rw [closure_Ioi] at e
  exact fun t ht => (e ht).trans (e (show (0:ℝ) ∈ Ici 0 by simp)).symm


private lemma compactMul {a g : ℝ → ℝ} (ha : Continuous a) (ca : HasCompactSupport a)
    (hg : Continuous g) : Integrable (fun x => a x * g x) :=
  (ha.mul hg).integrable_of_hasCompactSupport ca.mul_right

private lemma scalar {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ Ioi 0 →
      (∫ t in Ioi (0:ℝ), deriv a t * F t + a t * G t) = 0) ↔
    ∀ t : ℝ, 0 ≤ t → F t - F 0 = ∫ s in (0:ℝ)..t, G s := by
  let P := fun t => F 0 + ∫ s in (0:ℝ)..t, G s
  have dp : ∀ t, HasDerivAt P (G t) t := fun t => (prim hG t).const_add _
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have key (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
      (sa : tsupport a ⊆ Ioi 0) :
      (∫ t in Ioi (0:ℝ), deriv a t * F t + a t * G t) = ∫ t, deriv a t * (F t - P t) := by
    have da := ha.continuous_deriv (by simp)
    have i := compactMul da ca.deriv hF
    have j := compactMul da ca.deriv cp
    have k := compactMul ha.continuous ca hG
    have e := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => (ha.differentiable (by simp) t).hasDerivAt) (fun t _ => dp t)
      k j (compactMul ha.continuous ca cp)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add i k, e]
    · simp_rw [mul_sub]
      rw [integral_sub i j, sub_eq_add_neg]
    · intro t ht
      rw [image_eq_zero_of_notMem_tsupport (mt (fun h => sa (tsupport_deriv_subset h)) ht),
        image_eq_zero_of_notMem_tsupport (mt (@sa t) ht)]
      simp
  constructor
  · intro h t ht
    have e := weakConst (hF.sub cp) (fun a ha ca sa => (key a ha ca sa).symm.trans (h a ha ca sa)) t ht
    simp [P] at e
    linarith
  · intro h a ha ca sa
    rw [key a ha ca sa]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    by_cases ht : 0 < t
    · have e : F t = P t := by unfold P; linarith [h t ht.le]
      simp [e]
    · rw [image_eq_zero_of_notMem_tsupport (mt (fun h => sa (tsupport_deriv_subset h)) ht), zero_mul, Pi.zero_apply]


variable {V g : E n → ℝ} {μ : ℝ → ProbabilityMeasure (E n)}

private def op (V : E n → ℝ) (x : E n) (j : Jet n) :=
  j.2.1 + ((∑ i : Fin n, j.2.2.2 (EuclideanSpace.basisFun (Fin n) ℝ i)
    (EuclideanSpace.basisFun (Fin n) ℝ i)) - j.2.2.1 (gradient V x))

private lemma opCont (hV : ContDiff ℝ 1 V) :
    Continuous (fun p : E n × Jet n => op V p.1 p.2) := by
  have hv : Continuous (gradient V) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
      (hV.continuous_fderiv (by simp))
  unfold op
  fun_prop

private lemma gen (V g : E n → ℝ) (x : E n) :
    fpGenerator V g x = op V x (0,0,fderiv ℝ g x,fderiv ℝ (fderiv ℝ g) x) := by
  rw [fpGenerator, real_inner_comm, inner_gradient_left,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [op, iteratedFDeriv_two_apply]

private lemma genReg (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    Continuous (fpGenerator V g) ∧ HasCompactSupport (fpGenerator V g) := by
  constructor
  · rw [show fpGenerator V g = _ from funext (gen V g)]
    exact (opCont hV).comp (continuous_id.prodMk (continuous_const.prodMk
      (continuous_const.prodMk ((hg.continuous_fderiv (by simp)).prodMk
        ((hg.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp))))))
  · apply HasCompactSupport.of_support_subset_isCompact cg.isCompact
    intro x hx
    by_contra h
    obtain ⟨_,e,d⟩ := zeroSpatial h
    apply hx
    simp [gen, op,e,d]

private def avg (μ : ℝ → ProbabilityMeasure (E n)) (g : E n → ℝ) (t : ℝ) :=
  ∫ x, g x ∂(μ t : Measure (E n))

private lemma avgCont (hm : Continuous μ) (hg : Continuous g) (cg : HasCompactSupport g) :
    Continuous (avg μ g) := by
  obtain ⟨C,hC⟩ := cg.exists_bound_of_continuous hg
  exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hm
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)


private def evalJ (V : E n → ℝ) (μ : ℝ → ProbabilityMeasure (E n))
    (J : ℝ × E n → Jet n) (t : ℝ) :=
  ∫ x, op V x (J (t,x)) ∂(μ t : Measure (E n))

private lemma prodEq (hV : ContDiff ℝ 1 V) (μ : ℝ → ProbabilityMeasure (E n))
    (a : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    evalJ V μ (productJet a g) = fun t => deriv a t * avg μ g t + a t * avg μ (fpGenerator V g) t := by
  funext t
  obtain ⟨hc,hs⟩ := genReg hV hg cg
  unfold evalJ avg
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((hg.continuous.integrable_of_hasCompactSupport cg).const_mul _)
    ((hc.integrable_of_hasCompactSupport hs).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp [productJet, gen, op, mul_sub, Finset.mul_sum]

private lemma jetEq (V : E n → ℝ) (f : ℝ × E n → ℝ) (z : ℝ × E n) :
    op V z.2 (jet f z) = deriv (fun s => f (s,z.2)) z.1 +
      fpGenerator V (fun y => f (z.1,y)) z.2 := by
  simp [op, jet, gen]

private lemma sepEq (hV : ContDiff ℝ 1 V) (hm : Continuous μ)
    (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    (∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ Ioi 0 →
      (∫ t in Ioi (0:ℝ), evalJ V μ (productJet a g) t) = 0) ↔
    ∀ t : ℝ, 0 ≤ t → avg μ g t - avg μ g 0 = ∫ s in (0:ℝ)..t, avg μ (fpGenerator V g) s := by
  simp_rw [fun a => prodEq hV μ a hg cg]
  exact scalar (avgCont hm hg.continuous cg) (avgCont hm (genReg hV hg cg).1 (genReg hV hg cg).2)

private lemma productReal (a : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    jet (fun z : ℝ × E n => a z.1 * g z.2) = productJet a g := by
  funext z
  simp only [productJet,jet,deriv_mul_const_field,(scaleSpace hg (a z.1)).2,
      (scaleSpace hg (a z.1)).1]

private lemma prodSupp (a : ℝ → ℝ) (g : E n → ℝ) :
    tsupport (fun z : ℝ × E n => a z.1 * g z.2) ⊆ tsupport a ×ˢ tsupport g :=
  closure_minimal (fun z hz => by
    have h : a z.1 * g z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩)
    ((isClosed_tsupport _).prod (isClosed_tsupport _))


private def Sep (V : E n → ℝ) (μ : ℝ → ProbabilityMeasure (E n)) : Prop :=
  ∀ g : E n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ Ioi 0 →
      (∫ t in Ioi (0:ℝ), evalJ V μ (productJet a g) t) = 0

private lemma spanZero (hV : ContDiff ℝ 1 V) (hm : Continuous μ) (hs : Sep V μ)
    {T : Set ℝ} {X : Set (E n)} (ct : IsCompact T) (st : T ⊆ Ioi 0) (cx : IsCompact X)
    {J : ℝ × E n → Jet n}
    (hj : J ∈ Submodule.span ℝ {j : ℝ × E n → Jet n |
        ∃ (a : ℝ → ℝ) (g : E n → ℝ), ContDiff ℝ ∞ a ∧ tsupport a ⊆ T ∧
          ContDiff ℝ ∞ g ∧ tsupport g ⊆ X ∧ j = productJet a g}) :
    Continuous J ∧ (∀ z, z ∉ T ×ˢ X → J z = 0) ∧
    Integrable (evalJ V μ J) ∧ (∫ t in Ioi (0:ℝ), evalJ V μ J t) = 0 := by
  have aux (j : ℝ × E n → Jet n) (hc : Continuous j) (hz : ∀ z, z ∉ T ×ˢ X → j z = 0)
      (t : ℝ) : Integrable (fun x => op V x (j (t,x))) (μ t : Measure (E n)) := by
    apply ((opCont hV).comp (continuous_id.prodMk
      (hc.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact cx
    intro x hx
    by_contra hn
    apply hx
    change op V x (j (t,x)) = 0
    simp [hz (t,x) (fun h => hn h.2), op]
  induction hj using Submodule.span_induction with
  | mem j hj =>
    obtain ⟨a,g,ha,sa,hg,sg,rfl⟩ := hj
    have ca : HasCompactSupport a := ct.of_isClosed_subset (isClosed_tsupport _) sa
    have cg : HasCompactSupport g := cx.of_isClosed_subset (isClosed_tsupport _) sg
    refine ⟨?_,?_,?_,hs g hg cg a ha ca (sa.trans st)⟩
    · rw [← productReal a hg]
      exact jetCont ((ha.comp contDiff_fst).mul (hg.comp contDiff_snd))
    · rw [← productReal a hg]
      exact fun z hz => jetZero (fun h => hz ⟨sa ((prodSupp a g h).1),sg ((prodSupp a g h).2)⟩)
    · rw [prodEq hV μ a hg cg]
      exact (compactMul (ha.continuous_deriv (by simp)) ca.deriv (avgCont hm hg.continuous cg)).add
        (compactMul ha.continuous ca (avgCont hm (genReg hV hg cg).1 (genReg hV hg cg).2))
  | zero =>
    have e : evalJ V μ 0 = 0 := by ext; simp [evalJ,op]
    rw [e]
    exact ⟨continuous_const, fun _ _ => rfl, integrable_zero _ _ _, by simp⟩
  | add j k mj mk hj hk =>
    obtain ⟨cj,zj,ij,ej⟩ := hj
    obtain ⟨ck,zk,ik,ek⟩ := hk
    have e : evalJ V μ (j+k) = evalJ V μ j + evalJ V μ k := by
      funext t
      simp only [evalJ,Pi.add_apply]
      rw [← integral_add (aux j cj zj t) (aux k ck zk t)]
      apply integral_congr_ae
      filter_upwards with x
      simp [op,Finset.sum_add_distrib]
      ring
    rw [e]
    have cjk : Continuous (j+k) := by
      obtain ⟨h,e⟩ := realize (Submodule.add_mem _ mj mk)
      exact e ▸ jetCont h
    refine ⟨cjk,fun z hz => by rw [Pi.add_apply,zj z hz,zk z hz]; ext <;> simp,ij.add ik,?_⟩
    simp only [Pi.add_apply, integral_add ij.integrableOn ik.integrableOn, ej, ek, add_zero]
  | smul c j _ hj =>
    obtain ⟨cj,zj,ij,ej⟩ := hj
    have e : evalJ V μ (c • j) = fun t => c * evalJ V μ j t := by
      funext t
      unfold evalJ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp [op, mul_add,mul_sub,Finset.mul_sum]
    rw [e]
    exact ⟨continuous_const.smul cj,fun z hz => by simp [zj z hz],ij.const_mul c,
      by rw [integral_const_mul,ej,mul_zero]⟩


private lemma nearBound {Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    {A : Set Y} {B : Set Z} (ca : IsCompact A) (cb : IsCompact B)
    {u : Y × Z → ℝ} (hu : Continuous u) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ B, ∀ z, dist z y < δ → ‖u (x,z)‖ ≤ |C| := by
  obtain ⟨r,hr⟩ := (ca.prod cb).exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨δ,hd,h⟩ := (ca.prod cb).exists_thickening_subset_open
    (isOpen_lt hu.norm (continuous_const (y := r+1))) (fun p hp => (hr p hp).trans_lt (lt_add_one _))
  refine ⟨r+1,δ,hd,fun x hx y hy z hz => le_trans ?_ (le_abs_self _)⟩
  exact le_of_lt (h (show (x,z) ∈ Metric.thickening δ (A ×ˢ B) from
    Metric.mem_thickening_iff.mpr ⟨(x,y),⟨hx,hy⟩,by simpa [Prod.dist_eq,hd] using hz⟩))

private def ev {Z : Type} (μ : ℝ → ProbabilityMeasure (E n)) (u : E n → Z → ℝ)
    (j : ℝ × E n → Z) (t : ℝ) := ∫ x, u x (j (t,x)) ∂(μ t : Measure (E n))

private lemma limitZero {Z : Type} [MetricSpace Z] [Zero Z]
    (μ : ℝ → ProbabilityMeasure (E n)) (u : E n → Z → ℝ)
    (hu : Continuous (fun p : E n × Z => u p.1 p.2)) (h0 : ∀ x, u x 0 = 0)
    {T : Set ℝ} {X : Set (E n)} (ct : IsCompact T) (cx : IsCompact X)
    {f : ℝ × E n → Z} (hf : Continuous f)
    (ap : ∀ ε : ℝ, 0 < ε → ∃ j : ℝ × E n → Z,
      (Continuous j ∧ (∀ z, z ∉ T ×ˢ X → j z = 0) ∧ Integrable (ev μ u j) ∧
      (∫ t in Ioi (0:ℝ), ev μ u j t) = 0) ∧ ∀ z, dist (j z) (f z) < ε) :
    (∫ t in Ioi (0:ℝ), ev μ u f t) = 0 := by
  obtain ⟨C,δ,hd,hC⟩ := nearBound cx ((ct.prod cx).image hf) hu
  choose J hj dj using fun k : ℕ => ap (min δ (1 / ((k:ℝ)+1))) (lt_min hd (by positivity))
  have H := hj
  have bound (k : ℕ) (z : ℝ × E n) : ‖u z.2 (J k z)‖ ≤ |C| := by
    by_cases hz : z ∈ T ×ˢ X
    · exact hC z.2 hz.2 (f z) ⟨z,hz,rfl⟩ (J k z) (lt_min_iff.mp (dj k z)).1
    · simp [(H k).2.1 z hz,h0]
  have lim (t : ℝ) : Tendsto (fun k => ev μ u (J k) t) atTop (𝓝 (ev μ u (f) t)) := by
    unfold ev
    apply tendsto_integral_of_dominated_convergence (fun _ => |C|)
    · exact fun k => (hu.comp (continuous_id.prodMk
        ((H k).1.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => Eventually.of_forall fun x => bound k (t,x)
    · filter_upwards with x
      have l : Tendsto (fun k => J k (t,x)) atTop (𝓝 (f (t,x))) :=
        Metric.tendsto_nhds.mpr fun ε he =>
          (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).mono
            fun k hk => (lt_min_iff.mp (dj k (t,x))).2.trans hk
      exact (hu.tendsto (x,f (t,x))).comp (tendsto_const_nhds.prodMk_nhds l)
  have L : Tendsto (fun k => ∫ t in Ioi (0:ℝ), ev μ u (J k) t) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), ev μ u (f) t)) := by
    apply tendsto_integral_of_dominated_convergence (T.indicator (fun _ => |C|))
      (fun k => (H k).2.2.1.integrableOn.aestronglyMeasurable) _ _ (Eventually.of_forall lim)
    · exact ((integrable_indicator_iff ct.measurableSet).mpr
        (integrableOn_const ct.measure_lt_top.ne)).integrableOn
    · intro k
      filter_upwards with t
      by_cases ht : t ∈ T
      · rw [indicator_of_mem ht]
        simpa [ev] using norm_integral_le_of_norm_le_const
          (μ := (μ t : Measure (E n))) (f := fun x => u x (J k (t,x)))
          (Eventually.of_forall fun x => bound k (t,x))
      · have e (x : E n) := (H k).2.1 (t,x) (fun h => ht h.1)
        simp [ev,e,h0,ht]
  simp_rw [fun k => (H k).2.2.2] at L
  exact tendsto_nhds_unique L tendsto_const_nhds


private lemma full (hV : ContDiff ℝ 1 V) (hm : Continuous μ) (hs : Sep V μ)
    {f : ℝ × E n → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (sf : tsupport f ⊆ Ioi 0 ×ˢ univ) :
    (∫ t in Ioi (0:ℝ), evalJ V μ (jet f) t) = 0 := by
  obtain ⟨T,X,ct,st,cx,_,ap⟩ := approximate isOpen_Ioi f hf cf sf
  refine limitZero μ (op V) (opCont hV) (fun x => by simp [op]) ct cx (jetCont hf) ?_
  intro ε he
  obtain ⟨j,hj,dj⟩ := ap ε he
  exact ⟨j,spanZero hV hm hs ct st cx hj,dj⟩

private lemma convertTest (V : E n → ℝ) {ν : ℝ → ProbabilityMeasure (E n)}
    (he : ∀ t, 0 ≤ t → ν t = μ t) (f : ℝ × E n → ℝ) :
    (∫ t in Ioi (0:ℝ), evalJ V ν (jet f) t) =
    ∫ t in Ioi (0:ℝ), ∫ x, deriv (fun s => f (s,x)) t +
      fpGenerator V (fun y => f (t,y)) x ∂(μ t : Measure (E n)) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  unfold evalJ
  rw [he t (le_of_lt ht)]
  exact integral_congr_ae (Eventually.of_forall fun x => jetEq V f (t,x))

private lemma weakSep (hV : ContDiff ℝ 1 V) (hm : ContinuousOn μ (Ici 0))
    {ν : ℝ → ProbabilityMeasure (E n)} (hn : Continuous ν)
    (he : ∀ t, 0 ≤ t → ν t = μ t) :
    IsFokkerPlanckSolution V (μ 0) μ ↔ Sep V ν := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E n)
  constructor
  · intro h g hg cg a ha ca sa
    let f := fun z : ℝ × E n => a z.1 * g z.2
    have hf : ContDiff ℝ ∞ f := (ha.comp contDiff_fst).mul (hg.comp contDiff_snd)
    have cf : HasCompactSupport f := (ca.isCompact.prod cg.isCompact).of_isClosed_subset
      (isClosed_tsupport _) (prodSupp a g)
    rw [← productReal a hg, convertTest V he]
    apply h.2.2.2 (f ∘ e.toHomeomorph) (hf.comp e.contDiff) (cf.comp_homeomorph e.toHomeomorph)
    rw [tsupport_comp_eq_preimage]
    exact fun z hz => sa (prodSupp a g (show e z ∈ tsupport f from hz)).1
  · intro h
    refine ⟨hV,hm,rfl,?_⟩
    intro ψ hp cp sp
    let f := ψ ∘ e.symm.toHomeomorph
    have sf : tsupport f ⊆ Ioi 0 ×ˢ univ := by
      unfold f
      rw [tsupport_comp_eq_preimage]
      exact fun z hz => ⟨sp (show e.symm z ∈ tsupport ψ from hz),mem_univ _⟩
    exact (convertTest V he f).symm.trans
      (full hV hn h (hp.comp e.symm.contDiff) (cp.comp_homeomorph e.symm.toHomeomorph) sf)

theorem equivalence : OTFPTestsSpec.equivalence := by
  intro n V μ hV hm
  let ν := fun t => μ (max t 0)
  have hn : Continuous ν := hm.comp_continuous (continuous_id.max continuous_const)
    (fun t => show (0:ℝ) ≤ max t 0 from le_max_right t 0)
  have he : ∀ t, 0 ≤ t → ν t = μ t := fun t ht => congrArg μ (max_eq_left ht)
  rw [weakSep hV hm hn he]
  have eq (g : E n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      avg ν g t = avg μ g t := by unfold avg; rw [he t ht]
  have ei (g : E n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      (∫ s in (0:ℝ)..t, avg ν g s) = ∫ s in (0:ℝ)..t, avg μ g s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun s hs => eq g s hs.1
  constructor
  · intro h g hg cg t ht
    have H := (sepEq hV hn hg cg).mp (h g hg cg) t ht
    rw [eq g t ht,eq g 0 le_rfl,ei _ t ht] at H
    exact H
  · intro h g hg cg
    apply (sepEq hV hn hg cg).mpr
    intro t ht
    rw [eq g t ht,eq g 0 le_rfl,ei _ t ht]
    exact h g hg cg t ht

end A056.OTFPTests

