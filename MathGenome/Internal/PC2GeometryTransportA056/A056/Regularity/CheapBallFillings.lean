import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CheapBallFillings
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_ISOPERIMETRIC
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_REALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatRelaxation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GNearest
import Mathlib.MeasureTheory.Function.JacobianOneDim

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_ISOPERIMETRIC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_REALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GoodBallRestrictions
noncomputable section
open MeasureTheory TopologicalSpace Filter Metric Set
open scoped ENNReal Topology RealInnerProductSpace
namespace A056.CheapBallFillings
open GoodBallRestrictions
variable {N : ℕ} {m : ℤ}

private lemma cutSupport (T : AmbientCurrent N m) (h : HasLocallyFiniteMass T)
    (x : E N) (r : ℝ) : currentSupport (cut T h x r) ⊆ closedBall x r := by
  obtain ⟨_,hs,he⟩ := CurrentMeasure.restriction T h (ball x r) measurableSet_ball
  unfold cut
  rw [CurrentMeasure.support _ hs,he]
  apply image_subset_iff.mpr
  refine Measure.support_subset_of_isClosed
    (isClosed_closedBall.preimage continuous_subtype_val) ?_
  exact (ae_restrict_mem (measurableSet_ball.preimage measurable_subtype_coe)).mono
    (fun _ hy => ball_subset_closedBall hy)

private lemma localMass {T : AmbientCurrent N m} (ht : currentMass T < ∞) :
    HasLocallyFiniteMass T := by
  intro V _ _
  refine lt_of_le_of_lt ?_ ht
  exact iSup_le fun α => iSup_le fun _ => iSup_le fun ha =>
    le_iSup_of_le α (le_iSup_of_le (subset_univ _) (le_iSup_of_le ha le_rfl))

private lemma bounds {S : ℕ → AmbientCurrent N m} {C : ℝ≥0∞} (hc : C < ∞)
    (hs : ∀ i, currentMass (S i) ≤ C) : bounded S := by
  intro V _ _
  refine lt_of_le_of_lt (iSup_le fun i => le_trans ?_ (hs i)) hc
  exact iSup_le fun α => iSup_le fun _ => iSup_le fun ha =>
    le_iSup_of_le α (le_iSup_of_le (subset_univ _) (le_iSup_of_le ha le_rfl))

private lemma bdIntegral {T : AmbientCurrent N m} (ht : IsIntegralCurrent T) :
    IsIntegralCurrent (currentBoundary T) := by
  have hz : currentMass (currentBoundary (currentBoundary T)) < ∞ := by
    rw [currentBoundary_square]
    simp [currentMass,currentMassOn]
  exact ⟨⟨⟨ht.1.1.2,localMass hz⟩,ht.1.2.2,Or.inl (currentBoundary_square T)⟩,ht.2.2,hz⟩

theorem slices_conditional (cy : cycleSpec) (ex : extractionSpec) (integ : integralSpec) :
    slicesSpec := by
  intro N m _ ih S T data h x
  obtain ⟨⟨hs,_,⟨C,hc,hb⟩,hw,hn,_⟩,_,ht⟩ := data
  obtain ⟨φ,ν,_,_,_,_,cutlim⟩ := ex S T (fun i => (hs i).1.1.1) h
    (bounds hc fun i => (hb i).1) hw
  have balls := integ (fun i => S (φ i)) (fun i => (hs (φ i)).1)
    (bounds hc fun i => (hb (φ i)).1) (bounds hc fun i => (hb (φ i)).2) x
  filter_upwards [balls, cutlim x, cy T ⟨h,localMass hn.2⟩ ht x] with r br lr dr
  intro hr
  obtain ⟨d,hd,hm⟩ := dr hr (subset_univ _)
  refine ⟨?_,d,hd,hm⟩
  obtain ⟨hi,_,ψ,hψ,hbψ⟩ := br hr (subset_univ _)
  let R := fun i => cut (S (φ i)) (hs (φ i)).1.1.1 x r
  have hn' : IsNormalCurrent (currentBoundary (cut T h x r)) := by
    refine ⟨lt_of_le_of_lt hm ENNReal.ofReal_lt_top,?_⟩
    rw [currentBoundary_square]
    simp [currentMass,currentMassOn]
  have sub := cutSupport T h x r
  refine ih (fun i => currentBoundary (R (ψ i))) _ ⟨fun i => bdIntegral (hi _).1,
    ⟨_,isCompact_closedBall x r,fun i => (CurrentMeasure.boundarySupport _).trans (hi _).2⟩,
    ⟨_,hbψ,fun i => ⟨le_iSup (fun j => currentMass (currentBoundary (R (ψ j)))) i,?_⟩⟩,
    fun α => ((lr hr (subset_univ _)).2 (boundaryD _ _ α)).comp hψ.tendsto_atTop,
    hn',(isCompact_closedBall x r).of_isClosed_subset (SmoothPush.closedSupport _)
      ((CurrentMeasure.boundarySupport _).trans sub)⟩
  rw [currentBoundary_square]
  simp [currentMass,currentMassOn]


private lemma smallSlope {g : ℝ → ℝ} (mono : Monotone g) (pos : ∀ x, 0 ≤ g x)
    {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (small : g s ≤ b*s)
    {P : ℝ → Prop} (good : ∀ᵐ r ∂volume, P r) :
    ∃ r ∈ Ioo 0 s, P r ∧ HasDerivAt g (deriv g r) r ∧ deriv g r ≤ 2*b := by
  obtain ⟨Z,hZ,mZ,zZ⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (good.and mono.ae_differentiableAt))
  let D := Ioo 0 s \ Z
  have hd (r) (hr : r ∈ D) : P r ∧ DifferentiableAt ℝ g r :=
    by_contra fun h => hr.2 (hZ h)
  have vol : volume D = ENNReal.ofReal s := by
    rw [show D = Ioo 0 s \ Z from rfl, measure_sdiff_null zZ, Real.volume_Ioo, sub_zero]
  by_contra! hn
  have hle : ENNReal.ofReal (2*b) * ENNReal.ofReal s ≤ ENNReal.ofReal (b*s) := by
    rw [← vol, ← setLIntegral_const]
    refine le_trans (setLIntegral_mono' (μ := volume) (f := fun _ => ENNReal.ofReal (2*b))
      (g := fun r => ENNReal.ofReal (deriv g r)) (measurableSet_Ioo.diff mZ) ?_) ?_
    · intro r hr
      exact ENNReal.ofReal_le_ofReal (hn r hr.1 (hd r hr).1 (hd r hr).2.hasDerivAt).le
    rw [lintegral_deriv_eq_volume_image_of_monotoneOn (f := g) (measurableSet_Ioo.diff mZ)
      (fun r hr => (hd r hr).2.hasDerivAt.hasDerivWithinAt) (mono.monotoneOn _)]
    have sub : g '' D ⊆ Icc 0 (b*s) := by
      rintro _ ⟨r,hr,rfl⟩
      exact ⟨pos r,(mono hr.1.2.le).trans small⟩
    simpa using measure_mono (μ := (volume : Measure ℝ)) sub
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  nlinarith

private lemma chooseRadius {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    (f : ℝ → ℝ≥0∞) (mono : Monotone f) (fin : ∀ r, f r < ∞)
    (low : limsup (fun r => f r / (ENNReal.ofReal r)^n) (𝓝[>] 0) < (ENNReal.ofReal b)^n)
    {P : ℝ → Prop} (good : ∀ᵐ r ∂volume, P r) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ P r ∧ ∃ t d : ℝ, 0 ≤ t ∧
      f r = ENNReal.ofReal (t^n) ∧ HasDerivAt (fun u => (f u).toReal) d r ∧
      d ≤ (n * (2*b)) * t^(n-1) := by
  let g := fun r => (f r).toReal ^ (1 / (n : ℝ))
  have hp (r) : 0 ≤ g r := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hg : Monotone g := fun x y h => Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (fin y).ne (mono h)) (by positivity)
  have powg (r) : g r ^ n = (f r).toReal :=
    by simpa [g,one_div] using Real.rpow_inv_natCast_pow (ENNReal.toReal_nonneg (a := f r)) hn.ne'
  obtain ⟨s,ls,hs,es⟩ := ((eventually_lt_of_limsup_lt low).and
    (Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)))).exists
  change 0 < s at hs
  have small : g s ≤ b*s := by
    apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
    rw [powg]
    have h := (ENNReal.div_le_iff (by positivity) (by finiteness)).mp ls.le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb.le,
      ENNReal.toReal_ofReal hs.le,mul_pow] using ENNReal.toReal_mono (by finiteness) h
  obtain ⟨r,hr,hP,hg',hle⟩ := smallSlope hg hp hs hb small good
  refine ⟨r,hr.1,hr.2.trans es,hP,g r,(n : ℝ) * g r ^ (n-1) * deriv g r,hp r,by rw [powg,ENNReal.ofReal_toReal (fin r).ne],?_,?_⟩
  · have e : g ^ n = fun u => (f u).toReal := funext powg
    exact e ▸ hg'.pow n
  · have h := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (n : ℝ) * g r ^ (n-1) from mul_nonneg (by positivity) (pow_nonneg (hp r) _))
    linarith

private lemma constantBound (C : ℝ) (hc : 0 < C) (k : ℕ) (hk : 0 < k) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal C * (ENNReal.ofReal (((k:ℝ)+1)*(2*b)*t^k)) ^ (1 + 1 / (k:ℝ)) ≤
        ENNReal.ofReal (t^(k+1)) / 2 := by
  let a := 1 + 1 / (k:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have cont : Continuous (fun b : ℝ => C * (((k:ℝ)+1)*(2*b)) ^ a) := by
    fun_prop (disch := positivity)
  obtain ⟨b,hb,hl⟩ := (Eventually.and (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin)
    ((cont.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (show C * (((k:ℝ)+1)*(2*0)) ^ a < 1/2 by simp [Real.zero_rpow ha.ne'])))).exists
  refine ⟨b,hb,fun t ht => ?_⟩
  have eq : (k:ℝ) * a = ((k+1 : ℕ) : ℝ) := by
    unfold a
    push_cast
    have h : (k:ℝ) ≠ 0 := by positivity
    field_simp
  change C * (((k:ℝ)+1)*(2*b)) ^ a < 1/2 at hl
  have bound := mul_le_mul_of_nonneg_right hl.le (pow_nonneg ht (k+1))
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), ENNReal.ofReal_rpow_of_nonneg
      (by positivity) ha.le, ← ENNReal.ofReal_mul hc.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul ht, eq, Real.rpow_natCast,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma smallPoint {Q : AmbientCurrent N 0} (hq : IsIntegerRectifiable Q)
    (hm : currentMass Q < 1) : Q = 0 := by
  rcases hq with h | ⟨_,w,_,_,hw,act⟩ | ⟨M,θ,ξ,h,_⟩
  · exact h
  · simp only [ite_true] at hw
    have zero (x : E N) : w x = 0 := by
      let D := (closedBall x 1 ∩ Function.support w) \ {x}
      have hd : D.Finite := (hw.2 _ (isCompact_closedBall x 1) (subset_univ _)).sdiff
      have hx : {x} ⊆ ball x 1 \ D :=
        singleton_subset_iff.mpr ⟨mem_ball_self one_pos,fun h => h.2 rfl⟩
      obtain ⟨f,hf,hb,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
        (isOpen_ball.sdiff hd.isClosed) isClosed_singleton hx
      have hc : HasCompactSupport f := by
        apply (isCompact_closedBall x 1).of_isClosed_subset (isClosed_tsupport _)
        exact closure_minimal (hs ▸ (show ball x 1 \ D ⊆ closedBall x 1 from
          fun _ h => ball_subset_closedBall h.1)) isClosed_closedBall
      let a : Covector N 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ (E N) (Fin 0) (1:ℝ)
      let α : AmbientTest N 0 := ⟨fun y => f y • a,hf.smul contDiff_const,hc.smul_right,subset_univ _⟩
      have hn (y) : ‖α y‖ ≤ 1 := by
        change ‖f y • a‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb (mem_range_self y)).1,
          show ‖a‖ = 1 by exact (ContinuousAlternatingMap.norm_constOfIsEmpty (ι := Fin 0) ℝ (E N) (1:ℝ)).trans norm_one,mul_one]
        exact (hb (mem_range_self y)).2
      have ev : Q α = w x := by
        refine (act α).unique ?_
        have eq : (fun y => w y * α y (fun _ => 0)) = fun y => if y = x then w x else 0 := by
          funext y
          change w y * (f y * 1) = _
          split_ifs with hy
          · subst y
            rw [(ho x).mp rfl,mul_one,mul_one]
          by_cases hz : w y = 0
          · simp [hz]
          have e : f y = 0 := by
            by_contra hh
            have h : y ∈ ball x 1 \ D := hs ▸ (show y ∈ Function.support f from hh)
            exact h.2 ⟨⟨ball_subset_closedBall h.1,hz⟩,hy⟩
          simp [e]
        rw [eq]
        exact hasSum_ite_eq x (w x)
      have lt (β : AmbientTest N 0) (h : ∀ y, ‖β y‖ ≤ 1) : Q β < 1 := by
        have he : ENNReal.ofReal (Q β) ≤ currentMass Q :=
          le_iSup_of_le β (le_iSup_of_le (subset_univ _) (le_iSup_of_le
            (show ∀ y, comass (β y) ≤ 1 by simp only [comass_eq_norm]; exact h) le_rfl))
        exact ENNReal.ofReal_lt_one.mp (he.trans_lt hm)
      have up := lt α hn
      have lo := lt (-α) (by intro y; change ‖-α y‖ ≤ 1; rw [norm_neg]; exact hn y)
      rw [map_neg,ev] at lo
      rw [ev] at up
      obtain ⟨z,hz⟩ := hw.1 x
      rw [hz] at lo up ⊢
      have l : -z < 1 := by exact_mod_cast lo
      have u : z < 1 := by exact_mod_cast up
      simp [show z = 0 by omega]
    apply ContinuousLinearMap.ext
    intro α
    simpa [zero] using (act α).unique (by simp [zero])
  · exact False.elim (by have := h.1; omega)

private lemma projection (x : E N) {r : ℝ} (hr : 0 < r) :
    ∃ p : E N → E N, LipschitzWith 1 p ∧ (∀ z, p z ∈ closedBall x r) ∧
      EqOn p id (closedBall x r) := by
  have hc := convex_closedBall x r
  choose p hp he using fun z : E N => exists_norm_eq_iInf_of_complete_convex
    (show (closedBall x r).Nonempty from ⟨x,mem_closedBall_self hr.le⟩) isClosed_closedBall.isComplete hc z
  have proj (z) := (norm_eq_iInf_iff_real_inner_le_zero hc (hp z)).mp (he z)
  refine ⟨p, LipschitzWith.of_dist_le_mul ?_,hp,?_⟩
  · intro u v
    rw [dist_eq_norm_sub,dist_eq_norm_sub,NNReal.coe_one,one_mul]
    by_cases h : p u = p v
    · simp [h]
    apply le_of_mul_le_mul_right _ (norm_sub_pos_iff.mpr h)
    have a := proj u _ (hp v)
    have b := proj v _ (hp u)
    rw [← neg_sub (p u) (p v),inner_neg_right,neg_nonpos] at a
    refine le_trans ?_ (real_inner_le_norm (u-v) (p u-p v))
    rw [← real_inner_self_eq_norm_mul_norm,inner_sub_left u v]
    rw [inner_sub_left] at a b ⊢
    linarith
  · intro z hz
    have h := proj z z hz
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h real_inner_self_nonneg)) |>.symm

-- The identity sequence is itself an admissible approximation on the support.
private lemma fixedPush {Q A : AmbientCurrent N m} {p : E N → E N}
    (hq : CompactNormal Q) (hm : 0 ≤ m) (hp : EqOn p id (currentSupport Q))
    (ha : IsPushLimit Q p A) : A = Q := by
  obtain ⟨χ,hχ⟩ := SmoothPush.cutoff (f := id) hq ⊤ (subset_univ _)
    (fun _ _ => contDiffWithinAt_id)
  have hs : IsSmoothPush Q id χ Q := by
    refine ⟨hχ,fun α => SmoothPush.congr_on hq.2.1 ?_⟩
    intro x hx
    refine Eq.trans ?_ (SmoothPush.near hχ α hx).eq_of_nhds.symm
    rw [formPullback,fderiv_id]
    cases m with
    | ofNat n => rfl
    | negSucc n => omega
  have approx : NormalPush.Approx Q p (fun _ => id) (fun _ => Q) 1 := by
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr ?_,zero_le_one,?_,fun _ => ⟨χ,hs⟩⟩
    · intro ε hε
      exact Eventually.of_forall fun i x hx => by rw [hp hx,dist_self]; exact hε
    · intro i x _
      simpa using norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.id (α := E N)) (x₀ := x)
  exact ContinuousLinearMap.ext fun α =>
    tendsto_nhds_unique (NormalPush.converges hq ha approx α) tendsto_const_nhds

private lemma retract {R : AmbientCurrent N m} (hr : CompactNormal R) (hm : 0 < m)
    {x : E N} {r : ℝ} (h : 0 < r) (sub : currentSupport (currentBoundary R) ⊆ closedBall x r) :
    ∃ S : AmbientCurrent N m, IsNormalCurrent S ∧ currentSupport S ⊆ closedBall x r ∧
      currentBoundary S = currentBoundary R ∧ currentMass S ≤ currentMass R := by
  obtain ⟨p,lip,into,fix⟩ := projection x h
  obtain ⟨S,⟨_,hs,hsu,hb⟩,mass⟩ := NormalPush.push hr lip
  refine ⟨S,hs.2,hsu.trans (image_subset_iff.mpr fun z _ => into z),
    fixedPush (SmoothPush.bdNormal hr) (by omega) (fix.mono sub) hb,?_⟩
  simpa using mass

section
open Flat UniformSpace

private lemma boxCompact {K : Set (E N)} (hk : IsChainBox K) : IsCompact K := by
  obtain ⟨a,b,_,rfl⟩ := hk
  have e : {x : E N | ∀ i, x i ∈ Icc (a i) (b i)} =
      WithLp.toLp 2 '' Icc (⇑a) (⇑b) := by
    ext x
    exact ⟨fun h => ⟨⇑x,⟨fun i => (h i).1,fun i => (h i).2⟩,rfl⟩,
      by rintro ⟨y,hy,rfl⟩ i; exact ⟨hy.1 i,hy.2 i⟩⟩
  rw [e]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ => ℝ))

private lemma shift {j : ℤ} (e : j = m) (d : j-1 = m-1) (D : Chain N j)
    (B : Chain N (m-1)) (h : (d ▸ Flat.boundary D : Chain N (m-1)) = B)
    {K} (hk : D ∈ inSet K j) :
    ∃ A ∈ inSet K m, Flat.boundary A = B ∧ mass A = mass D := by
  subst j
  exact ⟨D,hk,h,rfl⟩

private lemma flatFill (iso : Flat.Spec.isoperimetric) (emb : Flat.Spec.rectifiableEmbedding)
    (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ), 1 < m → m ≤ N →
    ∀ Q : AmbientCurrent N (m-1), IsCompact (currentSupport Q) → IsIntegralCurrent Q →
      currentBoundary Q = 0 → ∃ R : AmbientCurrent N m, CompactNormal R ∧
        currentBoundary R = Q ∧ currentMass R ≤ ENNReal.ofReal C *
          currentMass Q ^ (1 + 1 / ((m-1 : ℤ) : ℝ)) := by
  obtain ⟨_,_,iso'⟩ := iso
  obtain ⟨_,_,emb'⟩ := emb
  obtain ⟨C,hc,fill⟩ := iso' N
  obtain ⟨R,hR⟩ := emb' N
  refine ⟨C,hc,?_⟩
  intro m hm hn Q hq hi hz
  obtain ⟨K,hk,_,B,hB,eq,mB,bd⟩ := (hR (m-1)).2.2.2 Q hq hi.1.2.1 hi.2.1
  obtain ⟨hb,eb,_⟩ := bd hi
  have cycle : Flat.boundary B = 0 := by
    apply (hR _).2.2.1 K K hk hk _ hb _ (AddSubgroup.zero_mem _)
    rw [eb,hz,map_zero]
  obtain ⟨D,hD,md,J,hj,_,hmem⟩ := fill (m-1) (by omega) (by omega) K hk B hB
    (mB.trans_lt hi.2.1) cycle
  obtain ⟨A,ha,ba,ma⟩ := shift (sub_add_cancel m 1) (add_sub_cancel_right (m-1) 1)
    D B hD hmem
  have realB : toCurrent N (m-1) B = Q := by
    rw [← eq]
    apply ContinuousLinearMap.ext
    intro α
    change pairing α B = R (m-1) B α
    refine Completion.induction_on B (isClosed_eq (pairing_continuous α) ((hR _).2.1 α)) ?_
    intro P
    change pairing α (embed P) = R (m-1) (embed P) α
    rw [pairing_embed,(hR _).1]
  have bdA : currentBoundary (toCurrent N m A) = Q := by
    rw [← toCurrent_boundary,ba,realB]
  rw [mB] at md
  have massA := (currentMass_le_mass A).trans (ma.trans_le md)
  refine ⟨_,⟨(boxCompact hj).of_isClosed_subset (SmoothPush.closedSupport _)
    (toCurrent_support (boxCompact hj).isClosed ha),massA.trans_lt ?_,by rw [bdA]; exact hi.2.1⟩,
    bdA,massA⟩
  have : 0 < ((m-1 : ℤ) : ℝ) := by exact_mod_cast (show 0 < m-1 by omega)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hi.2.1.ne)
end

theorem fillings_conditional (iso : Flat.Spec.isoperimetric)
    (emb : Flat.Spec.rectifiableEmbedding)
    (cy : cycleSpec) (ex : extractionSpec) (integ : integralSpec) : fillingsSpec := by
  intro N m hm
  obtain ⟨C,hc,fill⟩ := flatFill iso emb N
  let k := m.toNat - 1
  have hk : m.toNat = k+1 := by unfold k; omega
  have choice : ∃ b : ℝ, 0 < b ∧ (k = 0 → 2*b < 1) ∧
      (0 < k → ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal C * (ENNReal.ofReal (((k:ℝ)+1)*(2*b)*t^k)) ^ (1 + 1 / (k:ℝ)) ≤
          ENNReal.ofReal (t^(k+1)) / 2) := by
    by_cases h : k = 0
    · exact ⟨1/4, by norm_num,fun _ => by norm_num,fun e => False.elim (by omega)⟩
    obtain ⟨b,hb,bd⟩ := constantBound C hc k (by omega)
    exact ⟨b,hb,fun e => False.elim (h e),fun _ => bd⟩
  obtain ⟨b,hb,one,higher⟩ := choice
  refine ⟨b,hb,?_⟩
  intro ih S T data h x hx μ low ε he
  have hn : m ≤ (N : ℤ) := by
    by_contra! hh
    have zero : T = 0 := (current_outside (Or.inr hh)).elim T 0
    exact hx.2 ⊤ trivial (fun α _ => by rw [zero]; rfl)
  have good := slices_conditional cy ex integ hm ih S T data h x
  obtain ⟨⟨hs,_,⟨C',hc',hb'⟩,hw,ht,_⟩,_⟩ := data
  obtain ⟨_,ν,_,_,_,dom,lim⟩ := ex S T (fun i => (hs i).1.1.1) h
    (bounds hc' fun i => (hb' i).1) hw
  let f := fun r => μ (Subtype.val ⁻¹' ball x r)
  have mono : Monotone f := fun _ _ hle => measure_mono (preimage_mono (ball_subset_ball hle))
  have fin (r) : f r < ∞ := by
    have hu : currentMass T = μ univ := (CurrentMeasure.representation T h).2.2 ⊤
    exact (measure_mono (subset_univ _)).trans_lt (hu ▸ ht.1)
  obtain ⟨r,hr,er,⟨hg,hl⟩,t,d,hp,ft,hd,le⟩ :=
    chooseRadius (n := m.toNat) (by omega) hb f mono fin low (good.and (lim x)) he
  obtain ⟨hi,d',hd',mass⟩ := hg hr
  have de : d' = d := hd'.unique hd
  rw [de] at mass
  have small := mass.trans (ENNReal.ofReal_le_ofReal le)
  rw [hk,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at small
  refine ⟨r,hr,er,le_zero_iff.mp ((dom _).trans (hl hr (subset_univ _)).1.le),hi,?_⟩
  let Q := currentBoundary (cut T h x r)
  by_cases e : k = 0
  · have qsmall : currentMass Q < 1 := small.trans_lt (ENNReal.ofReal_lt_one.mpr
      (by simpa [e] using one e))
    have zero : Q = 0 := by
      have aux : ∀ {j : ℤ}, j = 0 → ∀ A : AmbientCurrent N j, IsIntegerRectifiable A →
          currentMass A < 1 → A = 0 := by
        rintro _ rfl A ha hl
        exact smallPoint ha hl
      exact aux (by omega) Q hi.1.2.1 qsmall
    refine ⟨0,?_,?_,zero.symm,?_⟩
    · have eq : currentBoundary (0 : AmbientCurrent N m) = 0 := rfl
      simp [IsNormalCurrent,eq,currentMass,currentMassOn]
    · exact fun _ hy => False.elim (hy.2 ⊤ trivial (fun _ _ => rfl))
    · simp [currentMass,currentMassOn]
  have sub : currentSupport Q ⊆ closedBall x r :=
    (CurrentMeasure.boundarySupport _).trans (cutSupport T h x r)
  obtain ⟨R,hR,bd,mR⟩ := fill m (by omega) hn Q
    ((isCompact_closedBall x r).of_isClosed_subset (SmoothPush.closedSupport _) sub)
    hi (currentBoundary_square _)
  obtain ⟨A,ha,sa,ba,ma⟩ := retract hR hm hr (by rw [bd]; exact sub)
  refine ⟨A,ha,sa,ba.trans bd,ma.trans (mR.trans ?_)⟩
  change _ ≤ f r / 2
  have ek : ((m-1 : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast (show m-1 = (k : ℤ) by omega)
  rw [ft,hk,ek]
  refine le_trans ?_
    (higher (by omega) t hp)
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow small (by positivity)) (by positivity)

end A056.CheapBallFillings

theorem _root_.«A056».«CheapBallFillings».«fillings» : _root_.«A056».«CheapBallFillings».«fillingsSpec» :=
  @_root_.«A056».«CheapBallFillings».«fillings_conditional» (@_root_.«A056».«Flat».«isoperimetric») (@_root_.«A056».«Flat».«rectifiableEmbedding») (@_root_.«A056».«GoodBallRestrictions».«cycle») (@_root_.«A056».«GoodBallRestrictions».«extraction») (@_root_.«A056».«GoodBallRestrictions».«integral»)
theorem _root_.«A056».«CheapBallFillings».«slices» : _root_.«A056».«CheapBallFillings».«slicesSpec» :=
  @_root_.«A056».«CheapBallFillings».«slices_conditional» (@_root_.«A056».«GoodBallRestrictions».«cycle») (@_root_.«A056».«GoodBallRestrictions».«extraction») (@_root_.«A056».«GoodBallRestrictions».«integral»)
