import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CycleReduction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CONE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology ContDiff
namespace A056.CycleReduction
open private flip_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition
variable {N : ℕ} {m : ℤ} {T S : AmbientCurrent N m}

private lemma negMeas {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X} {f : X → F} (h : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => -f x) μ := h.neg
lemma negRect (hm : 0 < m) (h : IsIntegerRectifiable T) : IsIntegerRectifiable (-T) := by
  rcases h with rfl|h|⟨M,w,ξ,h,rfl⟩
  · exact Or.inl neg_zero
  · exact (hm.ne' h.1).elim
  cases m with
  | negSucc k => omega
  | ofNat k =>
    have hn : OrientedCarrier true ⊤ (Int.ofNat k) M w (fun x => -ξ x) := by
      obtain ⟨a,b,c,d,e,f,g,i,P,p,q⟩ := h
      exact ⟨a,b,c,d,e,f,negMeas (F := ExteriorVector N (Int.ofNat k)) g,i,P,p,q.mono fun x hx => flip_plane (k := k) (by change 0 < (k : ℤ) at hm; omega) hx⟩
    refine Or.inr (Or.inr ⟨M,w,_,hn,ContinuousLinearMap.ext fun α => ?_⟩)
    rw [neg_apply, orientedCurrent_apply h, orientedCurrent_apply hn]
    simp [integral_neg]

set_option maxHeartbeats 1200000 in
lemma addRect (hm : 0 < m) (ht : IsIntegerRectifiable T) (hs : IsIntegerRectifiable S) :
    IsIntegerRectifiable (T + S) := by
  rcases ht with rfl|h|⟨A,u,ξ,ha,rfl⟩
  · rwa [zero_add]
  · exact (hm.ne' h.1).elim
  rcases hs with rfl|h|⟨B,v,η,hb,rfl⟩
  · rw [add_zero]
    exact Or.inr (Or.inr ⟨_,_,_,ha,rfl⟩)
  · exact (hm.ne' h.1).elim
  let M : ℕ → Set (E N) := fun i => if i = 0 then A else if i = 1 then B else ∅
  let w : ℕ → E N → ℝ := fun i => if i = 0 then u else if i = 1 then v else 0
  let z : ℕ → E N → ExteriorVector N m := fun i => if i = 0 then ξ else η
  have hc (i) : OrientedCarrier true ⊤ m (M i) (w i) (z i) := by
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | i+2 =>
      obtain ⟨a,b,_,_,⟨D,f,hf,_⟩,_,_,_,P,_⟩ := ha
      change OrientedCarrier true ⊤ m ∅ 0 η
      refine ⟨a,b,empty_subset _,by simp,⟨D,f,hf,by simp⟩,?_,?_,?_,P,?_,?_⟩ <;>
        simp
      exact locallyIntegrableOn_zero
  have hf (K : Set (E N)) (hk : IsCompact K) (hu : K ⊆ (⊤ : Opens (E N))) :
      (∑' i, orientedMassMeasure (exteriorArity N m) (M i) (w i) K) < ⊤ := by
    rw [tsum_eq_sum (s := {0,1})]
    · apply ENNReal.sum_lt_top.mpr
      intro i _
      rw [orientedMassMeasure,withDensity_apply _ hk.measurableSet]
      have hi := (hc i).2.2.2.2.2.1.integrableOn_compact_subset hu hk
      simpa only [HasFiniteIntegral, ← Real.norm_eq_abs, ofReal_norm] using hi.hasFiniteIntegral
    · intro i hi
      simp at hi
      simp [M,hi.1,hi.2,orientedMassMeasure]
  obtain ⟨D,t,ζ,hd,_,_,_,he⟩ := OrientedSuperposition.superposition M w z hc hf
  refine Or.inr (Or.inr ⟨_,_,_,hd,ContinuousLinearMap.ext fun α => ?_⟩)
  rw [← (he α).tsum_eq,tsum_eq_sum (s := {0,1})]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    rfl
  · intro i hi
    simp at hi
    rw [orientedCurrent_apply (hc i)]
    simp [M,hi.1,hi.2]


/-- Integrate the weak limits on the smooth slices. The common mass bound
provides a constant integrable majorant on the unit interval. -/
lemma weakProduct {U : ℕ → AmbientCurrent N m} {C : ℝ≥0∞}
    (hc : C < ⊤) (hn : ∀ i, CompactNormal (U i)) (hb : ∀ i, currentMass (U i) ≤ C)
    (hw : currentWeaklyConverges atTop U T) (α : AmbientTest (N+1) (m+1)) :
    Tendsto (fun i => intervalPairing (U i) α) atTop (𝓝 (intervalPairing T α)) := by
  unfold intervalPairing
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => ‖timeComponent N m‖ * ‖SmoothPush.supMap _ _ α‖ * C.toReal)
    (fun i => (SmoothPush.sliceCont (hn i) α).aestronglyMeasurable)
    (integrable_const _) (fun i => Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => hw _)
  refine (SmoothPush.estimate (hn i).2.1 _ (C := ‖timeComponent N m‖ *
    ‖SmoothPush.supMap _ _ α‖) ?_).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hc.ne (hb i)) (by positivity))
  intro x _
  exact ((timeComponent N m).le_opNorm (α (timeSlice s x))).trans
    (mul_le_mul_of_nonneg_left ((SmoothPush.supMap _ _ α).norm_coe_le_norm _) (norm_nonneg _))

def radial (N : ℕ) := straightHomotopy (fun _ : E N => (0 : E N)) id

lemma smoothRadial : ContDiff ℝ ∞ (radial N) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact SmoothHomotopy.smoothAt contDiffAt_const contDiffAt_id

def liftD {i j : ℤ} (e : i+1 = j) : AmbientTest N i →L[ℝ] AmbientTest N j :=
  Eq.mp (congrArg (fun k => AmbientTest N i →L[ℝ] AmbientTest N k) e) (formD ⊤ i)

/-- Identify the output degree of the homotopy with the original degree. -/
lemma transport {i j : ℤ} (e : i+1 = j) (H : AmbientCurrent N (i+1))
    (hn : CompactNormal H) (hi : IsIntegerRectifiable H)
    (b : AmbientCurrent N i) (he : ∀ α, H (formD ⊤ i α) = b α) :
    ∃ S : AmbientCurrent N j, CompactNormal S ∧ IsIntegerRectifiable S ∧
      currentSupport S = currentSupport H ∧ currentMass S = currentMass H ∧
      (∀ α, S (liftD e α) = b α) ∧
      ∀ α, S α = H (Eq.mpr (congrArg (AmbientTest N) e) α) := by
  subst j
  exact ⟨H,hn,hi,rfl,rfl,he,fun _ => rfl⟩

def tube (K : Set (E N)) :=
  (fun p : ℝ × E N => timeSlice p.1 p.2) '' (Icc 0 1 ×ˢ K)

lemma commonCut {K : Set (E N)} (hk : IsCompact K) :
    ∃ χ : E (N+1) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ z ∈ tube K, χ =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨χ,h,c,_,u,_⟩ := pullback_cutoff (U := ⊤) 0 (α := fun _ => 0)
    ((isCompact_Icc.prod hk).image SmoothPush.joint) (subset_univ _)
    smoothRadial.contDiffOn (fun _ _ => contDiffAt_const)
  exact ⟨χ,h,c,u⟩

def coneTest (χ : E (N+1) → ℝ) (α : AmbientTest N m) :=
  cutoffPullback (radial N) χ
    (Eq.mpr (congrArg (AmbientTest N) (sub_add_cancel m 1)) α)

set_option maxHeartbeats 1600000 in
lemma cone (hm : 0 < m) (ht : CompactNormal T)
    (hi : IsIntegerRectifiable (currentBoundary T))
    {R : ℝ} (hr : 0 ≤ R) (hts : currentSupport T ⊆ Metric.closedBall 0 R)
    {χ : E (N+1) → ℝ} (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hu : ∀ z ∈ tube (Metric.closedBall 0 R), χ =ᶠ[𝓝 z] fun _ => 1) :
    ∃ S : AmbientCurrent N m, CompactNormal S ∧ IsIntegerRectifiable S ∧
      currentSupport S ⊆ Metric.closedBall 0 R ∧
      (currentMass S).toReal ≤ R * (currentMass (currentBoundary T)).toReal ∧
      currentBoundary S = currentBoundary T ∧
      ∀ α, S α = intervalPairing (currentBoundary T) (coneTest χ α) := by
  have hb := SmoothPush.bdNormal ht
  have hs := (CurrentMeasure.boundarySupport T).trans hts
  obtain ⟨φ,ψ,F,G,hf,hg,hL,hfL,hgL⟩ := SmoothHomotopy.endpointData ht
    (contDiff_const (c := (0 : E N))) contDiff_id (LipschitzWith.const _) LipschitzWith.id
  have hF := SmoothPush.boundary ht hf
  have hG := SmoothPush.boundary ht hg
  obtain ⟨H,B,⟨hn,P,θ,hp,hpn,push⟩,⟨_,Q,_,hq,_,bp⟩,he,hM,_⟩ :=
    SmoothHomotopy.homotopy hb hF hG hL
      (fun x hx => hfL x (CurrentMeasure.boundarySupport T hx))
      (fun x hx => hgL x (CurrentMeasure.boundarySupport T hx))
  have hz (α) : B α = 0 := by
    rw [bp.2,smoothPushPairing,hq,intervalPairing,currentBoundary_square]
    simp
  have bd (α) : H (formD ⊤ (m-1) α) = currentBoundary T α := by
    have h := he α
    -- This also gives vanishing augmentation for m = 1, since F is the
    -- constant pushforward of the original positive-degree current.
    have h0 : currentBoundary F α = 0 :=
      Cone.constPair hm.le ht hf (fun e => (hm.ne' e).elim) _
    rw [Cone.idPair hb hG,h0,sub_zero,hz,add_zero] at h
    exact h.symm
  have rect : IsIntegerRectifiable H := IntegerPush.homotopy hb hi
    (LipschitzWith.const (0 : E N)) LipschitzWith.id
    ⟨P,hp,Cone.smoothLimit hpn smoothRadial push⟩
  obtain ⟨S,sn,si,ss,sm,sb,sa⟩ := transport (sub_add_cancel m 1) H hn rect _ bd
  obtain ⟨W,hw,_,hwS⟩ := SmoothPush.interval hb
  have eq : W = P := ContinuousLinearMap.ext fun α => (hw α).trans (hp α).symm
  subst W
  refine ⟨S,sn,si,ss.subset.trans ?_,?_,ContinuousLinearMap.ext sb,?_⟩
  · intro y hy
    obtain ⟨z,hz',rfl⟩ := SmoothPush.support hpn push hy
    obtain ⟨s,h,x,hx,rfl⟩ := hwS hz'
    rw [straightHomotopy_slice]
    exact convex_closedBall 0 R (Metric.mem_closedBall_self hr) (hs hx)
      (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)
  · rw [sm]
    exact (hM.trans (Cone.sharp (by omega) hr hb hs hF.1 hG.1)).trans
      (div_le_self (mul_nonneg hr ENNReal.toReal_nonneg)
        (le_add_of_nonneg_left (by exact_mod_cast (show 0 ≤ m-1 by omega))))
  · have cut : IsPushCutoff P (radial N) χ := by
      refine ⟨hc,hk,?_,fun _ _ => smoothRadial.contDiffAt⟩
      intro z hz'
      obtain ⟨s,h,x,hx,rfl⟩ := hwS hz'
      exact hu _ ⟨(s,x),⟨h,hs hx⟩,rfl⟩
    intro α
    rw [sa,push.2,SmoothPush.independent hpn push.1 cut,smoothPushPairing,hp]
    rfl

lemma localMass (h : currentMass T < ⊤) : HasLocallyFiniteMass T := by
  intro V _ _
  refine lt_of_le_of_lt ?_ h
  exact iSup_le fun α => iSup_le fun _ => iSup_le fun ha =>
    le_iSup_of_le α (le_iSup_of_le (Set.subset_univ _) (le_iSup_of_le ha le_rfl))

lemma localNormal (h : IsNormalCurrent T) : IsLocallyNormal T :=
  ⟨localMass h.1,localMass h.2⟩

lemma subMass (ht : currentMass T < ⊤) (hs : currentMass S < ⊤) :
    currentMass (T - S) ≤ ENNReal.ofReal ((currentMass T).toReal + (currentMass S).toReal) := by
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun ha => ?_
  simp_rw [comass_eq_norm] at ha
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans ((norm_sub_le (T α) (S α)).trans ?_)
  simpa only [one_mul] using add_le_add (SmoothPush.estimate ht α (fun x _ => ha x))
    (SmoothPush.estimate hs α (fun x _ => ha x))

lemma subSupport {K : Set (E N)} (ht : currentSupport T ⊆ K) (hs : currentSupport S ⊆ K) :
    currentSupport (T - S) ⊆ K := by
  intro x hx
  by_contra h
  have aux (A : AmbientCurrent N m) (ha : currentSupport A ⊆ K) :
      ∃ V : Opens (E N), x ∈ V ∧ currentVanishesOn A V := by
    by_contra! hn
    exact h (ha ⟨hx.1,hn⟩)
  obtain ⟨U,hu,au⟩ := aux T ht
  obtain ⟨V,hv,av⟩ := aux S hs
  apply hx.2 (U ⊓ V) ⟨hu,hv⟩
  intro α ha
  exact sub_eq_zero.mpr ((au α (fun _ h => (ha h).1)).trans
    (av α (fun _ h => (ha h).2)).symm)

lemma cycleNormal (ht : IsNormalCurrent T) (hs : IsNormalCurrent S)
    (hb : currentBoundary S = currentBoundary T) :
    currentBoundary (T-S) = 0 ∧ IsNormalCurrent (T-S) := by
  have he : currentBoundary (T-S) = 0 := by
    change currentBoundary T - currentBoundary S = 0
    rw [hb,sub_self]
  refine ⟨he,(subMass ht.1 hs.1).trans_lt ENNReal.ofReal_lt_top,?_⟩
  rw [he]
  simp [currentMass,currentMassOn]

lemma bdIntegral (ht : CompactNormal T) (hi : IsIntegralCurrent T) :
    IsIntegralCurrent (currentBoundary T) := by
  have hn := (SmoothPush.bdNormal ht).2
  exact ⟨⟨localNormal hn,hi.1.2.2,Or.inl (currentBoundary_square T)⟩,hn⟩

lemma compactOf {K : Set (E N)} (hk : IsCompact K) (hs : currentSupport T ⊆ K)
    (hn : IsNormalCurrent T) : CompactNormal T :=
  ⟨hk.of_isClosed_subset (SmoothPush.closedSupport T) hs,hn⟩

lemma bdLimit {U : ℕ → AmbientCurrent N m} (h : IntegralLimitHypotheses U T) :
    IntegralLimitHypotheses (fun i => currentBoundary (U i)) (currentBoundary T) := by
  obtain ⟨hi,⟨K,hk,hs⟩,⟨C,hc,hb⟩,hw,hn,ht⟩ := h
  have hbT := SmoothPush.bdNormal (T := T) ⟨ht,hn⟩
  refine ⟨fun i => bdIntegral (compactOf hk (hs i) (hi i).2) (hi i),
    ⟨K,hk,fun i => (CurrentMeasure.boundarySupport _).trans (hs i)⟩,
    ⟨C,hc,fun i => ⟨(hb i).2,?_⟩⟩,fun α => hw (boundaryD ⊤ m α),hbT.2,hbT.1⟩
  rw [currentBoundary_square]
  simp [currentMass,currentMassOn]

set_option maxHeartbeats 1600000 in
/-- Reduction to cycles in the induction for geometric compactness. -/
theorem reduction : CycleReductionSpec.reduction := by
  intro N m hm ih cycles U T h
  have bi := ih _ _ (bdLimit h)
  obtain ⟨hi,⟨K,hk,hs⟩,⟨C,hc,hb⟩,hw,hn,ht⟩ := h
  have hu (i) := compactOf hk (hs i) (hi i).2
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E N)).mp
    (hk.union ht).isBounded
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have cover := hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))
  have big := isCompact_closedBall (0 : E N) R
  have uS (i) : currentSupport (U i) ⊆ Metric.closedBall 0 R :=
    (hs i).trans (subset_union_left.trans cover)
  have tS : currentSupport T ⊆ Metric.closedBall 0 R := subset_union_right.trans cover
  obtain ⟨χ,hd,hh,hχ⟩ := commonCut big
  obtain ⟨S,sn,si,ss,_,sb,sa⟩ := cone hm ⟨ht,hn⟩ bi.1.2.1 hR tS hd hh hχ
  choose V vn vi vs vm vb va using fun i =>
    cone hm (hu i) (hi i).1.2.2 hR (uS i) hd hh hχ
  have vw : currentWeaklyConverges atTop V S := by
    intro α
    simp_rw [va,sa]
    exact weakProduct (U := fun i => currentBoundary (U i)) hc
      (fun i => SmoothPush.bdNormal (hu i)) (fun i => (hb i).2)
      (T := currentBoundary T) (fun β => hw (boundaryD ⊤ m β)) _
  have cu (i) := cycleNormal (hi i).2 (vn i).2 (vb i)
  have ct := cycleNormal hn sn.2 sb
  refine ⟨⟨localNormal hn,?_,bi.1.2.1⟩,hn⟩
  suffices rect : IsIntegerRectifiable (T - S) by
    simpa only [sub_add_cancel] using addRect hm rect si
  refine cycles (fun i => U i - V i) _ ⟨⟨?_,⟨_,big,fun i => subSupport (uS i) (vs i)⟩,
    ⟨ENNReal.ofReal (C.toReal + R * C.toReal),ENNReal.ofReal_lt_top,?_⟩,
    fun α => (hw α).sub (vw α),ct.2,
    big.of_isClosed_subset (SmoothPush.closedSupport _) (subSupport tS ss)⟩,
    fun i => (cu i).1,ct.1⟩
  · intro i
    refine ⟨⟨localNormal (cu i).2,?_,Or.inl (cu i).1⟩,(cu i).2⟩
    change IsIntegerRectifiable (U i - V i)
    rw [sub_eq_add_neg]
    exact addRect hm (hi i).1.2.1 (negRect hm (vi i))
  · intro i
    refine ⟨(subMass (hi i).2.1 (vn i).2.1).trans (ENNReal.ofReal_le_ofReal
      (add_le_add (ENNReal.toReal_mono hc.ne (hb i).1)
        ((vm i).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hc.ne (hb i).2) hR)))),?_⟩
    rw [(cu i).1]
    simp [currentMass,currentMassOn]

end A056.CycleReduction
