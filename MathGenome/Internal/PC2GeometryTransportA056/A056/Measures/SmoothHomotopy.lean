import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothHomotopy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothPush
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace MeasureTheory Filter Set
open scoped ContDiff Topology
namespace A056.SmoothHomotopy
open SmoothPush SmoothHomotopySpec
open private commute sliceTime e lower from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothPush

variable {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f g : E N → E q}
  {χ ψ : E N → ℝ} {θ : E (N+1) → ℝ}

lemma proj (s : ℝ) (x : E N) : spaceProjection N (timeSlice s x) = x := by
  ext i
  change (timeSlice s x) i.succ = x i
  simp [timeSlice]

lemma smoothAt {z : E (N+1)} (hf : ContDiffAt ℝ ∞ f (spaceProjection N z))
    (hg : ContDiffAt ℝ ∞ g (spaceProjection N z)) :
    ContDiffAt ℝ ∞ (straightHomotopy f g) z := by
  have ht : ContDiffAt ℝ ∞ (fun w : E (N+1) => w 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (N+1)) 0).contDiff.contDiffAt
  exact ((contDiffAt_const.sub ht).smul (hf.comp z (spaceProjection N).contDiff.contDiffAt)).add
    (ht.smul (hg.comp z (spaceProjection N).contDiff.contDiffAt))

lemma derivs {x : E N} (s : ℝ) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    let A := fderiv ℝ (straightHomotopy f g) (timeSlice s x)
    A (timeSlice 1 (0 : E N)) = g x - f x ∧
    A.comp (spaceInclusion N) = (1-s) • fderiv ℝ f x + s • fderiv ℝ g x := by
  have hh := (smoothAt (z := timeSlice s x) (f := f) (g := g)
    (by rwa [proj]) (by rwa [proj])).differentiableAt (by simp)
  constructor
  · have h := hh.hasFDerivAt.comp_hasDerivAt s (sliceTime s x)
    have d : HasDerivAt (straightHomotopy f g ∘ (fun t => timeSlice t x)) (g x - f x) s := by
      simp only [Function.comp_def, straightHomotopy_slice f g]
      convert (((hasDerivAt_id' s).const_sub 1).smul_const (f x)).add
        ((hasDerivAt_id' s).smul_const (g x)) using 1
      all_goals simp [sub_eq_add_neg,add_comm]
    exact h.unique d
  · have h := hh.hasFDerivAt.comp x (sliceSpace s x)
    have d : HasFDerivAt (straightHomotopy f g ∘ timeSlice s)
        ((1-s) • fderiv ℝ f x + s • fderiv ℝ g x) x := by
      simp only [Function.comp_def, straightHomotopy_slice f g]
      exact (((hf.differentiableAt (by simp)).hasFDerivAt).const_smul (1-s)).add
        (((hg.differentiableAt (by simp)).hasFDerivAt).const_smul s)
    exact h.unique d

lemma algebra (A : E (N+1) →L[ℝ] E q) (b : Covector q (m+1)) :
    ‖timeComponent N m (exteriorPullback A (m+1) b)‖ ≤
      ‖b‖ * ‖A (timeSlice 1 (0 : E N))‖ * ‖A.comp (spaceInclusion N)‖ ^ m.toNat := by
  cases m with
  | negSucc k =>
    simp only [timeComponent, zero_apply,norm_zero]
    positivity
  | ofNat k =>
    let c : E q [⋀^Fin (k+1)]→L[ℝ] ℝ := b
    let v := A (timeSlice 1 (0 : E N))
    let D := A.comp (spaceInclusion N)
    have he : timeComponent N (Int.ofNat k) (exteriorPullback A (Int.ofNat k+1) b) =
        (c.curryLeft v).compContinuousLinearMap D := by
      apply ContinuousAlternatingMap.ext
      intro u
      change c (A ∘ Matrix.vecCons (timeSlice 1 (0 : E N)) (spaceInclusion N ∘ u)) =
        c (Matrix.vecCons v (D ∘ u))
      congr 1
      funext i
      cases i using Fin.cases <;> simp [v,D]
      rfl
    rw [he]
    refine ((c.curryLeft v).norm_compContinuousLinearMap_le D).trans ?_
    rw [Fintype.card_fin]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := c.curryLeft.le_opNorm v
    rw [ContinuousAlternatingMap.norm_curryLeft] at h
    exact h

structure Cylinder (T : AmbientCurrent N m) (f g : E N → E q)
    (θ : E (N+1) → ℝ) : Prop where
  diff : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  one : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ currentSupport T,
    θ =ᶠ[𝓝 (timeSlice s x)] fun _ => 1
  regular : ∀ z ∈ tsupport θ, ContDiffAt ℝ ∞ (straightHomotopy f g) z

lemma inside (hf : IsPushCutoff T f χ) {x} (hx : x ∈ currentSupport T) :
    x ∈ interior (tsupport χ) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hf.2.2.1 x hx] with y hy
  exact subset_tsupport _ (show χ y ≠ 0 by rw [hy]; exact one_ne_zero)

lemma cylinder (ht : CompactNormal T) (hf : IsPushCutoff T f χ) (hg : IsPushCutoff T g ψ) :
    ∃ θ, Cylinder T f g θ := by
  let U : Opens (E (N+1)) := ⟨spaceProjection N ⁻¹'
    (interior (tsupport χ) ∩ interior (tsupport ψ)),
    (isOpen_interior.inter isOpen_interior).preimage (spaceProjection N).continuous⟩
  have hd : ∀ z ∈ U, ContDiffAt ℝ ∞ (straightHomotopy f g) z :=
    fun z hz => smoothAt (hf.2.2.2 _ (interior_subset hz.1)) (hg.2.2.2 _ (interior_subset hz.2))
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod ht.1).image joint
  have hu : (fun p : ℝ × E N => timeSlice p.1 p.2) '' (Icc 0 1 ×ˢ currentSupport T) ⊆ U := by
    rintro _ ⟨⟨s,x⟩,⟨_,hx⟩,rfl⟩
    change spaceProjection N (timeSlice s x) ∈ interior (tsupport χ) ∩ interior (tsupport ψ)
    rw [proj]
    exact ⟨inside hf hx,inside hg hx⟩
  obtain ⟨θ,hθ,hc,hs,h1,_⟩ := pullback_cutoff (U := U) m (α := fun _ => 0)
    hk hu (f := straightHomotopy f g) (fun z hz => (hd z hz).contDiffWithinAt)
    (fun _ _ => contDiffAt_const)
  exact ⟨θ,hθ,hc,fun s hs' x hx => h1 _ ⟨(s,x),⟨hs',hx⟩,rfl⟩,fun z hz => hd z (hs hz)⟩

lemma construct (ht : CompactNormal T) (hc : Cylinder T f g θ) :
    ∃ H, sweep T f g H ∧
      (∀ α, H α = intervalPairing T (cutoffPullback (straightHomotopy f g) θ α)) ∧
      (∀ α : AmbientTest q m, H (formD ⊤ m α) =
        intervalPairing T (formD ⊤ m (cutoffPullback (straightHomotopy f g) θ α))) ∧
      (∀ (i : ℤ) (α : AmbientTest q i) s, s ∈ Icc (0 : ℝ) 1 → ∀ x ∈ currentSupport T,
        cutoffPullback (straightHomotopy f g) θ α (timeSlice s x) =
        formPullback i (straightHomotopy f g) α (timeSlice s x)) := by
  obtain ⟨P,hp,hn,hs⟩ := interval ht
  have hθ : IsPushCutoff P (straightHomotopy f g) θ := by
    refine ⟨hc.diff,hc.compact,?_,hc.regular⟩
    intro z hz
    obtain ⟨s,hs',x,hx,rfl⟩ := hs hz
    exact hc.one s hs' x hx
  have hzZero (i : ℤ) : IsPushCutoff (0 : AmbientCurrent (N+1) i) (straightHomotopy f g) θ :=
    ⟨hc.diff,hc.compact,fun z hz => False.elim (hz.2 ⊤ (mem_univ _) (fun _ _ => rfl)),hc.regular⟩
  obtain ⟨H,hH,hN⟩ := push hn hθ
  refine ⟨H,⟨hN,P,θ,hp,hn,hH⟩,fun α => (hH.2 α).trans (hp _),?_,?_⟩
  · intro α
    rw [hH.2,smoothPushPairing,← hp]
    apply congr_on hn.2.1
    intro z hz
    rw [(near hθ _ hz).eq_of_nhds]
    exact (commute (i := m) rfl (smooth hθ hz) α (cutoffPullback (straightHomotopy f g) θ α) (by
      filter_upwards [hθ.2.2.1 z hz] with w hw
      rw [cutoffPullback_apply (hzZero m),hw,one_smul])).symm
  · intro i α s hs' x hx
    rw [cutoffPullback_apply (hzZero i),(hc.one s hs' x hx).eq_of_nhds,one_smul]

lemma spatialContinuous (ht : CompactNormal T) (hf : IsPushCutoff T f χ)
    (hg : IsPushCutoff T g ψ) : Continuous (spatialSup T f g) := by
  have := isCompact_iff_compactSpace.mp ht.1
  let d (u : E N → E q) (x : currentSupport T) := fderiv ℝ u x
  have cont {u : E N → E q} {η} (hu : IsPushCutoff T u η) : Continuous (d u) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    exact fun x hx => ((smooth hu hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  let b (s : ℝ) (x : currentSupport T) := ‖(1-s) • d f x + s • d g x‖
  have hb : Continuous ↿b := by
    have h1 := cont hf
    have h2 := cont hg
    change Continuous (fun z : ℝ × currentSupport T => ‖(1-z.1) • d f z.2 + z.1 • d g z.2‖)
    fun_prop
  convert isCompact_univ.continuous_sSup (f := b) hb using 1
  funext s
  unfold spatialSup
  congr 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  · rintro ⟨x,_,rfl⟩
    exact ⟨x,x.property,rfl⟩

lemma displacement (ht : CompactNormal T) (hf : IsPushCutoff T f χ)
    (hg : IsPushCutoff T g ψ) :
    0 ≤ supportDisplacement T f g ∧ ∀ x ∈ currentSupport T,
      ‖g x - f x‖ ≤ supportDisplacement T f g := by
  have h : ContinuousOn (fun x => ‖f x - g x‖) (currentSupport T) :=
    fun x hx => ((smooth hf hx).continuousAt.sub (smooth hg hx).continuousAt).norm.continuousWithinAt
  constructor
  · apply Real.sSup_nonneg
    rintro _ ⟨x,_,rfl⟩
    exact norm_nonneg _
  · intro x hx
    rw [norm_sub_rev]
    exact le_csSup (ht.1.image_of_continuousOn h).bddAbove (mem_image_of_mem _ hx)

lemma spatialBounds {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ currentSupport T, ‖fderiv ℝ f x‖ ≤ L)
    (hg : ∀ x ∈ currentSupport T, ‖fderiv ℝ g x‖ ≤ L)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ spatialSup T f g s ∧ spatialSup T f g s ≤ L ∧
    ∀ x ∈ currentSupport T, ‖(1-s) • fderiv ℝ f x + s • fderiv ℝ g x‖ ≤ spatialSup T f g s := by
  let A := (fun x => ‖(1-s) • fderiv ℝ f x + s • fderiv ℝ g x‖) '' currentSupport T
  have hb : L ∈ upperBounds A := by
    rintro _ ⟨x,hx,rfl⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,
      abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hf x hx) (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left (hg x hx) hs.1)).trans_eq (by ring)
  refine ⟨Real.sSup_nonneg ?_,?_,fun x hx => le_csSup (show BddAbove A from ⟨L,hb⟩)
    (mem_image_of_mem _ hx)⟩
  · rintro _ ⟨x,_,rfl⟩
    exact norm_nonneg _
  · rcases eq_empty_or_nonempty A with h|h
    · change sSup A ≤ L
      rwa [h,Real.sSup_empty]
    exact csSup_le h (fun _ hx => hb hx)

lemma massBound {H : AmbientCurrent q (m+1)} (ht : CompactNormal T)
    (hf : IsPushCutoff T f χ) (hg : IsPushCutoff T g ψ)
    (hp : ∀ α, H α = intervalPairing T (cutoffPullback (straightHomotopy f g) θ α))
    (he : ∀ (i : ℤ) (α : AmbientTest q i) s, s ∈ Icc (0 : ℝ) 1 → ∀ x ∈ currentSupport T,
        cutoffPullback (straightHomotopy f g) θ α (timeSlice s x) =
        formPullback i (straightHomotopy f g) α (timeSlice s x))
    {a : ℝ} (ha : 0 ≤ a) (ha' : ∀ x ∈ currentSupport T, ‖g x - f x‖ ≤ a)
    {D : ℝ → ℝ} (hd : Continuous D) (hd' : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ D s)
    (hdx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ currentSupport T,
      ‖(1-s) • fderiv ℝ f x + s • fderiv ℝ g x‖ ≤ D s) :
    (currentMass H).toReal ≤ (∫ s in (0 : ℝ)..1, a * D s ^ m.toNat) * (currentMass T).toReal := by
  rw [← intervalIntegral.integral_mul_const]
  have hc : Continuous (fun s => a * D s ^ m.toNat * (currentMass T).toReal) := by fun_prop
  have hn : 0 ≤ ∫ s in (0 : ℝ)..1, a * D s ^ m.toNat * (currentMass T).toReal :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs => by
      have := hd' s hs
      positivity
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hn)
  · refine iSup_le fun α => iSup_le fun _ => iSup_le fun hα => ?_
    simp_rw [comass_eq_norm] at hα
    apply ENNReal.ofReal_le_ofReal
    rw [hp,intervalPairing]
    refine (le_abs_self _).trans ((intervalIntegral.norm_integral_le_integral_norm
      zero_le_one).trans (intervalIntegral.integral_mono_on zero_le_one
        ((sliceCont ht _).norm.intervalIntegrable _ _) (hc.intervalIntegrable _ _) ?_))
    intro s hs
    apply estimate ht.2.1
    intro x hx
    change ‖timeComponent N m (cutoffPullback (straightHomotopy f g) θ α (timeSlice s x))‖ ≤ _
    rw [he _ α s hs x hx,formPullback]
    refine (algebra _ _).trans ?_
    obtain ⟨h1,h2⟩ := derivs s (smooth hf hx) (smooth hg hx)
    rw [h1,h2]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (hdx s hs x hx) _)
      (by positivity) ha
    exact (mul_le_mul (hα _) (ha' x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma endPair {u : E N → E q} {F : AmbientCurrent q m}
    (ht : CompactNormal T) (hf : IsPushCutoff T f χ) (hg : IsPushCutoff T g ψ)
    {η} (hu : IsSmoothPush T u η F)
    {s : ℝ} (h : straightHomotopy f g ∘ timeSlice s = u)
    (α : AmbientTest q m)
    (he : ∀ x ∈ currentSupport T, cutoffPullback (straightHomotopy f g) θ α (timeSlice s x) =
      formPullback m (straightHomotopy f g) α (timeSlice s x)) :
    T (spatial m (cutoffPullback (straightHomotopy f g) θ α) s) = F α := by
  rw [hu.2,smoothPushPairing]
  apply congr_on ht.2.1
  intro x hx
  have hh := smoothAt (z := timeSlice s x) (f := f) (g := g)
    (by rw [proj]; exact smooth hf hx) (by rw [proj]; exact smooth hg hx)
  rw [(near hu.1 α hx).eq_of_nhds,← h,pullback_comp m _ (sliceSpace s x).differentiableAt
    (hh.differentiableAt (by simp)),formPullback,(sliceSpace s x).fderiv]
  change exteriorPullback _ _ (cutoffPullback _ _ α (timeSlice s x)) = _
  rw [he x hx]

lemma castPull {i j : ℤ} (h : i = j) (u : E N → E q) (α : AmbientTest q j) :
    cutoffPullback u χ (Eq.mpr (congrArg (AmbientTest q) h) α) =
      Eq.mpr (congrArg (AmbientTest N) h) (cutoffPullback u χ α) := by
  subst j
  rfl

lemma castNorm {i j : ℤ} (h : i = j) (α : AmbientTest q j) :
    testNorm (Eq.mpr (congrArg (AmbientTest q) h) α) = testNorm α := by
  subst j
  rfl

lemma testEstimate {H : AmbientCurrent q m} (hn : CompactNormal H) {C : ℝ}
    (hc : (currentMass H).toReal ≤ C) (α : AmbientTest q m) :
    ‖H α‖ ≤ C * testNorm α := by
  rw [mul_comm]
  exact (estimate hn.2.1 α (fun x _ => (supMap q m α).norm_coe_le_norm x)).trans
    (mul_le_mul_of_nonneg_left hc (norm_nonneg _))

theorem homotopy : SmoothHomotopySpec.homotopy := by
  intro N q m T f g χ ψ F G L ht hf hg hL hF hG
  obtain ⟨θ,hc⟩ := cylinder ht hf.1 hg.1
  obtain ⟨H,hs,hp,hd,he⟩ := construct ht hc
  have sub := CurrentMeasure.boundarySupport T
  have hb : Cylinder (currentBoundary T) f g θ :=
    ⟨hc.diff,hc.compact,fun s h x hx => hc.one s h x (sub hx),hc.regular⟩
  obtain ⟨B,bs,bp,_,be⟩ := construct (bdNormal ht) hb
  have hi (α : AmbientTest q m) : G α - F α = H (formD ⊤ m α) +
      B (Eq.mpr (congrArg (AmbientTest q) (sub_add_cancel m 1)) α) := by
    have h0 : straightHomotopy f g ∘ timeSlice 0 = f := by
      funext x
      simp [straightHomotopy_slice f g]
    have h1 : straightHomotopy f g ∘ timeSlice 1 = g := by
      funext x
      simp [straightHomotopy_slice f g]
    rw [hd,formula ht,endPair ht hf.1 hg.1 hg h1 α (he _ α 1 (right_mem_Icc.mpr zero_le_one)),
      endPair ht hf.1 hg.1 hf h0 α (he _ α 0 (left_mem_Icc.mpr zero_le_one)),
      bp,castPull (sub_add_cancel m 1),lower,sub_add_cancel]
  obtain ⟨ha,hax⟩ := displacement ht hf.1 hg.1
  have hD := spatialBounds hL hF hG
  have hm := massBound ht hf.1 hg.1 hp he ha hax (spatialContinuous ht hf.1 hg.1)
    (fun s h => (hD s h).1) (fun s h => (hD s h).2.2)
  have hdx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ currentSupport T,
      ‖(1-s) • fderiv ℝ f x + s • fderiv ℝ g x‖ ≤ L :=
    fun s h x hx => ((hD s h).2.2 x hx).trans (hD s h).2.1
  have hu := massBound ht hf.1 hg.1 hp he ha hax (D := fun _ => L)
    continuous_const (fun _ _ => hL) hdx
  have bv := massBound (bdNormal ht) (boundary ht hf).1 (boundary ht hg).1 bp be ha
    (fun x hx => hax x (sub hx)) (D := fun _ => L) continuous_const (fun _ _ => hL)
    (fun s h x hx => hdx s h x (sub hx))
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hu bv
  refine ⟨H,B,hs,bs,hi,hm,hu,?_⟩
  intro α
  rw [hi,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (testEstimate hs.1 hu _).trans_eq (by ring)
  · split_ifs with h
    · subst m
      rw [bp,currentBoundary_degreeZero]
      simp [intervalPairing]
    · refine (testEstimate bs.1 bv _).trans_eq ?_
      rw [castNorm (sub_add_cancel m 1)]
      ring

open scoped NNReal in
/-- Supply the endpoint data of the theorem directly from smooth Lipschitz maps. -/
lemma endpointData (ht : CompactNormal T) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {K J : ℝ≥0} (lf : LipschitzWith K f) (lg : LipschitzWith J g) :
    ∃ χ ψ F G, IsSmoothPush T f χ F ∧ IsSmoothPush T g ψ G ∧
      0 ≤ max (K : ℝ) (J : ℝ) ∧
      (∀ x ∈ currentSupport T, ‖fderiv ℝ f x‖ ≤ max (K : ℝ) (J : ℝ)) ∧
      (∀ x ∈ currentSupport T, ‖fderiv ℝ g x‖ ≤ max (K : ℝ) (J : ℝ)) := by
  obtain ⟨χ,hχ⟩ := cutoff ht ⊤ (subset_univ _) hf.contDiffOn
  obtain ⟨ψ,hψ⟩ := cutoff ht ⊤ (subset_univ _) hg.contDiffOn
  obtain ⟨F,hF,_⟩ := push ht hχ
  obtain ⟨G,hG,_⟩ := push ht hψ
  exact ⟨χ,ψ,F,G,hF,hG,K.coe_nonneg.trans (le_max_left _ _),
    fun _ _ => (norm_fderiv_le_of_lipschitz ℝ lf).trans (le_max_left _ _),
    fun _ _ => (norm_fderiv_le_of_lipschitz ℝ lg).trans (le_max_right _ _)⟩

end A056.SmoothHomotopy
