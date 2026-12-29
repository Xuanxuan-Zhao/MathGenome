import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactSymbolTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.CompactSymbolTransform
open Bookkeeping KernelLimit
variable {n : ℕ} {X Y : Set (E n)} {m : ℝ} {p : Amplitude n}

theorem support_symbol (hp : Supported X Y m p) (x ξ : E n)
    (h : symbol p (x,ξ) ≠ 0) : x ∈ X := by
  by_contra hx
  have e (y ζ : E n) : p (x,y,ζ) = 0 := by
    by_contra ne
    exact hx (hp.2 x y ζ ne).1
  exact h (by simp [symbol, transform, fourier, e])

theorem zero_partials {w : Triple n} (hp : p =ᶠ[𝓝 w] 0) (ds : List (Triple n)) :
    partials ds p w = 0 := by
  induction ds generalizing w with
  | nil => exact hp.self_of_nhds
  | cons v ds ih =>
    have he : partials ds p =ᶠ[𝓝 w] 0 :=
      hp.eventually_nhds.mono fun _ h => ih h
    change fderiv ℝ (partials ds p) w v = 0
    rw [he.fderiv_eq]
    simp

theorem finite_control (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (N : ℕ) : ∃ M, 0 ≤ M ∧ Controlled N M m p := by
  choose C hC bound using hp.1.2.2 X (Set.subset_univ _) hX Y (Set.subset_univ _) hY
  let I := Fin n → Fin (N+1)
  let f (a : I) : MI n := fun i => a i
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun a : I × I × I =>
    C (f a.1) (f a.2.1) (f a.2.2))
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro α γ β hd x y ξ
  have hr := (Real.rpow_pos_of_pos (rho_pos ξ) (m - degree β)).le
  by_cases h : (x,y) ∈ X ×ˢ Y
  · apply (bound α γ β x h.1 y h.2 ξ).trans
    apply mul_le_mul_of_nonneg_right _ hr
    have t (a : MI n) (i : Fin n) : a i ≤ degree a :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    apply le_max_of_le_left
    apply hB
    exact ⟨(fun i => ⟨α i, by have := t α i; omega⟩,
      fun i => ⟨γ i, by have := t γ i; omega⟩,
      fun i => ⟨β i, by have := t β i; omega⟩), rfl⟩
  · have he : p =ᶠ[𝓝 (x,y,ξ)] 0 := by
      have hc : Continuous (fun w : Triple n => (w.1,w.2.1)) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      filter_upwards [hc.continuousAt (x := (x,y,ξ))
        ((hX.prod hY).isClosed.isOpen_compl.mem_nhds h)] with w hw
      exact Classical.byContradiction fun ne => hw (hp.2 _ _ _ ne)
    rw [zero_partials he, norm_zero]
    exact mul_nonneg (le_max_right _ _) hr

theorem transform_cont (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p) :
    Continuous (fun w : Triple n => transform p w.1 (w.2.1,w.2.2)) := by
  have cp : Continuous p := by
    have h := hp.1.2.1.continuousOn
    simpa using h
  let f (w : Triple n) (z : E n) :=
    Complex.exp (-Complex.I * (dot z w.1 : ℂ)) * p (w.2.1,w.2.1 + z,w.2.2)
  have hf : Continuous f.uncurry := by
    unfold Function.uncurry f dot
    apply Continuous.mul
    · fun_prop
    · apply cp.comp (f := fun t : Triple n × E n => (t.1.2.1,t.1.2.1 + t.2,t.1.2.2))
      fun_prop
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (μ := volume) (f := f)
    ((hX.prod hY).image (show Continuous (fun t : E n × E n => t.2 - t.1) by fun_prop))
    hf.continuousOn
  intro w z _ hz
  apply mul_eq_zero_of_right
  by_contra ne
  exact hz ⟨(w.2.1,w.2.1 + z),hp.2 _ _ _ ne,by simp⟩

theorem shifted_bound (hd : Expected.decay) (hX : IsCompact X) (hY : IsCompact Y)
    (hp : Supported X Y m p) (μ ν : MI n) :
    ∃ B : E n → ℝ, Integrable B ∧ ∀ x ξ η,
      ‖mixed μ ν (transform p η) (x,ξ + η)‖ ≤ B η * rho ξ ^ (m - degree ν) := by
  let s := m - degree ν
  obtain ⟨L,hL⟩ := exists_nat_gt (|s| + (Module.finrank ℝ (E n) : ℝ))
  obtain ⟨N,C,hC,h⟩ := hd (m := m) hX hY μ ν L
  obtain ⟨M,hM,b⟩ := finite_control hX hY hp N
  refine ⟨fun η => (C * M * 2 ^ (|s| / 2)) * rho η ^ (-(L : ℝ) + |s|),
    (rho_int (n := n) (s := -(L : ℝ) + |s|) (by linarith)).const_mul _, ?_⟩
  intro x ξ η
  apply (h hp hM b x η (ξ + η)).trans
  have he := rho_pos η
  apply (mul_le_mul_of_nonneg_left (C01_02.weight_add s ξ η)
    (show 0 ≤ C * M * rho η ^ (-(L : ℝ)) by positivity)).trans
  dsimp only
  rw [Real.rpow_add he]
  unfold s
  exact le_of_eq (by ring)

theorem shifted_integrable (hd : Expected.decay) (hX : IsCompact X) (hY : IsCompact Y)
    (hp : Supported X Y m p) (x ξ : E n) :
    Integrable (fun η => transform p η (x,ξ + η)) := by
  obtain ⟨B,hB,b⟩ := shifted_bound hd hX hY hp 0 0
  have hc := (transform_cont hX hY hp).comp
    (show Continuous (fun η => (η,x,ξ + η)) by fun_prop)
  apply (hB.mul_const (rho ξ ^ (m - degree (0 : MI n)))).mono' hc.aestronglyMeasurable
  have hz : coords (0 : MI n) = [] := by simp [coords, List.flatMap_eq_nil_iff]
  exact Eventually.of_forall fun η => by simpa [mixed, hz, partials] using b x ξ η

theorem symbol_of_differentiation (hd : Expected.decay) (hX : IsCompact X) (hY : IsCompact Y)
    (hp : Supported X Y m p) (hs : ContDiff ℝ ∞ (symbol p))
    (diff : ∀ μ ν x ξ, mixed μ ν (symbol p) (x,ξ) =
      coeff n * ∫ η, mixed μ ν (transform p η) (x,ξ + η)) :
    UniformSymbol Set.univ m (symbol p) := by
  refine ⟨isOpen_univ, hs.contDiffOn, ?_⟩
  intro μ ν
  obtain ⟨B,hB,b⟩ := shifted_bound hd hX hY hp μ ν
  refine ⟨‖coeff n‖ * |∫ η, B η|, by positivity, ?_⟩
  intro x _ ξ
  rw [diff, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := norm_integral_le_of_norm_le (f := fun η => mixed μ ν (transform p η) (x,ξ + η))
    (hB.mul_const (rho ξ ^ (m - degree ν))) (Eventually.of_forall (b x ξ))
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (Real.rpow_nonneg (rho_pos ξ).le _))

section CompactIntegral
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {S : Set (E n)} {f : V × E n → W}

def paramD (f : V × E n → W) (w : V × E n) :=
  (fderiv ℝ f w).comp (ContinuousLinearMap.inl ℝ V (E n))

theorem paramD_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (paramD f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem paramD_at (hf : ContDiff ℝ ∞ f) (x : V) (z : E n) :
    HasFDerivAt (fun y => f (y,z)) (paramD f (x,z)) x :=
  ((hf.differentiable (by simp)) (x,z)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const z x))

theorem paramD_zero (hf : ContDiff ℝ ∞ f) (hz : ∀ x z, z ∉ S → f (x,z) = 0) :
    ∀ x z, z ∉ S → paramD f (x,z) = 0 := by
  intro x z h
  rw [← (paramD_at hf x z).fderiv, show (fun y => f (y,z)) = fun _ => 0 from
    funext fun y => hz y z h]
  simp

theorem compact_int (hf : ContDiff ℝ ∞ f) (hS : IsCompact S)
    (hz : ∀ x z, z ∉ S → f (x,z) = 0) (x : V) : Integrable (fun z => f (x,z)) := by
  apply (hf.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hS
  exact fun z h => by_contra fun he => h (hz x z he)

theorem compact_diff (hf : ContDiff ℝ ∞ f) (hS : IsCompact S)
    (hz : ∀ x z, z ∉ S → f (x,z) = 0) (x : V) :
    HasFDerivAt (fun y => ∫ z, f (y,z)) (∫ z, paramD f (x,z)) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hS).exists_bound_of_continuousOn
    (paramD_smooth hf).continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => f (y,z)) (F' := fun y z => paramD f (y,z))
    (bound := S.indicator (fun _ => C)) (Metric.closedBall_mem_nhds x one_pos)
    (.of_forall fun y => (compact_int hf hS hz y).aestronglyMeasurable)
    (compact_int hf hS hz x)
    (compact_int (paramD_smooth hf) hS (paramD_zero hf hz) x).aestronglyMeasurable
    (.of_forall fun z y hy => ?_)
    ((integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_ne_top))
    (.of_forall fun z y _ => paramD_at hf y z)
  by_cases h : z ∈ S
  · rw [Set.indicator_of_mem h]
    exact hC (y,z) ⟨hy,h⟩
  · simp [h,paramD_zero hf hz y z h]

theorem compact_smooth (hf : ContDiff ℝ ∞ f) (hS : IsCompact S)
    (hz : ∀ x z, z ∉ S → f (x,z) = 0) :
    ContDiff ℝ ∞ (fun y => ∫ z, f (y,z)) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing W with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun y => (compact_diff hf hS hz y).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (compact_diff hf hS hz y).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun y => ∫ z, f (y,z)) = fun y => ∫ z, paramD f (y,z) from
      funext fun y => (compact_diff hf hS hz y).fderiv]
    exact ih (paramD_smooth hf) (paramD_zero hf hz)
end CompactIntegral

def CompactBase (X Y : Set (E n)) (p : Amplitude n) : Prop :=
  ContDiff ℝ ∞ p ∧ ∀ x y ξ, p (x,y,ξ) ≠ 0 → x ∈ X ∧ y ∈ Y

theorem Supported.compactBase (hp : Supported X Y m p) : CompactBase X Y p :=
  ⟨by apply contDiffOn_univ.mp; simpa using hp.1.2.1, hp.2⟩

def deltaSet (X Y : Set (E n)) := (fun t : E n × E n => t.2 - t.1) '' (X ×ˢ Y)

theorem delta_compact (hX : IsCompact X) (hY : IsCompact Y) : IsCompact (deltaSet X Y) :=
  (hX.prod hY).image (by fun_prop)

theorem CompactBase.out (hp : CompactBase X Y p) (x ξ z) (hz : z ∉ deltaSet X Y) :
    p (x,x+z,ξ) = 0 := by
  by_contra ne
  exact hz ⟨(x,x+z),hp.2 _ _ _ ne,by simp⟩

def phased (p : Amplitude n) (w : Triple n × E n) :=
  Complex.exp (-Complex.I * (dot w.2 w.1.1 : ℂ)) * p (w.1.2.1,w.1.2.1+w.2,w.1.2.2)

theorem smooth_exponential (n : ℕ) : ContDiff ℝ ∞ (fun x : Triple n × E n => Complex.exp (-Complex.I * (inner ℝ x.2 x.1.1 : ℂ))) := by
  apply ContDiff.cexp
  apply contDiff_const.mul
  exact Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ (contDiff_fst.comp contDiff_fst))

theorem phased_smooth (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (phased p) := by
  unfold phased dot
  apply ContDiff.mul
  · exact smooth_exponential n
  · apply hp.comp (f := fun w : Triple n × E n => (w.1.2.1,w.1.2.1+w.2,w.1.2.2))
    fun_prop

theorem transform_smooth (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p) :
    ContDiff ℝ ∞ (fun w : Triple n => transform p w.1 (w.2.1,w.2.2)) := by
  apply compact_smooth (phased_smooth hp.1) (delta_compact hX hY)
  intro w z hz
  exact mul_eq_zero_of_right _ (hp.out _ _ _ hz)

def dp (v : Triple n) (p : Amplitude n) (w : Triple n) := fderiv ℝ p w v

theorem CompactBase.step (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (v : Triple n) : CompactBase X Y (dp v p) := by
  refine ⟨(hp.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, ?_⟩
  intro x y ξ h
  by_contra he
  have e : p =ᶠ[𝓝 (x,y,ξ)] 0 := by
    have hc : Continuous (fun w : Triple n => (w.1,w.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    filter_upwards [hc.continuousAt (x := (x,y,ξ))
      ((hX.prod hY).isClosed.isOpen_compl.mem_nhds
        (show (x,y) ∉ X ×ˢ Y from he))] with w hw
    exact Classical.byContradiction fun ne => hw (hp.2 _ _ _ ne)
  exact h (zero_partials e [v])

def diag (v : Base n) : Triple n := (v.1,v.1,v.2)

theorem transform_deriv (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (η : E n) (w v : Base n) :
    fderiv ℝ (transform p η) w v = transform (dp (diag v) p) η w := by
  let f := fun t : Base n × E n => phased p ((η,t.1),t.2)
  have hf : ContDiff ℝ ∞ f := (phased_smooth hp.1).comp
    (show ContDiff ℝ ∞ (fun t : Base n × E n => ((η,t.1),t.2)) by fun_prop)
  have hz : ∀ x z, z ∉ deltaSet X Y → f (x,z) = 0 :=
    fun _ _ h => mul_eq_zero_of_right _ (hp.out _ _ _ h)
  change fderiv ℝ (fun x => ∫ z, f (x,z)) w v = _
  rw [(compact_diff hf (delta_compact hX hY) hz w).fderiv,
    ContinuousLinearMap.integral_apply (compact_int (paramD_smooth hf)
      (delta_compact hX hY) (paramD_zero hf hz) w)]
  apply integral_congr_ae
  filter_upwards with z
  let L := ContinuousLinearMap.fst ℝ (E n) (E n)
  let R := ContinuousLinearMap.snd ℝ (E n) (E n)
  have d : HasFDerivAt (fun t : Base n => (t.1,t.1+z,t.2)) (L.prod (L.prod R)) w :=
    L.hasFDerivAt.prodMk ((L.hasFDerivAt.add_const z).prodMk R.hasFDerivAt)
  have e := (((hp.1.differentiable (by simp)) _).hasFDerivAt.comp w d).const_mul
    (Complex.exp (-Complex.I * (dot z η : ℂ)))
  rw [← (paramD_at hf w z).fderiv]
  change fderiv ℝ (fun x => Complex.exp (-Complex.I * (dot z η : ℂ)) *
    (p ∘ (fun t : Base n => (t.1,t.1+z,t.2))) x) w v = _
  rw [e.fderiv]
  rfl

theorem compact_partials (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (ds : List (Triple n)) : CompactBase X Y (partials ds p) := by
  induction ds with
  | nil => exact hp
  | cons v ds ih => exact CompactBase.step hX hY ih v

theorem transform_partials (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (η : E n) (ds : List (Base n)) :
    partials ds (transform p η) = transform (partials (ds.map diag) p) η := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext w
    change fderiv ℝ (partials ds (transform p η)) w v = _
    rw [ih]
    exact transform_deriv hX hY (compact_partials hX hY hp _) η w v

def slice (p : Amplitude n) (x ξ z : E n) := p (x,x+z,ξ)

theorem slice_data (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (x ξ : E n) : ContDiff ℝ ∞ (slice p x ξ) ∧ HasCompactSupport (slice p x ξ) := by
  refine ⟨hp.1.comp (show ContDiff ℝ ∞ (fun z => (x,x+z,ξ)) by fun_prop), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (delta_compact hX hY)
  exact fun z h => by_contra fun he => h (hp.out _ _ _ he)

theorem transform_factor (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (i : Fin n) (x ξ η : E n) :
    factor i η * transform p η (x,ξ) =
      transform p η (x,ξ) + transform (dp (liftDir (.inr i)) p) η (x,ξ) := by
  obtain ⟨hs,hc⟩ := slice_data hX hY hp x ξ
  have h := (FourierScale.schwartz (n := n) (hc.toSchwartzMap hs)).2.2.2.2.1 i η
  change fourier (D i (slice p x ξ)) η = (η i : ℂ) * transform p η (x,ξ) at h
  have e : fourier (D i (slice p x ξ)) η =
      -Complex.I * transform (dp (liftDir (.inr i)) p) η (x,ξ) := by
    unfold transform fourier
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    have d := ((hasFDerivAt_const (𝕜 := ℝ) x z).prodMk
      (((hasFDerivAt_id (𝕜 := ℝ) z).const_add x).prodMk (hasFDerivAt_const ξ z)))
    have de := ((hp.1.differentiable (by simp)) _).hasFDerivAt.comp z d
    have ez : D i (slice p x ξ) z = -Complex.I * dp (liftDir (.inr i)) p (x,x+z,ξ) := by
      unfold D
      rw [show fderiv ℝ (slice p x ξ) z = _ from de.fderiv]
      rfl
    rw [ez]
    ring
  unfold factor
  rw [add_mul, one_mul, mul_assoc, ← h, e, ← mul_assoc]
  simp

theorem transform_bound (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (x ξ η : E n) (A : ℝ) (ha : ∀ y, ‖p (x,y,ξ)‖ ≤ A) :
    ‖transform p η (x,ξ)‖ ≤ (volume.real (deltaSet X Y)) * A := by
  have hs := (delta_compact hX hY).measurableSet
  rw [← smul_eq_mul, ← integral_indicator_const A hs]
  unfold transform fourier euclideanVolume
  apply norm_integral_le_of_norm_le
    ((integrable_indicator_iff hs).mpr (integrableOn_const (delta_compact hX hY).measure_ne_top))
  filter_upwards with z
  by_cases hz : z ∈ deltaSet X Y
  · rw [Set.indicator_of_mem hz, norm_mul, neg_mul, mul_comm Complex.I, ← neg_mul,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact ha _
  · simp [hz, hp.out x ξ z hz]

theorem prod_estimate (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (x ξ η : E n) (A : ℝ) (l : List (Fin n))
    (ha : ∀ b : List (Side n), b.length ≤ l.length → ∀ y,
      ‖partials (b.map liftDir) p (x,y,ξ)‖ ≤ A) :
    ‖(l.map factor).prod η * transform p η (x,ξ)‖ ≤
      2 ^ l.length * (volume.real (deltaSet X Y) * A) := by
  induction l generalizing p with
  | nil =>
    simpa using transform_bound hX hY hp x ξ η A (ha [] le_rfl)
  | cons i l ih =>
    have b1 := ih hp (fun b h => ha b (by simp; omega))
    have b2 := ih (CompactBase.step hX hY hp (liftDir (.inr i))) (by
      intro b h y
      have e := ha (b ++ [.inr i]) (by simpa) y
      simp only [List.map_append, List.map_cons, List.map_nil, partials,
        List.foldr_append, List.foldr_cons, List.foldr_nil] at e
      exact e)
    rw [List.map_cons,List.prod_cons,Pi.mul_apply,mul_comm (factor i η),mul_assoc,
      transform_factor hX hY hp,mul_add,List.length_cons,pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add b1 b2).trans_eq (by ring))

def paired (i : Fin n) : Triple n := (axis i,axis i,0)

theorem coords_len (α : MI n) : (coords α).length = degree α := by
  simp [coords, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n), degree]

theorem paired_bound (hp : ContDiff ℝ ∞ p) {N : ℕ} {M : ℝ}
    (hc : Controlled N M m p) (ν : MI n) (w : Triple n)
    (l : List (Fin n)) (b : List (Side n))
    (hl : l.length + b.length + degree ν ≤ N) :
    ‖partials (l.map paired ++ b.map liftDir ++ (coords ν).map (fun v => (0,0,v))) p w‖ ≤
      2 ^ l.length * (M * rho w.2.2 ^ (m - degree ν)) := by
  induction l generalizing b with
  | nil =>
    obtain ⟨α,γ,h⟩ := base_perm b
    have he := h.length_eq
    simp only [List.length_map,List.length_append,coords_len] at he
    simp only [List.map_nil,List.nil_append,List.length_nil,pow_zero,one_mul]
    rw [partials_perm isOpen_univ hp.contDiffOn (h.append_right _) (Set.mem_univ w)]
    exact hc α γ ν (by simp at hl; omega) _ _ _
  | cons i l ih =>
    let d := (coords ν).map (fun v => ((0 : E n),(0 : E n),v))
    let t := l.map paired ++ b.map liftDir ++ d
    have h (j : Side n) :
        ‖fderiv ℝ (partials t p) w (liftDir j)‖ ≤
          2 ^ l.length * (M * rho w.2.2 ^ (m - degree ν)) := by
      have e := ih (j :: b) (by simp at hl ⊢; omega)
      change ‖partials (liftDir j :: t) p w‖ ≤ _
      have perm : (liftDir j :: t).Perm
          (l.map paired ++ (j :: b).map liftDir ++ d) := by
        exact List.perm_middle.symm.append_right _
      rw [partials_perm isOpen_univ hp.contDiffOn perm (Set.mem_univ w)]
      exact e
    change ‖fderiv ℝ (partials t p) w (paired i)‖ ≤ _
    rw [show paired i = liftDir (.inl i) + liftDir (.inr i) by
      simp [paired,liftDir,unitDir],map_add,List.length_cons,pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add (h _) (h _)).trans_eq (by ring))

theorem decay : Expected.decay := by
  intro n X Y m hX hY μ ν L
  let l := blocks (List.finRange n) (fun _ => L)
  let a := blocks (List.finRange n) μ
  let d := (coords ν).map (fun v => ((0 : E n),(0 : E n),v))
  let t := a.map paired ++ d
  let V := volume.real (deltaSet X Y)
  refine ⟨a.length + l.length + degree ν, 2 ^ l.length * V * 2 ^ a.length,
    by unfold V; positivity, ?_⟩
  intro p M hp hM hc x η ξ
  have e : mixed μ ν (transform p η) = transform (partials t p) η := by
    unfold mixed
    rw [transform_partials hX hY hp.compactBase]
    have ha : coords μ = a.map axis := by simp [coords,a,blocks,List.map_flatMap,axis]
    simp [ha,t,d,List.map_map,Function.comp_def,diag]
    rfl
  rw [e,Real.rpow_neg (rho_pos η).le, Real.rpow_natCast]
  have hb := prod_estimate hX hY (compact_partials hX hY hp.compactBase t)
    x ξ η (2 ^ a.length * (M * rho ξ ^ (m - degree ν))) l (by
      intro b h y
      have perm : (b.map liftDir ++ t).Perm (a.map paired ++ b.map liftDir ++ d) := by
        unfold t
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _
      have eq := partials_perm isOpen_univ hp.compactBase.1.contDiffOn perm
        (Set.mem_univ (x,y,ξ))
      unfold partials at eq ⊢
      rw [List.foldr_append] at eq
      rw [eq]
      exact paired_bound hp.compactBase.1 hc ν (x,y,ξ) a b (by omega))
  unfold l at hb
  rw [blocks_prod, norm_mul, norm_pow] at hb
  have he := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rho_pos η).le (prod_bound η) L) (norm_nonneg _)).trans hb
  have hη := rho_pos η
  apply le_of_mul_le_mul_left _ (pow_pos hη L)
  apply he.trans_eq
  unfold V l
  field_simp

def J (p : Amplitude n) (b : List (Side n)) (w : Base n) (η : E n) :=
  partials (b.map unitDir) (transform p η) (w.1,w.2+η)

theorem transform_slice (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (η : E n) : ContDiff ℝ ∞ (transform p η) := by
  have h := (transform_smooth hX hY hp).comp
    (show ContDiff ℝ ∞ (fun z : Base n => (η,z)) by fun_prop)
  simpa only [Function.comp_def] using h

set_option maxHeartbeats 300000
theorem J_smooth (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (b : List (Side n)) : ContDiff ℝ ∞ (fun t : Base n × E n => J p b t.1 t.2) := by
  simp only [J, transform_partials hX hY hp]
  have h := (transform_smooth hX hY (compact_partials hX hY hp ((b.map unitDir).map diag))).comp
    (show ContDiff ℝ ∞ (fun t : Base n × E n => (t.2,t.1.1,t.1.2+t.2)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem J_deriv (hX : IsCompact X) (hY : IsCompact Y) (hp : CompactBase X Y p)
    (b : List (Side n)) (w : Base n) (η : E n) (i : Side n) :
    paramD (fun t : Base n × E n => J p b t.1 t.2) (w,η) (unitDir i) = J p (i::b) w η := by
  rw [← (paramD_at (J_smooth hX hY hp b) w η).fderiv]
  let f := partials (b.map unitDir) (transform p η)
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    rw [transform_partials hX hY hp]
    exact transform_slice hX hY (compact_partials hX hY hp ((b.map unitDir).map diag)) η
  have d := ((hf.differentiable (by simp)) _).hasFDerivAt.comp w
    ((hasFDerivAt_id (𝕜 := ℝ) w).add_const ((0 : E n),η))
  have e : (fun x => J p b x η) = f ∘ (fun x => id x + ((0 : E n),η)) := by
    funext x; rcases x with ⟨x,y⟩
    simp [J,f]
  change fderiv ℝ (fun x => J p b x η) w _ = _
  rw [e,d.fderiv]
  rcases w with ⟨x,y⟩
  simp only [J,List.map_cons,partials,List.foldr_cons,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,id_eq,Prod.mk_add_mk,add_zero,f]

theorem J_bound (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (b : List (Side n)) (S : Set (Base n)) (hs : IsCompact S) :
    ∃ B : E n → ℝ, Integrable B ∧ ∀ w ∈ S, ∀ η, ‖J p b w η‖ ≤ B η := by
  obtain ⟨μ,ν,h⟩ := base_perm b
  have perm := h.map (fun v => (v.1,v.2.1))
  simp only [List.map_map,List.map_append,Function.comp_def,liftDir] at perm
  change (b.map unitDir).Perm ((coords μ).map (fun v => (v,(0 : E n))) ++ (coords ν).map (fun v => ((0 : E n),v))) at perm
  obtain ⟨B,hB,hb⟩ := shifted_bound decay hX hY hp μ ν
  have ht : Continuous (fun w : Base n => rho w.2 ^ (m - degree ν)) :=
    (show Continuous (fun w : Base n => rho w.2) by unfold rho; fun_prop).rpow_const
      (fun w => .inl (rho_pos _).ne')
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨fun η => ‖B η‖ * C, hB.norm.mul_const _, ?_⟩
  intro w hw η
  have ht' := transform_slice hX hY hp.compactBase η
  unfold J
  rw [partials_perm isOpen_univ ht'.contDiffOn perm (Set.mem_univ _)]
  apply (hb w.1 w.2 η).trans
  exact mul_le_mul (le_abs_self _) ((le_abs_self _).trans (hC w hw))
    (Real.rpow_nonneg (rho_pos _).le _) (norm_nonneg _)

def Jint (p : Amplitude n) (b : List (Side n)) (w : Base n) := ∫ η, J p b w η

theorem Jint_deriv (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (b : List (Side n)) (w : Base n) :
    DifferentiableAt ℝ (Jint p b) w ∧ ∀ i,
      fderiv ℝ (Jint p b) w (unitDir i) = Jint p (i::b) w := by
  let f := fun t : Base n × E n => J p b t.1 t.2
  have hf := J_smooth hX hY hp.compactBase b
  let S := Metric.closedBall w 1
  have hs : IsCompact S := isCompact_closedBall w 1
  have hw : w ∈ S := Metric.mem_closedBall_self zero_le_one
  have cm (x : Base n) : Continuous (J p b x) := by
    simpa only [Function.comp_def] using hf.continuous.comp
      (show Continuous (fun η : E n => (x,η)) by fun_prop)
  have cd : Continuous (fun η => paramD f (w,η)) :=
    (paramD_smooth hf).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨A,hA,a⟩ := J_bound hX hY hp b S hs
  choose B hB bound using fun i : Side n => J_bound hX hY hp (i::b) S hs
  let G := fun η => ∑ i, ‖insertDir i‖ * B i η
  have hG : Integrable G := integrable_finsetSum _ fun i _ => (hB i).const_mul _
  have bg (η) (x) (hx : x ∈ S) : ‖paramD f (x,η)‖ ≤ G η := by
    rw [← assemble_eq (paramD f (x,η))]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply ((insertDir i).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    dsimp only
    rw [show paramD f (x,η) (unitDir i) = _ from J_deriv hX hY hp.compactBase b x η i]
    exact bound i x hx η
  have d : HasFDerivAt (Jint p b) (∫ η, paramD f (w,η)) w :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := J p b) (F' := fun x η => paramD f (x,η)) (bound := G)
      (Metric.closedBall_mem_nhds w one_pos)
      (.of_forall fun x => (cm x).aestronglyMeasurable)
      (hA.mono' (cm w).aestronglyMeasurable (.of_forall (a w hw)))
      cd.aestronglyMeasurable (.of_forall bg) hG
      (.of_forall fun η x _ => paramD_at hf x η)
  refine ⟨d.differentiableAt, fun i => ?_⟩
  rw [d.fderiv,ContinuousLinearMap.integral_apply
    (hG.mono' cd.aestronglyMeasurable (.of_forall fun η => bg η w hw))]
  exact integral_congr_ae (.of_forall fun η => J_deriv hX hY hp.compactBase b w η i)

theorem Jint_smooth (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (b : List (Side n)) : ContDiff ℝ ∞ (Jint p b) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing b with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero,continuous_iff_continuousAt]
    exact fun w => (Jint_deriv hX hY hp b w).1.continuousAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun w => (Jint_deriv hX hY hp b w).1, by simp, ?_⟩
    have e : fderiv ℝ (Jint p b) = fun w => ∑ i, insertDir i (Jint p (i::b) w) := by
      funext w
      rw [← assemble_eq (fderiv ℝ (Jint p b) w)]
      simp_rw [(Jint_deriv hX hY hp b w).2]
      rfl
    rw [e]
    exact ContDiff.sum (fun i _ => (insertDir i).contDiff.comp (ih (i::b)))

theorem symbol_partials (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (b : List (Side n)) :
    partials (b.map unitDir) (symbol p) = fun w => coeff n * Jint p b w := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    funext w
    change fderiv ℝ (partials (b.map unitDir) (symbol p)) w (unitDir i) = _
    rw [ih,fderiv_const_mul (Jint_deriv hX hY hp b w).1]
    change coeff n * fderiv ℝ (Jint p b) w (unitDir i) = _
    rw [(Jint_deriv hX hY hp b w).2]

theorem differentiate_symbol (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p) :
    ContDiff ℝ ∞ (symbol p) ∧ ∀ μ ν x ξ, mixed μ ν (symbol p) (x,ξ) =
      coeff n * ∫ η, mixed μ ν (transform p η) (x,ξ + η) := by
  refine ⟨contDiff_const.mul (Jint_smooth hX hY hp []), ?_⟩
  intro μ ν x ξ
  let b : List (Side n) := (blocks (List.finRange n) μ).map Sum.inl ++
    (blocks (List.finRange n) ν).map Sum.inr
  have e : (coords μ).map (fun v => (v,(0 : E n))) ++
      (coords ν).map (fun v => ((0 : E n),v)) = b.map unitDir := by
    simp [b,coords,blocks,List.map_flatMap,unitDir,axis]
  unfold mixed
  simp_rw [e,symbol_partials hX hY hp b]
  rfl

abbrev Test (n : ℕ) := TestSpace (⊤ : Opens (E n))

def raw (p : Amplitude n) (v : Test n) (ζ : E n) (z : Base n) :=
  wave (z.1-z.2) ζ * p (z.1,z.2,ζ) * v z.1

theorem raw_int (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (v : Test n) (ζ : E n) : Integrable (raw p v ζ) := by
  have h : Continuous (raw p v ζ) :=
    (((wave_x ζ).continuous.comp (continuous_fst.sub continuous_snd)).mul
      (hp.compactBase.1.continuous.comp (continuous_fst.prodMk
        (continuous_snd.prodMk continuous_const)))).mul (v.contDiff.continuous.comp continuous_fst)
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hX.prod hY)
  intro z hz
  exact hp.2 _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul
    (show wave (z.1-z.2) ζ * p (z.1,z.2,ζ) * v z.1 ≠ 0 from hz)))

theorem norm_wave (x ξ : E n) : ‖wave x ξ‖ = 1 := by
  unfold wave
  rw [mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem test_fourier_int (u : Test n) : Integrable (fourier u) := by
  have h := (FourierScale.l1 (n := n) u
    (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)).1
  apply (rho_pow_integrable 0 u).mono' h.aestronglyMeasurable
  simp

def plane (p : Amplitude n) (u v : Test n) (ζ ξ : E n) (z : Base n) :=
  raw p v ζ z * (wave z.2 ξ * fourier u ξ)

theorem plane_int (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (u v : Test n) (ζ : E n) :
    Integrable (Function.uncurry (plane p u v ζ)) := by
  have hu := (FourierScale.l1 (n := n) u
    (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)).1
  have c : Continuous (fun t : E n × Base n => wave t.2.2 t.1) :=
    wave_cont.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
  have hr := raw_int hX hY hp v ζ
  refine ((test_fourier_int u).norm.mul_prod hr.norm).mono'
    (hr.aestronglyMeasurable.comp_snd.mul
      (c.mul (hu.comp continuous_fst)).aestronglyMeasurable) ?_
  filter_upwards with t
  simp [Function.uncurry,plane,norm_mul,norm_wave,mul_comm]

def spectral (p : Amplitude n) (u v : Test n) (ζ : E n) (t : Base n) :=
  wave t.2 t.1 * (transform p (ζ-t.1) (t.2,ζ) * fourier u t.1) * v t.2

theorem plane_change (p : Amplitude n) (u v : Test n) (ζ ξ x : E n) :
    (∫ y, plane p u v ζ ξ (x,y)) = spectral p u v ζ (ξ,x) := by
  rw [← integral_add_left_eq_self (fun y => plane p u v ζ ξ (x,y)) x]
  unfold spectral transform fourier euclideanVolume
  rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  have he : wave (x-(x+z)) ζ * wave (x+z) ξ =
      wave x ξ * Complex.exp (-Complex.I * (dot z (ζ-ξ) : ℂ)) := by
    unfold wave dot
    rw [← Complex.exp_add,← Complex.exp_add,inner_sub_left,inner_add_left,
      inner_add_left,inner_sub_right,Complex.ofReal_sub,Complex.ofReal_sub,
      Complex.ofReal_add,Complex.ofReal_add]
    congr 1
    ring
  change wave (x-(x+z)) ζ * p (x,x+z,ζ) * v x * (wave (x+z) ξ * fourier u ξ) =
    wave x ξ * (Complex.exp (-Complex.I * (dot z (ζ-ξ) : ℂ)) * p (x,x+z,ζ) *
      fourier u ξ) * v x
  linear_combination (p (x,x+z,ζ) * v x * fourier u ξ) * he

theorem tested_spectral (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (u v : Test n) (ζ : E n) :
    (∫ z, tested p (kernelTensor v u) ζ z) =
      coeff n * ∫ ξ, ∫ x, spectral p u v ζ (ξ,x) := by
  have hi := plane_int hX hY hp u v ζ
  have he (y : E n) : u y = coeff n * ∫ ξ, wave y ξ * fourier u ξ :=
    ((FourierScale.l1 (n := n) u
      (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)).2.2.2
      (test_fourier_int u)).2 y u.contDiff.continuous.continuousAt
  calc
    _ = coeff n * ∫ z, ∫ ξ, plane p u v ζ ξ z := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change wave (z.1-z.2) ζ * (p (z.1,z.2,ζ) * (v z.1 * u z.2)) = _
      unfold plane raw
      rw [integral_const_mul,he]
      ring
    _ = _ := by
      rw [← integral_integral_swap hi]
      congr 1
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae] with ξ hξ
      refine (integral_prod (plane p u v ζ ξ) hξ).trans ?_
      exact integral_congr_ae (.of_forall (plane_change p u v ζ ξ))

theorem spectral_cont (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (u v : Test n) : Continuous (fun t : Base n × E n => spectral p u v t.2 t.1) := by
  have hu := (FourierScale.l1 (n := n) u
    (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)).1
  have h1 := wave_cont.comp (show Continuous (fun t : Base n × E n => (t.1.2,t.1.1)) by fun_prop)
  have h2 := (transform_cont hX hY hp).comp
    (show Continuous (fun t : Base n × E n => (t.2-t.1.1,t.1.2,t.2)) by fun_prop)
  exact (h1.mul (h2.mul (hu.comp (continuous_fst.comp continuous_fst)))).mul
    (v.contDiff.continuous.comp (continuous_snd.comp continuous_fst))

theorem spectral_int (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (u v : Test n) (B : E n → ℝ) (hB : Integrable B)
    (b : ∀ x ξ η, ‖transform p η (x,ξ + η)‖ ≤ B η * rho ξ ^ m) :
    Integrable (Function.uncurry (spectral p u v)) := by
  let f := fun t : Base n × E n => spectral p u v t.2 t.1
  let W := fun t : Base n => rho t.1 ^ m * ‖fourier u t.1‖ * ‖v t.2‖
  have hw : Integrable W := (rho_pow_integrable m u).mul_prod
    (v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).norm
  have hf : Continuous f := spectral_cont hX hY hp u v
  have H (t : Base n) :
      Integrable (fun ζ => spectral p u v ζ t) ∧
      (∫ ζ, ‖spectral p u v ζ t‖) ≤ (∫ η, B η) * W t := by
    let g := fun ζ => spectral p u v ζ t
    have cg : Continuous g := by
      simpa only [Function.comp_def,f,g] using hf.comp (show Continuous (fun ζ : E n => (t,ζ)) by fun_prop)
    have h : ∀ η, ‖g (t.1 + η)‖ ≤ B η * W t := by
      intro η
      simp only [g,spectral,add_sub_cancel_left,norm_mul,norm_wave,one_mul]
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (b t.2 t.1 η) (norm_nonneg (fourier u t.1))) (norm_nonneg (v t.2))).trans_eq
      unfold W
      ring
    constructor
    · apply ((measurePreserving_add_left volume t.1).integrable_comp_emb
        (MeasurableEquiv.addLeft t.1).measurableEmbedding (g := g)).mp
      exact (hB.mul_const (W t)).mono' (cg.comp (show Continuous (fun η => t.1 + η) by fun_prop)).aestronglyMeasurable
        (.of_forall h)
    · rw [← integral_add_left_eq_self (fun ζ => ‖spectral p u v ζ t‖) t.1,
        ← integral_mul_const]
      exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (hB.mul_const (W t)) (.of_forall h)
  have hi : Integrable f := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨.of_forall fun t => (H t).1, ?_⟩
    apply (hw.const_mul (∫ η, B η)).mono' hf.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (H t).2
  exact hi.swap

theorem spectral_symbol (p : Amplitude n) (u v : Test n) (t : Base n) :
    coeff n * (∫ ζ, spectral p u v ζ t) = phaseInput (symbol p) u t.1 t.2 * v t.2 := by
  rw [← integral_add_left_eq_self (fun ζ => spectral p u v ζ t) t.1]
  simp only [spectral,add_sub_cancel_left,integral_mul_const,integral_const_mul]
  unfold phaseInput symbol wave coeff
  ring

theorem action (hX : IsCompact X) (hY : IsCompact Y) (hp : Supported X Y m p)
    (hs : IsSymbol Set.univ m (symbol p))
    (hb : ∃ B : E n → ℝ, Integrable B ∧ ∀ x ξ η,
        ‖transform p η (x,ξ + η)‖ ≤ B η * rho ξ ^ m)
    (K : Kernel (⊤ : Opens (E n))) (hK : IsAmplitudeKernel p K) (u v : Test n) :
    kernelAction K u v = testPairing (Op (symbol p) u) v := by
  obtain ⟨B,hB,b⟩ := hb
  have hi := spectral_int hX hY hp u v B hB b
  have eq : (fun ζ => ∫ z, tested p (kernelTensor v u) ζ z) =ᵐ[volume]
      (fun ζ => coeff n * ∫ t, spectral p u v ζ t) := by
    filter_upwards [hi.prod_right_ae] with ζ hζ
    rw [tested_spectral hX hY hp]
    exact congrArg (coeff n * ·) (integral_prod (spectral p u v ζ) hζ).symm
  have ht : Integrable (fun ζ => ∫ z, tested p (kernelTensor v u) ζ z) :=
    (hi.integral_prod_left.const_mul (coeff n)).congr eq.symm
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have e := tendsto_nhds_unique (hK χ hχ (kernelTensor v u))
    (convergence_of_tested (U := ⊤) hp.1 _ hχ ht)
  have hph := phase_integrable (U := ⊤) hs u v
  unfold kernelAction
  rw [e,integral_congr_ae eq,integral_const_mul,integral_integral_swap hi,
    ← integral_const_mul]
  have ee : (∫ t, coeff n * ∫ ζ, spectral p u v ζ t) =
      ∫ t : Base n, phaseInput (symbol p) u t.1 t.2 * v t.2 :=
    integral_congr_ae (.of_forall (spectral_symbol p u v))
  rw [ee]
  refine (congrArg (coeff n * ·) (integral_prod_symm _ hph)).trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold Op inverseFourier euclideanVolume coeff phaseInput
  rw [integral_mul_const, mul_assoc]

theorem reduction : Expected.reduction := by
  intro n X Y m p hX hY hp
  obtain ⟨hs, diff⟩ := differentiate_symbol hX hY hp
  have hu := symbol_of_differentiation decay hX hY hp hs diff
  have hl : IsSymbol Set.univ m (symbol p) := uniform_to_local (U := ⊤) hu
  refine ⟨shifted_integrable decay hX hY hp, hu, hl, support_symbol hp,
    action hX hY hp hl ?_⟩
  obtain ⟨B,hB,b⟩ := shifted_bound decay hX hY hp 0 0
  have hz : coords (0 : MI n) = [] := by simp [coords, List.flatMap_eq_nil_iff]
  exact ⟨B,hB,by simpa [mixed, hz, partials, degree] using b⟩

end JointExpansions.AN19.CompactSymbolTransform
