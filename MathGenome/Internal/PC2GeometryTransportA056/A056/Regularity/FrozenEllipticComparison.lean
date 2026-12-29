import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FrozenEllipticComparison
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskHilbert
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskPoincare
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory A056.Disk Filter InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace A056.Frozen
set_option maxHeartbeats 1000000
variable {m : ℕ} {B D : Disk m}

private lemma project {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (V : Submodule ℝ X) (hc : IsClosed (V : Set X))
    (L : X →L[ℝ] X →L[ℝ] ℝ) (hs : ∀ x y, L x y = L y x)
    (hp : ∀ x, 0 ≤ L x x) (hk : IsCoercive (L.bilinearComp V.subtypeL V.subtypeL))
    (u : X) : ∃ v, u - v ∈ V ∧ (∀ z, u - z ∈ V → L v v ≤ L z z) ∧
      ∀ t ∈ V, L v t = 0 := by
  letI := hc.completeSpace_coe
  let f := (toDual ℝ V).symm ((L u).comp V.subtypeL)
  obtain ⟨d,hd⟩ := hk.continuousLinearEquivOfBilin.surjective f
  let v := u - (d : X)
  have orth (t : X) (ht : t ∈ V) : L v t = 0 := by
    have h := hk.continuousLinearEquivOfBilin_apply d ⟨t,ht⟩
    rw [hd] at h
    unfold f at h
    rw [toDual_symm_apply] at h
    change L u t = L (d : X) t at h
    simp [v,h]
  have hv : u - v ∈ V := by simpa [v] using d.property
  refine ⟨v,hv,?_,orth⟩
  intro z hz
  have ht : z - v ∈ V := by simpa using V.sub_mem hv hz
  have h := orth _ ht
  have h' := hp (z - v)
  rw [map_sub] at h
  simp only [map_sub, sub_apply, hs z v] at h'
  linarith

private def row : Jacobian m 1 →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun J => WithLp.toLp 2 (fun i => J i 0)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

private def G (B : Disk m) : B.Pair 1 →L[ℝ] Lp (E m) 2 B.measure :=
  (row.compLpL 2 B.measure).comp (WithLp.sndL 2 ℝ _ _)

private lemma Gae (u : B.Pair 1) : G B u =ᵐ[B.measure] grad u :=
  row.coeFn_compLpL u.snd

private def form (B : Disk m) (T : E m →L[ℝ] E m) :=
  (innerSL ℝ).bilinearComp ((T.compLpL 2 B.measure).comp (G B)) (G B)

private lemma form_eq (T : E m →L[ℝ] E m) (u v : B.Pair 1) :
    form B T u v = ∫ x, ⟪T (grad u x), grad v x⟫_ℝ ∂B.measure := by
  change ⟪T.compLpL 2 B.measure (G B u), G B v⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.coeFn_compLpL (G B u), Gae u, Gae v] with x h i j
  simp only [h,i,j]

private lemma intInner {f g : E m → E m} (hf : MemLp f 2 B.measure)
    (hg : MemLp g 2 B.measure) : Integrable (fun x => ⟪f x,g x⟫_ℝ) B.measure := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x h k
  rw [h,k]

private lemma mg (u : B.Pair 1) : MemLp (grad u) 2 B.measure :=
  row.comp_memLp u.snd

private lemma lower {a : ℝ} {T : E m →L[ℝ] E m}
    (he : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪T x,x⟫_ℝ) (u : B.Pair 1) :
    a * ‖u.snd‖ ^ 2 ≤ form B T u u := by
  rw [form_eq, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  apply integral_mono ((L2.integrable_inner (𝕜 := ℝ) u.snd u.snd).const_mul a)
    (intInner (T.comp_memLp' (mg u)) (mg u))
  intro x
  change a * ⟪u.snd x,u.snd x⟫_ℝ ≤ _
  rw [real_inner_self_eq_norm_sq]
  have hn : ‖u.snd x‖ ^ 2 = ‖grad u x‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, grad]
  rw [hn]
  exact he _

private lemma minimize {a : ℝ} (ha : 0 < a) {T : E m →L[ℝ] E m}
    (hs : ∀ x y, ⟪T x,y⟫_ℝ = ⟪T y,x⟫_ℝ)
    (he : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪T x,x⟫_ℝ) (u : B.Pair 1) :
    ∃ v, u - v ∈ B.W012 1 ∧
      (∀ z, u - z ∈ B.W012 1 → energy B T v ≤ energy B T z) ∧
      ∀ t ∈ B.W012 1, form B T v t = 0 := by
  obtain ⟨V,hV,hc⟩ := closedGraph B 1 (B.W012 1) (.inr rfl)
  rw [← hV] at hc ⊢
  have symm (x y) : form B T x y = form B T y x := by
    rw [form_eq,form_eq]
    exact integral_congr_ae (Eventually.of_forall fun _ => hs _ _)
  have pos (x) : 0 ≤ form B T x x := (mul_nonneg ha.le (sq_nonneg _)).trans (lower he x)
  have hk : IsCoercive ((form B T).bilinearComp V.subtypeL V.subtypeL) := by
    refine ⟨a / ((2 * B.radius)^2 + 1), by positivity, fun x => ?_⟩
    let y := (x : B.Pair 1)
    have hy : y ∈ B.W012 1 := hV ▸ (show y ∈ (V : Set _) from x.property)
    have h := zeroPoincare B y hy
    change _ * ‖y‖ * ‖y‖ ≤ form B T y y
    apply le_trans _ (lower he y)
    rw [mul_assoc, ← sq, WithLp.prod_norm_sq_eq_of_L2, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at hh
    linarith only [mul_le_mul_of_nonneg_left hh ha.le]
  obtain ⟨v,hv,hm,ho⟩ := project V hc _ symm pos hk u
  refine ⟨v,hv,fun z hz => ?_,ho⟩
  unfold energy
  rw [← form_eq T v v, ← form_eq T z z]
  exact hm z hz

private def dφ (φ : E m → ℝ) (x : E m) : E m :=
  WithLp.toLp 2 (fun i => partialD φ i x)

private lemma outside {φ : E m → ℝ} (h : B.IsTest φ) {x} (hx : x ∉ B.domain) :
    φ x = 0 ∧ ∀ i, partialD φ i x = 0 := by
  constructor
  · exact not_ne_iff.mp fun hn => hx (h.2.2 (subset_tsupport φ hn))
  intro i
  exact not_ne_iff.mp fun hn => hx (h.2.2 (tsupport_fderiv_apply_subset ℝ
    (EuclideanSpace.single i 1) (subset_tsupport (partialD φ i) hn)))

private lemma localize (h : B.domain ⊆ D.domain) (f : E m → ℝ)
    (hf : ∀ x ∉ B.domain, f x = 0) :
    (∫ x, f x ∂B.measure) = ∫ x, f x ∂D.measure := by
  unfold Disk.measure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hf x (mt (@h x) hx))]

private lemma restrictSol {A : E m → E m →L[ℝ] E m} {F : E m → E m} {w : D.Pair 1}
    (hw : D.SolvesDiv A F w) (h : B.domain ⊆ D.domain) :
    ∃ u : B.Pair 1, B.SolvesDiv A F u ∧ u.fst =ᵐ[B.measure] w.fst ∧
      u.snd =ᵐ[B.measure] w.snd := by
  have le : B.measure ≤ D.measure := Measure.restrict_mono h le_rfl
  have hf := (Lp.memLp w.fst).mono_measure le
  have hg := (Lp.memLp w.snd).mono_measure le
  let u : B.Pair 1 := WithLp.toLp 2 (hf.toLp _,hg.toLp _)
  have ef : u.fst =ᵐ[B.measure] w.fst := hf.coeFn_toLp
  have eg : u.snd =ᵐ[B.measure] w.snd := hg.coeFn_toLp
  refine ⟨u,⟨?_,?_⟩,ef,eg⟩
  · intro i j φ ht
    have e := hw.1 i j φ ⟨ht.1,ht.2.1,ht.2.2.trans h⟩
    rw [← localize h _ (fun x hx => mul_eq_zero_of_right _ ((outside ht hx).2 i)),
        ← localize h _ (fun x hx => mul_eq_zero_of_right _ (outside ht hx).1)] at e
    refine Eq.trans (integral_congr_ae ?_) (e.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [ef] with x hx; rw [hx]
    · filter_upwards [eg] with x hx; rw [hx]
  · intro φ ht
    have e := hw.2 φ ⟨ht.1,ht.2.1,ht.2.2.trans h⟩
    have hz (x) (hx : x ∉ B.domain) (c : E m) : ⟪c,dφ φ x⟫_ℝ = 0 := by
      rw [show dφ φ x = 0 by ext i; exact (outside ht hx).2 i, inner_zero_right]
    change (∫ x, ⟪A x (grad w x),dφ φ x⟫_ℝ ∂D.measure) = ∫ x, ⟪F x,dφ φ x⟫_ℝ ∂D.measure at e
    rw [← localize h _ (fun x hx => hz x hx _), ← localize h _ (fun x hx => hz x hx _)] at e
    refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards [eg] with x hx; unfold grad dφ; rw [hx]

private lemma ibp {φ : E m → ℝ} (ht : B.IsTest φ) (i : Fin m)
    {f : E m → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, f x * partialD φ i x ∂B.measure) =
      -(∫ x, partialD f i x * φ x ∂B.measure) := by
  have hc {g : E m → ℝ} (h : ContDiff ℝ ∞ g) : Continuous (partialD g i) :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (partialD φ i) := ht.2.1.fderiv_apply ℝ _
  unfold Disk.measure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => mul_eq_zero_of_right _ ((outside ht hx).2 i)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => mul_eq_zero_of_right _ (outside ht hx).1)]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hc hf).mul ht.1.continuous).integrable_of_hasCompactSupport ht.2.1.mul_left)
    ((hf.continuous.mul (hc ht.1)).integrable_of_hasCompactSupport hs.mul_left)
    ((hf.continuous.mul ht.1.continuous).integrable_of_hasCompactSupport ht.2.1.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => ht.1.differentiable (by simp) x)

private lemma constTest {φ : E m → ℝ} (ht : B.IsTest φ) (c : E m) :
    (∫ x, ⟪c,dφ φ x⟫_ℝ ∂B.measure) = 0 := by
  have e (x) : ⟪c,dφ φ x⟫_ℝ = ∑ i, c i * partialD φ i x := by
    simp [PiLp.inner_apply,dφ,Real.inner_apply,mul_comm]
  simp_rw [e]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    simpa [partialD] using ibp ht i (f := fun _ => c i) contDiff_const
  · intro i _
    letI : IsFiniteMeasureOnCompacts B.measure := by unfold Disk.measure; infer_instance
    have hc : Continuous (partialD φ i) :=
      (ht.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.integrable_of_hasCompactSupport (ht.2.1.fderiv_apply ℝ _)).const_mul _

private lemma testGrad {t : B.Pair 1} (ht : t ∈ B.testPairs 1) :
    ∃ φ, B.IsTest φ ∧ grad t =ᵐ[B.measure] dφ φ := by
  obtain ⟨ψ,h,_,hg⟩ := ht
  let L : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨L ∘ ψ,⟨L.contDiff.comp h.1,h.2.1.comp_left L.map_zero,?_⟩,?_⟩
  · apply Set.Subset.trans _ h.2.2
    apply closure_mono
    intro x hx
    change ψ x ≠ 0
    intro e
    exact hx (by simp [e])
  filter_upwards [hg] with x hx
  ext i
  change t.snd x i 0 = partialD (L ∘ ψ) i x
  rw [hx, partialD, fderiv_comp x L.differentiableAt (h.1.differentiable (by simp) x),
    L.fderiv]
  rfl

private lemma liftTest {φ : E m → ℝ} (ht : B.IsTest φ) :
    ∃ t ∈ B.W012 1, grad t =ᵐ[B.measure] dφ φ := by
  let L : ℝ →L[ℝ] E 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  let ψ := L ∘ φ
  have h : B.IsTest ψ := by
    refine ⟨L.contDiff.comp ht.1,ht.2.1.comp_left L.map_zero,?_⟩
    apply Set.Subset.trans _ ht.2.2
    apply closure_mono
    intro x hx
    change φ x ≠ 0
    intro e
    exact hx (by simp [ψ,e])
  letI : IsFiniteMeasureOnCompacts B.measure := by unfold Disk.measure; infer_instance
  have hf : MemLp ψ 2 B.measure := h.1.continuous.memLp_of_hasCompactSupport h.2.1
  have hg : MemLp (jacobian ψ) 2 B.measure := by
    apply MemLp.of_eval_piLp
    intro i
    have hc : Continuous (partialD ψ i) :=
      (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport (h.2.1.fderiv_apply ℝ _)
  let t : B.Pair 1 := WithLp.toLp 2 (hf.toLp _,hg.toLp _)
  have ef : t.fst =ᵐ[B.measure] ψ := hf.coeFn_toLp
  have eg : t.snd =ᵐ[B.measure] jacobian ψ := hg.coeFn_toLp
  have dg (x) (i) : jacobian ψ x i 0 = partialD φ i x := by
    change (fderiv ℝ (L ∘ φ) x _ : E 1) 0 = _
    rw [fderiv_comp x L.differentiableAt (ht.1.differentiable (by simp) x),L.fderiv]
    simp [L,partialD]
  refine ⟨t,⟨?_,subset_closure (show t ∈ B.testPairs 1 from ⟨ψ,h,ef,eg⟩)⟩,?_⟩
  · intro i j χ hc
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    refine Eq.trans (integral_congr_ae ?_)
      ((ibp hc i ht.1).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [ef] with x hx; simp [hx,ψ,L]
    · filter_upwards [eg] with x hx; rw [hx,dg]
  filter_upwards [eg] with x hx
  ext i
  change t.snd x i 0 = _
  rw [hx,dg]
  rfl

private lemma homogeneous {T : E m →L[ℝ] E m} {u v : B.Pair 1}
    (hu : u ∈ B.W12 1) (hd : u - v ∈ B.W012 1)
    (ho : ∀ t ∈ B.W012 1, form B T v t = 0) :
    B.SolvesDiv (fun _ => T) (fun _ => 0) v := by
  constructor
  · obtain ⟨V,e,_⟩ := closedGraph B 1 (B.W12 1) (.inl rfl)
    have h := hd.1
    rw [← e] at hu h ⊢
    simpa using V.sub_mem hu h
  intro φ ht
  obtain ⟨t,hm,hg⟩ := liftTest ht
  have eq := ho t hm
  rw [form_eq] at eq
  simp only [inner_zero_left,integral_zero]
  refine Eq.trans (integral_congr_ae ?_) eq
  filter_upwards [hg] with x hx
  rw [hx]
  rfl

private lemma pairingCont {f : E m → E m} (hf : MemLp f 2 B.measure) :
    Continuous (fun t : B.Pair 1 => ∫ x, ⟪f x,grad t x⟫_ℝ ∂B.measure) := by
  apply (continuous_const (y := hf.toLp f) |>.inner (𝕜 := ℝ) (G B).continuous).congr
  intro t
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,Gae t] with x h k
  rw [h,k]

private lemma density {A : E m → E m →L[ℝ] E m} {F : E m → E m} {u : B.Pair 1}
    (hu : B.SolvesDiv A F u) (ha : MemLp (fun x => A x (grad u x)) 2 B.measure)
    (hf : MemLp F 2 B.measure) (c : E m) (hc : MemLp (fun _ => c) 2 B.measure)
    {t : B.Pair 1} (ht : t ∈ B.W012 1) :
    (∫ x, ⟪A x (grad u x), grad t x⟫_ℝ ∂B.measure) =
      (∫ x, ⟪F x, grad t x⟫_ℝ ∂B.measure) - ∫ x, ⟪c,grad t x⟫_ℝ ∂B.measure := by
  apply closure_minimal _ (isClosed_eq (pairingCont ha)
    ((pairingCont hf).sub (pairingCont hc))) ht.2
  intro z hz
  obtain ⟨φ,hφ,e⟩ := testGrad hz
  have aux (g : E m → E m) :
      (∫ x, ⟪g x,grad z x⟫_ℝ ∂B.measure) = ∫ x, ⟪g x,dφ φ x⟫_ℝ ∂B.measure := by
    apply integral_congr_ae
    filter_upwards [e] with x hx; rw [hx]
  change (∫ x, ⟪A x (grad u x), grad z x⟫_ℝ ∂B.measure) =
      (∫ x, ⟪F x, grad z x⟫_ℝ ∂B.measure) - ∫ x, ⟪c,grad z x⟫_ℝ ∂B.measure
  rw [aux (fun x => A x (grad u x)),aux F,aux (fun _ => c),constTest hφ c,sub_zero]
  exact hu.2 φ hφ

private lemma finite (B : Disk m) : IsFiniteMeasure B.measure := by
  constructor
  rw [Disk.measure,Measure.restrict_apply_univ]
  exact measure_ball_lt_top

private lemma holderBounds {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SecondCountableTopology Y] {f : E m → Y} {H σ : ℝ} (hh : 0 ≤ H) (hs : 0 < σ)
    (h : ∀ x ∈ B.domain, ∀ y ∈ B.domain, ‖f x - f y‖ ≤ H * dist x y ^ σ) :
    AEStronglyMeasurable f B.measure ∧
    ∀ᵐ x ∂B.measure, ‖f x - f B.center‖ ≤ H * B.radius ^ σ := by
  have hc : ContinuousOn f B.domain := by
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    have lim : Tendsto (fun y => H * dist y x ^ σ) (nhdsWithin x B.domain) (nhds 0) := by
      have ct : Continuous (fun y => H * dist y x ^ σ) :=
        continuous_const.mul ((Real.continuous_rpow_const hs.le).comp
          (continuous_id.dist continuous_const))
      simpa [ContinuousWithinAt,Real.zero_rpow hs.ne'] using ct.continuousWithinAt (x := x) (s := B.domain)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [dist_eq_norm]
    exact h y hy x hx
  refine ⟨hc.aestronglyMeasurable Metric.isOpen_ball.measurableSet,?_⟩
  filter_upwards [ae_restrict_mem (μ := euclideanVolume m)
    (show MeasurableSet B.domain from Metric.isOpen_ball.measurableSet)] with x hx
  exact (h x hx _ (Metric.mem_ball_self B.radius_pos)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (Metric.mem_ball.mp hx).le hs.le) hh)

private lemma tested {A : E m → E m →L[ℝ] E m} {F : E m → E m} {u v : B.Pair 1}
    (hu : B.SolvesDiv A F u) (d : B.Pair 1) (ed : d = u - v)
    (hd : d ∈ B.W012 1) (ho : form B (A B.center) v d = 0)
    {H σ : ℝ} (hh : 0 ≤ H) (hs : 0 < σ)
    (hA : ∀ x ∈ B.domain, ∀ y ∈ B.domain, ‖A x - A y‖ ≤ H * dist x y ^ σ)
    (hF : ∀ x ∈ B.domain, ∀ y ∈ B.domain, ‖F x - F y‖ ≤ H * dist x y ^ σ) :
    ∃ R : E m → E m, MemLp R 2 B.measure ∧
      (∀ᵐ x ∂B.measure, ‖R x‖ ≤ H * B.radius ^ σ * (‖grad u x‖ + 1)) ∧
      form B (A B.center) d d = ∫ x, ⟪R x,grad d x⟫_ℝ ∂B.measure := by
  letI := finite B
  let T := A B.center
  let c := F B.center
  let K := H * B.radius ^ σ
  let g := grad u
  obtain ⟨ma,ba⟩ := holderBounds hh hs hA
  obtain ⟨mf,bf⟩ := holderBounds hh hs hF
  have af : MemLp (fun x => A x (g x)) 2 B.measure := by
    apply ((mg u).norm.const_mul (K + ‖T‖)).mono'
    · have ct : Continuous (fun p : (E m →L[ℝ] E m) × E m => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact ct.comp_aestronglyMeasurable (ma.prodMk (mg u).aestronglyMeasurable)
    filter_upwards [ba] with x hx
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((norm_le_norm_sub_add (A x) T).trans (add_le_add_left hx _)) (norm_nonneg _))
  have ff : MemLp F 2 B.measure := MemLp.of_bound mf (K + ‖c‖) (by
    filter_upwards [bf] with x hx
    exact (norm_le_norm_sub_add (F x) c).trans (add_le_add_left hx _))
  have cc : MemLp (fun _ => c) 2 B.measure := memLp_const _
  have tt : MemLp (fun x => T (g x)) 2 B.measure := T.comp_memLp' (mg u)
  let R := fun x => T (g x) - A x (g x) + (F x - c)
  refine ⟨R,(tt.sub af).add (ff.sub cc),?_,?_⟩
  · filter_upwards [ba,bf] with x ha hf
    have h : ‖T - A x‖ ≤ K := by rw [norm_sub_rev]; exact ha
    rw [mul_add,mul_one]
    exact (norm_add_le _ _).trans (add_le_add
      (((T - A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) hf)
  have e := density hu af ff c cc hd
  have hv : form B T d d = form B T u d := by
    conv => lhs; arg 1; arg 2; rw [ed]
    rw [map_sub,sub_apply,ho,sub_zero]
  rw [hv,form_eq]
  simp only [R,inner_add_left,inner_sub_left]
  erw [integral_add ((intInner tt (mg d)).sub (intInner af (mg d)))
    ((intInner ff (mg d)).sub (intInner cc (mg d))),
    integral_sub (intInner tt (mg d)) (intInner af (mg d)),
    integral_sub (intInner ff (mg d)) (intInner cc (mg d))]
  unfold g
  rw [e,sub_add_cancel]

private lemma young (a K : ℝ) (ha : 0 < a) (R d g : E m)
    (hr : ‖R‖ ≤ K * (‖g‖ + 1)) :
    2 * a * ⟪R,d⟫_ℝ ≤ a ^ 2 * ‖d‖ ^ 2 + 2 * K ^ 2 * (‖g‖ ^ 2 + 1) := by
  have h := (real_inner_le_norm R d).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left h ha.le,
    sq_nonneg (a * ‖d‖ - K * (‖g‖ + 1)),sq_nonneg (K * (‖g‖ - 1))]

private lemma estimate {T : E m →L[ℝ] E m} {a K : ℝ} (ha : 0 < a)
    (he : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪T x,x⟫_ℝ) (u d : B.Pair 1)
    {R : E m → E m} (hr : MemLp R 2 B.measure)
    (hb : ∀ᵐ x ∂B.measure, ‖R x‖ ≤ K * (‖grad u x‖ + 1))
    (eq : form B T d d = ∫ x, ⟪R x,grad d x⟫_ℝ ∂B.measure) :
    (∫ x, ‖grad d x‖ ^ 2 ∂B.measure) ≤
      2 * K ^ 2 / a ^ 2 * ((∫ x, ‖grad u x‖ ^ 2 ∂B.measure) + B.measure.real Set.univ) := by
  letI := finite B
  have idd := (mg d).norm.integrable_sq
  have iu := (mg u).norm.integrable_sq
  have h1 : a * (∫ x, ‖grad d x‖ ^ 2 ∂B.measure) ≤ form B T d d := by
    rw [form_eq,← integral_const_mul]
    exact integral_mono (idd.const_mul a) (intInner (T.comp_memLp' (mg d)) (mg d))
      (fun x => he _)
  have ic : Integrable (fun _ : E m => (1 : ℝ)) B.measure := integrable_const _
  have is : Integrable (fun x => ‖grad u x‖ ^ 2 + 1) B.measure := iu.add ic
  have h2 := integral_mono_ae ((intInner hr (mg d)).const_mul (2*a))
    (show Integrable (fun x => a ^ 2 * ‖grad d x‖ ^ 2 +
      2 * K ^ 2 * (‖grad u x‖ ^ 2 + 1)) B.measure from
      (idd.const_mul _).add (is.const_mul _)) (hb.mono fun x hx => young a K ha _ _ _ hx)
  rw [integral_add (idd.const_mul _) (is.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add iu ic,integral_const,smul_eq_mul,mul_one,← eq] at h2
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h2,mul_le_mul_of_nonneg_left h1 ha.le]

private lemma volume_eq (B : Disk m) : B.measure.real Set.univ =
    B.radius ^ m * (A056.ω m).toReal := by
  have hr := B.radius_pos
  rw [Measure.real,Disk.measure,Measure.restrict_apply_univ,domain,
    Measure.addHaar_ball_of_pos _ _ hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [E,A056.ω]

private lemma scale {a H σ r W U : ℝ} (hr : 0 < r) (hw : 0 ≤ W) (hu : 0 ≤ U) :
    let C := 1 + 2 * H ^ 2 / a ^ 2 * (1 + W)
    2 * (H * r ^ σ) ^ 2 / a ^ 2 * (U + r ^ m * W) ≤
      C * r ^ (2 * σ) * U + C * r ^ ((m : ℝ) + 2 * σ) := by
  dsimp
  have e : r ^ (2 * σ) = (r ^ σ) ^ 2 := by
    rw [two_mul,Real.rpow_add hr,sq]
  rw [Real.rpow_add hr,Real.rpow_natCast,e]
  have h : 0 ≤ 2 * H ^ 2 / a ^ 2 := by positivity
  have h1 := mul_nonneg (mul_nonneg h hw) (mul_nonneg (sq_nonneg (r ^ σ)) hu)
  have h2 := mul_nonneg h (mul_nonneg (pow_nonneg hr.le m) (sq_nonneg (r ^ σ)))
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2,mul_nonneg (sq_nonneg (r ^ σ)) hu,
    mul_nonneg (pow_nonneg hr.le m) (sq_nonneg (r ^ σ))]

theorem compareEnergy : comparison := by
  intro m a H σ ha hh hs _
  refine ⟨1 + 2 * H ^ 2 / a ^ 2 * (1 + (A056.ω m).toReal),by positivity,?_⟩
  intro D A F w hw B hB hSym hEll hA hF
  obtain ⟨u,hu,ef,eg⟩ := restrictSol hw hB
  have hc : B.center ∈ B.domain := Metric.mem_ball_self B.radius_pos
  obtain ⟨v,hd,hm,ho⟩ := minimize ha (hSym _ hc) (hEll _ hc) u
  refine ⟨u,v,hu.1,ef,eg,hd,hm,homogeneous hu.1 hd ho,?_⟩
  obtain ⟨R,hr,hb,eq⟩ := tested hu (u-v) rfl hd (ho _ hd) hh hs hA hF
  have h := estimate ha (hEll _ hc) u (u-v) hr hb eq
  have eu : (∫ x, ‖grad w x‖ ^ 2 ∂B.measure) = ∫ x, ‖grad u x‖ ^ 2 ∂B.measure := by
    apply integral_congr_ae
    filter_upwards [eg] with x hx
    unfold grad
    rw [hx]
  have ed : (∫ x, ‖grad w x - grad v x‖ ^ 2 ∂B.measure) =
      ∫ x, ‖grad (u-v) x‖ ^ 2 ∂B.measure := by
    apply integral_congr_ae
    filter_upwards [eg,Lp.coeFn_sub u.snd v.snd] with x hx hy
    have e : grad (u-v) x = grad w x - grad v x := by
      change row ((u.snd - v.snd) x) = row (w.snd x) - row (v.snd x)
      rw [hy,Pi.sub_apply,hx,map_sub]
    rw [e]
  rw [ed,eu]
  rw [volume_eq] at h
  exact h.trans (scale B.radius_pos ENNReal.toReal_nonneg (integral_nonneg fun _ => sq_nonneg _))

end A056.Frozen
