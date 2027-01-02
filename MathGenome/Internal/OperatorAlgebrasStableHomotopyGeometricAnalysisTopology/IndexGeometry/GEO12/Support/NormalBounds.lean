import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import MathGenome.Internal.ODEDynamics.D13Unified.Ch07.LinearSystemExistence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ParallelTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NormalBounds
import Mathlib.LinearAlgebra.Multilinear.Curry
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.FlatLocalEuclidean
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialNormalCoordinates
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open Set
namespace IndexGeometry.GEO12.Support.NormalBounds

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a radial segment, the order k differentiated Euler equation controls
the derivative of t^(k+1) times the order k jet on every initial subsegment. -/
def RayEstimate (k : ℕ) (f : ℝ → E) (g : ℝ → F) (A a : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : E,
    HasDerivWithinAt (fun u : ℝ => u^(k+1) • f (s*u)) v (Icc 0 1) t ∧
    ‖v‖ ≤ A + a * ‖g (s*t)‖

omit [NormedSpace ℝ F] in
theorem RayEstimate.bound {k : ℕ} {f : ℝ → E} {g : ℝ → F} {A a G : ℝ}
    (h : RayEstimate k f g A a) (ha : 0 ≤ a) (hg : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ G)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖f s‖ ≤ A + a * G := by
  choose! v hv hb using h s hs
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' hv (C := A + a * G) (by
    intro t ht
    exact (hb t (Ico_subset_Icc_self ht)).trans (by
      gcongr
      exact hg _ ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2.le⟩))
  simpa using he

/-- Use separate maxima for the two unknowns. The coupling product is
independent of the differentiation order. -/
theorem coupled {k : ℕ} {f : ℝ → E} {g : ℝ → F} {A B a b : ℝ}
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (hf : RayEstimate k f g A a) (hg : RayEstimate k g f B b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 1/2) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ 2*(A+a*B) ∧ ‖g s‖ ≤ 2*(B+b*A) := by
  obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cf.norm
  obtain ⟨y,hy,my⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cg.norm
  have X := hf.bound ha (G := ‖g y‖) (fun _ ht => my ht) x hx
  have Y := hg.bound hb (G := ‖f x‖) (fun _ ht => mx ht) y hy
  intro s hs
  constructor
  · apply le_trans (show ‖f s‖ ≤ ‖f x‖ from mx hs)
    linarith [mul_le_mul_of_nonneg_left Y ha, mul_le_mul_of_nonneg_right hab (norm_nonneg (f x))]
  · apply le_trans (show ‖g s‖ ≤ ‖g y‖ from my hs)
    linarith [mul_le_mul_of_nonneg_left X hb, mul_le_mul_of_nonneg_right hab (norm_nonneg (g y))]


/-- The Euler operator S + k + 1 on the restriction of a jet to a ray. -/
def euler (k : ℕ) (f : ℝ → E) (t : ℝ) : E :=
  t • deriv f t + ((k : ℝ) + 1) • f t

omit [NormedSpace ℝ F] in
theorem rayEstimate_of_euler {k : ℕ} {f : ℝ → E} {g : ℝ → F} {A a : ℝ}
    (df : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖euler k f t‖ ≤ A + a * ‖g t‖) :
    RayEstimate k f g A a := by
  intro s hs t ht
  have hm : s*t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
  refine ⟨t^k • euler k f (s*t), ?_, ?_⟩
  · have ds : HasDerivAt (fun u => s*u) s t := by
      simpa using (hasDerivAt_id' t).const_mul s
    have d := (hasDerivAt_pow (k+1) t).smul ((df _ hm).hasDerivAt.scomp t ds)
    unfold euler
    rw [smul_add, smul_smul, smul_smul, show t^k * (s*t) = t^(k+1) * s by ring,
        mul_smul, show t^k * ((k : ℝ)+1) = ((k+1 : ℕ) : ℝ) * t^(k+1-1) by
          simp [mul_comm]]
    exact d.hasDerivWithinAt
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans (h _ hm)


/-- The contracted curvature term is linear in the coframe because
θ(S) = x. The forcing terms collect all lower derivatives. -/
theorem structure_bound {k : ℕ} {f : ℝ → E} {g : ℝ → F}
    {L : ℝ → F →L[ℝ] E} {R : ℝ → E →L[ℝ] F} {u : ℝ → E} {v : ℝ → F}
    {A B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 1/2)
    (df : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (dg : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ g t)
    (sys : ∀ t ∈ Icc (0 : ℝ) 1,
      euler k f t = u t + L t (g t) ∧ euler k g t = v t + R t (f t))
    (bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ A ∧ ‖v t‖ ≤ B ∧ ‖L t‖ ≤ a ∧ ‖R t‖ ≤ b) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ 2*(A+a*B) ∧ ‖g s‖ ≤ 2*(B+b*A) := by
  refine coupled (k := k) (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
    (rayEstimate_of_euler df ?_) (rayEstimate_of_euler dg ?_) ha hb hab
  · intro t ht
    rw [(sys t ht).1]
    exact (norm_add_le _ _).trans (add_le_add (bd t ht).1
      ((L t).le_of_opNorm_le (bd t ht).2.2.1 _))
  · intro t ht
    rw [(sys t ht).2]
    exact (norm_add_le _ _).trans (add_le_add (bd t ht).2.1
      ((R t).le_of_opNorm_le (bd t ht).2.2.2 _))

theorem radial_small {θ : ℝ → E} {ω : ℝ → F} (I : E)
    {L : ℝ → F →L[ℝ] E} {R : ℝ → E →L[ℝ] F}
    {C D r : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : 0 ≤ r) (hs : C*D*r^2 ≤ 1/2)
    (dθ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ θ t)
    (dω : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ω t)
    (sys : ∀ t ∈ Icc (0 : ℝ) 1,
      euler 0 θ t = I + L t (ω t) ∧ euler 0 ω t = R t (θ t))
    (bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖L t‖ ≤ C*r ∧ ‖R t‖ ≤ D*r) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖θ s - I‖ ≤ 2*C*D*‖I‖*r^2 ∧ ‖ω s‖ ≤ 2*D*‖I‖*r := by
  have h := structure_bound (k := 0) (f := fun t => θ t - I) (g := ω)
    (L := L) (R := R) (u := fun _ => 0) (v := fun t => R t I)
    (A := 0) (B := D*r*‖I‖) (mul_nonneg hc hr) (mul_nonneg hd hr)
    (by linarith) (fun t ht => (dθ t ht).sub_const I) dω
    (by
      intro t ht
      constructor
      · have eq := (sys t ht).1
        simp only [euler, Nat.cast_zero, zero_add, one_smul, deriv_sub_const] at eq ⊢
        rw [← add_sub_assoc, eq]
        abel
      · rw [(sys t ht).2, map_sub]
        abel)
    (fun t ht => ⟨norm_zero.le, (R t).le_of_opNorm_le (bd t ht).2 _, bd t ht⟩)
  intro s ht
  constructor
  · exact (h s ht).1.trans (le_of_eq (by ring))
  · exact (h s ht).2.trans (le_of_eq (by ring))


open scoped ContDiff Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D}

/-- Commuting one ordinary derivative through S increments the weight by one. -/
theorem differentiate_euler {f h : D → E} {k : ℕ}
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (he : ∀ x ∈ U, fderiv ℝ f x x + ((k : ℝ)+1) • f x = h x) :
    ∀ x ∈ U, fderiv ℝ (fderiv ℝ f) x x + (((k+1 : ℕ) : ℝ)+1) • fderiv ℝ f x =
      fderiv ℝ h x := by
  intro x hx
  have c := hf.contDiffAt (ho.mem_nhds hx)
  have df := c.differentiableAt (by simp)
  have ddf := ((hf.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp)
  have q : h =ᶠ[𝓝 x] fun y => fderiv ℝ f y y + ((k : ℝ)+1) • f y :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => (he y hy).symm
  rw [q.fderiv_eq]
  have d := (ddf.hasFDerivAt.clm_apply (hasFDerivAt_id x)).add
    (df.hasFDerivAt.const_smul ((k : ℝ)+1))
  rw [show fderiv ℝ (fun y => fderiv ℝ f y y + ((k : ℝ)+1) • f y) x = _ from d.fderiv]
  ext v
  simp [ContinuousLinearMap.flip_apply, add_smul]
  rw [c.isSymmSndFDerivAt (by simp) x v]
  abel


theorem restrict_euler {f h : D → E} {k : ℕ} {x : D}
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (he : ∀ y ∈ U, fderiv ℝ f y y + ((k : ℝ)+1) • f y = h y)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s : ℝ => f (s • x)) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, euler k (fun s : ℝ => f (s • x)) t = h (t • x) := by
  have d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (t • x) x) t := by
    have ds : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    exact ((hf.contDiffAt (ho.mem_nhds (hx t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ds
  refine ⟨fun t ht => (d t ht).differentiableAt, fun t ht => ?_⟩
  rw [euler, (d t ht).deriv, ← he _ (hx t ht), map_smul]

/-- Absorption for actual spatial Fréchet derivatives. No higher-order
smallness is needed, even on an open domain where global suprema may be infinite. -/
theorem jet_bound {x : D} (ho : IsOpen U) (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    {A B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 1/2) (j : ℕ) :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {f u : D → E} {g v : D → F} {k : ℕ},
    ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
    (∀ y ∈ U, fderiv ℝ f y y + ((k : ℝ)+1) • f y = u y) →
    (∀ y ∈ U, fderiv ℝ g y y + ((k : ℝ)+1) • g y = v y) →
    (∀ y ∈ U, ‖iteratedFDeriv ℝ j u y‖ ≤ A + a * ‖iteratedFDeriv ℝ j g y‖) →
    (∀ y ∈ U, ‖iteratedFDeriv ℝ j v y‖ ≤ B + b * ‖iteratedFDeriv ℝ j f y‖) →
    ‖iteratedFDeriv ℝ j f x‖ ≤ 2*(A+a*B) ∧ ‖iteratedFDeriv ℝ j g x‖ ≤ 2*(B+b*A) := by
  induction j with
  | zero =>
    intro E F _ _ _ _ f u g v k hf hg ef eg bu bv
    simp only [norm_iteratedFDeriv_zero] at bu bv ⊢
    obtain ⟨df,uf⟩ := restrict_euler ho hf ef hx
    obtain ⟨dg,vg⟩ := restrict_euler ho hg eg hx
    have H := coupled (k := k) (f := fun t : ℝ => f (t • x)) (g := fun t : ℝ => g (t • x))
      (A := A) (B := B) (fun t ht => (df t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
      (rayEstimate_of_euler df (fun t ht => by rw [uf t ht]; exact bu _ (hx t ht)))
      (rayEstimate_of_euler dg (fun t ht => by rw [vg t ht]; exact bv _ (hx t ht)))
      ha hb hab 1 (right_mem_Icc.mpr zero_le_one)
    simpa using H
  | succ j ih =>
    intro E F _ _ _ _ f u g v k hf hg ef eg bu bv
    simp only [← norm_iteratedFDeriv_fderiv] at bu bv ⊢
    exact ih (hf.fderiv_of_isOpen ho (by simp)) (hg.fderiv_of_isOpen ho (by simp))
      (differentiate_euler ho hf ef) (differentiate_euler ho hg eg) bu bv


/-- The only term involving order j of g carries the undifferentiated
operator L with coefficient one. -/
theorem product_bound {L : D → F →L[ℝ] E} {g : D → F} {a : ℝ} {x : D}
    (ho : IsOpen U) (hx : x ∈ U) (hL : ContDiffOn ℝ ∞ L U) (hg : ContDiffOn ℝ ∞ g U)
    (j : ℕ) (P Q : ℕ → ℝ) (h0 : ‖L x‖ ≤ a)
    (hp : ∀ i, 0 < i → i ≤ j → ‖iteratedFDeriv ℝ i L x‖ ≤ P i)
    (hq : ∀ i, i < j → ‖iteratedFDeriv ℝ i g x‖ ≤ Q i) :
    ‖iteratedFDeriv ℝ j (fun y => L y (g y)) x‖ ≤
      (∑ i ∈ Finset.range j, (j.choose (i+1) : ℝ) * P (i+1) * Q (j-(i+1))) +
        a * ‖iteratedFDeriv ℝ j g x‖ := by
  have H := norm_iteratedFDerivWithin_clm_apply hL hg ho.uniqueDiffOn hx (n := j) (by simp)
  have loc {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {w : D → G}
      (hw : ContDiffOn ℝ ∞ w U) (i : ℕ) :
      iteratedFDerivWithin ℝ i w U x = iteratedFDeriv ℝ i w x :=
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
      ((hw.contDiffAt (ho.mem_nhds hx)).of_le (by simp)) hx
  simp only [loc (hL.clm_apply hg), loc hL, loc hg] at H
  apply H.trans
  rw [Finset.sum_range_succ']
  apply add_le_add
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hl := hp (i+1) (by omega) (by omega)
    have hr := hq (j-(i+1)) (by omega)
    have hn := (norm_nonneg _).trans hl
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hr
      (norm_nonneg _) (by positivity)
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero,
      Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)


theorem affine_bound {L : D → F →L[ℝ] E} {g : D → F} {a : ℝ} {x : D}
    (ho : IsOpen U) (hx : x ∈ U) (hL : ContDiffOn ℝ ∞ L U) (hg : ContDiffOn ℝ ∞ g U)
    (j : ℕ) (P Q : ℕ → ℝ) (h0 : ‖L x‖ ≤ a)
    (hp : ∀ i, 0 < i → i ≤ j → ‖iteratedFDeriv ℝ i L x‖ ≤ P i)
    (hq : ∀ i, i < j → ‖iteratedFDeriv ℝ i g x‖ ≤ Q i) (c : E) :
    ‖iteratedFDeriv ℝ j (fun y => c + L y (g y)) x‖ ≤
      (‖c‖ + ∑ i ∈ Finset.range j, (j.choose (i+1) : ℝ) * P (i+1) * Q (j-(i+1))) +
        a * ‖iteratedFDeriv ℝ j g x‖ := by
  have hc : ContDiffAt ℝ j (fun _ : D => c) x := contDiffAt_const
  have hl : ContDiffAt ℝ j (fun y => L y (g y)) x :=
    ((hL.clm_apply hg).contDiffAt (ho.mem_nhds hx)).of_le (by simp)
  rw [fun_iteratedFDeriv_add_apply hc hl, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (product_bound ho hx hL hg j P Q h0 hp hq))
  by_cases hj : j = 0
  · subst j
    exact norm_iteratedFDeriv_zero.le
  · rw [iteratedFDeriv_const_of_ne hj]
    simp

/-- Uniform induction across a family of radial gauges. Positive-order
coefficient bounds may depend on all strictly lower jets of both fields.
Only the two zeroth-order coefficients enter the radius restriction. -/
theorem uniform_jets {ι : Type*} (ho : IsOpen U)
    (star : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    (f : ι → D → E) (g : ι → D → F)
    (L : ι → D → F →L[ℝ] E) (R : ι → D → E →L[ℝ] F) (c : E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 1/2)
    (sm : ∀ i, ContDiffOn ℝ ∞ (f i) U ∧ ContDiffOn ℝ ∞ (g i) U ∧
      ContDiffOn ℝ ∞ (L i) U ∧ ContDiffOn ℝ ∞ (R i) U)
    (sys : ∀ i x, x ∈ U →
      fderiv ℝ (f i) x x + f i x = c + L i x (g i x) ∧
      fderiv ℝ (g i) x x + g i x = R i x (f i x))
    (small : ∀ i x, x ∈ U → ‖L i x‖ ≤ a ∧ ‖R i x‖ ≤ b)
    (coeff : ∀ (j : ℕ) (Q : ℕ → ℝ),
      (∀ k, k < j → ∀ i x, x ∈ U →
        ‖iteratedFDeriv ℝ k (f i) x‖ ≤ Q k ∧ ‖iteratedFDeriv ℝ k (g i) x‖ ≤ Q k) →
      ∃ P : ℕ → ℝ, ∀ k, 0 < k → k ≤ j → ∀ i x, x ∈ U →
        ‖iteratedFDeriv ℝ k (L i) x‖ ≤ P k ∧ ‖iteratedFDeriv ℝ k (R i) x‖ ≤ P k) :
    ∀ j, ∃ B : ℝ, ∀ i x, x ∈ U →
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ j (g i) x‖ ≤ B := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    choose! Q hQ using ih
    obtain ⟨P,hP⟩ := coeff j Q hQ
    let Z := ∑ i ∈ Finset.range j, (j.choose (i+1) : ℝ) * P (i+1) * Q (j-(i+1))
    let A := ‖c‖ + Z
    let B := ‖(0 : F)‖ + Z
    refine ⟨max (2*(A+a*B)) (2*(B+b*A)), fun i x hx => ?_⟩
    obtain ⟨hf,hg,hL,hR⟩ := sm i
    have H := jet_bound ho (star x hx) (A := A) (B := B) ha hb hab j
      (k := 0) (u := fun y => c + L i y (g i y)) (v := fun y => 0 + R i y (f i y))
      hf hg (fun y hy => by simpa using (sys i y hy).1)
      (fun y hy => by simpa using (sys i y hy).2)
      (fun y hy => affine_bound ho hy hL hg j P Q (small i y hy).1
        (fun k hk hj => (hP k hk hj i y hy).1) (fun k hk => (hQ k hk i y hy).2) c)
      (fun y hy => affine_bound ho hy hR hf j P Q (small i y hy).2
        (fun k hk hj => (hP k hk hj i y hy).2) (fun k hk => (hQ k hk i y hy).1) 0)
    exact ⟨H.1.trans (le_max_left _ _), H.2.trans (le_max_right _ _)⟩


theorem postcompose {V K : Set E} (hv : IsOpen V) (hk : IsCompact K) (sub : K ⊆ V)
    {h : E → F} (hh : ContDiffOn ℝ ∞ h V) (Q : ℕ → ℝ) (j : ℕ) :
    ∃ B : ℝ, ∀ (U : Set D), IsOpen U → ∀ f : D → E, ContDiffOn ℝ ∞ f U →
      MapsTo f U K → ∀ x ∈ U, (∀ i, i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ Q i) →
      ‖iteratedFDeriv ℝ j (h ∘ f) x‖ ≤ B := by
  have bounded (i : ℕ) := hk.exists_bound_of_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (m := i) (by simp) hv.uniqueDiffOn).mono sub)
  choose C hc using bounded
  obtain ⟨A,ha⟩ := ((finite_Iic j).image C).bddAbove
  obtain ⟨M,hm⟩ := ((finite_Iic j).image Q).bddAbove
  refine ⟨j.factorial * A * (max 1 M)^j, fun U hu f hf hmap x hx hQ => ?_⟩
  have hV : MapsTo f U V := fun _ hy => sub (hmap hy)
  have comp := hh.comp hf hV
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu.uniqueDiffOn
    ((comp.contDiffAt (hu.mem_nhds hx)).of_le (by simp)) hx]
  apply norm_iteratedFDerivWithin_comp_le hh hf (by simp) hv.uniqueDiffOn hu.uniqueDiffOn hV hx
  · intro i hi
    exact (hc i _ (hmap hx)).trans (ha (mem_image_of_mem C hi))
  · intro i hi hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu.uniqueDiffOn
      ((hf.contDiffAt (hu.mem_nhds hx)).of_le (by simp)) hx]
    have he : Q i ≤ M := hm (mem_image_of_mem Q hj)
    exact (hQ i hj).trans ((he.trans (le_max_right _ _)).trans (by
      simpa using pow_le_pow_right₀ (le_max_left (1 : ℝ) M) hi))

open scoped Matrix.Norms.Operator Matrix

open _root_.IndexGeometry.GEO12.NormalBounds SmoothManifolds.ModelData
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

theorem entries {n : ℕ} {V K : Set (Mat n)} (hv : IsOpen V) (hk : IsCompact K) (sub : K ⊆ V)
    {h : Mat n → Mat n} (hh : ContDiffOn ℝ ∞ h V) (Q : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, ∀ (U : Set (Euclidean n)), IsOpen U → ∀ f : Euclidean n → Mat n,
      ContDiffOn ℝ ∞ f U → MapsTo f U K →
      (∀ i x, x ∈ U → ‖iteratedFDeriv ℝ i f x‖ ≤ Q i) → Controlled U B (h ∘ f) := by
  let e (p : Fin n × Fin n) := LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ p.1 p.2)
  have he (p : Fin n × Fin n) : ContDiffOn ℝ ∞ ((e p) ∘ h) V :=
    (e p).contDiff.comp_contDiffOn hh
  choose C hC using fun j p => postcompose (D := Euclidean n) hv hk sub (he p) Q j
  have bb (j : ℕ) := (finite_range (C j)).bddAbove
  choose B hB using bb
  refine ⟨B, fun U hu f hf hm hQ i j => ?_⟩
  have hV : MapsTo f U V := fun _ hy => sub (hm hy)
  exact ⟨(he (i,j)).comp hf hV, fun k x hx =>
    (hC k (i,j) U hu f hf hm x hx (fun l _ => hQ l x hx)).trans
      (hB k (mem_range_self (i,j)))⟩

def gram {n : ℕ} (a : Mat n) := aᵀ * a

/-- A single neighborhood of the identity suffices for all derivative orders
of both the metric and its inverse, also in dimension zero. -/
theorem gram_control (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : ℕ → ℝ, ∃ B : ℕ → ℝ,
    ∀ (U : Set (Euclidean n)), IsOpen U → ∀ f : Euclidean n → Mat n,
      ContDiffOn ℝ ∞ f U → (∀ x ∈ U, ‖f x - 1‖ ≤ δ) →
      (∀ i x, x ∈ U → ‖iteratedFDeriv ℝ i f x‖ ≤ Q i) →
      Controlled U B (gram ∘ f) ∧ Controlled U B (fun x => (gram (f x))⁻¹) := by
  have ht : ContDiff ℝ ∞ (fun a : Mat n => aᵀ) :=
    (LinearMap.toContinuousLinearMap
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap).contDiff
  have hg : ContDiff ℝ ∞ (gram (n := n)) := ht.mul contDiff_id
  let V := {a : Mat n | IsUnit (gram a)}
  have hv : IsOpen V := Units.isOpen.preimage hg.continuous
  have hi : (1 : Mat n) ∈ V := by simp [V, gram]
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds hi)
  refine ⟨δ,hδ,fun Q => ?_⟩
  have hinv : ContDiffOn ℝ ∞ (fun a : Mat n => (gram a)⁻¹) V := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    intro a ha
    have ha' : IsUnit (gram a) := ha
    have ci : ContDiffAt ℝ ∞ Ring.inverse (gram a) := contDiffAt_ringInverse ℝ ha'.unit
    exact (ci.comp a hg.contDiffAt).contDiffWithinAt
  obtain ⟨A,hA⟩ := entries hv (isCompact_closedBall _ _) hs hg.contDiffOn Q
  obtain ⟨B,hB⟩ := entries hv (isCompact_closedBall _ _) hs hinv Q
  refine ⟨fun i => max (A i) (B i), fun U hu f hf hm hQ => ?_⟩
  have maps : MapsTo f U (Metric.closedBall 1 δ) := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hm x hx
  constructor
  · intro i j
    obtain ⟨h,d⟩ := hA U hu f hf maps hQ i j
    exact ⟨h,fun k x hx => (d k x hx).trans (le_max_left _ _)⟩
  · intro i j
    obtain ⟨h,d⟩ := hB U hu f hf maps hQ i j
    exact ⟨h,fun k x hx => (d k x hx).trans (le_max_right _ _)⟩


abbrev Operators (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := X →L[ℝ] Y

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
/-- Analytic portion of the normal chart estimate. The radius is fixed
before the family and the positive-order coefficient estimates are given. -/
theorem radial_control (n : ℕ) {ρ C H : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ C) (hh : 0 ≤ H) :
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧
    ∀ {ι : Type*} {U : Set (Euclidean n)}, IsOpen U →
    (∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) →
    ∀ (θ : ι → Euclidean n → Mat n) (conn : ι → Euclidean n → F)
      (L : ι → Euclidean n → Operators F (Mat n)) (R : ι → Euclidean n → Operators (Mat n) F),
    (∀ i, ContDiffOn ℝ ∞ (θ i) U ∧ ContDiffOn ℝ ∞ (conn i) U ∧
      ContDiffOn ℝ ∞ (L i) U ∧ ContDiffOn ℝ ∞ (R i) U) →
    (∀ i x, x ∈ U →
      fderiv ℝ (θ i) x x + θ i x = 1 + L i x (conn i x) ∧
      fderiv ℝ (conn i) x x + conn i x = R i x (θ i x)) →
    (∀ i x, x ∈ U → ‖L i x‖ ≤ C*r ∧ ‖R i x‖ ≤ H*r) →
    (∀ (j : ℕ) (Q : ℕ → ℝ),
      (∀ k, k < j → ∀ i x, x ∈ U →
        ‖iteratedFDeriv ℝ k (θ i) x‖ ≤ Q k ∧ ‖iteratedFDeriv ℝ k (conn i) x‖ ≤ Q k) →
      ∃ P : ℕ → ℝ, ∀ k, 0 < k → k ≤ j → ∀ i x, x ∈ U →
        ‖iteratedFDeriv ℝ k (L i) x‖ ≤ P k ∧ ‖iteratedFDeriv ℝ k (R i) x‖ ≤ P k) →
    ∃ B : ℕ → ℝ, ∀ i, Controlled U B (gram ∘ θ i) ∧
      Controlled U B (fun x => (gram (θ i x))⁻¹) := by
  obtain ⟨δ,hδ,hgram⟩ := gram_control n
  have small (a ε : ℝ) (hε : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, a*t^2 < ε := by
    have h : Continuous (fun t : ℝ => a*t^2) := by fun_prop
    exact (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using hε))
  obtain ⟨r,hr,hlt,hs,hd⟩ := (Filter.eventually_mem_set.mpr
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)) |>.and
    ((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds |>.and
    ((small (C*H) (1/2) (by norm_num)).and (small (2*C*H*‖(1 : Mat n)‖) δ hδ)))).exists
  change 0 < r at hr
  refine ⟨r,hr,hlt,?_⟩
  intro ι U ho star θ conn L R sm sys bd coeff
  choose Q hQ using uniform_jets ho star θ conn L R 1
    (mul_nonneg hc hr.le) (mul_nonneg hh hr.le) (by linarith) sm sys bd coeff
  obtain ⟨B,hB⟩ := hgram Q
  refine ⟨B,fun i => hB U ho (θ i) (sm i).1 ?_ (fun k x hx => (hQ k i x hx).1)⟩
  intro x hx
  obtain ⟨dθ,eθ⟩ := restrict_euler (k := 0) (x := x)
    (h := fun y => 1 + L i y (conn i y)) ho (sm i).1
    (fun y hy => by simpa using (sys i y hy).1) (star x hx)
  obtain ⟨dconn,econn⟩ := restrict_euler (k := 0) (x := x)
    (h := fun y => R i y (θ i y)) ho (sm i).2.1
    (fun y hy => by simpa using (sys i y hy).2) (star x hx)
  have h := radial_small (L := fun t : ℝ => L i (t • x)) (R := fun t : ℝ => R i (t • x))
    1 hc hh hr.le hs.le dθ dconn (fun t ht => ⟨eθ t ht,econn t ht⟩)
    (fun t ht => bd i _ (star x hx t ht)) 1 (right_mem_Icc.mpr zero_le_one)
  simpa using h.1.trans hd.le


open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ExponentialData P202.LeviCivitaData P202.MetricData
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_norm_formula)
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}

def disk (n : ℕ) (r : ℝ) : Set (Euclidean n) := {x | Real.sqrt (∑ i, x i ^ 2) < r}

theorem disk_eq (g : P202.MetricData.RiemannianMetric S) (p : X)
    (e : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (he : IsOrthonormalCoordinates g p e)
    (r : ℝ) : {x | tangentNorm g p (e.symm x) < r} = disk n r := by
  ext x
  simp [disk,orthonormal_norm_formula g p e he]

theorem disk_open (n : ℕ) (r : ℝ) : IsOpen (disk n r) :=
  isOpen_lt (Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).pow 2))) continuous_const

theorem disk_star {r : ℝ} (x : Euclidean n) (hx : x ∈ disk n r)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ disk n r := by
  apply lt_of_le_of_lt (Real.sqrt_le_sqrt _) hx
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)

theorem controlled_congr {U : Set (Euclidean n)} {B : ℕ → ℝ}
    {a b : Euclidean n → Mat n} (ho : IsOpen U) (he : EqOn a b U)
    (hb : Controlled U B b) : Controlled U B a := by
  intro i j
  have h : EqOn (fun x => a x i j) (fun x => b x i j) U := fun x hx => congrArg (fun m : Mat n => m i j) (he hx)
  refine ⟨(hb i j).1.congr h,fun k x hx => ?_⟩
  have eq := Filter.eventuallyEq_of_mem (ho.mem_nhds hx) h
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (hb i j).2 k x hx

theorem orthonormal_pair (g : P202.MetricData.RiemannianMetric S) (p : X)
    (e : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (he : IsOrthonormalCoordinates g p e)
    (v w : TangentSpace S p) : P202.MetricData.pairing g p v w = ∑ i, e v i * e w i := by
  have h := P202.Geometry.SmoothMetrics.bilinear_coordinates e (g.form p) v w
  simp_rw [show ∀ i j, g.form p (e.symm (Pi.single i 1)) (e.symm (Pi.single j 1)) =
    if i = j then 1 else 0 from he] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h

/-- Columns of the coframe are the coordinates of the chart basis in
an orthonormal frame at the chart point. -/
theorem coefficients_gram (g : P202.MetricData.RiemannianMetric S)
    (c : ModelChart n .euclidean X) (hc : c ∈ S.smoothStructure.val) (x : Euclidean n)
    (e : TangentSpace S (c.symm ⟨x, by simp [modelSet]⟩) ≃ₗ[ℝ] Euclidean n)
    (he : IsOrthonormalCoordinates g _ e) :
    coefficients g c hc x = gram (n := n) (fun i j =>
      e (coordinateVector ⟨c,hc⟩ j (c.symm ⟨x, by simp [modelSet]⟩)) i) := by
  let p := c.symm ⟨x, by simp [modelSet]⟩
  ext i j
  exact orthonormal_pair g p e he (coordinateVector ⟨c,hc⟩ i p) (coordinateVector ⟨c,hc⟩ j p)


section Families
variable {ι : Type*} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform bounds through a finite order on a family of smooth functions. -/
structure JetFamily (U : Set D) (j : ℕ) (f : ι → D → E) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) U
  bound : ∀ k, k ≤ j → ∃ b : ℝ, ∀ i x, x ∈ U → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ b

namespace JetFamily
variable {j : ℕ} {f : ι → D → E} {g : ι → D → F}

theorem linear (hf : JetFamily U j f) (ho : IsOpen U) (L : E →L[ℝ] F) :
    JetFamily U j (fun i x => L (f i x)) := by
  refine ⟨fun i => L.contDiff.comp_contDiffOn (hf.smooth i), fun k hk => ?_⟩
  obtain ⟨B,hB⟩ := hf.bound k hk
  exact ⟨‖L‖ * B,fun i x hx =>
    (L.norm_iteratedFDeriv_comp_left (n := k)
      ((hf.smooth i).contDiffAt (ho.mem_nhds hx)) (by simp)).trans
      (mul_le_mul_of_nonneg_left (hB i x hx) (norm_nonneg _))⟩

theorem apply {L : ι → D → F →L[ℝ] G} (hL : JetFamily U j (E := F →L[ℝ] G) L) (hg : JetFamily U j g)
    (ho : IsOpen U) : JetFamily U j (fun i x => L i x (g i x)) := by
  refine ⟨fun i => (hL.smooth i).clm_apply (hg.smooth i), fun k hk => ?_⟩
  choose! P hp using hL.bound
  choose! Q hq using hg.bound
  refine ⟨(∑ l ∈ Finset.range k, (k.choose (l+1) : ℝ) * P (l+1) * Q (k-(l+1))) +
    |P 0| * Q k,fun i x hx => ?_⟩
  have h0 := hp 0 (Nat.zero_le _) i x hx
  rw [norm_iteratedFDeriv_zero] at h0
  exact (product_bound ho hx (hL.smooth i) (hg.smooth i) k P Q (h0.trans (le_abs_self _))
    (fun l _ hl => hp l (hl.trans hk) i x hx) (fun l hl => hq l (hl.le.trans hk) i x hx)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq k hk i x hx) (abs_nonneg _)))

theorem bilinear (hf : JetFamily U j f) (hg : JetFamily U j g) (ho : IsOpen U)
    (L : E →L[ℝ] F →L[ℝ] G) : JetFamily U j (fun i x => L (f i x) (g i x)) :=
  (hf.linear ho L).apply hg ho

theorem add {u : ι → D → E} (hf : JetFamily U j f) (hu : JetFamily U j u) (ho : IsOpen U) :
    JetFamily U j (fun i x => f i x + u i x) := by
  refine ⟨fun i => (hf.smooth i).add (hu.smooth i), fun k hk => ?_⟩
  obtain ⟨A,hA⟩ := hf.bound k hk
  obtain ⟨B,hB⟩ := hu.bound k hk
  refine ⟨A+B,fun i x hx => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (i := k)
    (((hf.smooth i).contDiffAt (ho.mem_nhds hx)).of_le (by simp))
    (((hu.smooth i).contDiffAt (ho.mem_nhds hx)).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hA i x hx) (hB i x hx))

theorem of_derivative {v : ι → D → D →L[ℝ] E}
    (hv : JetFamily U j v) (ho : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (B : ℝ) (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ B)
    (he : ∀ i x, x ∈ U → fderiv ℝ (f i) x = v i x) : JetFamily U (j+1) f := by
  refine ⟨hf, fun k hk => ?_⟩
  cases k with
  | zero => exact ⟨B,fun i x hx => by rw [norm_iteratedFDeriv_zero]; exact hb i x hx⟩
  | succ l =>
    obtain ⟨A,hA⟩ := hv.bound l (by omega)
    refine ⟨A,fun i x hx => ?_⟩
    have eq : fderiv ℝ (f i) =ᶠ[𝓝 x] v i :=
      Filter.eventuallyEq_of_mem (ho.mem_nhds hx) (he i)
    rw [← norm_iteratedFDeriv_fderiv, (eq.iteratedFDeriv ℝ l).eq_of_nhds]
    exact hA i x hx
end JetFamily

def continuousBilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (b : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

end Families


section Contractions
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def continuousTrilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (b : E → F → G → H)
    (h₁ : ∀ x y u v, b (x+y) u v = b x u v + b y u v)
    (s₁ : ∀ (c : ℝ) x u v, b (c • x) u v = c • b x u v)
    (h₂ : ∀ x u w v, b x (u+w) v = b x u v + b x w v)
    (s₂ : ∀ (c : ℝ) x u v, b x (c • u) v = c • b x u v)
    (h₃ : ∀ x u v w, b x u (v+w) = b x u v + b x u w)
    (s₃ : ∀ (c : ℝ) x u v, b x u (c • v) = c • b x u v) :
    E →L[ℝ] F →L[ℝ] G →L[ℝ] H :=
  continuousBilinear (LinearMap.mk₂ ℝ (fun x u =>
    LinearMap.toContinuousLinearMap (show G →ₗ[ℝ] H from
      ⟨⟨b x u, h₃ x u⟩,fun c => s₃ c x u⟩))
    (fun x y u => ContinuousLinearMap.ext (h₁ x y u))
    (fun c x u => ContinuousLinearMap.ext (s₁ c x u))
    (fun x u w => ContinuousLinearMap.ext (h₂ x u w))
    (fun c x u => ContinuousLinearMap.ext (s₂ c x u)))

abbrev ConnectionArray (n : ℕ) := Fin n → Mat n
abbrev Components (n m : ℕ) := (Fin (4+m) → Fin n) → ℝ

/-- Inserting a coordinate vector in the leading covariant derivative slot. -/
def insertDirection (n m : ℕ) :
    Operators (Mat n) (Operators (Components n (m+1)) (Operators (Euclidean n) (Components n m))) :=
  continuousTrilinear
    (fun θ q v I => ∑ i, ∑ a, v i * θ a i * q (Fin.cons a I))
    (by intros; ext; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])
    (by intros; ext; simp [add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])

/-- Sum of connection actions on the slots of a lowered curvature derivative. -/
def rotateSlots (n m : ℕ) :
    Operators (ConnectionArray n) (Operators (Components n m) (Operators (Euclidean n) (Components n m))) :=
  continuousTrilinear
    (fun w q v I => ∑ i, ∑ l, ∑ a, v i * w i a (I l) * q (Function.update I l a))
    (by intros; ext; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_assoc])
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_assoc])
    (by intros; ext; simp [add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])

/-- Connection term in the contracted first structure equation. -/
def actRadial (n : ℕ) : Operators (Euclidean n) (Operators (ConnectionArray n) (Mat n)) :=
  continuousBilinear (LinearMap.mk₂ ℝ
    (fun x w a i => ∑ b, x b * w i a b)
    (by intros; ext; simp [add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_assoc])
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm]))

/-- R(x,θ_i) in an orthonormal frame, with the output index last in q. -/
def radialCurvature (n : ℕ) :
    Operators (Euclidean n) (Operators (Components n 0) (Operators (Mat n) (ConnectionArray n))) :=
  continuousTrilinear
    (fun x q θ i l k => ∑ a, ∑ b, x a * θ b i * q ![a,b,k,l])
    (by intros; ext; simp [add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc])
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_assoc])
    (by intros; ext; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_assoc])

end Contractions


theorem disk_norm {r : ℝ} {x : Euclidean n} (hx : x ∈ disk n r) : ‖x‖ ≤ r := by
  have h : Real.sqrt (∑ i, x i ^ 2) < r := hx
  refine (pi_norm_le_iff_of_nonneg ((Real.sqrt_nonneg _).trans h.le)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i))).trans h.le

theorem disk_mono {r ρ : ℝ} (hr : r ≤ ρ) : disk n r ⊆ disk n ρ :=
  fun _ hx => lt_of_lt_of_le hx hr

/-- Component form of the two radial equations and of the covariant derivative.
No bounds on ordinary derivatives are included. -/
structure RadialSystem (n : ℕ) (ρ : ℝ) (K : ℕ → ℝ) where
  θ : Euclidean n → Mat n
  w : Euclidean n → ConnectionArray n
  q : ∀ m, Euclidean n → Components n m
  smoothθ : ContDiffOn ℝ ∞ θ (disk n ρ)
  smoothW : ContDiffOn ℝ ∞ w (disk n ρ)
  smoothQ : ∀ m, ContDiffOn ℝ ∞ (q m) (disk n ρ)
  bound : ∀ m x, x ∈ disk n ρ → ∀ I, |q m x I| ≤ K m
  covariant : ∀ m x, x ∈ disk n ρ → fderiv ℝ (q m) x =
    insertDirection n m (θ x) (q (m+1) x) + rotateSlots n m (w x) (q m x)
  torsion : ∀ x ∈ disk n ρ, fderiv ℝ θ x x + θ x = 1 + actRadial n x (w x)
  curvature : ∀ x ∈ disk n ρ, fderiv ℝ w x x + w x = radialCurvature n x (q 0 x) (θ x)

namespace RadialSystem
variable {ρ r : ℝ} {K : ℕ → ℝ}

theorem norm_q (z : RadialSystem n ρ K) (m : ℕ) (x : Euclidean n) (hx : x ∈ disk n ρ) :
    ‖z.q m x‖ ≤ |K m| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro I
  rw [Real.norm_eq_abs]
  exact (z.bound m x hx I).trans (le_abs_self _)

/-- A derivative of q uses only lower ordinary derivatives of θ and w.
The induction quantifies over every covariant order m. -/
theorem components (hr : r ≤ ρ) (j : ℕ) (Q : ℕ → ℝ)
    (lower : ∀ k, k < j → ∀ (z : RadialSystem n ρ K) x, x ∈ disk n r →
      ‖iteratedFDeriv ℝ k z.θ x‖ ≤ Q k ∧ ‖iteratedFDeriv ℝ k z.w x‖ ≤ Q k) :
    ∀ m, JetFamily (disk n r) j (fun z : RadialSystem n ρ K => z.q m) := by
  have sub : disk n r ⊆ disk n ρ := disk_mono hr
  induction j with
  | zero =>
    intro m
    refine ⟨fun z => (z.smoothQ m).mono sub, fun k hk => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact ⟨|K m|,fun z x hx => by rw [norm_iteratedFDeriv_zero]; exact z.norm_q m x (sub hx)⟩
  | succ j ih =>
    have h := ih (fun k hk => lower k (Nat.lt_succ_of_lt hk))
    have ht : JetFamily (disk n r) j (fun z : RadialSystem n ρ K => z.θ) :=
      ⟨fun z => z.smoothθ.mono sub, fun k hk =>
        ⟨Q k,fun z x hx => (lower k (Nat.lt_succ_of_le hk) z x hx).1⟩⟩
    have hw : JetFamily (disk n r) j (fun z : RadialSystem n ρ K => z.w) :=
      ⟨fun z => z.smoothW.mono sub, fun k hk =>
        ⟨Q k,fun z x hx => (lower k (Nat.lt_succ_of_le hk) z x hx).2⟩⟩
    intro m
    have ho := disk_open n r
    exact JetFamily.of_derivative
      ((ht.bilinear (h (m+1)) ho (insertDirection n m)).add
        (hw.bilinear (h m) ho (rotateSlots n m)) ho) ho
      (fun z => (z.smoothQ m).mono sub) |K m| (fun z x hx => z.norm_q m x (sub hx))
      (fun z x hx => z.covariant m x (sub hx))

theorem position (j : ℕ) : JetFamily (disk n r) j (fun (_ : RadialSystem n ρ K) x => x) := by
  refine ⟨fun _ => contDiffOn_id,fun k _ => ?_⟩
  have hc := (contDiff_id : ContDiff ℝ ∞ (id : Euclidean n → Euclidean n)).continuous_iteratedFDeriv
    (m := k) (by simp)
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : Euclidean n) r).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨b,fun _ x hx => hb x (by simpa [Metric.mem_closedBall] using disk_norm hx)⟩


theorem coefficient_jets (hr : r ≤ ρ) (j : ℕ) (Q : ℕ → ℝ)
    (lower : ∀ k, k < j → ∀ (z : RadialSystem n ρ K) x, x ∈ disk n r →
      ‖iteratedFDeriv ℝ k z.θ x‖ ≤ Q k ∧ ‖iteratedFDeriv ℝ k z.w x‖ ≤ Q k) :
    ∃ P : ℕ → ℝ, ∀ k, 0 < k → k ≤ j → ∀ (z : RadialSystem n ρ K) x, x ∈ disk n r →
      ‖iteratedFDeriv ℝ k (actRadial n) x‖ ≤ P k ∧
      ‖iteratedFDeriv ℝ k (fun y => radialCurvature n y (z.q 0 y)) x‖ ≤ P k := by
  have ho := disk_open n r
  have hp := position (n := n) (r := r) (ρ := ρ) (K := K) j
  have hL := hp.linear ho (actRadial n)
  have hR := hp.bilinear (components hr j Q lower 0) ho (radialCurvature n)
  choose! A hA using hL.bound
  choose! B hB using hR.bound
  exact ⟨fun k => max (A k) (B k),fun k _ hk z x hx =>
    ⟨(hA k hk z x hx).trans (le_max_left _ _), (hB k hk z x hx).trans (le_max_right _ _)⟩⟩

theorem control (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (K : ℕ → ℝ) :
    ∃ (r : ℝ) (B : ℕ → ℝ), 0 < r ∧ r < ρ ∧ ∀ z : RadialSystem n ρ K,
      Controlled (disk n r) B (gram ∘ z.θ) ∧
      Controlled (disk n r) B (fun x => (gram (z.θ x))⁻¹) := by
  obtain ⟨r,hr,hlt,h⟩ := radial_control (F := ConnectionArray n) n hρ
    (norm_nonneg (actRadial n)) (mul_nonneg (norm_nonneg (radialCurvature n)) (abs_nonneg (K 0)))
  have sub : disk n r ⊆ disk n ρ := disk_mono hlt.le
  have sm (z : RadialSystem n ρ K) :
      ContDiffOn ℝ ∞ (fun x => radialCurvature n x (z.q 0 x)) (disk n r) :=
    (radialCurvature n).contDiff.contDiffOn.clm_apply ((z.smoothQ 0).mono sub)
  have bd (z : RadialSystem n ρ K) (x : Euclidean n) (hx : x ∈ disk n r) :
      ‖actRadial n x‖ ≤ ‖actRadial n‖ * r ∧
      ‖radialCurvature n x (z.q 0 x)‖ ≤ ‖radialCurvature n‖ * |K 0| * r := by
    have hxr := disk_norm hx
    constructor
    · exact ((actRadial n).le_opNorm x).trans (mul_le_mul_of_nonneg_left hxr (norm_nonneg _))
    · refine ((radialCurvature n x).le_opNorm _).trans ?_
      rw [mul_right_comm ‖radialCurvature n‖]
      exact mul_le_mul (((radialCurvature n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_left hxr (norm_nonneg _))) (z.norm_q 0 x (sub hx))
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) hr.le)
  obtain ⟨B,hB⟩ := h (disk_open n r) disk_star θ w (fun _ => actRadial n)
    (fun z x => radialCurvature n x (z.q 0 x))
    (fun z => ⟨z.smoothθ.mono sub,z.smoothW.mono sub,(actRadial n).contDiff.contDiffOn,sm z⟩)
    (fun z x hx => ⟨z.torsion x (sub hx),z.curvature x (sub hx)⟩)
    bd (coefficient_jets hlt.le)
  exact ⟨r,B,hr,hlt,hB⟩

end RadialSystem
end IndexGeometry.GEO12.Support.NormalBounds
noncomputable section
open P202.ConnectionData P202.CurvatureData
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.Geometry.ConnectionForms (scalarDerivative_global section_add_apply section_smul_apply)
open Function
namespace IndexGeometry.GEO12.Support.NormalBounds
open _root_.IndexGeometry.GEO12.NormalBounds
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

section Algebra
variable {l : ℕ} {A B : Type} [AddCommMonoid A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
abbrev TensorR (l : ℕ) (A B : Type) [AddCommMonoid A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] := MultilinearMap ℝ (fun _ : Fin l => A) B
variable (C : A →ₗ[ℝ] A →ₗ[ℝ] A) (D : A →ₗ[ℝ] B →ₗ[ℝ] B) (T : TensorR l A B)

def onSlot (i : Fin l) (Y : A) : TensorR l A B :=
  T.compLinearMap (update (fun _ => LinearMap.id) i (C Y))

theorem onSlot_apply (i : Fin l) (Y : A) (V : Fin l → A) :
    onSlot C T i Y V = T (update V i (C Y (V i))) := by
  unfold onSlot
  rw [MultilinearMap.compLinearMap_apply]
  congr 1
  funext j
  by_cases he : j = i
  · subst j; simp
  · simp [he]

def differentiateTensor (Y : A) : TensorR l A B :=
  (D Y).compMultilinearMap T - ∑ i, onSlot C T i Y

theorem differentiateTensor_apply (Y : A) (V : Fin l → A) :
    differentiateTensor C D T Y V =
      D Y (T V) - ∑ i, T (update V i (C Y (V i))) := by
  simp only [differentiateTensor, sub_apply, sum_apply,
    LinearMap.compMultilinearMap_apply, onSlot_apply]

def tensorDirection : A →ₗ[ℝ] TensorR l A B where
  toFun := differentiateTensor C D T
  map_add' := by
    intro Y Z
    apply MultilinearMap.ext
    intro V
    simp only [add_apply, differentiateTensor_apply, map_add,
      LinearMap.add_apply, MultilinearMap.map_update_add, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c Y
    apply MultilinearMap.ext
    intro V
    simp only [smul_apply, differentiateTensor_apply, map_smul,
      LinearMap.smul_apply, MultilinearMap.map_update_smul, Finset.smul_sum,
      RingHom.id_apply, smul_sub]
end Algebra

abbrev FieldTensor (S : SmoothManifold n .euclidean X) (l : ℕ) :=
  TensorR l (P202.ConnectionData.Field S) (GlobalSmooth S)

def fieldAct (S : SmoothManifold n .euclidean X) :
    P202.ConnectionData.Field S →ₗ[ℝ] GlobalSmooth S →ₗ[ℝ] GlobalSmooth S where
  toFun Y := (act S Y).toLinearMap
  map_add' := by
    intro Y Z
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext p
    change (act S (Y + Z) f).val p = (act S Y f).val p + (act S Z f).val p
    rw [← scalarDerivative_global, ← scalarDerivative_global, ← scalarDerivative_global,
        section_add_apply, map_add]
  map_smul' := by
    intro c Y
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext p
    change (act S (c • Y) f).val p = c • (act S Y f).val p
    rw [← scalarDerivative_global, ← scalarDerivative_global, section_smul_apply, map_smul]

variable (C : Connection (tangentBundle S))

variable (g : P202.MetricData.RiemannianMetric S) (T : CurvatureTensor S)

def curvatureFields (V : Fin 4 → P202.ConnectionData.Field S) : GlobalSmooth S :=
  P202.Geometry.LeviCivita.fieldPairing g
    ⟨_,T.smooth (V 0) (V 1) (V 2)⟩ (V 3)

def curvatureTensorFields : FieldTensor S 4 :=
  MultilinearMap.mk' (curvatureFields g T)
    (by
      intro V i Y Z
      apply Subtype.ext
      funext p
      simp only [curvatureFields, P202.Geometry.LeviCivita.fieldPairing_apply, Subalgebra.coe_add, Pi.add_apply]
      fin_cases i <;> simp [P202.MetricData.pairing])
    (by
      intro V i c Y
      apply Subtype.ext
      funext p
      simp only [curvatureFields, P202.Geometry.LeviCivita.fieldPairing_apply, Subalgebra.coe_smul, Pi.smul_apply]
      fin_cases i <;> simp [P202.MetricData.pairing])

def globalJet : (m : ℕ) → FieldTensor S (4+m)
  | 0 => curvatureTensorFields g T
  | m+1 => LinearMap.uncurryLeft (M := fun _ : Fin (4+m+1) => P202.ConnectionData.Field S)
      (tensorDirection C.cov (fieldAct S) (globalJet m))

theorem globalJet_apply (m : ℕ) (V : Fin (4+m) → P202.ConnectionData.Field S) (p : X) :
    (globalJet C g T m V).val p = curvatureJet g C T m V p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    let W : Fin (4+m) → P202.ConnectionData.Field S := fun i => V i.succ
    rw [curvatureJet,globalJet]
    change (differentiateTensor C.cov (fieldAct S) (globalJet C g T m) (V 0) W).val p = _
    rw [differentiateTensor_apply]
    let ev : GlobalSmooth S →ₗ[ℝ] ℝ := ⟨⟨fun f => f.val p,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change ev (act S (V 0) (globalJet C g T m W) - ∑ i, globalJet C g T m (update W i (C.cov (V 0) (W i)))) = _
    rw [map_sub,map_sum]
    congr 1
    · have eq : (globalJet C g T m W).val = curvatureJet g C T m W :=
        funext (fun q => ih W q)
      rw [← eq, scalarDerivative_global]
      rfl
    · exact Finset.sum_congr rfl (fun i _ => ih _ p)

open P202.MetricData (tangentNorm)

/-- Only one slot changes in the frame derivative formula. Scaling a field
vanishing at p costs nothing in the intrinsic bound, so its contribution is zero. -/
theorem jet_slot_congr {K : ℕ → ℝ} (hb : CurvatureBounds g C T K)
    (m : ℕ) (V : Fin (4+m) → P202.ConnectionData.Field S) (l : Fin (4+m)) (p : X)
    (hv : ∀ i, tangentNorm g p ((V i).val p) ≤ 1)
    (Y Z : P202.ConnectionData.Field S) (he : Y.val p = Z.val p) :
    curvatureJet g C T m (update V l Y) p = curvatureJet g C T m (update V l Z) p := by
  let W := Y + (-1 : ℝ) • Z
  have hw : W.val p = 0 := by
    rw [show W = Y + (-1 : ℝ) • Z from rfl, section_add_apply, section_smul_apply, he,
      neg_one_smul,add_neg_cancel]
  let A := globalJet C g T m
  have h (c : ℝ) : |c * (A (update V l W)).val p| ≤ K m := by
    have u := hb m (update V l (c • W)) p (by
      intro i
      by_cases hi : i = l
      · subst i
        rw [update_self, section_smul_apply, hw, smul_zero,
          P202.Geometry.SmoothMetrics.tangentNorm_zero]
        exact zero_le_one
      · rw [update_of_ne hi]
        exact hv i)
    rw [← globalJet_apply, MultilinearMap.map_update_smul] at u
    exact u
  have hz : (A (update V l W)).val p = 0 := by
    by_contra hn
    have a := h ((|K m|+1) / (A (update V l W)).val p)
    rw [div_mul_cancel₀ _ hn, abs_of_pos (by positivity)] at a
    linarith [le_abs_self (K m)]
  rw [show W = Y + (-1 : ℝ) • Z from rfl, MultilinearMap.map_update_add,
    MultilinearMap.map_update_smul] at hz
  change (A (update V l Y)).val p + (-1 : ℝ) * (A (update V l Z)).val p = 0 at hz
  rw [← globalJet_apply, ← globalJet_apply]
  change (A (update V l Y)).val p = (A (update V l Z)).val p
  linarith
end IndexGeometry.GEO12.Support.NormalBounds
noncomputable section
open P202.ConnectionData P202.CurvatureData
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.Geometry.ConnectionForms (scalarDerivative_global section_add_apply section_smul_apply)
open Function
namespace IndexGeometry.GEO12.Support.NormalBounds
open _root_.IndexGeometry.GEO12.NormalBounds
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

open P202.MetricData (tangentNorm)
variable (C : Connection (tangentBundle S)) (g : P202.MetricData.RiemannianMetric S)
    (T : CurvatureTensor S) {K : ℕ → ℝ}

theorem expand_slot (hb : CurvatureBounds g C T K)
    (m : ℕ) (V : Fin (4+m) → P202.ConnectionData.Field S) (l : Fin (4+m)) (p : X)
    (hv : ∀ i, tangentNorm g p ((V i).val p) ≤ 1)
    (Y : P202.ConnectionData.Field S) (Z : Fin n → P202.ConnectionData.Field S) (a : Euclidean n)
    (he : Y.val p = ∑ i, a i • (Z i).val p) :
    curvatureJet g C T m (update V l Y) p =
      ∑ i, a i * curvatureJet g C T m (update V l (Z i)) p := by
  let ev : P202.ConnectionData.Field S →ₗ[ℝ] TangentSpace S p :=
    ⟨⟨fun f => f.val p,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have e : Y.val p = ev (∑ i, a i • Z i) := by
    rw [map_sum]
    simp only [map_smul]
    exact he
  rw [jet_slot_congr C g T hb m V l p hv Y (∑ i, a i • Z i) e]
  let e' : GlobalSmooth S →ₗ[ℝ] ℝ := ⟨⟨fun f => f.val p,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let L := e'.comp ((globalJet C g T m).toLinearMap V l)
  have h (W : P202.ConnectionData.Field S) :
      curvatureJet g C T m (update V l W) p = L W := (globalJet_apply C g T m _ p).symm
  simp only [h, map_sum, map_smul, smul_eq_mul]

theorem frame_derivative (hb : CurvatureBounds g C T K)
    (m : ℕ) (V : Fin (4+m) → P202.ConnectionData.Field S) (p : X)
    (hv : ∀ i, tangentNorm g p ((V i).val p) ≤ 1)
    (Y : P202.ConnectionData.Field S) (Z : Fin n → P202.ConnectionData.Field S)
    (a : Euclidean n) (b : Fin (4+m) → Euclidean n)
    (he : Y.val p = ∑ i, a i • (Z i).val p)
    (hd : ∀ l, (C.cov Y (V l)).val p = ∑ i, b l i • (Z i).val p) :
    scalarDerivative S (curvatureJet g C T m V) p (Y.val p) =
      (∑ i, a i * curvatureJet g C T (m+1) (Fin.cons (Z i) V) p) +
      ∑ l, ∑ i, b l i * curvatureJet g C T m (update V l (Z i)) p := by
  let W : Fin (4+(m+1)) → P202.ConnectionData.Field S := Fin.cons 0 V
  have hw : ∀ i, tangentNorm g p ((W i).val p) ≤ 1 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change tangentNorm g p 0 ≤ 1
      rw [P202.Geometry.SmoothMetrics.tangentNorm_zero]
      exact zero_le_one
    | succ j => exact hv j
  have first := expand_slot C g T hb (m+1) W 0 p hw Y Z a he
  simp only [W, Fin.update_cons_zero] at first
  rw [← first]
  have second := fun l => expand_slot C g T hb m V l p hv (C.cov Y (V l)) Z (b l) (hd l)
  rw [← Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => second l)]
  conv_rhs => lhs; rw [curvatureJet]
  simp only [Fin.cons_zero, Fin.cons_succ, sub_add_cancel]

open SmoothManifolds.BundleOperationsData (TangentIndex)
open P202.Geometry.FlatLocalEuclidean (euclideanModelPoint euclideanChartDomain
  euclideanChartDomain_open coordinateFunction coordinateFunction_contDiffOn
  coordinateFunction_germ scalarDerivative_eq_fderiv)
open P202.LeviCivitaData (coordinateVector)
open P202.MetricData (tangentRealization)
open Set
open scoped ContDiff

def chartPoint (d : TangentIndex S) (x : Euclidean n) : X := d.val.symm (euclideanModelPoint x)

theorem smooth_in_chart (d : TangentIndex S) (f : GlobalSmooth S) :
    ContDiffOn ℝ ∞ (fun x => f.val (chartPoint d x)) (euclideanChartDomain d) :=
  coordinateFunction_contDiffOn d f.val fun p _ =>
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property p)

theorem chart_derivative (d : TangentIndex S) (f : GlobalSmooth S)
    (x : Euclidean n) (hx : x ∈ euclideanChartDomain d) (v : Euclidean n)
    (V : P202.ConnectionData.Field S)
    (hv : V.val (chartPoint d x) = ((tangentBundle S).trivialization d).symm (chartPoint d x) v) :
    fderiv ℝ (fun y => f.val (chartPoint d y)) x v =
      scalarDerivative S f.val (chartPoint d x) (V.val (chartPoint d x)) := by
  let p := chartPoint d x
  have hp : p ∈ d.val.source := d.val.map_target hx
  have hp' : p ∈ (tangentBundle S).baseSet d := by rw [(tangentRealization S).baseSet]; exact hp
  have hpx : (d.val p).val = x := congrArg Subtype.val (d.val.right_inv hx)
  have hcoord : (tangentBundle S).fiberCoordinates d p hp' (V.val p) = v := by
    rw [show V.val p = _ from hv]
    exact ((tangentBundle S).fiberCoordinates d p hp').apply_symm_apply _
  have h := scalarDerivative_eq_fderiv d p hp' f.val (fun y => f.val (chartPoint d y))
    (euclideanChartDomain d) (euclideanChartDomain_open d) (d.val.map_source hp)
    (smooth_in_chart d f) (coordinateFunction_germ d f.val p hp) (V.val p)
  rw [hcoord,hpx] at h
  exact h.symm

abbrev FrameFields (S : SmoothManifold n .euclidean X) := Fin n → P202.ConnectionData.Field S

def componentsInFrame (d : TangentIndex S) (Z : FrameFields S)
    (m : ℕ) (x : Euclidean n) : Components n m := fun I =>
  curvatureJet g C T m (fun l => Z (I l)) (chartPoint d x)

theorem components_smooth (d : TangentIndex S) (Z : FrameFields S) (m : ℕ) :
    ContDiffOn ℝ ∞ (componentsInFrame C g T d Z m) (euclideanChartDomain d) := by
  apply contDiffOn_pi.mpr
  intro I
  simp only [componentsInFrame, ← globalJet_apply]
  exact smooth_in_chart _ _


theorem components_derivative (hb : CurvatureBounds g C T K)
    (d : TangentIndex S) (Z Y : FrameFields S)
    (x : Euclidean n) (hx : x ∈ euclideanChartDomain d)
    (θ : Mat n) (w : ConnectionArray n)
    (hz : ∀ i, tangentNorm g (chartPoint d x) ((Z i).val (chartPoint d x)) ≤ 1)
    (hy : ∀ i, (Y i).val (chartPoint d x) = coordinateVector d i (chartPoint d x))
    (ht : ∀ i, (Y i).val (chartPoint d x) = ∑ a, θ a i • (Z a).val (chartPoint d x))
    (hw : ∀ i k, (C.cov (Y i) (Z k)).val (chartPoint d x) =
      ∑ a, w i a k • (Z a).val (chartPoint d x)) (m : ℕ) :
    fderiv ℝ (componentsInFrame C g T d Z m) x =
      insertDirection n m θ (componentsInFrame C g T d Z (m+1) x) +
      rotateSlots n m w (componentsInFrame C g T d Z m x) := by
  let q := componentsInFrame C g T d Z
  have hq : DifferentiableAt ℝ (q m) x :=
    ((components_smooth C g T d Z m).contDiffAt
      ((euclideanChartDomain_open d).mem_nhds hx)).differentiableAt (by simp)
  have aux (i : Fin n) (I : Fin (4+m) → Fin n) :
      fderiv ℝ (q m) x (Pi.single i 1) I =
        (∑ a, θ a i * q (m+1) x (Fin.cons a I)) +
        ∑ l, ∑ a, w i a (I l) * q m x (update I l a) := by
    let V := fun l => Z (I l)
    have e : fderiv ℝ (q m) x (Pi.single i 1) I =
        fderiv ℝ (fun y => q m y I) x (Pi.single i 1) := by
      rw [fderiv_apply hq I]
      rfl
    rw [e]
    have eq : (fun y => q m y I) =
        fun y => (globalJet C g T m V).val (chartPoint d y) :=
      funext fun y => (globalJet_apply C g T m V _).symm
    rw [eq,chart_derivative d _ x hx _ (Y i) (hy i)]
    have eq' : (globalJet C g T m V).val = curvatureJet g C T m V :=
      funext fun p => globalJet_apply C g T m V p
    rw [eq',frame_derivative C g T hb m V _ (fun l => hz (I l)) (Y i) Z
      (fun a => θ a i) (fun l a => w i a (I l)) (ht i) (fun l => hw i (I l))]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
      have he : update V l (Z a) = fun b => Z (update I l a b) := by
        funext b
        by_cases h : b = l <;> simp [h,V]
      rw [he]
      rfl
  apply ContinuousLinearMap.ext
  intro v
  funext I
  change fderiv ℝ (q m) x v I =
    (∑ i, ∑ a, v i * θ a i * q (m+1) x (Fin.cons a I)) +
      ∑ i, ∑ l, ∑ a, v i * w i a (I l) * q m x (update I l a)
  have hv : (∑ i, v i • (Pi.single i 1 : Euclidean n)) = v := by
    simpa only [Pi.basisFun_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply] using
      (Pi.basisFun ℝ (Fin n)).sum_equivFun v
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    aux, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
end IndexGeometry.GEO12.Support.NormalBounds
noncomputable section
open P202.ConnectionData P202.CurvatureData
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.Geometry.ConnectionForms (scalarDerivative_global section_add_apply section_smul_apply)
open SmoothManifolds.BundleOperationsData (TangentIndex)
open P202.Geometry.FlatLocalEuclidean (euclideanModelPoint euclideanChartDomain
  euclideanChartDomain_open coordinateFunction coordinateFunction_contDiffOn
  coordinateFunction_germ scalarDerivative_eq_fderiv)
open P202.LeviCivitaData (coordinateVector IsLeviCivita)
open P202.MetricData (tangentRealization tangentNorm)
open P202.Geometry.LeviCivita (fieldPairing)
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Operator
namespace IndexGeometry.GEO12.Support.NormalBounds
open _root_.IndexGeometry.GEO12.NormalBounds
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {d : TangentIndex S} {g : P202.MetricData.RiemannianMetric S}
  {C : Connection (tangentBundle S)} {ρ : ℝ}

/-- All fields are only constrained in the indicated open chart disk. -/
structure RadialFrame (d : TangentIndex S) (g : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)) (ρ : ℝ) where
  inside : disk n ρ ⊆ euclideanChartDomain d
  Y : FrameFields S
  Z : FrameFields S
  R : P202.ConnectionData.Field S
  coord : ∀ x ∈ disk n ρ, ∀ i, (Y i).val (chartPoint d x) = coordinateVector d i (chartPoint d x)
  radial : ∀ x ∈ disk n ρ, R.val (chartPoint d x) =
    ((tangentBundle S).trivialization d).symm (chartPoint d x) x
  ortho : ∀ x ∈ disk n ρ, ∀ i j, (fieldPairing g (Z i) (Z j)).val (chartPoint d x) =
    if i = j then 1 else 0
  expand : ∀ x ∈ disk n ρ, ∀ v : TangentSpace S (chartPoint d x),
    v = ∑ i, P202.MetricData.pairing g (chartPoint d x) v ((Z i).val (chartPoint d x)) •
      (Z i).val (chartPoint d x)
  speed : ∀ x ∈ disk n ρ, ∀ i, (fieldPairing g R (Z i)).val (chartPoint d x) = x i
  parallel : ∀ x ∈ disk n ρ, ∀ i, (C.cov R (Z i)).val (chartPoint d x) = 0

theorem smooth_matrix {U : Set (Euclidean n)} {f : Euclidean n → Mat n}
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) U) : ContDiffOn ℝ ∞ f U := by
  let L : (Fin n → Fin n → ℝ) →ₗ[ℝ] Mat n := (Matrix.ofLinearEquiv ℝ).toLinearMap
  exact (LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (f := fun x i j => f x i j)
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hf i j)

theorem matrix_derivative {f : Euclidean n → Mat n} {x : Euclidean n}
    (hf : DifferentiableAt ℝ f x) (i j : Fin n) (v : Euclidean n) :
    fderiv ℝ f x v i j = fderiv ℝ (fun y => f y i j) x v := by
  let L : Operators (Mat n) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact (congrArg (fun A : Euclidean n →L[ℝ] ℝ => A v)
    ((L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv)).symm

namespace RadialFrame
variable (z : RadialFrame d g C ρ)

def theta (x : Euclidean n) : Mat n := fun a i =>
  (fieldPairing g (z.Y i) (z.Z a)).val (chartPoint d x)
def conn (x : Euclidean n) : ConnectionArray n := fun i a k =>
  (fieldPairing g (C.cov (z.Y i) (z.Z k)) (z.Z a)).val (chartPoint d x)

theorem smoothθ : ContDiffOn ℝ ∞ z.theta (disk n ρ) :=
  smooth_matrix fun a i => (smooth_in_chart d (fieldPairing g (z.Y i) (z.Z a))).mono z.inside

theorem smoothW : ContDiffOn ℝ ∞ z.conn (disk n ρ) :=
  contDiffOn_pi.mpr fun i => smooth_matrix fun a k =>
    (smooth_in_chart d (fieldPairing g (C.cov (z.Y i) (z.Z k)) (z.Z a))).mono z.inside

theorem unit (x : Euclidean n) (hx : x ∈ disk n ρ) (i : Fin n) :
    tangentNorm g (chartPoint d x) ((z.Z i).val (chartPoint d x)) ≤ 1 := by
  change Real.sqrt ((fieldPairing g (z.Z i) (z.Z i)).val (chartPoint d x)) ≤ 1
  rw [z.ortho x hx i i]; simp

theorem gram_eq (x : Euclidean n) (hx : x ∈ disk n ρ) :
    coefficients g d.val d.property x = gram (z.theta x) := by
  ext i j
  let p := chartPoint d x
  change g.form p (coordinateVector d i p) (coordinateVector d j p) =
    ∑ a, z.theta x a i * z.theta x a j
  rw [← z.coord x hx i, ← z.coord x hx j]
  have e := z.expand x hx ((z.Y i).val p)
  rw [e,map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,g.symmetric p ((z.Z a).val p) ((z.Y j).val p)]
  rfl

open P202.MetricData (tangentStructure)
open P202.Geometry.LeviCivita (original_coordinates_eq originalBracket_operation)
open P202.TorsionMetricData (bracket)

include z in
theorem nearby (x : Euclidean n) (hx : x ∈ disk n ρ) :
    ∀ᶠ p in 𝓝 (chartPoint d x), p ∈ d.val.source ∧ (d.val p).val ∈ disk n ρ := by
  have hp : chartPoint d x ∈ d.val.source := d.val.map_target (z.inside hx)
  have hcont : ContinuousAt (fun p => (d.val p).val) (chartPoint d x) :=
    continuous_subtype_val.continuousAt.comp (d.val.continuousAt hp)
  have hd : (d.val (chartPoint d x)).val ∈ disk n ρ := by
    rw [chartPoint,d.val.right_inv (z.inside hx)]
    exact hx
  exact (eventually_mem_set.mpr (d.val.open_source.mem_nhds hp)).and
    (hcont (disk_open n ρ |>.mem_nhds hd))

theorem radial_bracket (x : Euclidean n) (hx : x ∈ disk n ρ) (i : Fin n) :
    (bracket z.R (z.Y i)).val (chartPoint d x) = -(z.Y i).val (chartPoint d x) := by
  let p := chartPoint d x
  let B := tangentStructure S
  let co (Y : P202.ConnectionData.Field S) :=
    SmoothManifolds.LieBracketData.coefficients B (originalField S Y).val d.val d.property
  have hp : p ∈ d.val.source := d.val.map_target (z.inside hx)
  have h (Y : P202.ConnectionData.Field S) (u : Euclidean n → Euclidean n)
      (he : ∀ y ∈ disk n ρ, Y.val (chartPoint d y) =
        ((tangentBundle S).trivialization d).symm (chartPoint d y) (u y)) :
      (fun q => u (d.val q).val) =ᶠ[𝓝 p] co Y := by
    filter_upwards [z.nearby x hx] with q hq
    have hq' : q ∈ (tangentBundle S).baseSet d := by
      rw [(tangentRealization S).baseSet]; exact hq.1
    have e := he _ hq.2
    rw [show chartPoint d (d.val q).val = q from d.val.left_inv hq.1] at e
    unfold co B
    rw [original_coordinates_eq d Y q hq',e]
    exact ((tangentBundle S).fiberCoordinates d q hq').apply_symm_apply _ |>.symm
  have dr : SmoothManifolds.FiniteRegularityData.HasCoordinateDerivative d.val (co z.R) p
      (ContinuousLinearMap.id ℝ _) :=
    ⟨id,hasFDerivAt_id _,h z.R id z.radial⟩
  have dy : SmoothManifolds.FiniteRegularityData.HasCoordinateDerivative d.val (co (z.Y i)) p 0 :=
    ⟨fun _ => Pi.single i 1,hasFDerivAt_const _ _,
      h (z.Y i) (fun _ => Pi.single i 1) (fun y hy => z.coord y hy i)⟩
  have hb := (SmoothManifolds.LieBrackets.bracket_coordinates S B _
    originalBracket_operation (originalField S z.R) (originalField S (z.Y i))).2
      d.val d.property p hp _ _ dr dy
  apply (B.fiberCoordinates.equiv d.val d.property p hp).injective
  rw [← neg_one_smul ℝ ((z.Y i).val (chartPoint d x)), map_smul,neg_one_smul]
  funext j
  have a := hb j
  simp only [SmoothManifolds.LieBrackets.coefficients_eq _ _ _ _ hp,
    zero_apply, Pi.zero_apply, mul_zero, zero_sub,
    ContinuousLinearMap.id_apply, Pi.single_apply, mul_ite, mul_one, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at a
  exact a

theorem radial_expansion (x : Euclidean n) (hx : x ∈ disk n ρ) :
    z.R.val (chartPoint d x) = ∑ i, x i • (z.Z i).val (chartPoint d x) := by
  refine (z.expand x hx _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun t : ℝ => t • (z.Z i).val (chartPoint d x)) (z.speed x hx i)

include z in
theorem diff_pair (hC : IsLeviCivita g C) (x : Euclidean n) (hx : x ∈ disk n ρ)
    (A B : P202.ConnectionData.Field S) (v : Euclidean n) (V : P202.ConnectionData.Field S)
    (hv : V.val (chartPoint d x) = ((tangentBundle S).trivialization d).symm (chartPoint d x) v) :
    fderiv ℝ (fun y => (fieldPairing g A B).val (chartPoint d y)) x v =
      g.form (chartPoint d x) ((C.cov V A).val (chartPoint d x)) (B.val (chartPoint d x)) +
      g.form (chartPoint d x) (A.val (chartPoint d x)) ((C.cov V B).val (chartPoint d x)) := by
  rw [chart_derivative d _ x (z.inside hx) v V hv]
  exact hC.2 V A B _

theorem skew (hC : IsLeviCivita g C) (x : Euclidean n) (hx : x ∈ disk n ρ)
    (i a b : Fin n) :
    g.form (chartPoint d x) ((z.Z b).val (chartPoint d x))
      ((C.cov (z.Y i) (z.Z a)).val (chartPoint d x)) = -z.conn x i a b := by
  have h := z.diff_pair hC x hx (z.Z b) (z.Z a) (Pi.single i 1) (z.Y i) (z.coord x hx i)
  have e : (fun y => (fieldPairing g (z.Z b) (z.Z a)).val (chartPoint d y)) =ᶠ[𝓝 x]
      fun _ => if b = a then (1 : ℝ) else 0 :=
    Filter.eventuallyEq_of_mem ((disk_open n ρ).mem_nhds hx) (fun y hy => z.ortho y hy b a)
  rw [e.fderiv_eq, fderiv_const_apply, zero_apply] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h.symm)

theorem speed_derivative (hC : IsLeviCivita g C) (x : Euclidean n) (hx : x ∈ disk n ρ)
    (i a : Fin n) :
    g.form (chartPoint d x) ((C.cov (z.Y i) z.R).val (chartPoint d x))
      ((z.Z a).val (chartPoint d x)) =
    (1 : Mat n) a i + actRadial n x (z.conn x) a i := by
  have h := z.diff_pair hC x hx z.R (z.Z a) (Pi.single i 1) (z.Y i) (z.coord x hx i)
  let L : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have e : (fun y => (fieldPairing g z.R (z.Z a)).val (chartPoint d y)) =ᶠ[𝓝 x] L :=
    Filter.eventuallyEq_of_mem ((disk_open n ρ).mem_nhds hx) (fun y hy => z.speed y hy a)
  have hl : L (Pi.single i 1) = (1 : Mat n) a i := by simp [L,Pi.single_apply,Matrix.one_apply]
  rw [e.fderiv_eq, L.hasFDerivAt.fderiv,hl,z.radial_expansion x hx,map_sum,LinearMap.sum_apply] at h
  simp_rw [map_smul,LinearMap.smul_apply,smul_eq_mul,z.skew hC x hx i a,mul_neg,
    Finset.sum_neg_distrib] at h
  exact (eq_add_of_sub_eq (show _ - (∑ b, x b * z.conn x i a b) = _ from h.symm))
end RadialFrame
end IndexGeometry.GEO12.Support.NormalBounds
noncomputable section
open P202.ConnectionData P202.CurvatureData
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.Geometry.ConnectionForms (scalarDerivative_global section_add_apply section_smul_apply)
open SmoothManifolds.BundleOperationsData (TangentIndex)
open P202.Geometry.FlatLocalEuclidean (euclideanModelPoint euclideanChartDomain
  euclideanChartDomain_open coordinateFunction coordinateFunction_contDiffOn
  coordinateFunction_germ scalarDerivative_eq_fderiv)
open P202.LeviCivitaData (coordinateVector IsLeviCivita)
open P202.MetricData (tangentRealization tangentNorm)
open P202.Geometry.LeviCivita (fieldPairing)
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Operator
namespace IndexGeometry.GEO12.Support.NormalBounds
open _root_.IndexGeometry.GEO12.NormalBounds
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {d : TangentIndex S} {g : P202.MetricData.RiemannianMetric S}
  {C : Connection (tangentBundle S)} {ρ : ℝ}
namespace RadialFrame
variable (z : RadialFrame d g C ρ)
open P202.Geometry.ConnectionForms (section_zero_apply section_add_apply section_smul_apply
  pointDerivative_global locality_section)
open P202.TorsionMetricData (bracket torsion)

theorem first_equation (hC : IsLeviCivita g C) (x : Euclidean n) (hx : x ∈ disk n ρ) :
    fderiv ℝ z.theta x x + z.theta x = 1 + actRadial n x (z.conn x) := by
  have ht := (z.smoothθ.contDiffAt ((disk_open n ρ).mem_nhds hx)).differentiableAt (by simp)
  ext a i
  rw [Matrix.add_apply,Matrix.add_apply,← z.speed_derivative hC x hx i a,
    matrix_derivative ht a i x]
  have h := z.diff_pair hC x hx (z.Y i) (z.Z a) x z.R (z.radial x hx)
  rw [z.parallel x hx a,map_zero,add_zero] at h
  let p := chartPoint d x
  have htor := congrArg (fun V : P202.ConnectionData.Field S => V.val p)
    (hC.1 z.R (z.Y i))
  simp only [torsion,section_add_apply,section_smul_apply,section_zero_apply,neg_one_smul,
    p,z.radial_bracket x hx i] at htor
  have he : (C.cov z.R (z.Y i)).val p + (z.Y i).val p = (C.cov (z.Y i) z.R).val p := by
    apply sub_eq_zero.mp
    rw [← htor]
    abel
  rw [← he,map_add,LinearMap.add_apply]
  exact congrArg (fun a' => a' + z.theta x a i) h

theorem cov_parallel (x : Euclidean n) (hx : x ∈ disk n ρ) (i k : Fin n) :
    (C.cov (z.Y i) (C.cov z.R (z.Z k))).val (chartPoint d x) = 0 := by
  have e : ∀ᶠ p in 𝓝 (chartPoint d x),
      (C.cov z.R (z.Z k)).val p = (0 : P202.ConnectionData.Field S).val p := by
    filter_upwards [z.nearby x hx] with p hp
    have h := z.parallel _ hp.2 k
    rw [show chartPoint d (d.val p).val = p from d.val.left_inv hp.1] at h
    exact h
  rw [locality_section (tangentBundle S) C (z.Y i) _ _ _ e,map_zero,section_zero_apply]

theorem second_cov (T : CurvatureTensor S) (hT : RepresentsCurvature C T)
    (x : Euclidean n) (hx : x ∈ disk n ρ) (i k : Fin n) :
    (C.cov z.R (C.cov (z.Y i) (z.Z k))).val (chartPoint d x) +
      (C.cov (z.Y i) (z.Z k)).val (chartPoint d x) =
    T.val (chartPoint d x) (z.R.val (chartPoint d x)) ((z.Y i).val (chartPoint d x))
      ((z.Z k).val (chartPoint d x)) := by
  rw [hT]
  simp only [curvature, section_add_apply, section_smul_apply, z.cov_parallel x hx i k,
    smul_zero,add_zero]
  rw [← pointDerivative_global,← pointDerivative_global,← pointDerivative_global,
    z.radial_bracket x hx i, ← neg_one_smul ℝ ((z.Y i).val (chartPoint d x)), map_smul,smul_smul, neg_mul_neg,one_mul,one_smul]

theorem curvature_components (T : CurvatureTensor S)
    (x : Euclidean n) (hx : x ∈ disk n ρ) (i l k : Fin n) :
    let p := chartPoint d x
    g.form p (T.val p (z.R.val p) ((z.Y i).val p) ((z.Z k).val p)) ((z.Z l).val p) =
      radialCurvature n x (componentsInFrame C g T d z.Z 0 x) (z.theta x) i l k := by
  dsimp only
  rw [z.radial_expansion x hx, z.expand x hx ((z.Y i).val (chartPoint d x))]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ a, ∑ b, z.theta x b i * (x a *
    componentsInFrame C g T d z.Z 0 x ![a,b,k,l])) =
    ∑ a, ∑ b, x a * z.theta x b i * componentsInFrame C g T d z.Z 0 x ![a,b,k,l]
  simp only [mul_assoc,mul_left_comm]

theorem second_equation (hC : IsLeviCivita g C) (T : CurvatureTensor S)
    (hT : RepresentsCurvature C T) (x : Euclidean n) (hx : x ∈ disk n ρ) :
    fderiv ℝ z.conn x x + z.conn x =
      radialCurvature n x (componentsInFrame C g T d z.Z 0 x) (z.theta x) := by
  have hw := (z.smoothW.contDiffAt ((disk_open n ρ).mem_nhds hx)).differentiableAt (by simp)
  funext i
  ext l k
  have hi : fderiv ℝ z.conn x x i = fderiv ℝ (fun y => z.conn y i) x x := by
    rw [fderiv_apply hw i]
    rfl
  rw [Pi.add_apply, Matrix.add_apply,hi,matrix_derivative ((differentiableAt_pi.mp hw) i) l k x,
    ← z.curvature_components T x hx i l k, ← z.second_cov T hT x hx i k,
    map_add, LinearMap.add_apply]
  have h := z.diff_pair hC x hx (C.cov (z.Y i) (z.Z k)) (z.Z l) x z.R (z.radial x hx)
  rw [z.parallel x hx l,map_zero,add_zero] at h
  exact congrArg (fun a => a + z.conn x i l k) h

def system (hC : IsLeviCivita g C) (T : CurvatureTensor S) (hT : RepresentsCurvature C T)
    {K : ℕ → ℝ} (hb : CurvatureBounds g C T K) : RadialSystem n ρ K where
  θ := z.theta
  w := z.conn
  q := componentsInFrame C g T d z.Z
  smoothθ := z.smoothθ
  smoothW := z.smoothW
  smoothQ m := (components_smooth C g T d z.Z m).mono z.inside
  bound m x hx I := hb m (fun l => z.Z (I l)) _ (fun l => z.unit x hx (I l))
  covariant m x hx := components_derivative C g T hb d z.Z z.Y x (z.inside hx) _ _
    (z.unit x hx) (z.coord x hx)
    (fun i => z.expand x hx ((z.Y i).val _))
    (fun i k => z.expand x hx ((C.cov (z.Y i) (z.Z k)).val _)) m
  torsion := z.first_equation hC
  curvature := z.second_equation hC T hT

end RadialFrame

open SmoothManifolds.MaximalFlowData P202.GeodesicData P202.ExponentialData

/-- The half-radius disk leaves room to extend local fields by cutoffs. -/
def FrameExistence : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (S : SmoothManifold n .euclidean X) (g : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → P202.GeodesicData.IsMaximalFamily S C F →
    ∀ p (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n), IsOrthonormalCoordinates g p E →
    ∀ ρ c (hc : IsNormalChart g F p E ρ c),
    Nonempty (RadialFrame ⟨c,hc.2.1⟩ g C (ρ/2))

theorem estimate_of_frames (hf : FrameExistence) :
    Specs.IndexGeometry.GEO12.NormalBounds.estimate := by
  intro n ρ hρ K
  obtain ⟨r,B,hr,hlt,h⟩ := RadialSystem.control n (ρ/2) (by positivity) K
  refine ⟨r,B,hr,by linarith,?_⟩
  intro X _ _ _ S g C T F hC hT hF _ hb p E he c hc
  obtain ⟨z⟩ := hf S g C F hC hF p E he ρ c hc
  have eg : EqOn (coefficients g c hc.2.1) (gram ∘ z.theta) (disk n r) :=
    fun x hx => z.gram_eq x (disk_mono hlt.le hx)
  have ei : EqOn (fun x => (coefficients g c hc.2.1 x)⁻¹)
      (fun x => (gram (z.theta x))⁻¹) (disk n r) :=
    fun x hx => congrArg Inv.inv (eg hx)
  obtain ⟨hg,hi⟩ := h (z.system hC T hT hb)
  dsimp only
  rw [disk_eq g p E he r]
  exact ⟨controlled_congr (disk_open n r) eg hg, controlled_congr (disk_open n r) ei hi⟩

end IndexGeometry.GEO12.Support.NormalBounds
end
end
end
end
end
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.Support.NormalBounds
open D13Unified D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch01.AutonomousParameters
open Specs.D13Unified.Ch04.MaximalSolutionMap
open SmoothManifolds.ModelData
variable {n : ℕ} {ρ : ℝ}
set_option maxHeartbeats 500000

theorem ray_interval {x : Euclidean n} (hx : x ∈ disk n ρ) :
    ∃ I : OpenTimeInterval, Icc (0 : ℝ) 1 ⊆ I.carrier ∧
      ∀ t ∈ I.carrier, t • x ∈ disk n ρ := by
  let U := {t : ℝ | t • x ∈ disk n ρ}
  have ho : IsOpen U := (disk_open n ρ).preimage (continuous_id.smul continuous_const)
  have hs : Icc (0 : ℝ) 1 ⊆ U := fun t ht => disk_star x hx t ht
  obtain ⟨a,b,h0,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hs (left_mem_Icc.mpr zero_le_one)))
  obtain ⟨c,d,h1,hd⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hs (right_mem_Icc.mpr zero_le_one)))
  refine ⟨⟨⟨Ioo a d,⟨0,h0.1,zero_lt_one.trans h1.2⟩,ordConnected_Ioo⟩,isOpen_Ioo⟩,
    fun t ht => ⟨h0.1.trans_le ht.1,ht.2.trans_lt h1.2⟩,?_⟩
  intro t ht
  change t ∈ Ioo a d at ht
  rcases lt_or_ge t 0 with ht0|ht0
  · exact hb ⟨ht.1,ht0.trans h0.2⟩
  rcases le_or_gt t 1 with ht1|ht1
  · exact hs ⟨ht0,ht1⟩
  · exact hd ⟨h1.1.trans ht1,ht.2⟩

/-- The connection is linear in the direction. Use a parameter ODE to get
smooth dependence, and linear existence to cover the full segment. -/
theorem radial_solution
    (A : Euclidean n → Euclidean n →L[ℝ] Euclidean n →L[ℝ] Euclidean n)
    (hA : ContDiffOn ℝ ∞ A (disk n ρ)) (v : Euclidean n) :
    ∃ f : Euclidean n → Euclidean n, ContDiffOn ℝ ∞ f (disk n ρ) ∧
      ∀ x ∈ disk n ρ, f 0 = v ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ => f (s • x)) (A (t • x) x (f (t • x))) (Icc 0 1) t := by
  classical
  let base := fun q : (ℝ × Euclidean n) × Euclidean n => q.1.1 • q.2
  have hbase : ContDiff ℝ ∞ base := contDiff_fst.fst.smul contDiff_snd
  let D := base ⁻¹' disk n ρ
  let rhs := fun q : (ℝ × Euclidean n) × Euclidean n => A (base q) q.2 q.1.2
  have hR : ContDiffOn ℝ ∞ rhs D :=
    ((hA.comp hbase.contDiffOn (fun _ h => h)).clm_apply contDiff_snd.contDiffOn).clm_apply
      contDiff_fst.snd.contDiffOn
  let sys : ParameterODE (Euclidean n) (Euclidean n) :=
    ⟨D,(disk_open n ρ).preimage hbase.continuous,fun q => rhs q,hR.continuousOn.domRestrict⟩
  have hs : ContDiffOn ℝ ∞ (field sys) sys.domain := hR.congr fun q hq => by
    change (if h : q ∈ sys.domain then sys.field ⟨q,h⟩ else 0) = _
    rw [dite_eq_left hq]
  have lip := sys.locallyLipschitzInState_of_contDiffOn (hs.of_le (m := 1) (by simp))
  let y (x : Euclidean n) (t : ℝ) := solution sys (t,((0,v),x))
  have valid (x : Euclidean n) (hx : x ∈ disk n ρ) :
      (∀ t ∈ Icc (0 : ℝ) 1, (t,((0,v),x)) ∈ parameterSolutionDomainValue sys) ∧
      y x 0 = v ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (y x) (A (t • x) x (y x t)) t := by
    obtain ⟨I,hI,hxI⟩ := ray_interval hx
    have h0 := hI (left_mem_Icc.mpr zero_le_one)
    have hdom : ((0,v),x) ∈ sys.domain := hxI 0 h0
    have hcont : ContinuousOn (fun t : ℝ => A (t • x) x) I.carrier :=
      (hA.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
        (fun t ht => hxI t ht)).clm_apply continuousOn_const
    obtain ⟨u,_,hu,du,_,cu,_⟩ := Ch07.LinearSystemExistence.existence I.toTimeInterval
      _ 0 v h0 hcont
    obtain ⟨_,_,_,_,_,hmax,_⟩ := ParameterODE.canonical_solution sys lip 0 v x hdom
    obtain ⟨hsub,heq⟩ := hmax I u ⟨⟨cu,fun t ht => hxI t ht,by
      intro t ht
      have hh : (t,u t) ∈ (atParameterValue sys x).domain := hxI t ht
      unfold ODE.eval
      rw [dite_eq_left hh]
      exact (du t ht).hasDerivAt (I.isOpen.mem_nhds ht)⟩,h0,hu⟩
    have hmem (t : ℝ) (ht : t ∈ I.carrier) :
        (t,((0,v),x)) ∈ parameterSolutionDomainValue sys := ⟨hdom,hsub ht⟩
    have eq : EqOn (y x) u I.carrier := fun t ht =>
      (ParameterODE.solutionValue_on_domain sys lip t 0 v x (hmem t ht)).1.trans (heq ht)
    refine ⟨fun t ht => hmem t (hI ht),(eq h0).trans hu,fun t ht => ?_⟩
    rw [eq (hI ht)]
    exact ((du t (hI ht)).hasDerivAt (I.isOpen.mem_nhds (hI ht))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (I.isOpen.mem_nhds (hI ht)) eq)
  obtain ⟨_,cd⟩ := Ch06.CkDependence.joint_smooth sys hs
  refine ⟨fun x => y x 1, cd.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
    (fun x hx => (valid x hx).1 1 (right_mem_Icc.mpr zero_le_one)),?_⟩
  intro x hx
  have ray (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y (t • x) 1 = y x t := by
    let J : TimeInterval := ⟨Icc 0 1,nonempty_Icc.mpr zero_le_one,ordConnected_Icc⟩
    have hu := valid (t • x) (disk_star x hx t ht)
    have hcont : ContinuousOn (fun s : ℝ => A (s • (t • x)) (t • x)) J.carrier :=
      (hA.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
        (fun s hs => disk_star _ (disk_star x hx t ht) s hs)).clm_apply continuousOn_const
    obtain ⟨u,_,_,_,_,_,uniq⟩ := Ch07.LinearSystemExistence.existence J _ 0 v
      (left_mem_Icc.mpr zero_le_one) hcont
    have he := uniq (y (t • x)) (fun s hs => (hu.2.2 s hs).continuousAt.continuousWithinAt)
      hu.2.1 (fun s hs => (hu.2.2 s hs).hasDerivWithinAt)
    have hd (s : ℝ) (h : s ∈ J.carrier) :
        HasDerivAt (fun a => y x (a*t)) (A (s • (t • x)) (t • x) (y x (s*t))) s := by
      have hm : s*t ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg h.1 ht.1,(mul_le_of_le_one_left ht.1 h.2).trans ht.2⟩
      have ds : HasDerivAt (fun a => a*t) t s := by simpa using (hasDerivAt_id' s).mul_const t
      rw [smul_smul,map_smul,smul_apply]
      exact ((valid x hx).2.2 _ hm).scomp s ds
    have he' := uniq (fun s => y x (s*t)) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (by simpa using (valid x hx).2.1) (fun s hs => (hd s hs).hasDerivWithinAt)
    have h1 : 1 ∈ J.carrier := right_mem_Icc.mpr zero_le_one
    simpa using (he h1).trans (he' h1).symm
  refine ⟨by simpa using (ray 0 (left_mem_Icc.mpr zero_le_one)).trans (valid x hx).2.1,?_⟩
  intro t ht
  dsimp only
  rw [ray t ht]
  exact ((valid x hx).2.2 t ht).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin ray) ht
end IndexGeometry.GEO12.Support.NormalBounds
noncomputable section
open P202.ConnectionData P202.CurvatureData
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.Geometry.ConnectionForms (scalarDerivative_global section_add_apply section_smul_apply)
open SmoothManifolds.BundleOperationsData (TangentIndex)
open P202.Geometry.FlatLocalEuclidean (euclideanModelPoint euclideanChartDomain
  euclideanChartDomain_open coordinateFunction coordinateFunction_contDiffOn
  coordinateFunction_germ scalarDerivative_eq_fderiv)
open P202.LeviCivitaData (coordinateVector IsLeviCivita)
open P202.MetricData (tangentRealization tangentNorm)
open P202.Geometry.LeviCivita (fieldPairing)
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Operator
namespace IndexGeometry.GEO12.Support.NormalBounds
open _root_.IndexGeometry.GEO12.NormalBounds
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {d : TangentIndex S} {g : P202.MetricData.RiemannianMetric S}
  {C : Connection (tangentBundle S)} {ρ : ℝ}

open P202.Geometry.FlatLocalEuclidean (exists_field_with_coordinate_germ continuous_euclideanModelPoint)
open P202.Geometry.LeviCivita (original_coordinates_eq)
open SmoothManifolds.SectionExtension (weighted_section_smooth section_smoothAt_congr)

theorem extend_disk (d : TangentIndex S) (hρ : 0 < ρ)
    (hin : disk n ρ ⊆ euclideanChartDomain d)
    (f : Euclidean n → Euclidean n) (hf : ContDiffOn ℝ ∞ f (disk n ρ)) :
    ∃ Y : P202.ConnectionData.Field S, ∀ x ∈ disk n (ρ/2), Y.val (chartPoint d x) =
      ((tangentBundle S).trivialization d).symm (chartPoint d x) (f x) := by
  let := S.topologicalManifold.hausdorff
  let D := {x : Euclidean n | Real.sqrt (∑ i, x i ^ 2) ≤ ρ/2}
  have hD : IsClosed D := isClosed_le
    (Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).pow 2))) continuous_const
  have hsub : D ⊆ disk n ρ := fun _ hx => lt_of_le_of_lt hx (half_lt_self hρ)
  have hc : IsCompact D := (isCompact_closedBall (0 : Euclidean n) ρ).of_isClosed_subset
    hD (fun x hx => by simpa [Metric.mem_closedBall] using disk_norm (hsub hx))
  have hcont : ContinuousOn (chartPoint d) D := by
    intro x hx
    exact ((d.val.continuousAt_symm (hin (hsub hx))).comp
      continuous_euclideanModelPoint.continuousAt).continuousWithinAt
  let U := d.val.source ∩ (fun p => (d.val p).val) ⁻¹' disk n ρ
  have ho : IsOpen U :=
    (continuous_subtype_val.comp_continuousOn d.val.continuousOn_toFun).isOpen_inter_preimage
      d.val.open_source (disk_open n ρ)
  have hU : chartPoint d '' D ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨d.val.map_target (hin (hsub hx)), ?_⟩
    change (d.val (chartPoint d x)).val ∈ disk n ρ
    rw [chartPoint,d.val.right_inv (hin (hsub hx))]
    exact hsub hx
  obtain ⟨χ,hχ,_,⟨V,_,hv,hv'⟩,hsupp⟩ := SmoothManifolds.exists_smooth_cutoff S _ U
    (hc.image_of_continuousOn hcont).isClosed ho hU
  let B := tangentBundle S
  let s := fun p => (B.trivialization d).symm p (f (d.val p).val)
  have hs : SmoothManifolds.SectionExtensionData.SmoothSection B (fun p => χ p • s p) := by
    apply weighted_section_smooth B hχ _ hsupp
    intro p hp
    obtain ⟨Y,hY⟩ := exists_field_with_coordinate_germ d p hp.1 _ (disk_open n ρ) hp.2 f hf
    apply section_smoothAt_congr B (Y.property p)
    filter_upwards [hY,ho.mem_nhds hp] with q hq hu
    have hq' : q ∈ B.baseSet d := by rw [(tangentRealization S).baseSet]; exact hu.1
    have e := (original_coordinates_eq d Y q hq').symm.trans hq
    exact ((B.fiberCoordinates d q hq').eq_symm_apply.mpr e)
  refine ⟨⟨_,hs⟩, fun x hx => ?_⟩
  have hxd : x ∈ D := (show Real.sqrt (∑ i, x i ^ 2) < ρ/2 from hx).le
  change χ (chartPoint d x) • s (chartPoint d x) = _
  rw [hv' (hv (mem_image_of_mem _ hxd)), one_smul]
  unfold s
  rw [show (d.val (chartPoint d x)).val = x from congrArg Subtype.val
    (d.val.right_inv (hin (hsub hxd)))]
end IndexGeometry.GEO12.Support.NormalBounds
end
end
noncomputable section
open P202.ConnectionData P202.CurvatureData
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.Geometry.ConnectionForms (scalarDerivative_global section_add_apply section_smul_apply)
open SmoothManifolds.BundleOperationsData (TangentIndex)
open P202.Geometry.FlatLocalEuclidean (euclideanModelPoint euclideanChartDomain
  euclideanChartDomain_open coordinateFunction coordinateFunction_contDiffOn
  coordinateFunction_germ scalarDerivative_eq_fderiv)
open P202.LeviCivitaData (coordinateVector IsLeviCivita)
open P202.MetricData (tangentRealization tangentNorm)
open P202.Geometry.LeviCivita (fieldPairing)
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Operator
namespace IndexGeometry.GEO12.Support.NormalBounds
open _root_.IndexGeometry.GEO12.NormalBounds
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {d : TangentIndex S} {g : P202.MetricData.RiemannianMetric S}
  {C : Connection (tangentBundle S)} {ρ : ℝ}
open P202.Geometry.FlatLocalEuclidean (euclideanChristoffel
  euclideanChristoffel_entry_at euclideanChristoffel_entry_contDiffOn)
open P202.CurveConnectionData
open P202.Geometry.CurveCovariantDerivative (derivative_frame_expansion)
open P202.Geometry.ParallelTransport (derivative_field_congr)
open SmoothManifolds.ConstantRankBundles (trivializationFrame)

abbrev GammaArray (n : ℕ) := Fin n → Fin n → Fin n → ℝ

def gammaAction (n : ℕ) : Operators (GammaArray n) (Operators (Euclidean n) (Operators (Euclidean n) (Euclidean n))) :=
  continuousTrilinear
    (fun G u v row => ∑ k, (∑ i, u i * G i row k) * v k)
    (by intros; ext; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_comm])
    (by intros; ext; simp [add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_comm])
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm,mul_comm])

def gamma (C : Connection (tangentBundle S)) (d : TangentIndex S) (x : Euclidean n) :
    GammaArray n := fun i a b => euclideanChristoffel C d i x a b

def parallelRhs (C : Connection (tangentBundle S)) (d : TangentIndex S) (x : Euclidean n) :=
  -(gammaAction n (gamma C d x))

theorem smooth_rhs (C : Connection (tangentBundle S)) (d : TangentIndex S) :
    ContDiffOn ℝ ∞ (parallelRhs C d) (euclideanChartDomain d) := by
  have h : ContDiffOn ℝ ∞ (gamma C d) (euclideanChartDomain d) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun k =>
      euclideanChristoffel_entry_contDiffOn C d i j k
  exact ((gammaAction n).contDiff.comp_contDiffOn h).neg

theorem rhs_eq (C : Connection (tangentBundle S)) (d : TangentIndex S)
    (p : X) (hp : p ∈ (tangentBundle S).baseSet d) (u : TangentSpace S p)
    (v : Euclidean n) :
    parallelRhs C d (d.val p).val ((tangentBundle S).fiberCoordinates d p hp u) v =
      -((connectionMatrix C (trivializationFrame (tangentBundle S) d) ⟨p,hp⟩ u).mulVec v) := by
  let e := (tangentBundle S).fiberCoordinates d p hp
  change -(gammaAction n (gamma C d (d.val p).val) (e u) v) = -_
  congr 1
  funext a
  change (∑ k, (∑ i, e u i * euclideanChristoffel C d i (d.val p).val a k) * v k) =
    ∑ k, connectionForm C (trivializationFrame (tangentBundle S) d) ⟨p,hp⟩ a k u * v k
  refine Finset.sum_congr rfl fun k _ => congrArg (fun t => t * v k) ?_
  conv_rhs => rw [← P202.Geometry.LeviCivita.coordinate_expansion d p hp u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,euclideanChristoffel_entry_at C d ⟨p,hp⟩ i a k]
  rfl

theorem parallel_along_chart_line
    (d : TangentIndex S) (C : Connection (tangentBundle S))
    (x : Euclidean n) (c : ℝ → X) (Z : P202.ConnectionData.Field S)
    (f : Euclidean n → Euclidean n)
    (hbase : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ (tangentBundle S).baseSet d)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, (d.val (c t)).val = t • x)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1,
      Z.val (c t) = ((tangentBundle S).trivialization d).symm (c t) (f (t • x)))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => f (s • x)) (parallelRhs C d (t • x) x (f (t • x))) (Icc 0 1) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : TangentSpace S (c t))
    (hu : HasVelocityWithinAt S c (Icc 0 1) t u)
    (hcoord : (tangentBundle S).fiberCoordinates d (c t) (hbase t ht) u = x) :
    HasCovariantDerivativeWithinAt C c (fun s => Z.val (c s)) (Icc 0 1) t 0 := by
  let b := trivializationFrame (tangentBundle S) d
  have e := rhs_eq C d (c t) (hbase t ht) u (f (t • x))
  rw [hline t ht,hcoord] at e
  have h := derivative_frame_expansion C b ht (hbase t ht) hu (hd t ht)
  rw [e,neg_add_cancel,map_zero] at h
  refine derivative_field_congr C ht ?_ h
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hz s hs,frameFieldAlong,dite_eq_left (hbase s hs)]
  change (((Pi.basisFun ℝ (Fin n)).map
    ((tangentBundle S).fiberCoordinates d (c s) (hbase s hs)).symm).equivFun.symm
    (f (s • x))) = _
  rw [Module.Basis.map_equivFun,Pi.basisFun_equivFun]
  rfl

open P202.MetricData (pairing)
open P202.Geometry.ParallelTransport (metric_pairing_deriv)

theorem pairing_endpoints (hC : IsLeviCivita g C)
    (c : ℝ → X) (u v : ∀ t, TangentSpace S (c t))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasCovariantDerivativeWithinAt C c u (Icc 0 1) t 0)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasCovariantDerivativeWithinAt C c v (Icc 0 1) t 0) :
    g.form (c 1) (u 1) (v 1) = g.form (c 0) (u 0) (v 0) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => g.form (c s) (u s) (v s)) 0 (Icc 0 1) t := by
    simpa only [map_zero, LinearMap.zero_apply, add_zero] using
      metric_pairing_deriv C g hC.2 ht (uniqueDiffOn_Icc zero_lt_one t ht) (hu t ht) (hv t ht)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun _ => 0) hd
      (fun _ _ => norm_zero.le)))

theorem basis_expansion (p : X) (e : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
    (Z : Fin n → TangentSpace S p)
    (hz : ∀ i j, g.form p (Z i) (Z j) = if i = j then 1 else 0)
    (v : TangentSpace S p) : v = ∑ i, g.form p v (Z i) • Z i := by
  let L := (Pi.basisFun ℝ (Fin n)).constr ℝ Z
  have h (x : Euclidean n) : L x = ∑ i, x i • Z i := by
    simpa only [L, Pi.basisFun_equivFun, LinearEquiv.refl_apply] using
      ((Pi.basisFun ℝ (Fin n)).constr_apply_fintype ℝ Z x)
  have eval (x : Euclidean n) (j : Fin n) : g.form p (L x) (Z j) = x j := by
    rw [h,map_sum,LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hz, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have inj : Function.Injective L := by
    intro x y he
    funext j
    rw [← eval x j,← eval y j,he]
  obtain ⟨x,hx⟩ :=
    (LinearEquiv.ofInjectiveEndo (e.toLinearMap.comp L) (e.injective.comp inj)).surjective (e v)
  have hL : L x = v := e.injective hx
  rw [← hL]
  simp_rw [eval]
  exact h x

open P202.GeodesicData P202.ExponentialData SmoothManifolds.MaximalFlowData
open P202.Geometry.ExponentialNormalCoordinates (radial_identity_at normal_chart_metric)
open P202.Geometry.ParallelTransport (hasVelocityWithinAt_mono covariantDerivative_mono)
open P202.Geometry.CurveCovariantDerivative (velocity_coordinates covariantDerivative_unique
  derivative_section_field)

def StraightRays (C : Connection (tangentBundle S)) (d : TangentIndex S) (ρ : ℝ) :=
  ∀ x ∈ disk n ρ, ∃ q : ℝ → Phase S, IsGeodesicOn S C (Icc 0 1) q ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (q t).1 = chartPoint d (t • x)

theorem chart_data (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (p : X) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (he : IsOrthonormalCoordinates g p E)
    (c : ModelChart n .euclidean X) (hc : IsNormalChart g F p E ρ c) :
    let d : TangentIndex S := ⟨c,hc.2.1⟩
    disk n ρ ⊆ euclideanChartDomain d ∧ StraightRays C d ρ ∧
    ∀ i j, P202.LeviCivitaData.metricMatrix g d (chartPoint d 0) i j =
      if i = j then 1 else 0 := by
  let d : TangentIndex S := ⟨c,hc.2.1⟩
  have hinside (x : Euclidean n) (hx : x ∈ disk n ρ) : tangentNorm g p (E.symm x) < ρ :=
    (show x ∈ {y | tangentNorm g p (E.symm y) < ρ} by rw [disk_eq g p E he]; exact hx)
  refine ⟨fun x hx => ?_,?_,?_⟩
  · change euclideanModelPoint x ∈ c.target
    rw [hc.2.2.2.2.1]
    exact hinside x hx
  · intro x hx
    let v := E.symm x
    have h0 := (hF ⟨p,v⟩).1
    have h1 : 1 ∈ (F.interval ⟨p,v⟩).carrier :=
      (hc.2.2.2.2.2 (euclideanModelPoint x) (hinside x hx)).1
    have hsub := (F.interval ⟨p,v⟩).ordConnected.out h0 h1
    refine ⟨F.curve ⟨p,v⟩,fun t ht => (hF ⟨p,v⟩).2.2.1 t (hsub ht), fun t ht => ?_⟩
    rw [← (radial_identity_at C F hF p v t (hsub ht)).2, show t • v = E.symm (t • x) from
      (E.symm.map_smul t x).symm]
    exact (hc.2.2.2.2.2 (euclideanModelPoint (t • x)) (hinside _ (disk_star x hx t ht))).2
  · have h : chartPoint d 0 = p := by
      have e : euclideanModelPoint (0 : Euclidean n) = c p := Subtype.ext hc.2.2.2.1.symm
      change c.symm (euclideanModelPoint 0) = p
      rw [e,c.left_inv hc.2.2.1]
    rw [h]
    exact normal_chart_metric C F hF g p E he ρ c hc

theorem line_velocity {c : ℝ → X} {x : Euclidean n} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : c t ∈ (tangentBundle S).baseSet d)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, (d.val (c s)).val = s • x)
    (v : TangentSpace S (c t)) (hv : HasVelocityWithinAt S c (Icc 0 1) t v) :
    (tangentBundle S).fiberCoordinates d (c t) hp v = x := by
  have hc : c t ∈ d.val.source := (tangentRealization S).baseSet d ▸ hp
  refine ((tangentRealization S).coordinates d (c t) hc v).trans ?_
  have a := velocity_coordinates hv ht d.val d.property hc
  have b : HasDerivAt (fun s : ℝ => s • x) x t := by simpa using (hasDerivAt_id' t).smul_const x
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ a
    (b.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin he) ht)

set_option maxHeartbeats 1400000 in
theorem build_frame (hC : IsLeviCivita g C) (hρ : 0 < ρ)
    (hin : disk n ρ ⊆ euclideanChartDomain d) (rays : StraightRays C d ρ)
    (metric0 : ∀ i j, P202.LeviCivitaData.metricMatrix g d (chartPoint d 0) i j =
      if i = j then 1 else 0) : Nonempty (RadialFrame d g C (ρ/2)) := by
  classical
  obtain ⟨R,hr⟩ := extend_disk d hρ hin id contDiffOn_id
  choose Y hy using fun i : Fin n => extend_disk d hρ hin (fun _ => Pi.single i 1) contDiffOn_const
  choose f hf hsol using fun i : Fin n =>
    radial_solution (parallelRhs C d) ((smooth_rhs C d).mono hin) (Pi.single i 1)
  choose Z hz using fun i => extend_disk d hρ hin (f i) (hf i)
  have sub : disk n (ρ/2) ⊆ disk n ρ := disk_mono (half_lt_self hρ).le
  have properties (x : Euclidean n) (hx : x ∈ disk n (ρ/2)) :
      (∀ i j, g.form (chartPoint d x) ((Z i).val (chartPoint d x))
        ((Z j).val (chartPoint d x)) = if i = j then 1 else 0) ∧
      (∀ i, g.form (chartPoint d x) (R.val (chartPoint d x)) ((Z i).val (chartPoint d x)) = x i) ∧
      (∀ i, (C.cov R (Z i)).val (chartPoint d x) = 0) := by
    have hx' := sub hx
    obtain ⟨q,hq,eq⟩ := rays x hx'
    let c : ℝ → X := fun t => (q t).1
    have hbase (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : c t ∈ (tangentBundle S).baseSet d := by
      rw [(tangentRealization S).baseSet,show c t = _ from eq t ht]
      exact d.val.map_target (hin (disk_star x hx' t ht))
    have hline (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (d.val (c t)).val = t • x := by
      rw [show c t = _ from eq t ht,chartPoint,d.val.right_inv (hin (disk_star x hx' t ht))]
      rfl
    have hvel (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasVelocityWithinAt S c (Icc 0 1) t (q t).2 :=
      hasVelocityWithinAt_mono (hq t ht).1 (subset_univ _)
    have hcoord (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
      line_velocity ht (hbase t ht) hline (q t).2 (hvel t ht)
    have hZ (i : Fin n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        (Z i).val (c t) = ((tangentBundle S).trivialization d).symm (c t) (f i (t • x)) := by
      rw [show c t = _ from eq t ht]
      exact hz i _ (disk_star x hx t ht)
    have hpar (i : Fin n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasCovariantDerivativeWithinAt C c (fun s => (Z i).val (c s)) (Icc 0 1) t 0 :=
      parallel_along_chart_line d C x c (Z i) (f i) hbase hline (hZ i) (hsol i x hx').2
        t ht (q t).2 (hvel t ht) (hcoord t ht)
    have hvpar (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasCovariantDerivativeWithinAt C c (fun s => (q s).2) (Icc 0 1) t 0 :=
      covariantDerivative_mono (hq t ht).2 (subset_univ _)
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have e0 : c 0 = chartPoint d 0 := by simpa [c] using eq 0 h0
    have e1 : c 1 = chartPoint d x := by simpa [c] using eq 1 h1
    have z0 (i : Fin n) : (Z i).val (c 0) = coordinateVector d i (c 0) := by
      rw [hZ i 0 h0,zero_smul,(hsol i x hx').1]
      rfl
    have g0 (i j : Fin n) : g.form (c 0) (coordinateVector d i (c 0))
        (coordinateVector d j (c 0)) = if i = j then 1 else 0 := by
      rw [e0]
      exact metric0 i j
    have rend : R.val (c 1) = (q 1).2 := by
      have h : R.val (c 1) = ((tangentBundle S).trivialization d).symm (c 1) x := by
        rw [e1]
        exact hr x hx
      rw [h]
      exact ((tangentBundle S).fiberCoordinates d (c 1) (hbase 1 h1)).symm_apply_eq.mpr
        (hcoord 1 h1).symm
    rw [← e1]
    refine ⟨fun i j => ?_,fun i => ?_,fun i => ?_⟩
    · have h := pairing_endpoints hC c _ _ (hpar i) (hpar j)
      rw [h,z0,z0]
      exact g0 i j
    · have h := pairing_endpoints hC c (fun t => (q t).2) (fun t => (Z i).val (c t))
        hvpar (hpar i)
      have hv0 := P202.Geometry.LeviCivita.coordinate_expansion d (c 0) (hbase 0 h0) (q 0).2
      rw [hcoord 0 h0] at hv0
      rw [rend,h,z0,← hv0,map_sum,LinearMap.sum_apply]
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,g0,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have vv : HasVelocityWithinAt S c (Icc 0 1) 1 (R.val (c 1)) := by
        rw [rend]
        exact hvel 1 h1
      exact covariantDerivative_unique C h1 (uniqueDiffOn_Icc zero_lt_one 1 h1)
        (derivative_section_field C (Z i) R h1 vv) (hpar i 1 h1)
  refine ⟨⟨sub.trans hin,Y,Z,R,fun x hx i => hy i x hx,hr,fun x hx => (properties x hx).1,
    ?_,fun x hx => (properties x hx).2.1,fun x hx => (properties x hx).2.2⟩⟩
  intro x hx v
  have hp : chartPoint d x ∈ (tangentBundle S).baseSet d := by
    rw [(tangentRealization S).baseSet]
    exact d.val.map_target (hin (sub hx))
  exact basis_expansion (g := g) (chartPoint d x) ((tangentBundle S).fiberCoordinates d _ hp)
    (fun i => (Z i).val (chartPoint d x)) (properties x hx).1 v

theorem frames : FrameExistence := by
  intro n X _ _ _ S g C F hC hF p E he ρ c hc
  obtain ⟨hin,hr,hm⟩ := chart_data F hF p E he c hc
  exact build_frame hC hc.1 hin hr hm

theorem estimate : Specs.IndexGeometry.GEO12.NormalBounds.estimate := estimate_of_frames frames

end IndexGeometry.GEO12.Support.NormalBounds
end
