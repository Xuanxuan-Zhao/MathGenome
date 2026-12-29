import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GRotationDerivatives
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHarmonics
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSurfacePolar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace A056.Geometry.GRotationDerivatives
variable {n m l : ℕ} {f g : UnitSphere n → ℝ}

private abbrev e (i : Fin n) : E n := EuclideanSpace.single i 1
private def V (i j : Fin n) (x : E n) := x i • e j - x j • e i

private def R (i j : Fin n) (t : ℝ) (x : E n) : E n :=
  x + ((Real.cos t - 1) * x i - Real.sin t * x j) • e i +
    (Real.sin t * x i + (Real.cos t - 1) * x j) • e j

private lemma Rnorm {i j : Fin n} (h : i ≠ j) (t : ℝ) (x : E n) : ‖R i j t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [R, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, e, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  simp [h,h.symm]
  linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq t

private def ortho {i j : Fin n} (h : i ≠ j) (t : ℝ) : O n :=
  let a : E n →ₗᵢ[ℝ] E n :=
    { toFun := R i j t
      map_add' := by
        intro x y
        simp [R, mul_add, add_smul, sub_smul]
        abel
      map_smul' := by
        intro r x
        simp [R, smul_add, smul_smul, smul_sub, sub_smul, mul_add, mul_left_comm]
      norm_map' := Rnorm h t }
  LinearIsometryEquiv.ofSurjective a
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := a.toLinearMap) rfl).mp a.injective)

private def path {i j : Fin n} (h : i ≠ j) (t : ℝ) (u : UnitSphere n) :=
  rotateSphere u (ortho h t)

@[simp] private lemma path_zero {i j : Fin n} (h : i ≠ j) (u : UnitSphere n) :
    path h 0 u = u := by
  apply Subtype.ext
  change R i j 0 u.val = u.val
  simp [R]

private lemma velocity {i j : Fin n} (h : i ≠ j) (u : UnitSphere n) (t : ℝ) :
    HasDerivAt (fun s => (path h s u).val) (V i j (path h t u).val) t := by
  let x := u.val
  have c := (Real.hasDerivAt_cos t).sub_const 1
  have s := Real.hasDerivAt_sin t
  have d := ((hasDerivAt_const t x).add
    (((c.mul_const (x i)).sub (s.mul_const (x j))).smul_const (e i))).add
    (((s.mul_const (x i)).add (c.mul_const (x j))).smul_const (e j))
  change HasDerivAt (fun s => R i j s x) (V i j (R i j t x)) t
  convert d using 1
  · rfl
  simp [V, R, e, h, h.symm]
  module

private def N (x : E n) := ‖x‖⁻¹ • x
private lemma Nu (u : UnitSphere n) : N u.val = u.val := by simp [N]
private lemma nz (u : UnitSphere n) : u.val ≠ 0 := by
  exact norm_ne_zero_iff.mp (by simp)
private lemma Ns {x : E n} (hx : x ≠ 0) : N x ∈ UnitSphere n := by
  simp [N, UnitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
private lemma Nd {x : E n} (hx : x ≠ 0) : ContDiffAt ℝ ∞ N x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private lemma radial_eq (f : UnitSphere n → ℝ) {x : E n} (hx : x ≠ 0) :
    sphereRadialExtension f x = f ⟨N x, Ns hx⟩ := by
  simp [sphereRadialExtension, hx, N]

private lemma ext_eq {u : UnitSphere n} {F : E n → ℝ}
    (h : ∀ᶠ v in 𝓝 u, F v.val = f v) :
    sphereRadialExtension f =ᶠ[𝓝 u.val] F ∘ N := by
  have h' : ∀ᶠ x in 𝓝[UnitSphere n] u.val, F x = sphereRadialExtension f x := by
    apply (eventually_nhds_subtype_iff _ u _).mp
    simpa only [sphereRadialExtension_apply] using h
  have ht : Tendsto N (𝓝 u.val) (𝓝[UnitSphere n] u.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [Nu] using (Nd (nz u)).continuousAt.tendsto,
      (eventually_ne_nhds (nz u)).mono fun _ hx => Ns hx⟩
  filter_upwards [ht.eventually h', eventually_ne_nhds (nz u)] with x he hx
  exact (radial_eq f hx).trans ((sphereRadialExtension_apply f ⟨_, Ns hx⟩).symm.trans he.symm)

private lemma radialD (hf : SphereSmooth f) (u : UnitSphere n) :
    ContDiffAt ℝ ∞ (sphereRadialExtension f) u.val := by
  obtain ⟨F,U,ho,hu,hF,he⟩ := hf u
  have d : ContDiffAt ℝ ∞ F (N u.val) := by rw [Nu]; exact hF.contDiffAt (ho.mem_nhds hu)
  apply (d.comp _ (Nd (nz u))).congr_of_eventuallyEq
  apply ext_eq
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hu)).mono he

private lemma along {i j : Fin n} (h : i ≠ j) (hf : SphereSmooth f)
    (u : UnitSphere n) (t : ℝ) :
    HasDerivAt (fun s => f (path h s u)) (rotationDerivative i j f (path h t u)) t := by
  have d := ((radialD hf (path h t u)).differentiableAt (by simp)).hasFDerivAt
  simpa [Function.comp_def, V, e, rotationDerivative] using
    d.comp_hasDerivAt t (velocity h u t)

theorem intrinsic (i j : Fin n) (f : UnitSphere n → ℝ) (u : UnitSphere n)
    (F : E n → ℝ) (hd : DifferentiableAt ℝ F u.val)
    (he : ∀ᶠ v in 𝓝 u, F v.val = f v) :
    rotationDerivative i j f u = fderiv ℝ F u.val (V i j u.val) := by
  by_cases h : i = j
  · subst j; simp [V, rotationDerivative]
  have d : DifferentiableAt ℝ (sphereRadialExtension f) u.val := by
    have dF : DifferentiableAt ℝ F (N u.val) := by rwa [Nu]
    exact (dF.comp _ ((Nd (nz u)).differentiableAt (by simp))).congr_of_eventuallyEq (ext_eq he)
  have v : HasDerivAt (fun s => (path h s u).val) (V i j u.val) 0 := by
    simpa using velocity h u 0
  have ht : Tendsto (fun s => path h s u) (𝓝 0) (𝓝 u) :=
    tendsto_subtype_rng.mpr (by simpa using v.continuousAt.tendsto)
  rw [← path_zero h u] at hd d
  have a := d.hasFDerivAt.comp_hasDerivAt 0 v
  have b := hd.hasFDerivAt.comp_hasDerivAt 0 v
  have eq := a.unique (b.congr_of_eventuallyEq (by
    filter_upwards [ht.eventually he] with t ht'
    simp [ht']))
  simpa [rotationDerivative, V, e] using eq

theorem smooth (i j : Fin n) {f : UnitSphere n → ℝ} (hf : SphereSmooth f) :
    SphereSmooth (rotationDerivative i j f) := by
  intro u
  obtain ⟨F,U,ho,hu,hF,he⟩ := hf u
  refine ⟨fun x => fderiv ℝ F x (V i j x), U, ho, hu, ?_, ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ((hF.contDiffAt (ho.mem_nhds hx)).fderiv_right (by simp)).clm_apply
    exact (((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.contDiffAt).smul contDiffAt_const).sub
      (((EuclideanSpace.proj j : E n →L[ℝ] ℝ).contDiff.contDiffAt).smul contDiffAt_const)
  · intro v hv
    apply Eq.symm
    apply intrinsic i j f v F ((hF.contDiffAt (ho.mem_nhds hv)).differentiableAt (by simp))
    exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hv)).mono he

private lemma cts (hf : SphereSmooth f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u
  simpa [Function.comp_def] using
    (radialD hf u).continuousAt.comp (continuous_subtype_val.continuousAt (x := u))

private instance fin : IsFiniteMeasure (σ n) := by unfold σ; infer_instance

private lemma int (hf : SphereSmooth f) : Integrable f (σ n) :=
  (cts hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma prodInt (hf : SphereSmooth f) (hg : SphereSmooth g) :
    Integrable (fun u => f u * g u) (σ n) :=
  ((cts hf).mul (cts hg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem skew (i j : Fin n) {f g : UnitSphere n → ℝ} (hf : SphereSmooth f) (hg : SphereSmooth g) :
    (∫ u, rotationDerivative i j f u * g u ∂σ n) =
      -(∫ u, f u * rotationDerivative i j g u ∂σ n) := by
  by_cases h : i = j
  · subst j; simp [rotationDerivative]
  let A := fun u => f u * g u
  let B := fun u => rotationDerivative i j f u * g u + f u * rotationDerivative i j g u
  have ca : Continuous A := (cts hf).mul (cts hg)
  have cb : Continuous B := ((cts (smooth i j hf)).mul (cts hg)).add
    ((cts hf).mul (cts (smooth i j hg)))
  have cp (t : ℝ) : Continuous (path h t) :=
    ((ortho h t).continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cb.continuousOn
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := σ n) (x₀ := (0 : ℝ)) (F := fun t => A ∘ path h t)
    (F' := fun t => B ∘ path h t) (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun t => (ca.comp (cp t)).aestronglyMeasurable)
    ((ca.comp (cp 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cb.comp (cp 0)).aestronglyMeasurable
    (ae_of_all _ fun u t _ => hC _ (mem_univ _)) (integrable_const _)
    (ae_of_all _ fun u t _ => (along h hf u t).mul (along h hg u t))
  have eq (t : ℝ) : (∫ u, (A ∘ path h t) u ∂σ n) = ∫ u, A u ∂σ n := by
    exact (integral_map (cp t).aemeasurable ca.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ u, A u ∂μ) (surface_invariant (ortho h t)))
  have hd := d.2
  simp only [eq] at hd
  simp only [Function.comp_apply, path_zero, B] at hd
  have hz := hd.unique (hasDerivAt_const _ _)
  rw [integral_add (prodInt (smooth i j hf) hg) (prodInt hf (smooth i j hg))] at hz
  exact eq_neg_of_add_eq_zero_left hz

private lemma expand (hf : SphereSmooth f) (hg : SphereSmooth g) :
    (∫ u, sphereLaplacian f u * g u ∂σ n) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ∫ u, rotationDerivative i j (rotationDerivative i j f) u * g u ∂σ n := by
  simp only [sphereLaplacian, Finset.sum_mul]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
      prodInt (smooth i j (smooth i j hf)) hg
  · exact fun i _ => integrable_finsetSum _ fun j _ => prodInt (smooth i j (smooth i j hf)) hg

theorem symmetric (hf : SphereSmooth f) (hg : SphereSmooth g) :
    (∫ u, sphereLaplacian f u * g u ∂σ n) = ∫ u, f u * sphereLaplacian g u ∂σ n := by
  simp_rw [mul_comm (f _) (sphereLaplacian g _)]
  rw [expand hf hg, expand hg hf]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [skew i j (smooth i j hf) hg, skew i j (smooth i j hg) hf]
  simp_rw [mul_comm (rotationDerivative i j g _)]

private lemma decomp (i : Fin n) (x v : E n) (hi : x i ≠ 0) (hv : ⟪x,v⟫_ℝ = 0) :
    v = ∑ j, (v j / x i) • V i j x := by
  have he : ∑ j, v j • e j = v := by
    ext k
    simp [e, Pi.single_apply]
  have h0 : ∑ j, v j * x j = 0 := by simpa [PiLp.inner_apply] using hv
  unfold V
  simp_rw [smul_sub, smul_smul, div_mul_cancel₀ _ hi, div_mul_eq_mul_div]
  rw [Finset.sum_sub_distrib, he, ← Finset.sum_smul, ← Finset.sum_div, h0,
    zero_div, zero_smul, sub_zero]

private def coeff (i j : Fin n) (p : E m → UnitSphere n) (x : E m) : E m →L[ℝ] ℝ :=
  ((p x).val i)⁻¹ • (EuclideanSpace.proj j : E n →L[ℝ] ℝ).comp
    (fderiv ℝ (fun y => (p y).val) x)

variable {U : Set (E m)} (ho : IsOpen U) (p : E m → UnitSphere n)
  (hp : ContDiffOn ℝ ∞ (fun x => (p x).val) U)
  {i : Fin n} (hi : ∀ x ∈ U, (p x).val i ≠ 0)

include ho hp hi in
private lemma coeffD (j : Fin n) : ContDiffOn ℝ ∞ (coeff i j p) U := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hp).2
  have hc := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp_contDiffOn hp
  exact (hc.inv hi).smul (contDiffOn_const.clm_comp hd)

include ho hp hi in
private lemma chartD (hf : SphereSmooth f) {x : E m} (hx : x ∈ U) :
    HasFDerivAt (f ∘ p) (∑ j, rotationDerivative i j f (p x) • coeff i j p x) x := by
  let q := fun y => (p y).val
  have d : HasFDerivAt q (fderiv ℝ q x) x :=
    ((hp.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have dz : HasFDerivAt (fun _ : E m => (1 : ℝ)) (2 • (innerSL ℝ (q x)).comp (fderiv ℝ q x)) x := by
    simpa [q] using d.norm_sq
  have dd := ((radialD hf (p x)).differentiableAt (by simp)).hasFDerivAt.comp x d
  have eq : sphereRadialExtension f ∘ q = f ∘ p := by ext; simp [q]
  rw [eq] at dd
  convert dd using 1
  ext w
  have ht : ⟪q x, fderiv ℝ q x w⟫_ℝ = 0 := by
    have hh := DFunLike.congr_fun (dz.unique (hasFDerivAt_const (1:ℝ) x)) w
    simp at hh; exact hh
  rw [ContinuousLinearMap.comp_apply, decomp i (q x) _ (hi x hx) ht, map_sum,
    sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [coeff, V, e, rotationDerivative, q, div_eq_mul_inv]
  ring

theorem chart :
  ∀ {n m : ℕ} (i : Fin n) {U : Set (E m)} (_hU : IsOpen U)
    (p : E m → UnitSphere n), ContDiffOn ℝ ∞ (fun x => (p x).val) U →
    (∀ x ∈ U, (p x).val i ≠ 0) → ∀ w : E m,
    (∀ j : Fin n, ContDiffOn ℝ ∞ (fun x =>
      (fderiv ℝ (fun y => (p y).val) x w) j / (p x).val i) U) ∧
    ∀ {f : UnitSphere n → ℝ}, SphereSmooth f → ∀ x ∈ U,
      fderiv ℝ (f ∘ p) x w = ∑ j : Fin n,
        ((fderiv ℝ (fun y => (p y).val) x w) j / (p x).val i) *
          rotationDerivative i j f (p x) := by
  intro n m i U ho p hp hi w
  constructor
  · intro j
    simpa [coeff, div_eq_mul_inv, mul_comm] using
      (coeffD ho p hp hi j).clm_apply (contDiffOn_const (c := w))
  · intro f hf x hx
    rw [(chartD ho p hp hi hf hx).fderiv, sum_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [coeff, div_eq_mul_inv]; ring

private def normal (a : ℕ → UnitSphere n → ℝ) : Prop :=
  ∀ L : List (Fin n × Fin n), ∃ b : ℕ → ℝ, Summable b ∧
    ∀ k u, ‖L.foldr (fun ij g => rotationDerivative ij.1 ij.2 g) (a k) u‖ ≤ b k

private lemma shift {a : ℕ → UnitSphere n → ℝ} (ha : normal a) (i j : Fin n) :
    normal (fun k => rotationDerivative i j (a k)) := by
  intro L
  simpa [List.foldr_append] using ha (L ++ [(i,j)])

include ho hp hi in
private lemma seriesD (a : ℕ → UnitSphere n → ℝ) (ha : ∀ k, SphereSmooth (a k))
    (hb : normal a) {x : E m} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' k, a k (p y))
      (∑ j, (∑' k, rotationDerivative i j (a k) (p x)) • coeff i j p x) x := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  choose C hC using fun j => (isCompact_closedBall x r).exists_bound_of_continuousOn
    ((coeffD ho p hp hi j).continuousOn.mono hsub)
  choose b sb bound using fun j => hb [(i,j)]
  obtain ⟨b₀,s₀,h₀⟩ := hb []
  have sa : Summable (fun k => a k (p x)) :=
    .of_norm_bounded s₀ (fun k => h₀ k _)
  have sr (j : Fin n) : Summable (fun k => rotationDerivative i j (a k) (p x)) :=
    .of_norm_bounded (sb j) (fun k => bound j k _)
  have hs := hasSum_sum (s := Finset.univ) fun j _ => (sr j).hasSum.smul_const (coeff i j p x)
  rw [← hs.tsum_eq]
  refine hasFDerivAt_tsum_of_isPreconnected
    (f := fun k y => a k (p y))
    (f' := fun k y => ∑ j, rotationDerivative i j (a k) (p y) • coeff i j p y)
    (u := fun k => ∑ j, b j k * C j)
    (summable_sum fun j _ => (sb j).mul_right _) Metric.isOpen_ball
    (convex_ball x r).isPreconnected
    (fun k y hy => chartD ho p hp hi (ha k) (hsub (Metric.ball_subset_closedBall hy)))
    ?_ (Metric.mem_ball_self hr) sa (Metric.mem_ball_self hr)
  intro k y hy
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul (bound j k (p y)) (hC j y (Metric.ball_subset_closedBall hy))
    (norm_nonneg _) ((norm_nonneg _).trans (bound j k (p y)))

include ho hp hi in
private lemma seriesSmooth (a : ℕ → UnitSphere n → ℝ) (ha : ∀ k, SphereSmooth (a k))
    (hb : normal a) : ContDiffOn ℝ ∞ (fun y => ∑' k, a k (p y)) U := by
  rw [contDiffOn_infty]
  intro r
  induction r generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (seriesD ho p hp hi a ha hb hx).continuousAt.continuousWithinAt
  | succ r ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (seriesD ho p hp hi a ha hb hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    apply ContDiffOn.congr _ (fun x hx => (seriesD ho p hp hi a ha hb hx).fderiv)
    exact ContDiffOn.sum fun j _ =>
      (ih _ (fun k => smooth i j (ha k)) (shift hb i j)).smul
        ((coeffD ho p hp hi j).of_le (by simp))

theorem summation (a : ℕ → UnitSphere n → ℝ) (ha : ∀ k, SphereSmooth (a k))
    (hb : normal a) : SphereSmooth (fun u => ∑' k, a k u) := by
  intro u
  obtain ⟨i,hi⟩ : ∃ i, u.val i ≠ 0 := by
    by_contra! h
    exact nz u (by ext i; exact h i)
  let p : E n → UnitSphere n := fun x => if hx : x = 0 then u else ⟨N x, Ns hx⟩
  let U : Set (E n) := {x | x i ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous continuous_const
  have h0 (x : E n) (hx : x ∈ U) : x ≠ 0 := fun he => hx (by rw [he]; rfl)
  have hq (x : E n) (hx : x ∈ U) : (p x).val = N x := by simp [p, h0 x hx]
  have hd : ContDiffOn ℝ ∞ (fun x => (p x).val) U :=
    ContDiffOn.congr (fun x hx => (Nd (h0 x hx)).contDiffWithinAt) hq
  have hn (x : E n) (hx : x ∈ U) : (p x).val i ≠ 0 := by
    rw [hq x hx]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (h0 x hx))) hx
  refine ⟨_, U, ho, hi, seriesSmooth ho p hd hn a ha hb, ?_⟩
  intro v hv
  have he : p v.val = v := Subtype.ext ((hq _ hv).trans (Nu v))
  simp [he]

open MvPolynomial
private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
private def Xrot (i j : Fin n) (P : Poly n) := MvPolynomial.X i * pderiv j P - MvPolynomial.X j * pderiv i P
private def ev (P : Poly n) (x : E n) := aeval (fun i => x i) P

private lemma polyD (P : Poly n) (i j : Fin n) (x : E n) :
    ∃ D : E n →L[ℝ] ℝ, HasFDerivAt (ev P) D x ∧ D (V i j x) = ev (Xrot i j P) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, by simp [ev, Xrot]⟩
    convert (hasFDerivAt_const (𝕜 := ℝ) a x) using 1
    ext y; simp [ev]
  | add P Q hP hQ =>
    obtain ⟨D,d,eD⟩ := hP
    obtain ⟨B,b,eB⟩ := hQ
    refine ⟨D + B, ?_, ?_⟩
    · convert d.add b using 1
      ext y; simp [ev]
    · rw [add_apply,eD,eB]
      simp [ev,Xrot]; ring
  | mul_X P k hP =>
    obtain ⟨D,d,eD⟩ := hP
    have dk := (EuclideanSpace.proj k : E n →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h := d.mul dk
    refine ⟨ev P x • (EuclideanSpace.proj k : E n →L[ℝ] ℝ) + x k • D, ?_, ?_⟩
    · convert! h using 1
      ext y
      simp [ev]
    · rw [add_apply, smul_apply, smul_apply, eD]
      simp [ev, Xrot, V, e, Pi.single_apply]
      split_ifs <;> try simp only [map_zero]
      all_goals ring

private lemma polyX (P : Poly n) (i j : Fin n) :
    rotationDerivative i j (restrictPolynomial n P) = restrictPolynomial n (Xrot i j P) := by
  funext u
  obtain ⟨D,d,h⟩ := polyD P i j u.val
  rw [intrinsic i j (restrictPolynomial n P) u (ev P) d.differentiableAt (Eventually.of_forall fun _ => rfl), d.fderiv]
  exact h

private def A (P : Poly n) (i j : Fin n) : Poly n :=
  MvPolynomial.X i ^ 2 * pderiv j (pderiv j P) - MvPolynomial.X i * pderiv i (MvPolynomial.X j * pderiv j P) -
    MvPolynomial.X i * pderiv i P + (if i = j then 2 * MvPolynomial.X i * pderiv i P else 0)

private lemma diag (P : Poly n) (i : Fin n) : A P i i = 0 := by
  simp [A]; ring

private lemma pair (P : Poly n) (i j : Fin n) (h : i < j) :
    Xrot i j (Xrot i j P) = A P i j + A P j i := by
  simp [A, Xrot, h.ne, h.ne']
  ring

private lemma allPairs (P : Poly n) :
    (∑ i, ∑ j ∈ Finset.Ioi i, Xrot i j (Xrot i j P)) = ∑ i, ∑ j, A P i j := by
  have hi (i : Fin n) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
  calc
    _ = ∑ i, ∑ j ∈ Finset.Ioi i, (A P i j + A P j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        pair P i j (Finset.mem_Ioi.mp hj)
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, hi, Finset.sum_filter]
      rw [Finset.sum_comm (f := fun i j => if i < j then A P j i else 0),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h|h|h
      · simp [h, not_lt.mpr h.le]
      · subst j; simp [diag]
      · simp [h, not_lt.mpr h.le]

private lemma row (P : Poly n) (h : P.IsHomogeneous l)
    (hz : ∑ j, pderiv j (pderiv j P) = 0) (i : Fin n) :
    ∑ j, A P i j = -(l : Poly n) * (MvPolynomial.X i * pderiv i P) -
      (n : Poly n) * (MvPolynomial.X i * pderiv i P) + 2 * (MvPolynomial.X i * pderiv i P) := by
  simp only [A, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← map_sum, h.sum_X_mul_pderiv, hz, map_nsmul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [nsmul_eq_mul]
  ring

theorem eigen {Y : UnitSphere n → ℝ} (hY : Y ∈ sphericalHarmonics n l) (u : UnitSphere n) :
    sphereLaplacian Y u = -((l : ℝ) * (l + n - 2)) * Y u := by
  obtain ⟨P,h,hz,he⟩ := (mem_sphericalHarmonics_iff Y).mp hY
  have hy : restrictPolynomial n P = Y := funext he
  rw [← hy, sphereLaplacian]
  simp_rw [polyX]
  have hs : (∑ i, ∑ j ∈ Finset.Ioi i, Xrot i j (Xrot i j P)) =
      -(l : Poly n) * (l • P) - (n : Poly n) * (l • P) + 2 * (l • P) := by
    rw [allPairs]
    simp_rw [row P h hz, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h.sum_X_mul_pderiv]
  change (∑ i, ∑ j ∈ Finset.Ioi i, aeval (fun k => u.val k) (Xrot i j (Xrot i j P))) =
    -((l : ℝ) * (l + n - 2)) * aeval (fun k => u.val k) P
  simp only [← map_sum, hs, map_add, map_sub, map_mul, map_neg, map_natCast,
    map_ofNat, nsmul_eq_mul]
  ring

end A056.Geometry.GRotationDerivatives
