import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicBasis
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SphereCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HarmonicAlgebra
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C03_LP_DENSITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_COMPACT_REGULARITY
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ComplexConjugate
namespace JointExpansions.AN16.HarmonicBasis
open SphereCalculus

local instance prob : IsProbabilityMeasure sphereAreaProb := area.2
local instance pos : sphereAreaProb.IsOpenPosMeasure := by
  haveI := (PolarVolume.sphere 3).2.1
  exact Measure.isOpenPosMeasure_smul _ (by positivity)

variable {l : ℕ}

lemma cont {f} (hf : f ∈ sphericalHarmonics l) : Continuous f :=
  continuous_sphere f (harmonic_smooth l f hf)

def includeL2 (l : ℕ) : sphericalHarmonics l →ₗ[ℂ] SphereL2 :=
  (ContinuousMap.toLp 2 sphereAreaProb ℂ).toLinearMap.comp
    ({ toFun := fun f => (⟨f.val, cont f.property⟩ : C(Direction 3, ℂ))
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : sphericalHarmonics l →ₗ[ℂ] C(Direction 3, ℂ))

lemma include_ae (f : sphericalHarmonics l) :
    ⇑(includeL2 l f) =ᵐ[sphereAreaProb] f.val :=
  ContinuousMap.coeFn_toLp (μ := sphereAreaProb) (p := 2) (𝕜 := ℂ)
    (⟨f.val, cont f.property⟩ : C(Direction 3, ℂ))

def equiv (l : ℕ) : sphericalHarmonics l ≃ₗ[ℂ] harmonicL2 l :=
  LinearEquiv.ofBijective ((includeL2 l).codRestrict (harmonicL2 l)
    (fun f => ⟨_, f.property, include_ae f⟩)) (by
      constructor
      · intro f g h
        have e : includeL2 l f = includeL2 l g := congrArg Subtype.val h
        apply Subtype.ext
        apply ((cont f.property).ae_eq_iff_eq (μ := sphereAreaProb) (cont g.property)).mp
        exact (include_ae f).symm.trans (e.symm ▸ include_ae g : ⇑(includeL2 l f) =ᵐ[_] g.val)
      · intro u
        obtain ⟨f,hf,hu⟩ := u.property
        exact ⟨⟨f,hf⟩, Subtype.ext (Lp.ext ((include_ae ⟨f,hf⟩).trans hu.symm))⟩)

local instance finite (l : ℕ) : FiniteDimensional ℂ (harmonicL2 l) := by
  haveI := harmonic_finite l
  exact Module.Finite.of_surjective _ (equiv l).surjective

theorem dimension : Expected.HarmonicBasis.dimension := by
  intro l
  exact (equiv l).finrank_eq.symm.trans (HarmonicAlgebra.harmonicDimension l)

lemma representative (u : harmonicL2 l) :
    ⇑u.val =ᵐ[sphereAreaProb] ((equiv l).symm u).val := by
  have h := include_ae ((equiv l).symm u)
  change ⇑((equiv l) ((equiv l).symm u)).val =ᵐ[_] _ at h
  rwa [LinearEquiv.apply_symm_apply] at h

private def pair (f g : Direction 3 → ℂ) := ∫ x, f x * conj (g x) ∂sphereAreaProb

private lemma pair_norm {f : Direction 3 → ℂ} {u : SphereL2}
    (hu : ⇑u =ᵐ[sphereAreaProb] f) : pair f f = (‖u‖ : ℂ)^2 := by
  refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [RCLike.inner_apply, hx]

private lemma energy {m : ℕ} {f g} (hf : f ∈ sphericalHarmonics l)
    (hg : g ∈ sphericalHarmonics m) :
    ∑ j, pair (rotationDeriv j f) (rotationDeriv j g) =
      ((l : ℂ)*(l+1)) * pair f g := by
  have e (j) : pair (rotationDeriv j f) (rotationDeriv j g) =
      -pair (rotationDeriv j (rotationDeriv j f)) g :=
    by
      apply neg_eq_iff_eq_neg.mp
      exact Eq.symm (skew j _ _ (harmonic_smooth l _ (differentiate l f hf j))
        (harmonic_smooth m g hg))
  simp_rw [e, pair]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum, ← integral_neg, ← integral_const_mul]
  · apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.sum_mul, ← sumSquares f (harmonic_smooth l f hf), eigenvalue l f hf]
    ring
  · intro j _
    exact ((cont (differentiate l _ (differentiate l f hf j) j)).mul
      (cont hg).star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def polys : Subalgebra ℂ C(Direction 3, ℂ) where
  carrier := {f | ∃ p : Poly3, sphereRestriction p = ⇑f}
  algebraMap_mem' c := ⟨MvPolynomial.C c, by
    funext x
    change MvPolynomial.aeval (fun i => (x.val i : ℂ)) _ = c
    simp⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q, by rw [map_add,hp,hq]; rfl⟩
  mul_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p*q, ?_⟩
    funext x
    change MvPolynomial.aeval (fun i => (x.val i : ℂ)) (p*q) = f x * g x
    rw [map_mul]
    exact congrArg₂ (· * ·) (congrFun hp x) (congrFun hq x)

private lemma poly_cont (p : Poly3) : Continuous (sphereRestriction p) :=
  (ambient_smooth p).continuous.comp continuous_subtype_val

private lemma sep : polys.SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
    by_contra! e
    exact h (Subtype.ext (by ext i; exact e i))
  let p : Poly3 := MvPolynomial.X i
  refine ⟨sphereRestriction p, ⟨⟨_,poly_cont p⟩, ⟨p,rfl⟩,rfl⟩, ?_⟩
  change MvPolynomial.aeval (fun j => (x.val j : ℂ)) p ≠
    MvPolynomial.aeval (fun j => (y.val j : ℂ)) p
  simpa [p]

private lemma closed_star : ∀ f ∈ polys, star f ∈ polys := by
  rintro f ⟨p,hp⟩
  suffices ∃ q, sphereRestriction q = star (sphereRestriction p) by
    rw [hp] at this
    exact this
  clear hp f
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨MvPolynomial.C (star a), ?_⟩
    funext x
    simp [sphereRestriction]
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s, by rw [map_add, map_add, hr, hs, star_add]⟩
  | mul_X p i hp =>
    obtain ⟨r,hr⟩ := hp
    refine ⟨r * MvPolynomial.X i, ?_⟩
    funext x
    have e := congrFun hr x
    simp [sphereRestriction] at e ⊢
    rw [e]
    simp [mul_comm]

theorem uniform : Expected.HarmonicBasis.uniform := by
  intro f ε hε
  obtain ⟨g,⟨p,hp⟩,h⟩ := AN13.complexStoneWeierstrass polys sep closed_star f ε hε
  refine ⟨p,fun x => ?_⟩
  rw [hp, norm_sub_rev]
  exact lt_of_le_of_lt ((g-f).norm_coe_le_norm x) h

private lemma pair_conj (f g) : conj (pair f g) = pair g f := by
  simp [pair, ← integral_conj, mul_comm]

private lemma ortho : OrthogonalFamily ℂ (fun l => harmonicL2 l)
    (fun l => (harmonicL2 l).subtypeₗᵢ) := by
  intro l m hlm u v
  obtain ⟨f,hf,hu⟩ := u.property
  obtain ⟨g,hg,hv⟩ := v.property
  change inner ℂ u.val v.val = 0
  rw [L2.inner_def]
  trans pair g f
  · apply integral_congr_ae
    filter_upwards [hu,hv] with x hx hy
    rw [RCLike.inner_apply,hx,hy]
  have h := congrArg (starRingEnd ℂ) (energy hf hg)
  simp only [map_sum, pair_conj, map_mul, map_natCast, map_add, map_one, energy hg hf] at h
  refine (mul_eq_mul_right_iff.mp h).resolve_left ?_
  intro e
  have ee : m*(m+1) = l*(l+1) := by exact_mod_cast e
  rcases lt_or_gt_of_ne hlm with hl|hl <;> nlinarith

private lemma span_mem {f : Direction 3 → ℂ} (hf : f ∈ ⨆ l, sphericalHarmonics l) :
    ∃ u ∈ ⨆ l, harmonicL2 l, ⇑u =ᵐ[sphereAreaProb] f := by
  refine Submodule.iSup_induction sphericalHarmonics (motive := fun g =>
    ∃ u ∈ ⨆ l, harmonicL2 l, ⇑u =ᵐ[sphereAreaProb] g) hf ?_ ?_ ?_
  · intro i g h
    exact ⟨_, (le_iSup harmonicL2 i) (show includeL2 i ⟨g,h⟩ ∈ harmonicL2 i from
      ⟨g,h,include_ae ⟨g,h⟩⟩), include_ae ⟨g,h⟩⟩
  · exact ⟨0,Submodule.zero_mem _,Lp.coeFn_zero ..⟩
  · intro f g h k
    obtain ⟨u,hu,e⟩ := h
    obtain ⟨v,hv,d⟩ := k
    exact ⟨u+v, Submodule.add_mem _ hu hv,(Lp.coeFn_add u v).trans (e.add d)⟩

theorem total : Expected.HarmonicBasis.total := by
  have := (AN13.compactRegularity sphereAreaProb).2
  have hd := (AN13.complexAlgebraLpDensity sphereAreaProb 2 (by simp) polys sep closed_star).1
  apply IsHilbertSum.mkInternal harmonicL2 ortho
  intro u _
  apply closure_mono _ (hd u)
  rintro _ ⟨g,rfl⟩
  obtain ⟨p,hp⟩ := g.property
  have h : ⇑g.val ∈ ⨆ l, sphericalHarmonics l := by
    rw [← HarmonicAlgebra.restrictionSpan]
    exact ⟨p,hp⟩
  obtain ⟨v,hv,e⟩ := span_mem h
  have eq : ContinuousMap.toLp 2 sphereAreaProb ℂ g.val = v :=
    Lp.ext ((ContinuousMap.coeFn_toLp sphereAreaProb g.val).trans e.symm)
  change ContinuousMap.toLp 2 sphereAreaProb ℂ g.val ∈ ⨆ l, harmonicL2 l
  rwa [eq]

private lemma norm_integral {f : Direction 3 → ℂ} {u : SphereL2}
    (hu : ⇑u =ᵐ[sphereAreaProb] f) :
    (∫ x, ‖f x‖ ^ 2 ∂sphereAreaProb) = ‖u‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow, ← pair_norm hu]
  apply integral_congr_ae
  filter_upwards with x
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private def ev (l : ℕ) (x : Direction 3) : harmonicL2 l →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp ((sphericalHarmonics l).subtype.comp (equiv l).symm.toLinearMap)

set_option maxHeartbeats 600000 in
private lemma good_point (l : ℕ) : ∃ x, ∀ u : harmonicL2 l,
    ‖ev l x u‖ ≤ Real.sqrt (2*l+1) * ‖u‖ := by
  classical
  let b := stdOrthonormalBasis ℂ (harmonicL2 l)
  let d := fun i (x : Direction 3) => ‖ev l x (b i)‖ ^ 2
  have hd (i) : Integrable (d i) sphereAreaProb :=
    ((cont ((equiv l).symm (b i)).property).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (i) : (∫ x, d i x ∂sphereAreaProb) = 1 := by
    refine (norm_integral (representative (b i))).trans ?_
    change ‖b i‖ ^ 2 = 1
    rw [b.orthonormal.1,one_pow]
  obtain ⟨x,hx⟩ := exists_le_integral (integrable_finsetSum Finset.univ (fun i _ => hd i))
  rw [integral_finsetSum _ (fun i _ => hd i)] at hx
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, dimension l,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hx
  refine ⟨x,fun u => ?_⟩
  calc
    _ = ‖∑ i, b.repr u i • ev l x (b i)‖ := by simp_rw [← map_smul, ← map_sum, b.sum_repr]
    _ ≤ ∑ i, ‖ev l x (b i)‖ * ‖inner ℂ (b i) u‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, b.repr_apply_apply, mul_comm]
    _ ≤ _ := by
      apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      rw [b.sum_sq_norm_inner_right,Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (norm_nonneg _)

lemma pointwise {f} (hf : f ∈ sphericalHarmonics l) {u : SphereL2}
    (hu : ⇑u =ᵐ[sphereAreaProb] f) (y : Direction 3) :
    ‖f y‖ ≤ Real.sqrt (2*l+1) * ‖u‖ := by
  obtain ⟨x,hx⟩ := good_point l
  let A := (Submodule.span ℝ {x.val - y.val}).orthogonal.reflection
  have hA : A x.val = y.val := Submodule.reflection_sub (by simp)
  let R : Direction 3 → Direction 3 := fun z => ⟨A z.val, by simp⟩
  have e : R x = y := Subtype.ext hA
  have hR : MeasurableEmbedding R :=
    (show Continuous R from (A.continuous.comp continuous_subtype_val).subtype_mk _).measurableEmbedding
      (fun a b h => Subtype.ext (A.injective (congrArg Subtype.val h)))
  let g : sphericalHarmonics l := ⟨fun z => f (R z), rotate l f hf A⟩
  have hnorm : ‖includeL2 l g‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← norm_integral (include_ae g), ← norm_integral hu]
    exact (invariant A).integral_comp hR (fun z => ‖f z‖ ^ 2)
  have b := hx (equiv l g)
  change ‖((equiv l).symm (equiv l g)).val x‖ ≤ _ * ‖includeL2 l g‖ at b
  rw [LinearEquiv.symm_apply_apply, hnorm] at b
  rw [← e]
  exact b

lemma derivative_bound {f} (hf : f ∈ sphericalHarmonics l) {u : SphereL2}
    (hu : ⇑u =ᵐ[sphereAreaProb] f) (j : Fin 3) :
    ‖includeL2 l ⟨_, differentiate l f hf j⟩‖ ≤ Real.sqrt ((l : ℝ)*(l+1)) * ‖u‖ := by
  let v := fun i => includeL2 l ⟨_, differentiate l f hf i⟩
  have h : ∑ i, ‖v i‖^2 = (l : ℝ)*(l+1) * ‖u‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one]
    rw [← pair_norm hu, ← energy hf hf]
    exact Finset.sum_congr rfl fun i _ => (pair_norm
      (include_ae (⟨_, differentiate l f hf i⟩ : sphericalHarmonics l))).symm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← h]
  exact Finset.single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem estimate : Expected.HarmonicBasis.estimate := by
  intro l f hf u hu js x
  let r := Real.sqrt ((l : ℝ)*(l+1))
  have h (ks : List (Fin 3)) : ks.foldr rotationDeriv f ∈ sphericalHarmonics l ∧
      ∃ v : SphereL2, ⇑v =ᵐ[sphereAreaProb] ks.foldr rotationDeriv f ∧ ‖v‖ ≤ r^ks.length * ‖u‖ := by
    induction ks with
    | nil => exact ⟨hf,u,hu,by simp⟩
    | cons j ks ih =>
      obtain ⟨hg,v,hv,hle⟩ := ih
      have hd := differentiate l _ hg j
      refine ⟨hd,_,include_ae ⟨_,hd⟩,(derivative_bound hg hv j).trans ?_⟩
      rw [List.length_cons,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  obtain ⟨hg,v,hv,hle⟩ := h js
  rw [mul_assoc]
  exact (pointwise hg hv x).trans (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))

end JointExpansions.AN16.HarmonicBasis
