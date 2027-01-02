import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PositiveKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Haar
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
namespace IndexGeometry.AN10.PositiveKernel
open Haar UniformSpace
open scoped ComplexConjugate ComplexOrder InnerProductSpace
universe u v w
variable {G : Type u} [Group G]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma orbit (U : UnitaryRep G H) (ξ : H) (s t : G) :
    ⟪U s ξ, U t ξ⟫_ℂ = ⟪ξ, U (s⁻¹ * t) ξ⟫_ℂ := by
  rw [← (U s).inner_map_map ξ (U _ ξ)]
  change _ = ⟪_, (U s * U (s⁻¹ * t)) ξ⟫_ℂ
  rw [← map_mul, mul_inv_cancel_left]

theorem coefficient : Spec.coefficient.{u,v} := by
  intro G _ _ H _ _ _ U ξ h
  refine ⟨continuous_const.inner (h ξ), ?_⟩
  intro ι _ s c
  let x := ∑ i, c i • U (s i) ξ
  have hp : 0 ≤ ⟪x, x⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; positivity
  unfold x at hp
  rw [sum_inner] at hp
  simp only [inner_sum] at hp
  simpa only [inner_smul_left, inner_smul_right, orbit, mul_assoc, mul_left_comm] using hp

private def gram (b : G → ℂ) (f g : G →₀ ℂ) :=
  f.sum fun s z => g.sum fun t w => conj z * w * b (s⁻¹ * t)

private lemma addL (b : G → ℂ) (f g k : G →₀ ℂ) :
    gram b (f+g) k = gram b f k + gram b g k := by
  unfold gram
  rw [Finsupp.sum_add_index'] <;> simp [add_mul, Finsupp.sum_add]

private lemma addR (b : G → ℂ) (f g k : G →₀ ℂ) :
    gram b f (g+k) = gram b f g + gram b f k := by
  unfold gram
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro s hs
  rw [Finsupp.sum_add_index'] <;> simp [mul_add, add_mul]

private lemma smulL (b : G → ℂ) (c : ℂ) (f g : G →₀ ℂ) :
    gram b (c • f) g = conj c * gram b f g := by
  unfold gram
  rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, mul_assoc]

private lemma smulR (b : G → ℂ) (c : ℂ) (f g : G →₀ ℂ) :
    gram b f (c • g) = c * gram b f g := by
  unfold gram
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro s hs
  rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, mul_assoc, mul_left_comm]

private abbrev core (b : G → ℂ) (h : ∀ f, 0 ≤ gram b f f) :
    PreInnerProductSpace.Core ℂ (G →₀ ℂ) where
  inner := gram b
  add_left := addL b
  smul_left f g c := smulL b c f g
  re_inner_nonneg f := (Complex.nonneg_iff.mp (h f)).1
  conj_inner_symm f g := by
    have im := fun x => (Complex.nonneg_iff.mp (h x)).2
    have a := im (f + g)
    have d := im (f + Complex.I • g)
    simp only [addL, addR, smulL, smulR, Complex.add_im, Complex.mul_im,
      Complex.add_re, Complex.mul_re, Complex.conj_im, Complex.conj_re, Complex.I_re, Complex.I_im] at a d
    change conj (gram b g f) = gram b f g
    apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;>
      linarith [im f, im g]

omit [CompleteSpace H] in
private lemma combo (b : G → ℂ) (x : G → H)
    (hx : ∀ s t, ⟪x s, x t⟫_ℂ = b (s⁻¹ * t)) (f g : G →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ x f, Finsupp.linearCombination ℂ x g⟫_ℂ = gram b f g := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, gram]
  rw [sum_inner]
  simp only [inner_sum]
  simp only [inner_smul_left, inner_smul_right, hx, mul_assoc, mul_left_comm]

private lemma build (b : G → ℂ) (h : ∀ f, 0 ≤ gram b f f) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (x : G → E),
      Dense (Submodule.span ℂ (Set.range x) : Set E) ∧
      ∀ s t, ⟪x s, x t⟫_ℂ = b (s⁻¹ * t) := by
  let := core b h
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ) (F := G →₀ ℂ)
  let : InnerProductSpace ℂ (G →₀ ℂ) := .ofCore _
  let E := Completion (G →₀ ℂ)
  let x : G → E := fun s => ↑(Finsupp.single s (1 : ℂ))
  refine ⟨E, inferInstance, inferInstance, inferInstance, x, ?_, ?_⟩
  · refine Dense.mono ?_ (Completion.denseRange_coe (α := G →₀ ℂ))
    rintro _ ⟨f, rfl⟩
    change Completion.toComplₗᵢ (𝕜 := ℂ) f ∈ Submodule.span ℂ (Set.range x)
    have he : (Completion.toComplₗᵢ (𝕜 := ℂ) (E := G →₀ ℂ)).toLinearMap =
        Finsupp.linearCombination ℂ x := by
      ext s
      simp [x]
    rw [← Finsupp.range_linearCombination]
    exact ⟨f, DFunLike.congr_fun he.symm f⟩
  · intro s t
    unfold x
    rw [Completion.inner_coe]
    change gram b (Finsupp.single s 1) (Finsupp.single t 1) = _
    simp [gram]

private lemma onto {D : Type u} [SeminormedAddCommGroup D] [NormedSpace ℂ D]
    (L : D →ₗᵢ[ℂ] H) (hd : DenseRange L) :
    ∃ T : Completion D ≃ₗᵢ[ℂ] H, ∀ f : D, T f = L f := by
  have hs : Set.range L ⊆ Set.range L.fromCompletion := by
    rintro _ ⟨f, rfl⟩
    exact ⟨↑f, L.fromCompletion_apply_coe f⟩
  have sur : Function.Surjective L.fromCompletion := by
    rw [← Set.range_eq_univ,
      ← L.fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq,
      (Dense.mono hs hd).closure_eq]
  exact ⟨.ofSurjective _ sur, L.fromCompletion_apply_coe⟩

private lemma compareGram (b : G → ℂ) (x : G → H) (y : G → K)
    (dx : Dense (Submodule.span ℂ (Set.range x) : Set H))
    (dy : Dense (Submodule.span ℂ (Set.range y) : Set K))
    (hx : ∀ s t, ⟪x s, x t⟫_ℂ = b (s⁻¹ * t))
    (hy : ∀ s t, ⟪y s, y t⟫_ℂ = b (s⁻¹ * t)) :
    ∃ T : H ≃ₗᵢ[ℂ] K, ∀ s, T (x s) = y s := by
  have h : ∀ f, 0 ≤ gram b f f := by
    intro f
    rw [← combo b x hx, inner_self_eq_norm_sq_to_K]
    positivity
  let := core b h
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ) (F := G →₀ ℂ)
  let _ : InnerProductSpace ℂ (G →₀ ℂ) := .ofCore _
  let A := (Finsupp.linearCombination ℂ x).isometryOfInner (combo b x hx)
  let B := (Finsupp.linearCombination ℂ y).isometryOfInner (combo b y hy)
  rw [← Finsupp.range_linearCombination, LinearMap.coe_range] at dx dy
  obtain ⟨S, hS⟩ := onto A dx
  obtain ⟨T, hT⟩ := onto B dy
  refine ⟨S.symm.trans T, fun s => ?_⟩
  have a : S ↑(Finsupp.single s (1 : ℂ)) = x s := by
    rw [hS]
    change Finsupp.linearCombination ℂ x _ = _
    simp
  rw [LinearIsometryEquiv.trans_apply, ← a, S.symm_apply_apply, hT]
  change Finsupp.linearCombination ℂ y _ = _
  simp

omit [Group G] [CompleteSpace H] [CompleteSpace K] in
private lemma agree (x : G → H) (dx : Dense (Submodule.span ℂ (Set.range x) : Set H))
    (S T : H ≃ₗᵢ[ℂ] K) (h : ∀ s, S (x s) = T (x s)) : S = T := by
  have he : S.toContinuousLinearEquiv.toContinuousLinearMap =
      T.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on dx
    rintro _ ⟨s,rfl⟩
    exact h s
  exact LinearIsometryEquiv.ext (fun z => DFunLike.congr_fun he z)

theorem uniqueness : Spec.uniqueness.{u,v,w} := by
  intro G _ H _ _ _ K _ _ _ U ξ V η d e h
  obtain ⟨T, ht⟩ := compareGram (fun s => ⟪ξ, U s ξ⟫_ℂ)
    (fun s => U s ξ) (fun s => V s η) d e (orbit U ξ)
    (fun s t => (orbit V η s t).trans (h _).symm)
  refine ⟨T, by simpa using ht 1, fun s z => ?_⟩
  have eq := agree (fun t => U t ξ) d ((U s).trans T) (T.trans (V s)) (by
    intro t
    change T ((U s * U t) ξ) = V s (T (U t ξ))
    rw [← map_mul, ht, ht, map_mul]
    rfl)
  exact DFunLike.congr_fun eq z

private lemma action (b : G → ℂ) (x : G → H)
    (dx : Dense (Submodule.span ℂ (Set.range x) : Set H))
    (hx : ∀ s t, ⟪x s, x t⟫_ℂ = b (s⁻¹ * t)) :
    ∃ U : UnitaryRep G H, ∀ s t, U s (x t) = x (s*t) := by
  have ex : ∀ s : G, ∃ T : H ≃ₗᵢ[ℂ] H, ∀ t, T (x t) = x (s*t) := by
    intro s
    apply compareGram b x (fun t => x (s*t)) dx _ hx
    · intro i j
      simp [hx, mul_assoc]
    · change Dense (Submodule.span ℂ (Set.range (x ∘ (Equiv.mulLeft s))) : Set H)
      rwa [Set.range_comp, (Equiv.mulLeft s).surjective.range_eq, Set.image_univ]
  choose U hu using ex
  refine ⟨{ toFun := U
            map_one' := agree x dx _ _ (by intro t; simp [hu])
            map_mul' := fun s t => agree x dx _ _ (by
              intro r
              change U (s*t) (x r) = U s (U t (x r))
              simp [hu, mul_assoc]) }, hu⟩

omit [CompleteSpace H] in
private lemma cont [TopologicalSpace G] [IsTopologicalGroup G] (b : G → ℂ)
    (hb : Continuous b) (x : G → H) (hx : ∀ s t, ⟪x s, x t⟫_ℂ = b (s⁻¹ * t)) :
    Continuous x := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc : Continuous (fun t => dist (x t) (x a)) := by
    simp only [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left,
      inner_sub_right, hx]
    fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa using hc.tendsto a

private lemma strong [TopologicalSpace G] [IsTopologicalGroup G] (U : UnitaryRep G H)
    (x : G → H) (dx : Dense (Submodule.span ℂ (Set.range x) : Set H))
    (cx : Continuous x) (hu : ∀ s t, U s (x t) = x (s*t)) : StronglyContinuous U := by
  have hs : ∀ y ∈ Submodule.span ℂ (Set.range x), Continuous (fun s => U s y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t,rfl⟩ := hz
      simp only [hu]
      exact cx.comp (continuous_id.mul_const t)
    | zero => simp only [map_zero]; exact continuous_const
    | add _ _ _ _ h k => simp only [map_add]; exact h.add k
    | smul c _ _ h => simp only [map_smul]; exact h.const_smul c
  intro z
  refine continuous_iff_continuousAt.mpr (fun a => Metric.continuousAt_iff'.mpr ?_)
  intro ε he
  obtain ⟨y, hy, hd⟩ := dx.exists_dist_lt z (show 0 < ε / 3 by positivity)
  filter_upwards [Metric.continuousAt_iff'.mp ((hs y hy).continuousAt (x := a)) (ε/3)
    (by positivity)] with s h
  calc
    dist (U s z) (U a z) ≤ dist (U s z) (U s y) + dist (U s y) (U a y) +
        dist (U a y) (U a z) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [(U s).isometry.dist_eq, (U a).isometry.dist_eq, dist_comm y z]
      linarith

theorem realization : Spec.realization.{u} := by
  intro G _ _ _ _ _ b
  constructor
  · rintro ⟨hb, hp⟩
    have hn : ∀ f : G →₀ ℂ, 0 ≤ gram b f f := by
      intro f
      simp only [gram, Finsupp.sum]
      simp_rw [Finset.sum_subtype f.support (p := fun s => s ∈ f.support) (fun _ => Iff.rfl)]
      exact hp _ Subtype.val (fun i => f i.val)
    obtain ⟨E, n, i, c, x, dx, hx⟩ := build b hn
    obtain ⟨U, hu⟩ := action b x dx hx
    refine ⟨E, n, i, c, U, x 1, strong U x dx (cont b hb x hx) hu, ?_, ?_⟩
    · change Dense (Submodule.span ℂ (Set.range fun s => U s (x 1)) : Set E)
      simpa only [hu, mul_one] using dx
    · intro s
      simp [hu, hx]
  · rintro ⟨E, n, i, c, U, ξ, hu, _, he⟩
    rw [funext he]
    exact coefficient U ξ hu

end IndexGeometry.AN10.PositiveKernel
