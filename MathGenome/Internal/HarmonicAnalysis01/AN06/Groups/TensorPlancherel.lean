import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.TensorPlancherel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ElementaryFactorPlancherel
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Product Plancherel for the elementary abelian models. Fubini applies the
factor Plancherel identities to sections of each integrable L² input. The
conjugate-transpose kernel gives an isometry in the reverse direction, and the
integral pairing identifies it with the adjoint of the forward isometry. -/

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace AN06.Groups
namespace TensorPlancherel

noncomputable section

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]

private def transform (μ : Measure A) (k : A × B → ℂ) (f : A → ℂ) (b : B) : ℂ :=
  ∫ a, f a * k (a, b) ∂μ

private def Compatible (μ : Measure A) (ν : Measure B) (k : A × B → ℂ)
    (U : Lp ℂ 2 μ → Lp ℂ 2 ν) : Prop :=
  ∀ f (hf : MemLp f 2 μ), Integrable f μ →
    (U (hf.toLp f) : B → ℂ) =ᵐ[ν] transform μ k f

private def Preserves (μ : Measure A) (ν : Measure B) (k : A × B → ℂ) : Prop :=
  ∀ f (hf : MemLp f 2 μ), Integrable f μ →
    ∃ hg : MemLp (transform μ k f) 2 ν, ‖hg.toLp _‖ = ‖hf.toLp f‖

private theorem Compatible.preserves {μ : Measure A} {ν : Measure B} {k : A × B → ℂ}
    {U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν} (h : Compatible μ ν k U) : Preserves μ ν k := by
  intro f hf hi
  have hg := (Lp.memLp (U (hf.toLp f))).ae_eq (h f hf hi)
  refine ⟨hg, ?_⟩
  have : hg.toLp (transform μ k f) = U (hf.toLp f) :=
    Lp.ext (hg.coeFn_toLp.trans (h f hf hi).symm)
  rw [this, U.norm_map]

omit [MeasurableSpace B] in
private theorem transform_congr {μ : Measure A} {k : A × B → ℂ} {f g : A → ℂ}
    (h : f =ᵐ[μ] g) : transform μ k f = transform μ k g := by
  funext b
  apply integral_congr_ae
  filter_upwards [h] with a ha
  rw [ha]

private theorem transform_stronglyMeasurable {μ : Measure A} [SFinite μ]
    {k : A × B → ℂ} (hk : Measurable k) {f : A → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (transform μ k f) := by
  exact ((hf.comp_measurable measurable_snd).mul
    (hk.comp measurable_swap).stronglyMeasurable).integral_prod_right'

private theorem integrable_mul_kernel {μ : Measure A} {f : A → ℂ} (hf : Integrable f μ)
    {k : A → ℂ} (hk : Measurable k) (hn : ∀ a, ‖k a‖ = 1) :
    Integrable (fun a => f a * k a) μ := by
  refine hf.mono (hf.aestronglyMeasurable.mul hk.aestronglyMeasurable) ?_
  exact ae_of_all _ (fun a => by simp [hn])

omit [MeasurableSpace B] in
private theorem transform_norm_le (μ : Measure A) {k : A × B → ℂ}
    (hn : ∀ p, ‖k p‖ = 1) (f : A → ℂ) (b : B) :
    ‖transform μ k f b‖ ≤ ∫ a, ‖f a‖ ∂μ := by
  simpa [transform, norm_mul, hn] using
    (norm_integral_le_integral_norm (μ := μ) (fun a => f a * k (a, b)))

private theorem integral_sq_norm {μ : Measure A} {f : A → ℂ} (hf : MemLp f 2 μ) :
    (∫ a, ‖f a‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  have h := congrArg (RCLike.re (K := ℂ))
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f))
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (hf.toLp f) (hf.toLp f)),
    ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with a ha
  rw [ha, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private theorem memLp_sections {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {f : A × B → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ a ∂μ, MemLp (fun b => f (a, b)) 2 ν := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with a ha hia
  exact (memLp_two_iff_integrable_sq_norm ha).mpr hia

/-- Apply a kernel transform to the second coordinate and integrate the
sectionwise L² identity over the first coordinate. -/
private theorem partial_preserves {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    [SFinite μ] [SFinite ν] [SFinite ρ] {k : A × B → ℂ}
    (hk : Measurable k) (h : Preserves μ ν k)
    {f : C × A → ℂ} (hfm : StronglyMeasurable f) (hf : MemLp f 2 (ρ.prod μ))
    (hi : ∀ᵐ c ∂ρ, Integrable (fun a => f (c, a)) μ) :
    let g : C × B → ℂ := fun p => transform μ k (fun a => f (p.1, a)) p.2
    ∃ hg : MemLp g 2 (ρ.prod ν), ‖hg.toLp g‖ = ‖hf.toLp f‖ := by
  let g : C × B → ℂ := fun p => transform μ k (fun a => f (p.1, a)) p.2
  have hgm : StronglyMeasurable g :=
    ((hfm.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).mul
      (hk.comp (measurable_snd.prodMk measurable_fst.snd)).stronglyMeasurable).integral_prod_right'
  have hsection :
      ∀ᵐ c ∂ρ, Integrable (fun b => ‖g (c, b)‖ ^ 2) ν ∧
        (∫ b, ‖g (c, b)‖ ^ 2 ∂ν) = ∫ a, ‖f (c, a)‖ ^ 2 ∂μ := by
    filter_upwards [memLp_sections hf, hi] with c hc hci
    rcases h (fun a => f (c, a)) hc hci with ⟨ht, heq⟩
    exact ⟨(memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht, by
      rw [integral_sq_norm ht, integral_sq_norm hc, heq]⟩
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hgi : Integrable (fun p => ‖g p‖ ^ 2) (ρ.prod ν) := by
    apply (integrable_prod_iff (hgm.aestronglyMeasurable.norm.pow 2)).mpr
    refine ⟨hsection.mono (fun _ h => h.1), ?_⟩
    refine hfi.integral_prod_left.congr ?_
    filter_upwards [hsection] with c hc
    rw [← hc.2]
    congr 1
    funext b
    exact (Real.norm_of_nonneg (sq_nonneg (‖g (c, b)‖))).symm
  have hg := (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mpr hgi
  refine ⟨hg, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [← integral_sq_norm hg, ← integral_sq_norm hf, integral_prod _ hgi, integral_prod _ hfi]
  exact integral_congr_ae (hsection.mono (fun _ h => h.2))

private theorem preserves_prod_of_stronglyMeasurable
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} {τ : Measure D}
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ]
    {k : A × B → ℂ} {l : C × D → ℂ}
    (hk : Measurable k) (hl : Measurable l)
    (hkn : ∀ p, ‖k p‖ = 1) (hln : ∀ p, ‖l p‖ = 1)
    (h : Preserves μ ν k) (h' : Preserves ρ τ l)
    {f : A × C → ℂ} (hfm : StronglyMeasurable f) (hf : MemLp f 2 (μ.prod ρ))
    (hi : Integrable f (μ.prod ρ)) :
    let F := transform (μ.prod ρ) (fun p : (A × C) × (B × D) =>
      k (p.1.1, p.2.1) * l (p.1.2, p.2.2)) f
    ∃ hF : MemLp F 2 (ν.prod τ), ‖hF.toLp F‖ = ‖hf.toLp f‖ := by
  let g : A × D → ℂ := fun p => transform ρ l (fun c => f (p.1, c)) p.2
  let gs : D × A → ℂ := g ∘ Prod.swap
  have hgsm : StronglyMeasurable gs :=
    ((hfm.comp_measurable (measurable_fst.snd.prodMk measurable_snd)).mul
      (hl.comp (measurable_snd.prodMk measurable_fst.fst)).stronglyMeasurable).integral_prod_right'
  rcases partial_preserves hl h' hfm hf hi.prod_right_ae with ⟨hg, hgn⟩
  have hgs := hg.comp_measurePreserving (measurePreserving_swap (μ := τ) (ν := μ))
  have hgns : ‖hgs.toLp gs‖ = ‖hf.toLp f‖ := by
    exact (Lp.norm_compMeasurePreserving (hg.toLp g)
      (measurePreserving_swap (μ := τ) (ν := μ))).trans hgn
  -- The first partial transform has an integrable majorant in the untouched
  -- coordinate, uniformly in its frequency.
  have hgis (d : D) : Integrable (fun a => gs (d, a)) μ := by
    apply hi.integral_norm_prod_left.mono (hgsm.comp_measurable (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable
    exact ae_of_all _ (fun a => (transform_norm_le ρ hln (fun c => f (a, c)) d).trans_eq
      (abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).symm)
  rcases partial_preserves hk h hgsm hgs (ae_of_all _ hgis) with ⟨hG, hGn⟩
  have hFs := hG.comp_measurePreserving (measurePreserving_swap (μ := ν) (ν := τ))
  have hEq (p : B × D) :
      transform (μ.prod ρ) (fun q : (A × C) × (B × D) =>
        k (q.1.1, q.2.1) * l (q.1.2, q.2.2)) f p =
        transform μ k (fun a => gs (p.2, a)) p.1 := by
    have hm : Measurable (fun q : A × C => k (q.1, p.1) * l (q.2, p.2)) :=
      (hk.comp (measurable_fst.prodMk measurable_const)).mul
        (hl.comp (measurable_snd.prodMk measurable_const))
    rw [transform, integral_prod _ (integrable_mul_kernel hi hm (fun q => by
      simp [hkn, hln])), transform]
    apply integral_congr_ae
    apply ae_of_all
    intro a
    change (∫ c, f (a, c) * (k (a, p.1) * l (c, p.2)) ∂ρ) =
      (∫ c, f (a, c) * l (c, p.2) ∂ρ) * k (a, p.1)
    rw [← integral_mul_const]
    congr 1
    funext c
    ring
  dsimp only
  rw [funext hEq]
  refine ⟨hFs, ?_⟩
  exact (Lp.norm_compMeasurePreserving (hG.toLp _)
    (measurePreserving_swap (μ := ν) (ν := τ))).trans (hGn.trans hgns)

private theorem preserves_prod
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} {τ : Measure D}
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ]
    {k : A × B → ℂ} {l : C × D → ℂ}
    (hk : Measurable k) (hl : Measurable l)
    (hkn : ∀ p, ‖k p‖ = 1) (hln : ∀ p, ‖l p‖ = 1)
    (h : Preserves μ ν k) (h' : Preserves ρ τ l) :
    Preserves (μ.prod ρ) (ν.prod τ)
      (fun p => k (p.1.1, p.2.1) * l (p.1.2, p.2.2)) := by
  intro f hf hi
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[μ.prod ρ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg := hf.ae_eq he
  rcases preserves_prod_of_stronglyMeasurable hk hl hkn hln h h'
    hf.aestronglyMeasurable.stronglyMeasurable_mk hg (hi.congr he) with ⟨hF, hn⟩
  have hfg : hg.toLp g = hf.toLp f :=
    Lp.ext (hg.coeFn_toLp.trans (he.symm.trans hf.coeFn_toLp.symm))
  rw [hfg] at hn
  revert hF hn
  rw [transform_congr he]
  exact fun hF hn => ⟨hF, hn⟩

private def adjointKernel (k : A × B → ℂ) : B × A → ℂ :=
  fun p => conj (k (p.2, p.1))

private theorem transform_pairing {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {k : A × B → ℂ} (hk : Measurable k) (hkn : ∀ p, ‖k p‖ = 1)
    {f : A → ℂ} {g : B → ℂ} (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ b, conj (transform μ k f b) * g b ∂ν) =
      ∫ a, conj (f a) * transform ν (adjointKernel k) g a ∂μ := by
  have hconj : Measurable (adjointKernel k) :=
    Complex.continuous_conj.measurable.comp (hk.comp measurable_swap)
  have hfc : Integrable (fun a => conj (f a)) μ :=
    hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ (fun a => by simp))
  have hprod : Integrable (fun p : A × B => conj (f p.1) * g p.2) (μ.prod ν) :=
    hfc.mul_prod hg
  have hini : Integrable
      (fun p : A × B => (conj (f p.1) * g p.2) * adjointKernel k (p.2, p.1))
      (μ.prod ν) :=
    integrable_mul_kernel hprod (hconj.comp measurable_swap)
      (fun p => by simp [adjointKernel, hkn])
  calc
    _ = ∫ b, ∫ a, (conj (f a) * g b) * adjointKernel k (b, a) ∂μ ∂ν := by
      apply integral_congr_ae
      apply ae_of_all
      intro b
      change conj (∫ a, f a * k (a, b) ∂μ) * g b = _
      rw [← integral_conj, ← integral_mul_const]
      congr 1
      funext a
      simp only [adjointKernel, map_mul]
      ring
    _ = ∫ a, ∫ b, (conj (f a) * g b) * adjointKernel k (b, a) ∂ν ∂μ := by
      rw [← integral_prod_symm _ hini, integral_prod _ hini]
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro a
      change _ = conj (f a) * ∫ b, g b * adjointKernel k (b, a) ∂ν
      rw [← integral_const_mul]
      simp only [mul_assoc]

private theorem inner_representatives {μ : Measure A} {u v : Lp ℂ 2 μ} {f g : A → ℂ}
    (hf : (u : A → ℂ) =ᵐ[μ] f) (hg : (v : A → ℂ) =ᵐ[μ] g) :
    ⟪u, v⟫_ℂ = ∫ a, conj (f a) * g a ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with a ha hb
  rw [ha, hb, RCLike.inner_apply']

/-- Testing on finite-measure indicators identifies the inverse with the
conjugate-transpose integral on integrable L² inputs. -/
private theorem Compatible.adjoint {μ : Measure A} {ν : Measure B}
    [SigmaFinite μ] [SigmaFinite ν] {k : A × B → ℂ}
    (hk : Measurable k) (hkn : ∀ p, ‖k p‖ = 1)
    {U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν} (hU : Compatible μ ν k U) :
    Compatible ν μ (adjointKernel k) U.symm := by
  intro g hg hgi
  let v := U.symm (hg.toLp g)
  let G := transform ν (adjointKernel k) g
  have hr := hgi.aestronglyMeasurable.ae_eq_mk
  have hGm : AEStronglyMeasurable G μ := by
    rw [show G = transform ν (adjointKernel k) (hgi.aestronglyMeasurable.mk g) from
      transform_congr hr]
    exact (transform_stronglyMeasurable
      (Complex.continuous_conj.measurable.comp (hk.comp measurable_swap))
      hgi.aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable
  have hGn : ∀ a, ‖G a‖ ≤ ∫ b, ‖g b‖ ∂ν :=
    transform_norm_le ν (fun p => by simp [adjointKernel, hkn]) g
  change (v : A → ℂ) =ᵐ[μ] G
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite ?_ (fun s _ hs =>
    μ.integrableOn_of_bounded hs.ne hGm (ae_of_all _ hGn)) ?_
  · intro s hs hμs
    let f : A → ℂ := s.indicator (fun _ => 1)
    have hf : MemLp f 2 μ := memLp_indicator_const _ hs.nullMeasurableSet _ (.inr hμs.ne)
    rw [← integrable_indicator_iff hs]
    have hi := hf.integrable_mul (Lp.memLp v)
    convert hi using 1
    ext a
    by_cases ha : a ∈ s <;> simp [f, ha]
  · intro s hs hμs
    let f : A → ℂ := s.indicator (fun _ => 1)
    have hf : MemLp f 2 μ := memLp_indicator_const _ hs.nullMeasurableSet _ (.inr hμs.ne)
    have hfi : Integrable f μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const (C := (1 : ℂ)) hμs.ne)
    have hind (q : A → ℂ) : (fun a => conj (f a) * q a) = s.indicator q := by
      ext a
      by_cases ha : a ∈ s <;> simp [f, ha]
    have hh := U.inner_map_eq_flip (hf.toLp f) (hg.toLp g)
    rw [inner_representatives (hU f hf hfi) hg.coeFn_toLp,
      inner_representatives hf.coeFn_toLp (EventuallyEq.rfl : (v : A → ℂ) =ᵐ[μ] v),
      transform_pairing hk hkn hfi hgi] at hh
    change (∫ a, conj (f a) * G a ∂μ) = ∫ a, conj (f a) * v a ∂μ at hh
    rw [hind, hind, integral_indicator hs, integral_indicator hs] at hh
    exact hh.symm

private def integrableL2 (μ : Measure A) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | Integrable (f : A → ℂ) μ}
  zero_mem' := (integrable_zero A ℂ μ).congr (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)).symm
  add_mem' {f g} hf hg := (hf.add hg).congr (Lp.coeFn_add f g).symm
  smul_mem' c f hf := (hf.smul c).congr (Lp.coeFn_smul c f).symm

private theorem dense_integrableL2 (μ : Measure A) :
    DenseRange (integrableL2 μ).subtype := by
  apply (Lp.simpleFunc.denseRange (μ := μ) (E := ℂ) (p := 2) (by norm_num)).mono
  rintro _ ⟨f, rfl⟩
  refine ⟨⟨f, ?_⟩, rfl⟩
  have hf := Lp.simpleFunc.memLp f
  have hi : Integrable (Lp.simpleFunc.toSimpleFunc f) μ := by
    exact (SimpleFunc.integrable_iff_finMeasSupp).2
      ((SimpleFunc.memLp_iff_finMeasSupp (by norm_num) (by norm_num)).1 hf)
  exact hi.congr (Lp.simpleFunc.toSimpleFunc_eq_toFun f)

private theorem transform_add {μ : Measure A} {k : A × B → ℂ} (hk : Measurable k)
    (hn : ∀ p, ‖k p‖ = 1) {f g : A → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    transform μ k (f + g) = transform μ k f + transform μ k g := by
  funext b
  have hb : Measurable (fun a => k (a, b)) := hk.comp (measurable_id.prodMk measurable_const)
  simpa only [transform, Pi.add_apply, add_mul] using
    integral_add (integrable_mul_kernel hf hb (fun a => hn (a, b)))
      (integrable_mul_kernel hg hb (fun a => hn (a, b)))

omit [MeasurableSpace B] in
private theorem transform_smul {μ : Measure A} {k : A × B → ℂ} (c : ℂ) (f : A → ℂ) :
    transform μ k (c • f) = c • transform μ k f := by
  funext b
  simp only [transform, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem exists_isometry {μ : Measure A} {ν : Measure B} {k : A × B → ℂ}
    (hk : Measurable k) (hkn : ∀ p, ‖k p‖ = 1) (h : Preserves μ ν k) :
    ∃ U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν, Compatible μ ν k U := by
  let output (f : integrableL2 μ) : Lp ℂ 2 ν :=
    (h _ (Lp.memLp f.val) f.property).choose.toLp _
  have hout (f : integrableL2 μ) :
      (output f : B → ℂ) =ᵐ[ν] transform μ k f.val :=
    MemLp.coeFn_toLp _
  let T : integrableL2 μ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := output
      map_add' := by
        intro f g
        apply Lp.ext
        exact (hout (f + g)).trans ((EventuallyEq.of_eq
          ((transform_congr (Lp.coeFn_add f.val g.val)).trans
            (transform_add hk hkn f.property g.property))).trans
            (((hout f).add (hout g)).symm.trans (Lp.coeFn_add _ _).symm))
      map_smul' := by
        intro c f
        apply Lp.ext
        exact (hout (c • f)).trans ((EventuallyEq.of_eq
          ((transform_congr (Lp.coeFn_smul c f.val)).trans (transform_smul c f.val))).trans
            (((hout f).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)) }
  have hnorm (f : integrableL2 μ) : ‖T f‖ = ‖(integrableL2 μ).subtype f‖ := by
    exact (h _ (Lp.memLp f.val) f.property).choose_spec.trans (congrArg norm (Lp.toLp_coeFn _ _))
  refine ⟨T.extendOfIsometry (dense_integrableL2 μ) hnorm, ?_⟩
  intro f hf hfi
  let x : integrableL2 μ := ⟨hf.toLp f, hfi.congr hf.coeFn_toLp.symm⟩
  change ((T.extendOfIsometry (dense_integrableL2 μ) hnorm) ((integrableL2 μ).subtype x) :
    B → ℂ) =ᵐ[ν] _
  rw [LinearMap.extendOfIsometry_eq]
  exact (hout x).trans (EventuallyEq.of_eq (transform_congr hf.coeFn_toLp))

private theorem exists_unitary {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {k : A × B → ℂ} (hk : Measurable k) (hkn : ∀ p, ‖k p‖ = 1)
    (h : Preserves μ ν k) (h' : Preserves ν μ (adjointKernel k)) :
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν, Compatible μ ν k U := by
  obtain ⟨U, hU⟩ := exists_isometry hk hkn h
  obtain ⟨V, hV⟩ := exists_isometry
    (Complex.continuous_conj.measurable.comp (hk.comp measurable_swap))
    (fun p => by simp [hkn]) h'
  have hp (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : ⟪U f, g⟫_ℂ = ⟪f, V g⟫_ℂ := by
    refine (dense_integrableL2 μ).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro f'
    refine (dense_integrableL2 ν).induction_on g (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro g'
    have hu := hU f'.val (Lp.memLp f'.val) f'.property
    have hv := hV g'.val (Lp.memLp g'.val) g'.property
    rw [Lp.toLp_coeFn] at hu hv
    exact (inner_representatives hu EventuallyEq.rfl).trans
      ((transform_pairing hk hkn f'.property g'.property).trans
        (inner_representatives EventuallyEq.rfl hv).symm)
  have hs : Function.Surjective U := by
    intro g
    refine ⟨V g, ext_inner_right ℂ (fun q => ?_)⟩
    rw [hp, V.inner_map_map]
  refine ⟨LinearIsometryEquiv.ofSurjective U hs, ?_⟩
  simpa only [Compatible, LinearIsometryEquiv.coe_ofSurjective] using hU

private theorem unitary_prod
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} {τ : Measure D}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] [SigmaFinite τ]
    {k : A × B → ℂ} {l : C × D → ℂ}
    (hk : Measurable k) (hl : Measurable l)
    (hkn : ∀ p, ‖k p‖ = 1) (hln : ∀ p, ‖l p‖ = 1)
    {U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν} {V : Lp ℂ 2 ρ ≃ₗᵢ[ℂ] Lp ℂ 2 τ}
    (hU : Compatible μ ν k U) (hV : Compatible ρ τ l V) :
    ∃ W : Lp ℂ 2 (μ.prod ρ) ≃ₗᵢ[ℂ] Lp ℂ 2 (ν.prod τ),
      Compatible (μ.prod ρ) (ν.prod τ)
        (fun p => k (p.1.1, p.2.1) * l (p.1.2, p.2.2)) W := by
  apply exists_unitary
  · exact (hk.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hl.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  · intro p
    simp [hkn, hln]
  · exact preserves_prod hk hl hkn hln
      (Compatible.preserves (U := U.toLinearIsometry) hU)
      (Compatible.preserves (U := V.toLinearIsometry) hV)
  · have hUk := hU.adjoint hk hkn
    have hVl := hV.adjoint hl hln
    have he : adjointKernel (fun p : (A × C) × (B × D) =>
        k (p.1.1, p.2.1) * l (p.1.2, p.2.2)) =
        fun p => adjointKernel k (p.1.1, p.2.1) * adjointKernel l (p.1.2, p.2.2) := by
      funext p
      simp [adjointKernel]
    rw [he]
    exact preserves_prod
      (Complex.continuous_conj.measurable.comp (hk.comp measurable_swap))
      (Complex.continuous_conj.measurable.comp (hl.comp measurable_swap))
      (fun p => by simp [adjointKernel, hkn]) (fun p => by simp [adjointKernel, hln])
      (Compatible.preserves (U := U.symm.toLinearIsometry) hUk)
      (Compatible.preserves (U := V.symm.toLinearIsometry) hVl)

/-- Pullback on L² along a measure-preserving measurable equivalence. -/
private def pullback {μ : Measure A} {ν : Measure B} (e : A ≃ᵐ B)
    (he : MeasurePreserving e μ ν) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) (by
    intro f
    refine ⟨Lp.compMeasurePreserving e.symm (he.symm e) f, ?_⟩
    change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm (he.symm e) f) = f
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ he).trans
      ((he.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (he.symm e))).trans
          (ae_of_all _ fun a => congrArg f (e.symm_apply_apply a))))

private theorem pullback_ae {μ : Measure A} {ν : Measure B} (e : A ≃ᵐ B)
    (he : MeasurePreserving e μ ν) (f : Lp ℂ 2 ν) :
    (pullback e he f : A → ℂ) =ᵐ[μ] f ∘ e := by
  change (Lp.compMeasurePreserving e he f : A → ℂ) =ᵐ[μ] f ∘ e
  exact Lp.coeFn_compMeasurePreserving f he

private theorem pullback_toLp {μ : Measure A} {ν : Measure B} (e : A ≃ᵐ B)
    (he : MeasurePreserving e μ ν) {f : B → ℂ} (hf : MemLp f 2 ν) :
    pullback e he (hf.toLp f) = (hf.comp_measurePreserving he).toLp (f ∘ e) := by
  apply Lp.ext
  exact (pullback_ae e he _).trans
    ((he.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
      (MemLp.coeFn_toLp _).symm)

private theorem transport {μ : Measure A} {ν : Measure B} {ρ : Measure C} {τ : Measure D}
    (e : A ≃ᵐ C) (d : B ≃ᵐ D)
    (he : MeasurePreserving e μ ρ) (hd : MeasurePreserving d ν τ)
    {k : C × D → ℂ} {U : Lp ℂ 2 ρ ≃ₗᵢ[ℂ] Lp ℂ 2 τ}
    (hU : Compatible ρ τ k U) :
    ∃ V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν,
      Compatible μ ν (fun p => k (e p.1, d p.2)) V := by
  refine ⟨((pullback e.symm (he.symm e)).trans U).trans (pullback d hd), ?_⟩
  intro f hf hi
  have hf' := hf.comp_measurePreserving (he.symm e)
  have hfi := (he.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hi
  change (pullback d hd (U (pullback e.symm (he.symm e) (hf.toLp f))) : B → ℂ)
    =ᵐ[ν] _
  rw [pullback_toLp]
  refine (pullback_ae d hd _).trans
    ((hd.quasiMeasurePreserving.ae_eq_comp (hU _ hf' hfi)).trans ?_)
  refine ae_of_all _ (fun b => ?_)
  change (∫ c, f (e.symm c) * k (c, d b) ∂ρ) = ∫ a, f a * k (e a, d b) ∂μ
  rw [← he.integral_comp']
  simp only [e.symm_apply_apply]

open Specs.AN06.Groups (ElementaryFactor)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance primalSigmaFinite (m : ElementaryFactor) : SigmaFinite m.primalMeasure := by
  cases m with
  | real => exact inferInstanceAs (SigmaFinite (volume : Measure ℝ))
  | circle => exact inferInstanceAs (SigmaFinite (AddCircle.haarAddCircle (T := (1 : ℝ))))
  | lattice => exact inferInstanceAs (SigmaFinite (count : Measure ℤ))
  | cyclic N h =>
    let : NeZero N := ⟨h.ne'⟩
    let : IsFiniteMeasure ((N : ℝ≥0∞)⁻¹ • (count : Measure (ZMod N))) :=
      ⟨by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (by simpa using h) (measure_lt_top _ _)⟩
    exact inferInstanceAs (SigmaFinite ((N : ℝ≥0∞)⁻¹ • (count : Measure (ZMod N))))

local instance dualSigmaFinite (m : ElementaryFactor) : SigmaFinite m.dualMeasure := by
  cases m with
  | real => exact inferInstanceAs (SigmaFinite (volume : Measure ℝ))
  | circle => exact inferInstanceAs (SigmaFinite (count : Measure ℤ))
  | lattice => exact inferInstanceAs (SigmaFinite (AddCircle.haarAddCircle (T := (1 : ℝ))))
  | cyclic N h =>
    let : NeZero N := ⟨h.ne'⟩
    exact inferInstanceAs (SigmaFinite (count : Measure (ZMod N)))

local instance factorBorel (m : ElementaryFactor) : BorelSpace m.Carrier := by
  cases m with
  | real => exact inferInstanceAs (BorelSpace ℝ)
  | circle => exact inferInstanceAs (BorelSpace (AddCircle (1 : ℝ)))
  | lattice => exact inferInstanceAs (BorelSpace ℤ)
  | cyclic N _ => exact inferInstanceAs (BorelSpace (ZMod N))

local instance factorSecondCountable (m : ElementaryFactor) :
    SecondCountableTopology m.Carrier := by
  cases m with
  | real => exact inferInstanceAs (SecondCountableTopology ℝ)
  | circle => exact inferInstanceAs (SecondCountableTopology (AddCircle (1 : ℝ)))
  | lattice => exact inferInstanceAs (SecondCountableTopology ℤ)
  | cyclic N h =>
    let : NeZero N := ⟨h.ne'⟩
    exact inferInstanceAs (SecondCountableTopology (ZMod N))

local instance factorLocallyCompact (m : ElementaryFactor) : LocallyCompactSpace m.Carrier := by
  cases m with
  | real => exact inferInstanceAs (LocallyCompactSpace ℝ)
  | circle => exact inferInstanceAs (LocallyCompactSpace (AddCircle (1 : ℝ)))
  | lattice => exact inferInstanceAs (LocallyCompactSpace ℤ)
  | cyclic N _ => exact inferInstanceAs (LocallyCompactSpace (ZMod N))

private def factorKernel (m : ElementaryFactor) (p : m.Carrier × m.dual.Carrier) : ℂ :=
  conj (m.character p.2 p.1 : ℂ)

private theorem measurable_factorKernel (m : ElementaryFactor) : Measurable (factorKernel m) := by
  have hEval : Continuous (fun p : CharacterGroup m.Carrier × m.Carrier => p.1 p.2) := by
    change Continuous (fun p : (m.Carrier →ₜ* Circle) × m.Carrier => p.1 p.2)
    exact continuous_eval
  have h := hEval.comp
    (((elementaryDualEquiv m).continuous.comp continuous_snd).prodMk continuous_fst)
  have hc : Continuous (fun p : m.Carrier × m.dual.Carrier =>
      conj (elementaryDualEquiv m p.2 p.1 : ℂ)) :=
    Complex.continuous_conj.comp (continuous_subtype_val.comp h)
  change Measurable (fun p : m.Carrier × m.dual.Carrier =>
    conj (m.character p.2 p.1 : ℂ))
  simpa only [elementaryDualEquiv_apply] using hc.measurable

private theorem norm_factorKernel (m : ElementaryFactor) (p : m.Carrier × m.dual.Carrier) :
    ‖factorKernel m p‖ = 1 := by simp [factorKernel]

private def productKernel {ι : Type*} [Fintype ι] (m : ι → ElementaryFactor)
    (p : (∀ i, (m i).Carrier) × (∀ i, (m i).dual.Carrier)) : ℂ :=
  ∏ i, factorKernel (m i) (p.1 i, p.2 i)

private theorem measurable_productKernel {ι : Type*} [Fintype ι] (m : ι → ElementaryFactor) :
    Measurable (productKernel m) := by
  classical
  exact Finset.measurable_prod _ fun i _ => (measurable_factorKernel (m i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

private theorem norm_productKernel {ι : Type*} [Fintype ι] (m : ι → ElementaryFactor)
    (p : (∀ i, (m i).Carrier) × (∀ i, (m i).dual.Carrier)) : ‖productKernel m p‖ = 1 := by
  simp [productKernel, norm_prod, norm_factorKernel]

private theorem unitary_empty :
    ∃ U : Lp ℂ 2 (Measure.dirac ()) ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.dirac ()),
      Compatible (Measure.dirac ()) (Measure.dirac ()) (fun _ : Unit × Unit => 1) U := by
  refine ⟨LinearIsometryEquiv.refl ℂ _, ?_⟩
  intro f hf _
  refine hf.coeFn_toLp.trans (ae_of_all _ fun b => ?_)
  cases b
  simp [transform]

private theorem unitary_fin (n : ℕ) (m : Fin n → ElementaryFactor) :
    ∃ U : Lp ℂ 2 (Measure.pi fun i => (m i).primalMeasure) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (Measure.pi fun i => (m i).dualMeasure),
      Compatible (Measure.pi fun i => (m i).primalMeasure)
        (Measure.pi fun i => (m i).dualMeasure) (productKernel m) U := by
  induction n with
  | zero =>
    obtain ⟨U, hU⟩ := unitary_empty
    obtain ⟨V, hV⟩ := transport _ _
      (measurePreserving_pi_empty (fun i => (m i).primalMeasure))
      (measurePreserving_pi_empty (fun i => (m i).dualMeasure)) hU
    have he : productKernel m = fun _ => (1 : ℂ) := by
      funext p
      exact Fintype.prod_empty _
    exact ⟨V, by rwa [he]⟩
  | succ n ih =>
    let m' := fun j : Fin n => m ((0 : Fin (n + 1)).succAbove j)
    obtain ⟨U, hU⟩ := elementaryFactorPlancherel (m 0)
    have hUc : Compatible (m 0).primalMeasure (m 0).dualMeasure (factorKernel (m 0)) U := hU
    obtain ⟨V, hV⟩ := ih m'
    obtain ⟨W, hW⟩ := unitary_prod
      (measurable_factorKernel (m 0)) (measurable_productKernel m')
      (norm_factorKernel (m 0)) (norm_productKernel m') hUc hV
    obtain ⟨Z, hZ⟩ := transport _ _
      (measurePreserving_piFinSuccAbove (fun i => (m i).primalMeasure) 0)
      (measurePreserving_piFinSuccAbove (fun i => (m i).dualMeasure) 0) hW
    refine ⟨Z, ?_⟩
    convert hZ using 2
    rename_i p
    exact (0 : Fin (n + 1)).prod_univ_succAbove
      (fun i => factorKernel (m i) (p.1 i, p.2 i))

end
end TensorPlancherel

attribute [local instance] TensorPlancherel.primalSigmaFinite TensorPlancherel.dualSigmaFinite

/-- Product Plancherel with the specified factor measures and Fourier pairings. -/
theorem elementaryProductPlancherel : Specs.AN06.Groups.elementaryProductPlancherelProp := by
  classical
  intro ι _ m
  let e := (Fintype.equivFin ι).symm
  obtain ⟨U, hU⟩ := TensorPlancherel.unitary_fin (Fintype.card ι) (m ∘ e)
  obtain ⟨V, hV⟩ := TensorPlancherel.transport _ _
    ((measurePreserving_piCongrLeft (fun i => (m i).primalMeasure) e).symm _)
    ((measurePreserving_piCongrLeft (fun i => (m i).dualMeasure) e).symm _) hU
  refine ⟨V, ?_⟩
  intro f hf hi
  refine (hV f hf hi).trans (ae_of_all _ fun t => ?_)
  unfold TensorPlancherel.transform Specs.AN06.Groups.elementaryProductFourierIntegral
  apply integral_congr_ae
  refine ae_of_all _ fun x => congrArg (f x * ·) ?_
  unfold TensorPlancherel.productKernel
  exact e.prod_comp (fun i => TensorPlancherel.factorKernel (m i) (x i, t i))

end AN06.Groups
