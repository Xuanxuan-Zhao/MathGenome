import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ClarkeChain
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D04_06
import Batteries.Tactic.OpenPrivate

open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace FourVolumeAnalysis.AN17
open private bounds steps slope from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LimitingClarke
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)
variable {m n : ℕ}

private theorem chainBound
    (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ) (hf : LocallyLipschitzOn U f)
    (W : Set (V m)) (hW : IsOpen W) (F : V m → ℝ) (hF : LocallyLipschitzOn W F)
    (x : V m) (hx : x ∈ W) (y : V n) (hy : y ∈ U)
    (g : V m → V n) (he : g x = y) (hg : ContDiffAt ℝ 1 g x)
    (eq : F =ᶠ[𝓝 x] f ∘ g) (d : V m) :
    clarkeDerivative W hW F hF x hx d ≤ clarkeDerivative U hU f hf y hy (fderiv ℝ g x d) := by
  subst y
  let A := fderiv ℝ g x
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := exists_between h
  obtain ⟨a, ha, ha'⟩ := exists_between hb
  obtain ⟨K, s, hs, hk⟩ := hf hy
  rw [hU.nhdsWithin_eq hy] at hs
  obtain ⟨c, hc, hc'⟩ := exists_pos_mul_lt (sub_pos.mpr ha') ((K : ℝ) * ‖d‖)
  have h₁ : Tendsto Prod.fst (𝓝 (x, (0 : ℝ))) (𝓝 x) := continuous_fst.tendsto _
  have h₂ : Tendsto (fun z : V m × ℝ => z.1 + z.2 • d) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    simpa [Pi.add_def, Pi.smul_def] using (continuous_fst.add (continuous_snd.smul (continuous_const (y := d)))).tendsto (x, (0 : ℝ))
  have h₃ : Tendsto (fun z : V m × ℝ => (g z.1,z.2)) (𝓝 (x, (0 : ℝ))) (𝓝 (g x, (0 : ℝ))) :=
    (hg.continuousAt.tendsto.comp h₁).prodMk_nhds (continuous_snd.tendsto _)
  have h₄ : Tendsto (fun z : V m × ℝ => g z.1 + z.2 • A d) (𝓝 (x, (0 : ℝ))) (𝓝 (g x)) := by
    simpa [Function.comp_def] using (hg.continuousAt.tendsto.comp h₁).add
      ((continuous_snd.tendsto (x,(0 : ℝ))).smul (tendsto_const_nhds (x := A d)))
  have ev := eventually_nhdsWithin_iff.mp (eventually_lt_of_limsup_lt ha
    (bounds U hU f hf (g x) hy (A d)).1)
  apply hb'.not_ge
  apply limsup_le_of_le (bounds W hW F hF x hx d).2
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h₁.eventually eq, h₂.eventually eq, h₃.eventually ev,
    (hg.continuousAt.tendsto.comp h₁) (hU.mem_nhds hy),
    (hg.continuousAt.tendsto.comp h₂) hs, h₄ (inter_mem hs (hU.mem_nhds hy)),
    (h₂.prodMk_nhds h₁).eventually ((hg.hasStrictFDerivAt one_ne_zero).isLittleO.def hc)]
    with z e₁ e₂ hu h₅ h₆ h₇ err hz
  have ht : 0 < z.2 := hz.1
  have hu' : (f (g z.1 + z.2 • A d) - f (g z.1)) / z.2 < a := hu ⟨ht,h₅,h₇.2⟩
  rw [div_lt_iff₀ ht] at hu'
  change ‖g (z.1 + z.2 • d) - g z.1 - A (z.1 + z.2 • d - z.1)‖ ≤
    c * ‖z.1 + z.2 • d - z.1‖ at err
  rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at err
  have lip := hk.dist_le_mul (g (z.1 + z.2 • d)) h₆ (g z.1 + z.2 • A d) h₇.1
  rw [Real.dist_eq, dist_eq_norm, sub_add_eq_sub_sub] at lip
  have he' := (le_abs_self _).trans (lip.trans (mul_le_mul_of_nonneg_left err K.coe_nonneg))
  change (F (z.1 + z.2 • d) - F z.1) / z.2 ≤ b
  rw [e₂, e₁, Function.comp_apply, Function.comp_apply, div_le_iff₀ ht]
  linarith only [he', hu', mul_lt_mul_of_pos_right hc' ht]

private theorem adjointMem (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ)
    (hf : LocallyLipschitzOn U f) (y : V n) (hy : y ∈ U)
    (A : V m →L[ℝ] V n) (p : V m)
    (hp : ∀ d, ⟪p,d⟫ ≤ clarkeDerivative U hU f hf y hy (A d)) :
    p ∈ A.adjoint '' clarkeSubdiff U hU f hf y hy := by
  obtain ⟨eq, _, hmax, hc, _⟩ := gradientRepresentation U hU f hf y hy
  rw [eq]
  by_contra hn
  obtain ⟨l,u,hu,hl⟩ := geometric_hahn_banach_closed_point
    ((convex_convexHull ℝ (gradientLimits U f y)).linear_image A.adjoint.toLinearMap)
    (hc.image A.adjoint.continuous).isClosed hn
  let d := (InnerProductSpace.toDual ℝ (V m)).symm l
  obtain ⟨q,hq,he⟩ := (hmax (A d)).1
  have hh := hp d
  rw [← he] at hh
  change ⟪p,d⟫ ≤ ⟪q,A d⟫ at hh
  rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm d p,
    real_inner_comm d (A.adjoint q)] at hh
  simp only [d, InnerProductSpace.toDual_symm_apply] at hh
  exact (hu (A.adjoint q) ⟨q, subset_convexHull ℝ _ hq, rfl⟩).not_ge (hl.le.trans hh)

theorem clarkeChain : clarkeChainStatement := by
  intro m n U hU f hf W hW g hg
  have ho := hg.continuousOn.isOpen_inter_preimage hW hU
  have hl : LocallyLipschitzOn (W ∩ g ⁻¹' U) (f ∘ g) := by
    intro x hx
    have hgx := hg.contDiffAt (hW.mem_nhds hx.1)
    obtain ⟨K, s, hs, hk⟩ := hf (show g x ∈ U from hx.2)
    rw [hU.nhdsWithin_eq hx.2] at hs
    obtain ⟨L, t, ht, hL⟩ := hgx.exists_lipschitzOnWith
    refine ⟨K * L, t ∩ g ⁻¹' s, mem_nhdsWithin_of_mem_nhds
      (inter_mem ht (hgx.continuousAt hs)), ?_⟩
    exact hk.comp (hL.mono inter_subset_left) (fun _ hz => hz.2)
  refine ⟨ho, hl, ?_⟩
  intro x hx hy C S
  have hdom : x ∈ W ∩ g ⁻¹' U := ⟨hx,hy⟩
  have hgx := hg.contDiffAt (hW.mem_nhds hx)
  have sub : C ⊆ S := by
    intro p hp
    apply adjointMem U hU f hf (g x) hy (fderiv ℝ g x) p
    intro d
    exact (hp d).trans (chainBound U hU f hf _ ho _ hl x hdom (g x) hy g rfl hgx
      EventuallyEq.rfl d)
  refine ⟨sub, ?_⟩
  intro h hh left right
  have inv : (fderiv ℝ h (g x)).comp (fderiv ℝ g x) = ContinuousLinearMap.id ℝ (V m) := by
    have hd := (hh.hasStrictFDerivAt one_ne_zero).hasFDerivAt.comp x
      (hgx.hasStrictFDerivAt one_ne_zero).hasFDerivAt
    exact (hd.congr_of_eventuallyEq left.symm).unique (hasFDerivAt_id _)
  have eq : f =ᶠ[𝓝 (g x)] (f ∘ g) ∘ h := by
    filter_upwards [right] with z hz
    exact congrArg f hz.symm
  apply sub.antisymm
  rintro _ ⟨q,hq,rfl⟩ d
  rw [ContinuousLinearMap.adjoint_inner_left]
  have bd := chainBound _ ho _ hl U hU f hf (g x) hy x hdom h left.eq_of_nhds hh eq
    (fderiv ℝ g x d)
  rw [← ContinuousLinearMap.comp_apply, inv, ContinuousLinearMap.id_apply] at bd
  exact (hq _).trans bd

end FourVolumeAnalysis.AN17
