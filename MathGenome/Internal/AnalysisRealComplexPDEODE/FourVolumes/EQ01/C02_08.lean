import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.InverseTest
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_04
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory P201Specs P201Specs.NormalTrace
namespace FourVolumes.EQ01.C02_08
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

private theorem represent {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (A : E →L[ℝ] E) (N : E →L[ℝ] B) (f : E) (g : B) :
    ∃ u : E, (∀ q, inner ℝ u q = inner ℝ f (A q) - inner ℝ g (N q)) ∧
      ‖u‖ ≤ (‖A‖ + ‖N‖ + 1) * (‖f‖ + ‖g‖) := by
  let L := (innerSL ℝ f).comp A - (innerSL ℝ g).comp N
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L,
    fun q => InnerProductSpace.toDual_symm_apply, ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  unfold L
  refine (norm_sub_le _ _).trans ((add_le_add
    (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_)
  rw [innerSL_apply_norm, innerSL_apply_norm]
  nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg g),
    mul_nonneg (norm_nonneg N) (norm_nonneg f), norm_nonneg f, norm_nonneg g]

variable {m : ℕ} {Ω : Domain (m+1)} {h : IsBoundedLipschitzOpen Ω}

private lemma normalMap (D : TraceData Ω h) (ν : Space (m+1) → Space (m+1))
    (G : Fin (m+1) → Lp ℝ Ω 2 →L[ℝ] H ℝ Ω 1) (C : ℝ)
    (hb : ∀ q, ∃ b : Trace.BoundaryL2 Ω, ‖b‖ ≤ C * ‖q‖ ∧
      ⇑b =ᵐ[boundaryMeasure Ω] fun x =>
        ∑ i, Trace.inclusion Ω h (D.trace (G i q)) x * ν x i) :
    ∃ N : Lp ℝ Ω 2 →L[ℝ] Trace.BoundaryL2 Ω, ∀ g q,
      inner ℝ g (N q) = ∫ x, g x *
        (∑ i, Trace.inclusion Ω h (D.trace (G i q)) x * ν x i) ∂boundaryMeasure Ω := by
  choose b bound he using hb
  let A := fun i => (Trace.inclusion Ω h).comp (D.trace.comp (G i))
  change ∀ q, ⇑(b q) =ᵐ[boundaryMeasure Ω] fun x => ∑ i, A i q x * ν x i at he
  let L : Lp ℝ Ω 2 →ₗ[ℝ] Trace.BoundaryL2 Ω := {
    toFun := b
    map_add' := by
      intro q r
      apply Lp.ext
      filter_upwards [he (q+r), he q, he r, Lp.coeFn_add (b q) (b r),
        ae_all_iff.mpr (fun i => Lp.coeFn_add (A i q) (A i r))] with x ha hq hr hs ht
      simp only [ha, hs, hq, hr, map_add, ht, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro c q
      simp only [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [he (c • q), he q, Lp.coeFn_smul c (b q),
        ae_all_iff.mpr (fun i => Lp.coeFn_smul c (A i q))] with x ha hq hs ht
      simp only [ha, hs, hq, map_smul, ht, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  refine ⟨L.mkContinuous C bound, ?_⟩
  intro g q
  change inner ℝ g (b q) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he q] with x hx
  simp [RCLike.inner_apply, hx, mul_comm]
  exact Or.inl rfl

private lemma greenIntegral (a v f q : Lp ℝ Ω 2) :
    (∫ x in Ω, a x * (-q) x - v x * (-f) x) =
      -inner ℝ a q + inner ℝ f v := by
  have pair (r s : Lp ℝ Ω 2) : inner ℝ r s = ∫ x in Ω, r x * s x := by
    rw [L2.inner_def]
    simp [RCLike.inner_apply, mul_comm, P201Specs.domainMeasure]
  have hi (r s : Lp ℝ Ω 2) : Integrable (fun x => r x * s x) (volume.restrict (Ω : Set (Space (m+1)))) :=
    (Lp.memLp r).integrable_mul (Lp.memLp s)
  rw [integral_sub (hi a (-q)) (hi v (-f)), ← pair, ← pair,
    inner_neg_right, inner_neg_right, sub_neg_eq_add, real_inner_comm v f]

theorem transposition : Spec.transposition := by
  intro m Ω hb hc
  have h := (BoundaryCharts.geometry Ω hb hc).2
  obtain ⟨D, _⟩ := C02_04.normalTrace.1 Ω h
  obtain ⟨ν,hν,agree⟩ := C02_04.green.2.2.1 Ω h
  obtain ⟨T,R,G,hR,hG,graph,_,hn⟩ := InverseTest.inverse Ω hb hc
  obtain ⟨C,_,bound⟩ := hn h D
  obtain ⟨N,hN⟩ := normalMap D ν G C (bound ν hν)
  let A := (hZeroUnderlying Ω).comp T
  refine ⟨h,D,ν,hν,‖A‖ + ‖N‖ + 1, by positivity, ?_⟩
  intro f g
  obtain ⟨u,hu,estimate⟩ := represent A N f g
  have unique (z) (hz : Spec.Solution D ν f g z) : z = u := by
    apply ext_inner_right ℝ
    intro q
    rw [hu, hN]
    exact hz (T q) (R q) (hR q) q ((graph q _).mpr rfl) (fun i => G i q) (fun i => hG i q)
  refine ⟨u, ?_, unique, estimate, ?_⟩
  · intro v w _ q hq V hV
    have ev := (graph q v).mp hq
    subst v
    have eV : V = fun i => G i q := funext fun i =>
      P201.hilbertUnderlyingInjective Ω 1 ((hV i).trans (hG i q).symm)
    subst V
    rw [hu, hN]
    rfl
  intro a ha hg
  apply unique
  intro v w _ q hq V hV
  obtain ⟨ta,tv,_,hp,he⟩ := C02_04.green.1 Ω h D a v.val (-f) (-q) ha hq
  have hv : D.trace v.val = 0 := by
    change v.val ∈ D.trace.ker
    rw [D.kernel]
    exact v.property
  have compV (i) : hUnderlying Ω 1 (V i) =ᵐ[domainMeasure Ω]
      fun x => hGradient v.val x i := by
    have grad : ⇑(hGradient v.val) =ᵐ[domainMeasure Ω]
        fun x => WithLp.toLp 2 (fun j => hFirstDerivative v.val j x) := MemLp.coeFn_toLp _
    rw [hV]
    filter_upwards [grad] with x hx
    rw [hx]
  obtain ⟨τ,_,ht,hint⟩ := (agree D (hGradient v.val) V compV).2 (-q)
    (P201.NormalTrace.gradientDivergence Ω v.val (-q) hq)
  rw [hv, map_zero, sub_zero, ht tv hp, (hint (D.trace a)).2, hg,
    greenIntegral] at he
  change inner ℝ (hUnderlying Ω 1 a) q = inner ℝ f (hUnderlying Ω 1 v.val) - _
  rw [← he]
  ring

end FourVolumes.EQ01.C02_08
