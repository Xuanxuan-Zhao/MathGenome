import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Amenable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Reduced
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Reiter

noncomputable section
namespace IndexGeometry.AN10.D02.Amenable
open MeasureTheory Covariance.Spec Haar.Spec Amenability.Spec
open scoped CStarAlgebra
universe u v w z y
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    (μ : Measure G) (hμ : LeftHaar μ)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : CovariantPair α H)

private lemma embedding (g : Cc G) (hg : ‖ccToLp μ hμ 2 g‖ = 1) :
    ∃ J : H →ₗᵢ[ℂ] Lp H 2 μ, ∀ x, ⇑(J x) =ᵐ[μ] fun s => g s • p.val.2.val s⁻¹ x := by
  let : IsFiniteMeasureOnCompacts μ := ⟨fun {K} => hμ.2.1.1 K⟩
  let F := fun (x : H) (s : G) => g s • p.val.2.val s⁻¹ x
  have hm (x : H) : MemLp (F x) 2 μ := by
    have hc : Continuous (F x) := g.continuous.smul ((p.val.2.property x).comp continuous_inv)
    apply hc.memLp_of_hasCompactSupport
    apply HasCompactSupport.intro g.hasCompactSupport
    intro s hs
    have hz : g s = 0 := by by_contra hn; exact hs (subset_tsupport g hn)
    simp [F,hz]
  let J := fun x => (hm x).toLp (F x)
  have he (x : H) : ⇑(J x) =ᵐ[μ] F x := (hm x).coeFn_toLp
  refine ⟨{ toFun := J
            map_add' := ?_
            map_smul' := ?_
            norm_map' := ?_ }, he⟩
  · intro x y
    apply Lp.ext
    filter_upwards [he (x+y), Lp.coeFn_add (J x) (J y), he x, he y] with s a b c d
    simp only [a,b,Pi.add_apply,c,d,F,map_add,smul_add]
  · intro c x
    apply Lp.ext
    filter_upwards [he (c • x), Lp.coeFn_smul c (J x), he x] with s a b d
    simp only [RingHom.id_apply,a,b,Pi.smul_apply,d,F,map_smul,smul_comm c]
  · intro x
    let v := ‖x‖ • ccToLp μ hμ 2 g
    have e : ∀ᵐ s ∂μ, ‖J x s‖ = ‖v s‖ := by
      filter_upwards [he x,Lp.coeFn_smul ‖x‖ (ccToLp μ hμ 2 g),
        Amenability.ccToLp_ae μ hμ 2 g] with s a b c
      dsimp [v]
      rw [a,b,Pi.smul_apply,c]
      simp [F,norm_smul,mul_comm]
    change ‖J x‖ = _
    calc
      _ = ‖v‖ := le_antisymm (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.le))
        (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.ge))
      _ = _ := by simp [v,norm_smul,hg]

open private diffRep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Reiter

variable (g : Cc G) (J : H →ₗᵢ[ℂ] Lp H 2 μ)
    (he : ∀ x, ⇑(J x) =ᵐ[μ] fun s => g s • p.val.2.val s⁻¹ x)
    (r : CovariantPair α (Lp H 2 μ))
    (ha : ∀ a ξ, ⇑(r.val.1 a ξ) =ᵐ[μ] fun s => p.val.1 (α.val s⁻¹ a) (ξ s))
    (hu : ∀ t ξ, ⇑(r.val.2.val t ξ) =ᵐ[μ] fun s => ξ (t⁻¹ * s))

include he ha in
private lemma intertwine (a : A) (x : H) :
    J (p.val.1 a x) = r.val.1 a (J x) := by
  apply Lp.ext
  filter_upwards [he (p.val.1 a x),ha a (J x),he x] with s h i j
  rw [h,i,j,map_smul,← p.property.2 s⁻¹ a,LinearIsometryEquiv.symm_apply_apply]

include he hu in
private lemma shiftError (t : G) (x : H) :
    ‖r.val.2.val t (J x) - J (p.val.2.val t x)‖ ≤
      ‖x‖ * ‖leftRegular μ hμ t (ccToLp μ hμ 2 g) - ccToLp μ hμ 2 g‖ := by
  have hp : MeasurePreserving (fun s => t⁻¹*s) μ μ :=
    ⟨(continuous_const_mul _).measurable,
      D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  change ∀ᵐ s ∂μ, _ ≤ ‖x‖ * ‖(leftTranslation μ hμ 2 t (ccToLp μ hμ 2 g) -
    ccToLp μ hμ 2 g) s‖
  filter_upwards [Lp.coeFn_sub (r.val.2.val t (J x)) (J (p.val.2.val t x)),
    hu t (J x),hp.quasiMeasurePreserving.ae_eq_comp (he x),
    he (p.val.2.val t x),diffRep μ hμ 2 t g] with s a b c d e
  simp only [Function.comp_apply] at c
  rw [a,Pi.sub_apply,b,c,d,e,mul_inv_rev,inv_inv,map_mul p.val.2.val]
  change ‖g (t⁻¹*s) • p.val.2.val s⁻¹ (p.val.2.val t x) -
    g s • p.val.2.val s⁻¹ (p.val.2.val t x)‖ ≤ _
  rw [← sub_smul,norm_smul,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,mul_comm]

include he ha hu in
private lemma integratedError (f : CompactlySupportedContinuousMap G A) (x : H)
    (ε : ℝ) (hb : ∀ t ∈ tsupport f,
      ‖leftRegular μ hμ t (ccToLp μ hμ 2 g) - ccToLp μ hμ 2 g‖ ≤ ε) :
    ‖integrated μ hμ r f (J x) - J (integrated μ hμ p f x)‖ ≤
      (∫ t, ‖f t‖ ∂μ) * (‖x‖ * ε) := by
  let : IsFiniteMeasureOnCompacts μ := ⟨fun {K} => hμ.2.1.1 K⟩
  have hi := Covariance.integrable μ hμ p f x
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport
  change ‖(∫ t, r.val.1 (f t) (r.val.2.val t (J x)) ∂μ) -
    J.toContinuousLinearMap (∫ t, p.val.1 (f t) (p.val.2.val t x) ∂μ)‖ ≤ _
  rw [← J.toContinuousLinearMap.integral_comp_comm hi,
    ← integral_sub (Covariance.integrable μ hμ r f (J x)) (J.toContinuousLinearMap.integrable_comp hi),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.norm.mul_const _)
  filter_upwards with t
  change ‖r.val.1 (f t) (r.val.2.val t (J x)) - J (p.val.1 (f t) (p.val.2.val t x))‖ ≤ _
  rw [intertwine μ p g J he r ha,← map_sub]
  by_cases ht : f t = 0
  · simp [ht]
  refine ((r.val.1 (f t)).le_opNorm _).trans (mul_le_mul
    (NonUnitalStarAlgHom.norm_apply_le r.val.1 _) ?_ (norm_nonneg _) (norm_nonneg _))
  exact (shiftError μ hμ p g J he r hu t x).trans
    (mul_le_mul_of_nonneg_left (hb t (subset_tsupport f ht)) (norm_nonneg _))

open Filter
open scoped Topology

private lemma domination (hm : Amenability.Spec.Amenable G)
    (f : CompactlySupportedContinuousMap G A) (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (ht : RegularComparison.Spec.Regular α μ hμ p.val.1 f T) (x : H) :
    ‖integrated μ hμ p f x‖ ≤ ‖T‖ * ‖x‖ := by
  obtain ⟨r,ha,hu,hT⟩ := ht
  have h₂ := (Reiter.equivalences μ hμ).2.mp ((Reiter.equivalences μ hμ).1.mp hm)
  have hl : Tendsto (fun ε : ℝ => (∫ t, ‖f t‖ ∂μ) * (‖x‖ * ε) + ‖T‖ * ‖x‖)
      (𝓝[>] 0) (𝓝 (‖T‖ * ‖x‖)) := by
    have hc : Continuous (fun ε : ℝ => (∫ t, ‖f t‖ ∂μ) * (‖x‖ * ε) + ‖T‖ * ‖x‖) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).add continuous_const
    simpa only [mul_zero,zero_add] using
      (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g,hg,c,hc,hb⟩ := h₂ (tsupport f) f.hasCompactSupport ε hε
  obtain ⟨J,he⟩ := embedding μ hμ p g hg
  have h := integratedError μ hμ p g J he r ha hu f x ε
    (fun t ht => (hb t ht).trans hc.le)
  rw [← hT,norm_sub_rev] at h
  rw [← J.norm_map (integrated μ hμ p f x)]
  exact (norm_le_norm_sub_add _ (T (J x))).trans
    (add_le_add h (by simpa using T.le_opNorm (J x)))

theorem isometric : Spec.isometric.{u,v,w,z,y} := by
  intro A _ G _ _ _ _ _ α μ hμ hm H _ _ _ π hp hi B _ j hj C _ q hq
  apply AddMonoidHomClass.isometry_of_norm
  intro b
  refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le q b) ?_
  refine hj.2.1.induction_on b (isClosed_le continuous_norm (map_continuous q).norm) ?_
  intro f
  obtain ⟨S,hs⟩ := (RegularComparison.comparison.{u,v,w,w} α μ hμ π hp f).1
  rw [hq f S hs]
  apply (hj.2.2.2.2.1 f).2
  rintro _ ⟨m,rfl⟩
  obtain ⟨T,ht⟩ := (RegularComparison.comparison.{u,v,max u v,w}
    α μ hμ m.pair.val.1 m.pair.property.1 f).1
  refine le_trans ?_ (Reduced.comparison α μ hμ m.pair.val.1 m.pair.property.1
    π hp hi f T ht S hs).1
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [m.eval]
  exact domination μ hμ m.pair hm f T ht x

end IndexGeometry.AN10.D02.Amenable
