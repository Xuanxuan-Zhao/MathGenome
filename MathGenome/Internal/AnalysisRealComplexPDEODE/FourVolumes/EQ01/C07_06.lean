import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Forms
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace FourVolumes.EQ01.C07_06
open Forms InnerProductSpace
open FourVolumes.EQ01.C07_06.Spec (Lower Lifts)
open scoped InnerProductSpace
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
  {b : Coupling V Q} {β : ℝ}

private theorem represent (F : (V →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ v : V, (∀ f : V →L[ℝ] ℝ, f v = F f) ∧ ‖v‖ ≤ ‖F‖ := by
  let J : V →L[ℝ] (V →L[ℝ] ℝ) := (toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
  let v := (toDual ℝ V).symm (F.comp J)
  refine ⟨v, ?_, ?_⟩
  · intro f
    obtain ⟨x, rfl⟩ := (toDual ℝ V).surjective f
    change inner ℝ x v = _
    rw [real_inner_comm]
    exact toDual_symm_apply
  · unfold v
    rw [LinearIsometryEquiv.norm_map]
    refine (F.comp J).opNorm_le_bound (norm_nonneg F) ?_
    intro x
    have hx : ‖J x‖ = ‖x‖ := (toDual ℝ V).norm_map x
    exact (F.le_opNorm (J x)).trans (by rw [hx])

omit [CompleteSpace Q] in
private theorem extendBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Q →L[ℝ] E) (hp : 0 < β) (h : ∀ q, β * ‖q‖ ≤ ‖A q‖) (g : Q →L[ℝ] ℝ) :
    ∃ F : E →L[ℝ] ℝ, (∀ q, F (A q) = g q) ∧ ‖F‖ ≤ 1 / β * ‖g‖ := by
  let T := A.toLinearMap
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun q hq => ?_
    have hl : β * ‖q‖ ≤ ‖T q‖ := h q
    rw [hq, norm_zero] at hl
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hl hp) (norm_nonneg _))
  let e := LinearEquiv.ofInjective T hi
  let l := g.toLinearMap.comp e.symm.toLinearMap
  have hl : ∀ x, ‖l x‖ ≤ 1 / β * ‖g‖ * ‖x‖ := by
    intro x
    have hx : β * ‖e.symm x‖ ≤ ‖T (e.symm x)‖ := h _
    rw [show T (e.symm x) = x.val from LinearEquiv.ofInjective_symm_apply T x] at hx
    refine (g.le_opNorm (e.symm x)).trans ?_
    rw [one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hp]
    calc
      _ = ‖g‖ * (β * ‖e.symm x‖) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  obtain ⟨F, hF, hn⟩ := exists_extension_norm_eq T.range (l.mkContinuous _ hl)
  refine ⟨F, fun q => ?_, hn.le.trans (l.mkContinuous_norm_le (by positivity) hl)⟩
  exact (hF (e q)).trans (congrArg g (e.symm_apply_apply q))

omit [CompleteSpace Q] in
private theorem controlled (hp : 0 < β) (h : Lower b β) (g : Q →L[ℝ] ℝ) :
    ∃ v, b v = g ∧ ‖v‖ ≤ 1 / β * ‖g‖ := by
  obtain ⟨F, hF, hn⟩ := extendBounded (transpose b) hp h g
  obtain ⟨v, hv, hvn⟩ := represent F
  exact ⟨v, ContinuousLinearMap.ext fun q => (hv (transpose b q)).trans (hF q), hvn.trans hn⟩

omit [CompleteSpace V] [CompleteSpace Q] in
private theorem uniqueLift {x y : (kernel b)ᗮ} (h : b x = b y) : x = y := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp (kernel b).orthogonal_disjoint
  · change b ((x : V) - y) = 0
    rw [map_sub, h, sub_self]
  · exact (kernel b)ᗮ.sub_mem x.property y.property

omit [CompleteSpace Q] in
private theorem project (b : Coupling V Q) (v : V) :
    ∃ x : (kernel b)ᗮ, b x = b v ∧ ‖x‖ ≤ ‖v‖ := by
  let : CompleteSpace (kernel b) := b.isClosed_ker.completeSpace_coe
  refine ⟨(kernel b)ᗮ.orthogonalProjectionOnto v, ?_,
    (kernel b)ᗮ.norm_orthogonalProjectionOnto_apply_le v⟩
  have hh := (kernel b)ᗮ.sub_starProjection_mem_orthogonal v
  rw [Submodule.orthogonal_orthogonal] at hh
  change b (v - (kernel b)ᗮ.starProjection v) = 0 at hh
  rw [map_sub] at hh
  exact (sub_eq_zero.mp hh).symm

omit [CompleteSpace Q] in
private theorem inverse (hp : 0 < β) (h : Lower b β) :
    ∃ R, Lifts b R ∧ ‖R‖ ≤ 1 / β := by
  have ex : ∀ g : Q →L[ℝ] ℝ, ∃ x : (kernel b)ᗮ, b x = g ∧ ‖x‖ ≤ 1 / β * ‖g‖ := by
    intro g
    obtain ⟨v, hv, hn⟩ := controlled hp h g
    obtain ⟨x, hx, hw⟩ := project b v
    exact ⟨x, hx.trans hv, hw.trans hn⟩
  choose r hr hn using ex
  let L : (Q →L[ℝ] ℝ) →ₗ[ℝ] (kernel b)ᗮ :=
    { toFun := r
      map_add' := fun x y => uniqueLift (by
        change b (r (x + y)) = b ((r x : V) + r y)
        rw [map_add, hr, hr, hr])
      map_smul' := fun c x => uniqueLift (by
        change b (r (c • x)) = b (c • (r x : V))
        rw [map_smul, hr, hr]) }
  exact ⟨L.mkContinuous _ hn, hr, L.mkContinuous_norm_le (by positivity) hn⟩

omit [CompleteSpace V] [CompleteSpace Q] in
private theorem lowerOfControlled {C : ℝ} (hc : 0 < C)
    (h : ∀ g : Q →L[ℝ] ℝ, ∃ v, b v = g ∧ ‖v‖ ≤ C * ‖g‖) :
    Lower b (1 / C) := by
  intro q
  obtain ⟨g, hg, he⟩ := exists_dual_vector'' ℝ q
  obtain ⟨v, hv, hn⟩ := h g
  have hvn : ‖v‖ ≤ C := hn.trans (mul_le_of_le_one_right hc.le hg)
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hc]
  calc
    ‖q‖ = ‖transpose b q v‖ := by
      change ‖q‖ = ‖b v q‖
      rw [hv, he]
      simp
    _ ≤ _ := ((transpose b q).le_opNorm v).trans (mul_le_mul_of_nonneg_left hvn (norm_nonneg _))

omit [CompleteSpace V] in
private theorem rangeEq {R} (hR : Lifts b R) :
    (transpose b).range = annihilator (kernel b) := by
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    apply (mem_annihilator _ _).mpr
    intro x hx
    change b x = 0 at hx
    change b x q = 0
    rw [hx]
    rfl
  · intro f hf
    let F := f.comp ((kernel b)ᗮ.subtypeL.comp R)
    obtain ⟨q, hq, _⟩ := represent F
    refine ⟨q, ContinuousLinearMap.ext fun v => ?_⟩
    have hm : v - (R (b v) : V) ∈ kernel b := by
      change b (v - (R (b v) : V)) = 0
      rw [map_sub, show b (R (b v)) = b v from hR _, sub_self]
    have hz := (mem_annihilator _ _).mp hf _ hm
    rw [map_sub] at hz
    exact (hq (b v)).trans (sub_eq_zero.mp hz).symm

theorem infSup : Spec.result := by
  intro V Q _ _ _ _ _ _ b
  refine ⟨fun β hp => ⟨inverse hp, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨R, hR, hn⟩
    have hl := lowerOfControlled (b := b) (one_div_pos.mpr hp) fun g =>
      ⟨R g, hR g, (R.le_opNorm g).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg g))⟩
    rw [one_div_one_div] at hl
    exact hl
  · intro R hR g v hv
    obtain ⟨x, hx, hn⟩ := project b v
    have he : R g = x := uniqueLift ((hR g).trans (hx.trans hv).symm)
    rw [he]
    exact hn
  · rintro ⟨β, hp, h⟩
    obtain ⟨R, hR, _⟩ := inverse hp h
    exact fun g => ⟨R g, hR g⟩
  · intro hs
    obtain ⟨C, hc, h⟩ := b.exists_preimage_norm_le hs
    exact ⟨1 / C, one_div_pos.mpr hc, lowerOfControlled hc h⟩
  · intro β hp h
    obtain ⟨R, hR, _⟩ := inverse hp h
    exact rangeEq hR
  · intro hs β _ q
    rw [Subsingleton.elim q 0, norm_zero, mul_zero]
    exact norm_nonneg _

end FourVolumes.EQ01.C07_06
