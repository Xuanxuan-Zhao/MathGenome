import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTorus
noncomputable section
namespace JointTopology.DTorus
open Real Filter Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every point admits a chart of the precise kind tested in InCharts. -/
theorem FlatAtlas.chart {p : E → X} (hp : FlatAtlas p) (x : X) :
    ∃ c : OpenPartialHomeomorph X E, ⇑c.symm = p ∧ x ∈ c.source := by
  obtain ⟨u,rfl⟩ := hp.2.1 x
  exact ⟨hp.1.localInverseAt u, hp.1.localInverseAt_symm u,
    hp.1.apply_self_mem_localInverseAt_source⟩

private def PeriodicFibers (q : F → Y) : Prop :=
  ∀ a b, q a = q b → ∀ t, q (t + a) = q (t + b)

/-- A linear lift becomes affine in arbitrary inverse branches. -/
private theorem lifted {p : E → X} {q : F → Y} {f : X → Y} {L : E →L[ℝ] F}
    (hq : PeriodicFibers q) (hf : Continuous f) (hl : ∀ u, f (p u) = q (L u)) :
    InCharts p q f L := by
  refine ⟨hf, ?_⟩
  intro c d hc hd x hx hy
  have h : q (L (c x)) = q (d (f x)) := by
    rw [← hl, ← hc, c.left_inv hx, ← hd, d.left_inv hy]
  let b := d (f x) - L (c x)
  have hb : L (c x) + b = d (f x) := add_sub_cancel _ _
  have ht : ∀ᶠ u in 𝓝 (c x), L u + b ∈ d.target :=
    (L.continuous.add continuous_const).continuousAt.eventually
      (d.open_target.eventually_mem (by change L (c x) + b ∈ d.target; rw [hb]; exact d.map_source hy))
  have he : d ∘ f ∘ c.symm =ᶠ[𝓝 (c x)] fun u => L u + b := by
    filter_upwards [ht] with u hu
    have hu' := hq _ _ h (L u - L (c x))
    rw [sub_add_cancel, show L u - L (c x) + d (f x) = L u + b by
      rw [sub_add_eq_add_sub, ← add_sub_assoc]] at hu'
    rw [Function.comp_apply, Function.comp_apply, hc, hl, hu', ← hd, d.right_inv hu]
  exact ⟨(L.contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq he,
    (L.hasFDerivAt.add_const b).congr_of_eventuallyEq he⟩

private theorem flat {p : E → X} (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) (ht : PeriodicFibers p) : FlatAtlas p :=
  ⟨hp, hs, lifted ht continuous_id (fun _ => rfl)⟩

omit [TopologicalSpace X] in
private theorem squarePeriodic {p : ℝ → X} (ht : PeriodicFibers p) :
    PeriodicFibers (square p) :=
  fun a b h t => Prod.ext (ht a.1 b.1 (congrArg Prod.fst h) t.1)
    (ht a.2 b.2 (congrArg Prod.snd h) t.2)

private theorem squareFlat {p : ℝ → X} (hp : FlatAtlas p) (ht : PeriodicFibers p) :
    FlatAtlas (square p) := by
  refine flat ?_ (hp.2.1.prodMap hp.2.1) (squarePeriodic ht)
  intro x
  obtain ⟨c,hc,ec⟩ := hp.1 x.1
  obtain ⟨d,hd,ed⟩ := hp.1 x.2
  refine ⟨c.prod d, ⟨hc,hd⟩, ?_⟩
  exact congrArg₂ Prod.map ec ed

private theorem axes {p : ℝ → X} (ht : PeriodicFibers p) : Axes p (p 0) := by
  have h : Continuous (fun x : X => (x,p 0)) := continuous_id.prodMk continuous_const
  have v : Continuous (fun x : X => (p 0,x)) := continuous_const.prodMk continuous_id
  exact ⟨IsEmbedding.of_comp h continuous_fst IsEmbedding.id,
    IsEmbedding.of_comp v continuous_snd IsEmbedding.id,
    lifted (squarePeriodic ht) h (fun _ => rfl),
    lifted (squarePeriodic ht) v (fun _ => rfl),
    fun _ _ e => congrArg Prod.fst e, fun _ _ e => congrArg Prod.snd e⟩

theorem identification : result := by
  have hu : PeriodicFibers unitProj := by
    intro a b h t
    exact (AddCircle.coe_add 1 t a).trans
      ((congrArg (unitProj t + ·) h).trans (AddCircle.coe_add 1 t b).symm)
  have hc : PeriodicFibers Circle.exp := by
    intro a b h t
    rw [Circle.exp_add, Circle.exp_add, h]
  have u : FlatAtlas unitProj :=
    flat (AddCircle.isLocalHomeomorph_coe (1 : ℝ)) QuotientAddGroup.mk_surjective hu
  have c := flat isLocalHomeomorph_circleExp Circle.exp_surjective hc
  let h := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have hh (t : ℝ) : h (unitProj t) = Circle.exp (2 * π * t) := by
    unfold h unitProj
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  have pos : 0 < 2 * π := by positivity
  have hi (t : ℝ) : h.symm (Circle.exp t) = unitProj ((2 * π)⁻¹ * t) := by
    apply h.injective
    rw [h.apply_symm_apply, hh, mul_inv_cancel_left₀ pos.ne']
  refine ⟨u, squareFlat u hu, c, squareFlat c hc, axes hu, ?_, ?_, ?_, ?_,
    h, hh, lifted (squarePeriodic hc) (h.continuous.prodMap h.continuous) ?_,
    lifted (squarePeriodic hu) (h.symm.continuous.prodMap h.symm.continuous) ?_, pos, ?_⟩
  · simpa using axes hc
  · change (1 : ℝ) * 1 - 0 * 0 = 1
    simp
  · change (0 : ℝ) * 0 - 1 * 1 = -1
    simp
  · change (-(0 : ℝ)) * 0 - (-1) * 1 = 1
    simp
  · exact fun z => Prod.ext (hh z.1) (hh z.2)
  · exact fun z => Prod.ext (hi z.1) (hi z.2)
  · change 0 < (2 * π * 1) * (2 * π * 1) - (2 * π * 0) * (2 * π * 0)
    simp

end JointTopology.DTorus
