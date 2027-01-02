import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.BoundedTopologies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Topologies
import Mathlib.Analysis.Normed.Group.Tannery
noncomputable section
namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star Filter Topology ExpandedFA.OperatorTopology.Boundaries
open scoped InnerProductSpace ComplexConjugate
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I : Type v} {l : Filter I} {f g : I → Operator H} {T S : Operator H}

private abbrev Lim (t : TopologicalSpace (Operator H)) (l : Filter I)
    (f : I → Operator H) (T : Operator H) := Tendsto f l (@nhds _ t T)

private theorem weak :
    Lim (wot H) l f T ↔ ∀ x y : H,
      Tendsto (fun i => ⟪y, f i x⟫_ℂ) l (𝓝 ⟪y, T x⟫_ℂ) := by
  unfold Lim wot Spec.wot
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact Prod.forall

private theorem uw :
    Lim (ultraweak H) l f T ↔ ∀ x y : Vectors H,
      Tendsto (fun i => ∑' j, ⟪y j, f i (x j)⟫_ℂ) l
        (𝓝 (∑' j, ⟪y j, T (x j)⟫_ℂ)) := by
  unfold Lim ultraweak Spec.ultraweak
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact Prod.forall

private theorem strong :
    Lim (sot H) l f T ↔ ∀ x : H, Tendsto (fun i => f i x) l (𝓝 (T x)) := by
  unfold Lim sot Spec.sot
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

private theorem us :
    Lim (ultrastrong H) l f T ↔ ∀ x : Vectors H,
      Tendsto (fun i => diagonal H (f i) x) l (𝓝 (diagonal H T x)) := by
  unfold Lim ultrastrong Spec.ultrastrong
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

private theorem both (t : TopologicalSpace (Operator H)) :
    Lim (t ⊓ .induced (adjoint H) t) l f T ↔
      Lim t l f T ∧ Lim t l (fun i => star (f i)) (star T) := by
  unfold Lim
  rw [nhds_inf, tendsto_inf, nhds_induced, tendsto_comap_iff]
  rfl

theorem shiftExample : Spec.shiftExample := by
  unfold Spec.shiftExample
  dsimp only
  have hw : Spec.wot (Vectors ℂ) = ExpandedFA.OperatorTopology.weakTopology ℂ (Vectors ℂ) (Vectors ℂ) := wot_eq_weak _
  rw [hw]
  refine ⟨fun n => ⟨?_, shift_pow_norm ℂ n⟩, forward_weak ℂ, forward_not_strong ℂ, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [shift_pow_norm, one_mul]
  · simp only [star_pow]
    exact backward_strong ℂ

private theorem adjWeak (h : Lim (wot H) l f T) :
    Lim (wot H) l (fun i => star (f i)) (star T) := by
  apply weak.mpr
  intro x y
  change Tendsto (fun i => ⟪y, (f i).adjoint x⟫_ℂ) l (𝓝 ⟪y, T.adjoint x⟫_ℂ)
  simpa only [Function.comp_def, inner_conj_symm, ContinuousLinearMap.adjoint_inner_right]
    using (Complex.continuous_conj.tendsto _).comp (weak.mp h y x)

private theorem adjUW (h : Lim (ultraweak H) l f T) :
    Lim (ultraweak H) l (fun i => star (f i)) (star T) := by
  apply uw.mpr
  intro x y
  change Tendsto (fun i => ∑' j, ⟪y j, (f i).adjoint (x j)⟫_ℂ) l
    (𝓝 (∑' j, ⟪y j, T.adjoint (x j)⟫_ℂ))
  simpa only [Function.comp_def, Complex.conj_tsum, inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_right] using
    (Complex.continuous_conj.tendsto _).comp (uw.mp h y x)

private theorem diagCont (A : Operator H) : Continuous (diagonal H A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp
    (show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from tendsto_id)).const_mul ‖A‖
  rw [mul_zero] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro y
  rw [← Real.norm_of_nonneg (norm_nonneg A), ← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro j
  change ‖A (y j) - A (x j)‖ ≤ ‖‖A‖ • (y j - x j)‖
  rw [← map_sub, norm_smul, Real.norm_of_nonneg (norm_nonneg A)]
  exact A.le_opNorm _

private def Fixed (t : TopologicalSpace (Operator H)) : Prop :=
  ∀ (A : Operator H) (l : Filter (Operator H)) (f : Operator H → Operator H)
    (T : Operator H), Lim t l f T →
      Lim t l (fun i => A * f i) (A * T) ∧ Lim t l (fun i => f i * A) (T * A)

private theorem fixedBoth {t : TopologicalSpace (Operator H)} (h : Fixed t) :
    Fixed (t ⊓ .induced (adjoint H) t) := by
  intro A l f T hf
  obtain ⟨h₁,h₂⟩ := (both t).mp hf
  obtain ⟨ha,hb⟩ := h A l f T h₁
  obtain ⟨hc,hd⟩ := h (star A) l _ _ h₂
  exact ⟨(both t).mpr ⟨ha, by simpa only [star_mul] using hd⟩,
    (both t).mpr ⟨hb, by simpa only [star_mul] using hc⟩⟩

private theorem fixedS : Fixed (sot H) := by
  intro A l f T h
  exact ⟨strong.mpr fun x => (A.continuous.tendsto _).comp (strong.mp h x),
    strong.mpr fun x => strong.mp h (A x)⟩

private theorem fixedUS : Fixed (ultrastrong H) := by
  intro A l f T h
  exact ⟨us.mpr fun x => ((diagCont A).tendsto _).comp (us.mp h x),
    us.mpr fun x => us.mp h (diagonal H A x)⟩

private theorem fixedW : Fixed (wot H) := by
  intro A l f T h
  refine ⟨weak.mpr ?_, weak.mpr fun x y => weak.mp h (A x) y⟩
  intro x y
  simpa only [ContinuousLinearMap.adjoint_inner_left] using! weak.mp h x (A.adjoint y)

private theorem fixedUW : Fixed (ultraweak H) := by
  intro A l f T h
  refine ⟨uw.mpr ?_, uw.mpr fun x y => uw.mp h (diagonal H A x) y⟩
  intro x y
  have e := uw.mp h x (diagonal H A.adjoint y)
  change Tendsto (fun i => ∑' j, ⟪A.adjoint (y j), f i (x j)⟫_ℂ) l
    (𝓝 (∑' j, ⟪A.adjoint (y j), T (x j)⟫_ℂ)) at e
  simpa only [ContinuousLinearMap.adjoint_inner_left] using! e

theorem fixedContinuity : Spec.fixedContinuity.{u} := by
  intro H _ _ _
  refine ⟨(@continuous_iff_continuousAt _ _ (wot H) (wot H) _).mpr (fun T =>
    adjWeak (f := id) (T := T) tendsto_id),
    (@continuous_iff_continuousAt _ _ (ultraweak H) (ultraweak H) _).mpr (fun T =>
    adjUW (f := id) (T := T) tendsto_id), ?_⟩
  intro A t ht
  have h : Fixed t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fixedW
    · exact fixedS
    · exact fixedBoth fixedS
    · exact fixedUW
    · exact fixedUS
    · exact fixedBoth fixedUS
  exact ⟨(@continuous_iff_continuousAt _ _ t t _).mpr fun T => (h A _ id T tendsto_id).1,
    (@continuous_iff_continuousAt _ _ t t _).mpr fun T => (h A _ id T tendsto_id).2⟩

variable {C : ℝ}

private theorem weakBound (hb : ∀ᶠ i in l, ‖f i‖ ≤ C) :
    Lim (wot H) l f T ↔ Lim (ultraweak H) l f T := by
  constructor
  · intro h
    apply uw.mpr
    intro x y
    have hs : Summable (fun j => ‖y j‖ * ‖x j‖) :=
      lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) y x
    refine tendsto_tsum_of_dominated_convergence (hs.mul_left C)
      (fun j => weak.mp h (x j) (y j)) ?_
    filter_upwards [hb] with i hi
    intro j
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (((f i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _)
  · intro h
    apply weak.mpr
    intro x y
    have e (A : Operator H) :
        (∑' j, ⟪(lp.single 2 0 y : Vectors H) j,
          A ((lp.single 2 0 x : Vectors H) j)⟫_ℂ) = ⟪y, A x⟫_ℂ := by
      rw [tsum_eq_single 0]
      · simp
      · intro j hj
        simp [lp.single_apply, Pi.single_eq_of_ne hj]
    simpa only [e] using uw.mp h (lp.single 2 0 x) (lp.single 2 0 y)

private theorem joint (hb : ∀ᶠ i in l, ‖f i‖ ≤ C)
    (hf : Lim (sot H) l f T) (hg : Lim (sot H) l g S) :
    Lim (sot H) l (fun i => f i * g i) (T * S) := by
  apply strong.mpr
  intro x
  have hz : Tendsto (fun i => f i (g i x - S x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (strong.mp hg x)).const_mul C
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hb] with i hi
    exact ((f i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  simpa only [map_sub, sub_add_cancel, zero_add] using! hz.add (strong.mp hf (S x))

private theorem strongBound (hb : ∀ᶠ i in l, ‖f i‖ ≤ C) :
    Lim (sot H) l f T ↔ Lim (ultrastrong H) l f T := by
  constructor
  · intro h
    apply us.mpr
    intro x
    have hs := (summable_pair_iff H x x).mpr ⟨lp.memℓp x, lp.memℓp x⟩
    have hx : Summable (fun j => ‖x j‖ ^ 2) :=
      .of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hs
    have ht : Tendsto (fun i => ∑' j, ‖(f i - T) (x j)‖ ^ 2) l (𝓝 0) := by
      have e : (∑' _ : ℕ, (0 : ℝ)) = 0 := tsum_zero
      rw [← e]
      refine tendsto_tsum_of_dominated_convergence (hx.mul_left ((C + ‖T‖) ^ 2)) ?_ ?_
      · intro j
        simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using!
          (tendsto_iff_norm_sub_tendsto_zero.mp (strong.mp h (x j))).pow 2
      · filter_upwards [hb] with i hi
        intro j
        rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact ((f i - T).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add_left hi _)) (norm_nonneg _))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he (A : Operator H) :
        ‖diagonal H A x - diagonal H T x‖ = Real.sqrt (∑' j, ‖(A - T) (x j)‖ ^ 2) :=
      (diagonal_norm H (A - T) x).2
    simp only [he]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto _).comp ht
  · intro h
    apply strong.mpr
    intro x
    have e := ((lp.evalCLM ℂ (fun _ : ℕ => H) 2 0).continuous.tendsto _).comp
      (us.mp h (lp.single 2 0 x))
    change Tendsto (fun i => f i ((lp.single 2 0 x : Vectors H) 0)) l
      (𝓝 (T ((lp.single 2 0 x : Vectors H) 0))) at e
    simpa using e

private theorem starBound (hb : ∀ᶠ i in l, ‖f i‖ ≤ C) :
    ∀ᶠ i in l, ‖star (f i)‖ ≤ C := by simpa only [norm_star] using hb

theorem boundedConvergence : Spec.boundedConvergence.{u,v} := by
  intro H _ _ _ I l f T C hb
  refine ⟨weakBound hb, strongBound hb, ?_, ?_⟩
  · exact (both (sot H)).trans ((and_congr (strongBound hb)
      (strongBound (starBound hb))).trans (both (ultrastrong H)).symm)
  · intro g S D hd
    refine ⟨joint hb, ?_⟩
    intro hf hg
    obtain ⟨hf₁,hf₂⟩ := (both (sot H)).mp hf
    obtain ⟨hg₁,hg₂⟩ := (both (sot H)).mp hg
    apply (both (sot H)).mpr
    exact ⟨joint hb hf₁ hg₁, by simpa only [star_mul] using joint (starBound hd) hg₂ hf₂⟩

end IndexGeometry.AN10.C05
