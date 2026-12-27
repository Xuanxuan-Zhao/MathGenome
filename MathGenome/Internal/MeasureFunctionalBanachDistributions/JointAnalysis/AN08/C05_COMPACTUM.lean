import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_COMPACTUM
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_METRIC
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.JohnCoordinates

noncomputable section
namespace JointAnalysis.AN08.BM
open Set Filter Topology
open John (Space)
variable {n : ℕ} [NeZero n]

private def family (n : ℕ) : Set (Space n → ℝ) :=
  {f | (∀ x, f x ∈ Icc ((Real.sqrt n)⁻¹ * ‖x‖) ‖x‖) ∧
       (∀ (c : ℝ) x, f (c • x) = ‖c‖ * f x) ∧
       (∀ x y, f (x + y) ≤ f x + f y) ∧
       (∀ x y, dist (f x) (f y) ≤ dist x y)}

private theorem closedAll {X I : Type} [TopologicalSpace X] {P : X → I → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  simp only [ofPred_forall]
  exact isClosed_iInter h

private theorem compactFamily (n : ℕ) : IsCompact (family n) := by
  simp only [family, ofPred_and]
  apply IsCompact.inter_right (isCompact_pi_infinite
    (s := fun x : Space n => Icc ((Real.sqrt n)⁻¹ * ‖x‖) ‖x‖) fun _ => isCompact_Icc)
  apply IsClosed.inter
  · exact closedAll fun c => closedAll fun x =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  apply IsClosed.inter
  · exact closedAll fun x => closedAll fun y =>
      isClosed_le (continuous_apply _) (by fun_prop)
  exact closedAll fun x => closedAll fun y =>
    isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const

private theorem positive (p : family n) (x : Space n) (hx : x ≠ 0) : 0 < p.val x := by
  have hn := NeZero.pos n
  exact lt_of_lt_of_le (mul_pos (by positivity) (norm_pos_iff.mpr hx)) (p.property.1 x).1

private def basisMap (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] Space n :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

private def rep (p : family n) : CoordinateNorm ℝ n :=
  let e := basisMap n
  letI N : Norm (Fin n → ℝ) := ⟨fun x => p.val (e x)⟩
  { val := N
    core := {
      norm_nonneg := fun x => le_trans (by positivity) (p.property.1 (e x)).1
      norm_smul := fun c x => show p.val (e (c • x)) = ‖c‖ * p.val (e x) by
        rw [map_smul, p.property.2.1]
      norm_triangle := fun x y => show p.val (e (x + y)) ≤ p.val (e x) + p.val (e y) by
        rw [map_add]
        exact p.property.2.2.1 _ _
      norm_eq_zero_iff := fun x => show p.val (e x) = 0 ↔ x = 0 by
        constructor
        · intro h
          by_contra hx
          exact (positive p _ ((map_ne_zero_iff e e.injective).mpr hx)).ne' h
        · rintro rfl
          simpa using p.property.2.1 0 0 } }

private def project (p : family n) : Spec.classesValue ℝ n :=
  Quotient.mk _ (rep p)

private theorem onto : Function.Surjective (project (n := n)) := by
  intro z
  refine Quotient.inductionOn z fun q => ?_
  obtain ⟨e, _, _, h⟩ := John.existsJohnCoordinates q.Space q.finrank_space
  let p : family n := ⟨fun x => ‖e x‖, h,
    fun c x => by dsimp only; rw [map_smul, norm_smul],
    fun x y => by dsimp only; rw [map_add]; exact norm_add_le _ _,
    fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact (abs_norm_sub_norm_le (e x) (e y)).trans (by rw [← map_sub]; exact (h _).2)⟩
  refine ⟨p, Quotient.sound ?_⟩
  change Nonempty ((rep p).Space ≃ₗᵢ[ℝ] q.Space)
  exact ⟨{ toLinearEquiv := (basisMap n).trans e, norm_map' := fun _ => rfl }⟩

omit [NeZero n] in
private theorem evalContinuous :
    Continuous (fun z : family n × Space n => z.1.val z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p,x⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : Continuous (fun z : family n × Space n => z.1.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Continuous (fun z : family n × Space n => z.2) := continuous_snd
  filter_upwards [Metric.tendsto_nhds.mp (h₁.tendsto (p,x)) (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp (h₂.tendsto (p,x)) (ε/2) (half_pos hε)] with z a b
  exact (dist_triangle _ (z.1.val x) _).trans_lt
    (add_halves ε ▸ add_lt_add ((z.1.property.2.2.2 z.2 x).trans_lt b) a)

private theorem compareNear (p : family n) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ q in 𝓝 p, ∀ x, q.val x ≤ r * p.val x ∧ p.val x ≤ r * q.val x := by
  have h : ∀ᶠ q in 𝓝 p, ∀ x ∈ Metric.sphere (0 : Space n) 1,
      q.val x < r * p.val x ∧ p.val x < r * q.val x := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    have hx' : x ≠ 0 := by rintro rfl; simp at hx
    have hlt := lt_mul_of_one_lt_left (positive p x hx') hr
    have hp : Continuous (fun z : family n × Space n => p.val z.2) :=
      evalContinuous.comp (continuous_const.prodMk continuous_snd)
    exact ((evalContinuous.tendsto (p,x)).eventually_lt
      ((continuous_const.mul hp).tendsto (p,x)) hlt).and
        ((hp.tendsto (p,x)).eventually_lt
          ((continuous_const.mul evalContinuous).tendsto (p,x)) hlt)
  filter_upwards [h] with q hq x
  by_cases hx : x = 0
  · subst x
    have hz (f : family n) : f.val 0 = 0 := by
      simpa using f.property.2.1 0 0
    simp [hz]
  have hn := norm_pos_iff.mpr hx
  have hi : 0 < ‖x‖⁻¹ := by positivity
  have a := hq (‖x‖⁻¹ • x) (by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hi.le,
      inv_mul_cancel₀ hn.ne'])
  rw [p.property.2.1, q.property.2.1, Real.norm_of_nonneg hi.le,
    mul_left_comm r, mul_left_comm r ‖x‖⁻¹ (q.val x)] at a
  exact ⟨(lt_of_mul_lt_mul_left a.1 hi.le).le, (lt_of_mul_lt_mul_left a.2 hi.le).le⟩

private theorem distortion (p q : family n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, q.val x ≤ r * p.val x ∧ p.val x ≤ r * q.val x) :
    distance ℝ (rep q).Space (rep p).Space ≤ r * r := by
  let e : (rep q).Space ≃ₗ[ℝ] (rep p).Space := LinearEquiv.refl ℝ (Fin n → ℝ)
  let T := e.toContinuousLinearEquiv
  apply (distance_le T).trans
  apply mul_le_mul _ _ (norm_nonneg _) hr
  · exact ContinuousLinearMap.opNorm_le_bound _ hr fun x => (h (basisMap n x)).2
  · exact ContinuousLinearMap.opNorm_le_bound _ hr fun x => (h (basisMap n x)).1

theorem compactum : Spec.compactumType := by
  intro n _ m hm
  let : CompactSpace (family n) := isCompact_iff_compactSpace.mp (compactFamily n)
  apply Function.Surjective.compactSpace _ (onto (n := n))
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hr : 1 < Real.exp (ε / 3) := Real.one_lt_exp_iff.mpr (by positivity)
  filter_upwards [compareNear p hr] with q hq
  rw [show dist (project q) (project p) =
      Real.log (distance ℝ (rep q).Space (rep p).Space) from hm (rep q) (rep p)]
  apply (Real.log_lt_iff_lt_exp (distance_pos
    ((rep q).finrank_space.trans (rep p).finrank_space.symm))).mpr
  apply (distortion p q (Real.exp_pos _).le hq).trans_lt
  rw [← Real.exp_add, Real.exp_lt_exp]
  linarith

end JointAnalysis.AN08.BM
