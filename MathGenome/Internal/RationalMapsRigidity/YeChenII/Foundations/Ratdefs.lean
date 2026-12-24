import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs
import Mathlib.Tactic.Ring

open scoped BigOperators Topology

noncomputable section

universe u

namespace YeChenII

open DiskSpec (S sphereFinite sphereInfty sphericalDist)

attribute [local instance] RatdefsSpec.chordalMetric

abbrev BinaryForm_conditional : RatdefsSpec.BinaryForm_type := RatdefsSpec.BinaryForm

def evalBinaryForm_conditional : RatdefsSpec.evalBinaryForm_type := RatdefsSpec.evalBinaryForm

abbrev HomogeneousPair_conditional : RatdefsSpec.HomogeneousPair_type := RatdefsSpec.HomogeneousPair

def IsAdmissible_conditional : RatdefsSpec.IsAdmissible_type := RatdefsSpec.IsAdmissible

abbrev AdmissiblePair_conditional : RatdefsSpec.AdmissiblePair_type := RatdefsSpec.AdmissiblePair

def projectivePoint_conditional : RatdefsSpec.projectivePoint_type := RatdefsSpec.projectivePoint

def sphereRepresentative_conditional : RatdefsSpec.sphereRepresentative_type := RatdefsSpec.sphereRepresentative

def evalHomogeneousPair_conditional : RatdefsSpec.evalHomogeneousPair_type := RatdefsSpec.evalHomogeneousPair

def ScalarEquivalent_conditional : RatdefsSpec.ScalarEquivalent_type := RatdefsSpec.ScalarEquivalent

abbrev Rat_conditional : RatdefsSpec.Rat_type := RatdefsSpec.Rat

@[instance_reducible] def ratCoeFun_conditional : RatdefsSpec.ratCoeFun_type := RatdefsSpec.ratCoeFun

def representedRat_conditional : RatdefsSpec.representedRat_type := RatdefsSpec.representedRat

@[instance_reducible] def ratTopology_conditional : RatdefsSpec.ratTopology_type := RatdefsSpec.ratTopology

def ratIterate_conditional : RatdefsSpec.ratIterate_type := RatdefsSpec.ratIterate

open RatdefsSpec

theorem evalBinaryForm_scale_conditional : evalBinaryForm_scale_type := by
  intro d A c X Y
  unfold evalBinaryForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
  have hpow : c ^ (i : ℕ) * c ^ (d - (i : ℕ)) = c ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [mul_pow, mul_pow, ← hpow]
  ring

private theorem projectivePoint_scale (c X Y : ℂ) (hc : c ≠ 0) :
    projectivePoint (c * X) (c * Y) = projectivePoint X Y := by
  by_cases hY : Y = 0
  · simp [projectivePoint, hY]
  · simp [projectivePoint, hY, hc, mul_div_mul_left _ _ hc]

theorem evalHomogeneousPair_projectivePoint_conditional :
    evalHomogeneousPair_projectivePoint_type := by
  intro d M X Y hp
  by_cases hY : Y = 0
  · subst Y
    have hX : X ≠ 0 := by
      intro h
      exact hp (by simp [h])
    change evalHomogeneousPair M
      (if (0 : ℂ) = 0 then sphereInfty else sphereFinite (X / 0)) = _
    rw [ite_eq_left rfl]
    change projectivePoint (evalBinaryForm M.val.1 1 0) (evalBinaryForm M.val.2 1 0) = _
    conv_rhs => rw [show X = X * 1 by simp, show (0 : ℂ) = X * 0 by simp]
    rw [evalBinaryForm_scale_conditional, evalBinaryForm_scale_conditional,
      projectivePoint_scale _ _ _ (pow_ne_zero _ hX)]
  · change evalHomogeneousPair M (if Y = 0 then sphereInfty else sphereFinite (X / Y)) = _
    rw [ite_eq_right hY]
    change projectivePoint (evalBinaryForm M.val.1 (X / Y) 1)
      (evalBinaryForm M.val.2 (X / Y) 1) = _
    have hscale := projectivePoint_scale (Y ^ d)
      (evalBinaryForm M.val.1 (X / Y) 1) (evalBinaryForm M.val.2 (X / Y) 1)
      (pow_ne_zero _ hY)
    rw [← evalBinaryForm_scale_conditional, ← evalBinaryForm_scale_conditional,
      mul_div_cancel₀ _ hY, mul_one] at hscale
    exact hscale.symm

theorem scalarEquivalent_equivalence_conditional : scalarEquivalent_equivalence_type := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro M
    exact ⟨1, one_ne_zero, (one_smul ℂ M.val).symm⟩
  · intro M N h
    obtain ⟨c, hc, hNM⟩ := h
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    rw [hNM, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro M N P hMN hNP
    obtain ⟨c, hc, hNM⟩ := hMN
    obtain ⟨b, hb, hPN⟩ := hNP
    refine ⟨b * c, mul_ne_zero hb hc, ?_⟩
    rw [hPN, hNM, smul_smul]

private theorem evalBinaryForm_smul {d : ℕ} (A : BinaryForm d) (c X Y : ℂ) :
    evalBinaryForm (c • A) X Y = c * evalBinaryForm A X Y := by
  unfold evalBinaryForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (c * A i) * _ = c * (A i * _)
  exact mul_assoc ..

theorem evalHomogeneousPair_eq_of_scalarEquivalent_conditional :
    evalHomogeneousPair_eq_of_scalarEquivalent_type := by
  intro d M N h
  obtain ⟨c, hc, hNM⟩ := h
  funext p
  unfold evalHomogeneousPair
  rcases hrep : sphereRepresentative p with ⟨X, Y⟩
  change projectivePoint (evalBinaryForm M.val.1 X Y) (evalBinaryForm M.val.2 X Y) =
    projectivePoint (evalBinaryForm N.val.1 X Y) (evalBinaryForm N.val.2 X Y)
  rw [hNM]
  change projectivePoint (evalBinaryForm M.val.1 X Y) (evalBinaryForm M.val.2 X Y) =
    projectivePoint (evalBinaryForm (c • M.val.1) X Y) (evalBinaryForm (c • M.val.2) X Y)
  rw [evalBinaryForm_smul, evalBinaryForm_smul, projectivePoint_scale _ _ _ hc]

private theorem dist_eq_chordal (p q : S) : dist p q = D12Complex.Chordal.chordal p q :=
  (Classical.choose_spec D12Complex.Chordal.chordal_metric).2.1 p q

theorem rat_tendsto_iff_conditional : rat_tendsto_iff_type.{u} := by
  intro d ι l F f
  rw [ratTopology, nhds_induced, Filter.tendsto_comap_iff,
    UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  change (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ p : S, dist (f.val p) ((F i).val p) < ε) ↔ _
  simp only [dist_eq_chordal, D12Complex.Chordal.chordal_comm (f.val _)]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp
      Real.continuous_arcsin.continuousAt ε hε
    filter_upwards [h δ hδ] with i hi p
    have hp := D12Complex.Chordal.chordal_nonneg ((F i).val p) (f.val p)
    have hbound := hδ' (show dist (D12Complex.Chordal.chordal ((F i).val p) (f.val p)) 0 < δ by
      simpa [Real.dist_eq, abs_of_nonneg hp] using hi p)
    simpa [sphericalDist, Real.dist_eq, abs_of_nonneg (Real.arcsin_nonneg.mpr hp)] using hbound
  · intro h ε hε
    have hpos : 0 < min ε 1 := lt_min hε zero_lt_one
    filter_upwards [h (Real.arcsin (min ε 1)) (Real.arcsin_pos.mpr hpos)] with i hi p
    by_contra! hge
    have hle := Real.arcsin_le_arcsin ((min_le_left ε 1).trans hge)
    exact (not_lt_of_ge hle) (hi p)

end YeChenII

universe v8_closure_611fa45e4ef9bac1_u0
abbrev _root_.«YeChenII».«AdmissiblePair» : _root_.«YeChenII».«RatdefsSpec».«AdmissiblePair_type» :=
  @_root_.«YeChenII».«AdmissiblePair_conditional»
abbrev _root_.«YeChenII».«BinaryForm» : _root_.«YeChenII».«RatdefsSpec».«BinaryForm_type» :=
  @_root_.«YeChenII».«BinaryForm_conditional»
abbrev _root_.«YeChenII».«HomogeneousPair» : _root_.«YeChenII».«RatdefsSpec».«HomogeneousPair_type» :=
  @_root_.«YeChenII».«HomogeneousPair_conditional»
noncomputable def _root_.«YeChenII».«IsAdmissible» : _root_.«YeChenII».«RatdefsSpec».«IsAdmissible_type» :=
  @_root_.«YeChenII».«IsAdmissible_conditional»
abbrev _root_.«YeChenII».«Rat» : _root_.«YeChenII».«RatdefsSpec».«Rat_type» :=
  @_root_.«YeChenII».«Rat_conditional»
noncomputable def _root_.«YeChenII».«ScalarEquivalent» : _root_.«YeChenII».«RatdefsSpec».«ScalarEquivalent_type» :=
  @_root_.«YeChenII».«ScalarEquivalent_conditional»
noncomputable def _root_.«YeChenII».«evalBinaryForm» : _root_.«YeChenII».«RatdefsSpec».«evalBinaryForm_type» :=
  @_root_.«YeChenII».«evalBinaryForm_conditional»
theorem _root_.«YeChenII».«evalBinaryForm_scale» : _root_.«YeChenII».«RatdefsSpec».«evalBinaryForm_scale_type» :=
  @_root_.«YeChenII».«evalBinaryForm_scale_conditional»
noncomputable def _root_.«YeChenII».«evalHomogeneousPair» : _root_.«YeChenII».«RatdefsSpec».«evalHomogeneousPair_type» :=
  @_root_.«YeChenII».«evalHomogeneousPair_conditional»
theorem _root_.«YeChenII».«evalHomogeneousPair_eq_of_scalarEquivalent» : _root_.«YeChenII».«RatdefsSpec».«evalHomogeneousPair_eq_of_scalarEquivalent_type» :=
  @_root_.«YeChenII».«evalHomogeneousPair_eq_of_scalarEquivalent_conditional»
theorem _root_.«YeChenII».«evalHomogeneousPair_projectivePoint» : _root_.«YeChenII».«RatdefsSpec».«evalHomogeneousPair_projectivePoint_type» :=
  @_root_.«YeChenII».«evalHomogeneousPair_projectivePoint_conditional»
noncomputable def _root_.«YeChenII».«projectivePoint» : _root_.«YeChenII».«RatdefsSpec».«projectivePoint_type» :=
  @_root_.«YeChenII».«projectivePoint_conditional»
noncomputable instance _root_.«YeChenII».«ratCoeFun» : _root_.«YeChenII».«RatdefsSpec».«ratCoeFun_type» :=
  @_root_.«YeChenII».«ratCoeFun_conditional»
noncomputable def _root_.«YeChenII».«ratIterate» : _root_.«YeChenII».«RatdefsSpec».«ratIterate_type» :=
  @_root_.«YeChenII».«ratIterate_conditional»
noncomputable instance _root_.«YeChenII».«ratTopology» : _root_.«YeChenII».«RatdefsSpec».«ratTopology_type» :=
  @_root_.«YeChenII».«ratTopology_conditional»
theorem _root_.«YeChenII».«rat_tendsto_iff» : _root_.«YeChenII».«RatdefsSpec».«rat_tendsto_iff_type».{v8_closure_611fa45e4ef9bac1_u0} :=
  @_root_.«YeChenII».«rat_tendsto_iff_conditional».{v8_closure_611fa45e4ef9bac1_u0}
noncomputable def _root_.«YeChenII».«representedRat» : _root_.«YeChenII».«RatdefsSpec».«representedRat_type» :=
  @_root_.«YeChenII».«representedRat_conditional»
theorem _root_.«YeChenII».«scalarEquivalent_equivalence» : _root_.«YeChenII».«RatdefsSpec».«scalarEquivalent_equivalence_type» :=
  @_root_.«YeChenII».«scalarEquivalent_equivalence_conditional»
noncomputable def _root_.«YeChenII».«sphereRepresentative» : _root_.«YeChenII».«RatdefsSpec».«sphereRepresentative_type» :=
  @_root_.«YeChenII».«sphereRepresentative_conditional»
