import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Params
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClProjective
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Sequences
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology
open scoped UniformConvergence

namespace YeChenII

open ParamsSpec
open Polynomial

open private coefficientQuotient ratOfCoefficients ratOfCoefficients_mk admissible_coeff_ne_zero
  coeffPair_smul pairCoeff_smul from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClProjective
open private projectivePoint_scale from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ratdefs
open private cross_eq_of_projectivePoint_eq coeff_dehomogenize natDegree_dehomogenize_le
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous

private abbrev Coeff (d : ℕ) := CoefficientIndex d → ℂ

private theorem coeffEquiv_exists {d : ℕ} (hd : 1 ≤ d) :
    ∃ e : rationalCoefficientLocus d ≃ Rat d, ∀ p, e p = ratOfCoefficients hd p := by
  obtain ⟨e, he⟩ := rat_equiv_coefficientLocus hd
  refine ⟨e, ?_⟩
  intro p
  obtain ⟨i, hi⟩ := coefficientChart_cover p.val
  let u := coefficientCoordinates i p.val
  have hu : coefficientChartPoint i u = p.val := coefficientChartPoint_left_inv i p.val hi
  have hu' : u ∈ rationalChartDomain i :=
    (coefficientChart_restrict i u).mp (by
      change coefficientChartPoint i u ∈ rationalCoefficientLocus d
      rw [hu]; exact p.property)
  obtain ⟨hm, hem⟩ := he i ⟨u, hu'⟩
  have hp : (⟨coefficientChartPoint i u, hm⟩ : rationalCoefficientLocus d) = p :=
    Subtype.ext hu
  change e (⟨coefficientChartPoint i u, hm⟩ : rationalCoefficientLocus d) = _ at hem
  rw [← hp, hem]
  let M : AdmissiblePair d := ⟨(pairCoefficients d).symm (normalizedCoefficients i u), hu'⟩
  have hv : pairCoefficients d M.val = normalizedCoefficients i u :=
    (pairCoefficients d).apply_symm_apply _
  have hmk : Projectivization.mk ℂ (pairCoefficients d M.val) (admissible_coeff_ne_zero M) =
      coefficientChartPoint i u := by
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨1, ?_⟩
    change (1 : ℂ) • normalizedCoefficients i u = pairCoefficients d M.val
    rw [one_smul, hv]
  have h : Projectivization.mk ℂ (pairCoefficients d M.val) (admissible_coeff_ne_zero M) ∈
      rationalCoefficientLocus d := hmk.symm ▸ hm
  have heq : (⟨coefficientChartPoint i u, hm⟩ : rationalCoefficientLocus d) =
      ⟨_, h⟩ := Subtype.ext hmk.symm
  rw [heq, ratOfCoefficients_mk hd M h]
  rfl

private theorem projectivePoint_continuousAt {v : ℂ × ℂ} (hv : v ≠ 0) :
    ContinuousAt (fun w : ℂ × ℂ => RatdefsSpec.projectivePoint w.1 w.2) v := by
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := fun h => hv (Prod.ext h hy)
    have hcont : ContinuousAt (fun w : ℂ × ℂ =>
        D12Complex.infinityParametrization (w.2 / w.1)) v :=
      D12Complex.continuous_infinityParametrization.continuousAt.comp
        (continuous_snd.continuousAt.div continuous_fst.continuousAt hx)
    apply hcont.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_ne hx] with w hw
    by_cases hw' : w.2 = 0
    · simp [RatdefsSpec.projectivePoint, hw', D12Complex.infinityParametrization_zero,
        DiskSpec.sphereInfty]
    · rw [D12Complex.infinityParametrization_ne_zero _ (div_ne_zero hw' hw),
        inv_div, RatdefsSpec.projectivePoint, ite_eq_right hw']
  · have hcont : ContinuousAt (fun w : ℂ × ℂ => D12Complex.sphereFinite (w.1 / w.2)) v :=
      D12Complex.continuous_sphereFinite.continuousAt.comp
        (continuous_fst.continuousAt.div continuous_snd.continuousAt hy)
    apply hcont.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_ne hy] with w hw
    exact ite_eq_right hw

private def coeffEvaluation {d : ℕ} (a : Coeff d × (ℂ × ℂ)) : ℂ × ℂ :=
  (RatdefsSpec.evalBinaryForm ((pairCoefficients d).symm a.1).1 a.2.1 a.2.2,
   RatdefsSpec.evalBinaryForm ((pairCoefficients d).symm a.1).2 a.2.1 a.2.2)

private theorem coeffEvaluation_continuous {d : ℕ} : Continuous (coeffEvaluation (d := d)) := by
  let j : Fin (d + 1) ⊕ Fin (d + 1) ≃ CoefficientIndex d :=
    finSumFinEquiv.trans (finCongr (by omega))
  have h (i : CoefficientIndex d) (k : Fin (d + 1)) :
      Continuous (fun a : Coeff d × (ℂ × ℂ) =>
        a.1 i * (a.2.1 ^ (k : ℕ) * a.2.2 ^ (d - (k : ℕ)))) := by fun_prop
  apply Continuous.prodMk
  · change Continuous (fun a : Coeff d × (ℂ × ℂ) =>
      ∑ k : Fin (d + 1), a.1 (j (.inl k)) * (a.2.1 ^ (k : ℕ) * a.2.2 ^ (d - (k : ℕ))))
    exact continuous_finsetSum _ fun k _ => h _ k
  · change Continuous (fun a : Coeff d × (ℂ × ℂ) =>
      ∑ k : Fin (d + 1), a.1 (j (.inr k)) * (a.2.1 ^ (k : ℕ) * a.2.2 ^ (d - (k : ℕ))))
    exact continuous_finsetSum _ fun k _ => h _ k


private theorem coeff_evaluation_continuous {d : ℕ} (X Y : ℂ) :
    Continuous (fun v : Coeff d =>
      (RatdefsSpec.evalBinaryForm ((pairCoefficients d).symm v).1 X Y,
       RatdefsSpec.evalBinaryForm ((pairCoefficients d).symm v).2 X Y)) := by
  let g (v : Coeff d) : Coeff d × (ℂ × ℂ) := (v, (X, Y))
  have hg : Continuous g := continuous_id.prodMk continuous_const
  change Continuous (coeffEvaluation (d := d) ∘ g)
  exact (coeffEvaluation_continuous (d := d)).comp hg

/-- A degree-bounded pair satisfying the cross-product identity with an admissible
degree-d pair is a scalar multiple even when the former pair is degenerate. -/
private theorem pair_proportional_of_cross {d : ℕ} (hd : 1 ≤ d)
    (M : AdmissiblePair d) (N : HomogeneousPair d)
    (h : ∀ z : ℂ, RatdefsSpec.evalBinaryForm M.val.1 z 1 * RatdefsSpec.evalBinaryForm N.2 z 1 =
      RatdefsSpec.evalBinaryForm N.1 z 1 * RatdefsSpec.evalBinaryForm M.val.2 z 1) :
    ∃ c : ℂ, N = c • M.val := by
  let P := dehomogenize M.val.1
  let Q := dehomogenize M.val.2
  let U := dehomogenize N.1
  let V := dehomogenize N.2
  obtain ⟨hQ, hcop, hdeg⟩ : Q ≠ 0 ∧ IsCoprime P Q ∧ max P.natDegree Q.natDegree = d :=
    (admissible_iff_dehomogenize hd M.val).mp M.property
  have hcross : P * V = U * Q := by
    apply eq_of_infinite_eval_eq
    have hall (z : ℂ) : (P * V).eval z = (U * Q).eval z := by
      simpa only [P, Q, U, V, eval_mul, eval_dehomogenize] using h z
    simpa only [hall, Set.ofPred_true] using (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
  obtain ⟨R, hV⟩ := hcop.symm.dvd_of_dvd_mul_left (show Q ∣ P * V from
    ⟨U, by rw [hcross, mul_comm U Q]⟩)
  have hU : U = P * R := by
    apply mul_left_cancel₀ hQ
    calc
      Q * U = P * V := (mul_comm Q U).trans hcross.symm
      _ = Q * (P * R) := by rw [hV]; ring
  have hRdeg : R.natDegree ≤ 0 := by
    by_cases hR : R = 0
    · simp [hR]
    have hleU : U.natDegree ≤ d := natDegree_dehomogenize_le N.1
    have hleV : V.natDegree ≤ d := natDegree_dehomogenize_le N.2
    rcases le_total P.natDegree Q.natDegree with hPQ | hQP
    · rw [max_eq_right hPQ] at hdeg
      rw [hV, natDegree_mul hQ hR, hdeg] at hleV
      omega
    · rw [max_eq_left hQP] at hdeg
      have hP : P ≠ 0 := by
        intro hp
        simp [hp] at hdeg
        omega
      rw [hU, natDegree_mul hP hR, hdeg] at hleU
      omega
  have hR := eq_C_of_natDegree_le_zero hRdeg
  refine ⟨R.coeff 0, Prod.ext ?_ ?_⟩
  · funext i
    change N.1 i = R.coeff 0 * M.val.1 i
    rw [hR, mul_comm] at hU
    have hi := congrArg (fun f : Polynomial ℂ => f.coeff (i : ℕ)) hU
    simpa only [P, U, coeff_C_mul, coeff_dehomogenize] using hi
  · funext i
    change N.2 i = R.coeff 0 * M.val.2 i
    rw [hR, mul_comm] at hV
    have hi := congrArg (fun f : Polynomial ℂ => f.coeff (i : ℕ)) hV
    simpa only [Q, V, coeff_C_mul, coeff_dehomogenize] using hi

private theorem chordalTopology :
    RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace DiskSpec.S) :=
  (Classical.choose_spec D12Complex.Chordal.chordal_metric).1

section UniformTopology

attribute [local instance] RatdefsSpec.chordalMetric

local instance : TopologicalSpace DiskSpec.S :=
  RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace

private theorem ratUniformInducing (d : ℕ) :
    IsInducing (fun f : Rat d => (UniformFun.ofFun f.val : DiskSpec.S →ᵤ DiskSpec.S)) :=
  ⟨rfl⟩

private theorem ratEvaluation_continuous {d : ℕ} (z : DiskSpec.S) :
    @Continuous (Rat d) DiskSpec.S _ RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace
      (fun f => f.val z) :=
  (UniformFun.uniformContinuous_eval DiskSpec.S z).continuous.comp (ratUniformInducing d).continuous

private theorem ratUniformEmbedding (d : ℕ) :
    IsEmbedding (fun f : Rat d => (UniformFun.ofFun f.val : DiskSpec.S →ᵤ DiskSpec.S)) :=
  ⟨ratUniformInducing d, Subtype.val_injective⟩

private theorem ratFirstCountable (d : ℕ) : FirstCountableTopology (Rat d) :=
  (ratUniformInducing d).firstCountableTopology

end UniformTopology

private theorem ratEvaluation_continuous_sphere {d : ℕ} (z : DiskSpec.S) :
    Continuous (fun f : Rat d => f.val z) := by
  exact (congrArg (fun t => @Continuous (Rat d) DiskSpec.S _ t (fun f => f.val z))
    chordalTopology).mp (ratEvaluation_continuous z)

private theorem coeffMk_smul {d : ℕ} {v : Coeff d} (hv : v ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    Projectivization.mk ℂ (c • v) (smul_ne_zero hc hv) = Projectivization.mk ℂ v hv :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    ⟨c, rfl⟩

private theorem represented_ratOfCoefficients {d : ℕ} (hd : 1 ≤ d)
    (v : Coeff d) (hv : v ≠ 0) (h : Projectivization.mk ℂ v hv ∈ rationalCoefficientLocus d) :
    (ratOfCoefficients hd ⟨_, h⟩).val =
      RatdefsSpec.evalHomogeneousPair
        ⟨(pairCoefficients d).symm v, (rationalCoefficientLocus_mk v hv).mp h⟩ := by
  symm
  apply evalHomogeneousPair_eq_of_scalarEquivalent
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  refine ⟨a, a.ne_zero, ?_⟩
  change (pairCoefficients d).symm (Projectivization.mk ℂ v hv).rep =
    (a : ℂ) • (pairCoefficients d).symm v
  rw [← ha]
  exact coeffPair_smul (a : ℂ) v

private theorem inverse_continuous {d : ℕ} (hd : 1 ≤ d)
    (e : rationalCoefficientLocus d ≃ Rat d) (he : ∀ p, e p = ratOfCoefficients hd p) :
    Continuous e.symm := by
  let _ := ratFirstCountable d
  apply continuous_iff_seqContinuous.mpr
  intro f g hg
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let p (n : ℕ) := e.symm (f (ns n))
  let v (n : ℕ) : Coeff d := (‖(p n).val.rep‖⁻¹ : ℂ) • (p n).val.rep
  have hvnorm (n : ℕ) : ‖v n‖ = 1 := norm_smul_inv_norm (p n).val.rep_nonzero
  have hv (n : ℕ) : v n ≠ 0 := by
    intro hz
    simpa [hz] using hvnorm n
  have hp (n : ℕ) : Projectivization.mk ℂ (v n) (hv n) = (p n).val :=
    (coeffMk_smul (p n).val.rep_nonzero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (p n).val.rep_nonzero)))).trans
      (Projectivization.mk_rep _)
  obtain ⟨w, hw, ms, hms, hlim⟩ := (isCompact_sphere (0 : Coeff d) 1).tendsto_subseq
    (fun n => (mem_sphere_zero_iff_norm.2 (hvnorm n) : v n ∈ Metric.sphere 0 1))
  have hw0 : w ≠ 0 := by
    intro hz
    simp [hz] at hw
  let q := e.symm g
  let M : AdmissiblePair d := ⟨(pairCoefficients d).symm q.val.rep, q.property⟩
  have hG : RatdefsSpec.evalHomogeneousPair M = g.val := by
    change (ratOfCoefficients hd q).val = g.val
    rw [← he, Equiv.apply_symm_apply]
  have hcross (z : ℂ) :
      RatdefsSpec.evalBinaryForm M.val.1 z 1 * RatdefsSpec.evalBinaryForm ((pairCoefficients d).symm w).2 z 1 =
        RatdefsSpec.evalBinaryForm ((pairCoefficients d).symm w).1 z 1 * RatdefsSpec.evalBinaryForm M.val.2 z 1 := by
    let E (a : Coeff d) := (RatdefsSpec.evalBinaryForm ((pairCoefficients d).symm a).1 z 1,
      RatdefsSpec.evalBinaryForm ((pairCoefficients d).symm a).2 z 1)
    by_cases hz : E w = 0
    · have h₁ := congrArg Prod.fst hz
      have h₂ := congrArg Prod.snd hz
      change (E w).1 = 0 at h₁
      change (E w).2 = 0 at h₂
      change _ * (E w).2 = (E w).1 * _
      simp [h₁, h₂]
    have hpoint : Tendsto (fun n => RatdefsSpec.projectivePoint (E (v (ms n))).1 (E (v (ms n))).2)
        atTop (𝓝 (RatdefsSpec.projectivePoint (E w).1 (E w).2)) :=
      (projectivePoint_continuousAt hz).tendsto.comp
        ((coeff_evaluation_continuous z 1).continuousAt.tendsto.comp hlim)
    have hval (n : ℕ) : (f (ns n)).val (DiskSpec.sphereFinite z) =
        RatdefsSpec.projectivePoint (E (v n)).1 (E (v n)).2 := by
      have hm : Projectivization.mk ℂ (v n) (hv n) ∈ rationalCoefficientLocus d := by
        rw [hp n]
        exact (p n).property
      have hpn : p n = (⟨_, hm⟩ : rationalCoefficientLocus d) := Subtype.ext (hp n).symm
      have hf : f (ns n) = ratOfCoefficients hd ⟨_, hm⟩ :=
        (e.apply_symm_apply (f (ns n))).symm.trans (hpn ▸ he (p n))
      rw [hf, represented_ratOfCoefficients hd (v n) (hv n) hm]
      rfl
    have hpoint' : Tendsto (fun n => (f (ns (ms n))).val (DiskSpec.sphereFinite z))
        atTop (𝓝 (g.val (DiskSpec.sphereFinite z))) :=
      (ratEvaluation_continuous_sphere (DiskSpec.sphereFinite z)).continuousAt.tendsto.comp
        (hg.comp (hns.comp hms.tendsto_atTop))
    have heq : g.val (DiskSpec.sphereFinite z) =
        RatdefsSpec.projectivePoint (E w).1 (E w).2 :=
      tendsto_nhds_unique hpoint' (by simpa only [hval] using hpoint)
    rw [← hG] at heq
    exact cross_eq_of_projectivePoint_eq heq
  obtain ⟨c, hc⟩ := pair_proportional_of_cross hd M ((pairCoefficients d).symm w) hcross
  have hscalar : w = c • q.val.rep := by
    apply (pairCoefficients d).symm.injective
    rw [coeffPair_smul]
    exact hc
  have hc0 : c ≠ 0 := by
    intro hz
    exact hw0 (by simp [hscalar, hz])
  have hq : Projectivization.mk ℂ w hw0 = q.val :=
    calc
      Projectivization.mk ℂ w hw0 =
          Projectivization.mk ℂ q.val.rep q.val.rep_nonzero :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, hscalar.symm⟩
      _ = q.val := Projectivization.mk_rep _
  refine ⟨ms, ?_⟩
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  have hLift : Tendsto (fun n => (⟨v (ms n), hv (ms n)⟩ : {a : Coeff d // a ≠ 0}))
      atTop (𝓝 ⟨w, hw0⟩) := IsInducing.subtypeVal.tendsto_nhds_iff.mpr hlim
  have hProj := (coefficientQuotient d).continuous.continuousAt.tendsto.comp hLift
  change Tendsto (fun n => Projectivization.mk ℂ (v (ms n)) (hv (ms n))) atTop
    (𝓝 (Projectivization.mk ℂ w hw0)) at hProj
  simp only [hp, hq] at hProj
  exact hProj

private abbrev SourceSphere := Metric.sphere (0 : ℂ × ℂ) 1

private theorem sourceSphere_ne_zero (u : SourceSphere) : u.val ≠ 0 := by
  have hu := mem_sphere_zero_iff_norm.mp u.property
  intro hz
  simp [hz] at hu

private theorem sourceSphere_surjective :
    Function.Surjective (fun u : SourceSphere => RatdefsSpec.projectivePoint u.val.1 u.val.2) := by
  intro x
  have hrep : ∃ u : ℂ × ℂ, u ≠ 0 ∧ RatdefsSpec.projectivePoint u.1 u.2 = x := by
    cases x with
    | none =>
      refine ⟨(1, 0), by simp, ?_⟩
      rw [RatdefsSpec.projectivePoint, ite_eq_left rfl]
      rfl
    | some z =>
      refine ⟨(z, 1), by simp, ?_⟩
      rw [RatdefsSpec.projectivePoint, ite_eq_right one_ne_zero, div_one]
      rfl
  obtain ⟨u, hu, he⟩ := hrep
  let c : ℂ := ‖u‖⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
  refine ⟨⟨c • u, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hu)⟩, ?_⟩
  exact (projectivePoint_scale c u.1 u.2 hc).trans he

private abbrev admissibleVectors (d : ℕ) :=
  (Projectivization.mk' ℂ : {v : Coeff d // v ≠ 0} → ProjectiveCoefficients d) ⁻¹'
    rationalCoefficientLocus d

private abbrev vectorToLocus (d : ℕ) :=
  (rationalCoefficientLocus d).restrictPreimage
    (Projectivization.mk' ℂ : {v : Coeff d // v ≠ 0} → ProjectiveCoefficients d)

private def liftedEvaluation {d : ℕ} (a : admissibleVectors d × SourceSphere) : DiskSpec.S :=
  let v := coeffEvaluation (a.1.val.val, a.2.val)
  RatdefsSpec.projectivePoint v.1 v.2

private theorem liftedEvaluation_continuous {d : ℕ} :
    Continuous (liftedEvaluation (d := d)) := by
  let lift (a : admissibleVectors d × SourceSphere) : Coeff d × (ℂ × ℂ) :=
    (a.1.val.val, a.2.val)
  let E := coeffEvaluation (d := d) ∘ lift
  have h₁ : Continuous (fun a : admissibleVectors d × SourceSphere => a.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Continuous (fun a : admissibleVectors d × SourceSphere => a.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hlift : Continuous lift := h₁.prodMk h₂
  have hE : Continuous E := (coeffEvaluation_continuous (d := d)).comp hlift
  apply continuous_iff_continuousAt.mpr
  intro a
  have ha := (rationalCoefficientLocus_mk a.1.val.val a.1.val.property).mp a.1.property
    a.2.val.1 a.2.val.2 (sourceSphere_ne_zero a.2)
  have hn : E a ≠ 0 := fun hz =>
    ha.elim (fun h => h (congrArg Prod.fst hz)) (fun h => h (congrArg Prod.snd hz))
  exact (projectivePoint_continuousAt hn).comp hE.continuousAt

private theorem liftedEvaluation_agrees {d : ℕ} (hd : 1 ≤ d)
    (a : admissibleVectors d) (u : SourceSphere) :
    (ratOfCoefficients hd (vectorToLocus d a)).val (RatdefsSpec.projectivePoint u.val.1 u.val.2) =
      liftedEvaluation (a, u) := by
  have ha : Projectivization.mk ℂ a.val.val a.val.property ∈ rationalCoefficientLocus d := a.property
  let M : AdmissiblePair d := ⟨(pairCoefficients d).symm a.val.val,
    (rationalCoefficientLocus_mk a.val.val a.val.property).mp ha⟩
  have hh : (ratOfCoefficients hd (vectorToLocus d a)).val =
      RatdefsSpec.evalHomogeneousPair M :=
    represented_ratOfCoefficients hd a.val.val a.val.property ha
  exact (congrFun hh _).trans (evalHomogeneousPair_projectivePoint M _ _ (sourceSphere_ne_zero u))

section LiftedUniformTopology

attribute [local instance] RatdefsSpec.chordalMetric

local instance : TopologicalSpace DiskSpec.S :=
  RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace

private theorem liftedEvaluation_uniform {d : ℕ} :
    Continuous (fun a : admissibleVectors d => UniformFun.ofFun (fun u : SourceSphere =>
      liftedEvaluation (a, u))) := by
  let _ : CompactSpace SourceSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hmetric : Continuous (liftedEvaluation (d := d)) :=
    (congrArg (fun t => @Continuous (admissibleVectors d × SourceSphere) DiskSpec.S _ t
      liftedEvaluation) chordalTopology).mpr liftedEvaluation_continuous
  let family := (⟨liftedEvaluation, hmetric⟩ : C(admissibleVectors d × SourceSphere, DiskSpec.S)).curry
  exact (ContinuousMap.continuous_iff_continuous_uniformFun family).mp family.continuous

private theorem ratOfCoefficients_continuous {d : ℕ} (hd : 1 ≤ d) :
    Continuous (ratOfCoefficients hd) := by
  have hπ : IsQuotientMap (vectorToLocus d) :=
    (coefficientQuotient d).restrictPreimage_isOpen (rationalCoefficientLocus_open hd)
  rw [hπ.continuous_iff]
  apply (ratUniformInducing d).continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro a
  have ht := UniformFun.tendsto_iff_tendstoUniformly.mp
    ((liftedEvaluation_uniform (d := d)).continuousAt (x := a))
  rw [Metric.tendstoUniformly_iff] at ht
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [ht ε hε] with b hb x
  obtain ⟨u, rfl⟩ := sourceSphere_surjective x
  simpa only [Function.comp_apply, UniformFun.toFun_ofFun, liftedEvaluation_agrees] using hb u

end LiftedUniformTopology

theorem rat_coefficient_homeomorph : rat_coefficient_homeomorph_type := by
  intro d hd
  have h₁ : 1 ≤ d := by omega
  obtain ⟨e, he⟩ := coeffEquiv_exists h₁
  have hc : Continuous e := by
    rw [show (e : rationalCoefficientLocus d → Rat d) = ratOfCoefficients h₁ from funext he]
    exact ratOfCoefficients_continuous h₁
  exact ⟨⟨e, hc, inverse_continuous h₁ e he⟩, he⟩

private def locusChart {d : ℕ} (i : CoefficientIndex d) (t : rationalChartDomain i) :
    rationalCoefficientLocus d :=
  ⟨coefficientChartPoint i t.val, (coefficientChart_restrict i t.val).mpr t.property⟩

private theorem locusChart_openEmbedding {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d) :
    IsOpenEmbedding (locusChart i) := by
  obtain ⟨e, _, he⟩ := coefficientChart_homeomorph i
  have h := ((coefficientChart_open i).isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding).comp
    ((rationalChartDomain_open hd i).isOpenEmbedding_subtypeVal)
  apply IsOpenEmbedding.of_comp _ ((rationalCoefficientLocus_open hd).isOpenEmbedding_subtypeVal)
  have hf : (fun t : rationalChartDomain i => (locusChart i t).val) =
      (fun t : rationalChartDomain i => (e.symm t.val).val) :=
    funext fun t => (he t.val).symm
  change IsOpenEmbedding (fun t : rationalChartDomain i => (locusChart i t).val)
  rw [hf]
  exact h

private theorem locusChart_cover {d : ℕ} (p : rationalCoefficientLocus d) :
    ∃ (i : CoefficientIndex d) (t : rationalChartDomain i), locusChart i t = p := by
  obtain ⟨i, hi⟩ := coefficientChart_cover p.val
  let t := coefficientCoordinates i p.val
  have ht : coefficientChartPoint i t = p.val := coefficientChartPoint_left_inv i p.val hi
  have ht' : t ∈ rationalChartDomain i := (coefficientChart_restrict i t).mp (by
    change coefficientChartPoint i t ∈ rationalCoefficientLocus d
    rw [ht]; exact p.property)
  exact ⟨i, ⟨t, ht'⟩, Subtype.ext ht⟩

private theorem locusChart_represents {d : ℕ} (hd : 1 ≤ d) (i : CoefficientIndex d)
    (t : rationalChartDomain i) :
    ratOfCoefficients hd (locusChart i t) = ratInCoefficientChart hd i t := by
  apply Subtype.ext
  exact represented_ratOfCoefficients hd (normalizedCoefficients i t.val) _ _

theorem rat_coefficient_charts : rat_coefficient_charts_type := by
  intro d hd
  have h₁ : 1 ≤ d := by omega
  obtain ⟨e, he⟩ := rat_coefficient_homeomorph hd
  have hchart (i : CoefficientIndex d) :
      (fun t => e (locusChart i t)) = ratInCoefficientChart h₁ i :=
    funext fun t => (he _).trans (locusChart_represents h₁ i t)
  refine ⟨rationalChartDomain_open h₁, fun i => ?_, fun f => ?_⟩
  · change IsOpenEmbedding (ratInCoefficientChart h₁ i)
    rw [← hchart i]
    exact e.isOpenEmbedding.comp (locusChart_openEmbedding h₁ i)
  · obtain ⟨i, t, ht⟩ := locusChart_cover (e.symm f)
    refine ⟨i, t, ?_⟩
    change ratInCoefficientChart h₁ i t = f
    rw [← hchart i]
    change e (locusChart i t) = f
    rw [ht, e.apply_symm_apply]

private theorem ratT2 (d : ℕ) : T2Space (Rat d) := by
  let _ := RatdefsSpec.chordalMetric
  exact (ratUniformEmbedding d).t2Space

theorem rat_parameter_properties : rat_parameter_properties_type := by
  intro d hd
  have h₁ : 1 ≤ d := by omega
  obtain ⟨e, _⟩ := rat_coefficient_homeomorph hd
  have : ConnectedSpace (rationalCoefficientLocus d) :=
    isConnected_iff_connectedSpace.mp (rationalCoefficientLocus_pathConnected h₁).isConnected
  have hconn : IsConnected (Set.univ : Set (Rat d)) := by
    rw [← e.surjective.range_eq, ← image_univ]
    exact isConnected_univ.image e e.continuous.continuousOn
  obtain ⟨hopen, hemb, hcover⟩ := rat_coefficient_charts hd
  let hc : LocallyCompactSpace (Rat d) := ⟨fun f V hV => by
    obtain ⟨i, t, ht⟩ := hcover f
    let _ := (hopen i).locallyCompactSpace
    have hm := (hemb i).continuous.continuousAt (ht.symm ▸ hV)
    obtain ⟨K, hKt, hKV, hK⟩ := local_compact_nhds hm
    refine ⟨_, ht ▸ (hemb i).image_mem_nhds.mpr hKt, image_subset_iff.mpr hKV, ?_⟩
    exact hK.image (hemb i).continuous⟩
  let _ := ratT2 d
  exact ⟨hconn, hc, inferInstance⟩

end YeChenII
