import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.NormalizedColumn
import Mathlib.Topology.Instances.Matrix

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_08
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix
namespace FourVolumes.EQ02.D03_05
open Levinson D02_08
open private regular from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.NormalizedColumn
variable {n : ℕ} {L : Fin n → ℝ → ℂ} {R : Perturbation n} {a T : ℝ}

private theorem halfLine (a : ℝ) : SolutionInterval (Ici a) :=
  ⟨ordConnected_Ici, a, self_mem_Ici, a+1, by simp, by linarith⟩

private theorem localCoeff (hL : ∀ j, ContinuousOn (L j) (Ici a))
    (hR : IntegrableOn R (Ici a)) :
    LocallyIntegrableOn (fun t => Matrix.of.symm (coefficient L R t)) (Ici a) := by
  let B : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) →ₗ[ℂ] (Fin n → Fin n → ℂ) :=
    { toFun := fun r => Matrix.of.symm (LinearMap.toMatrix' r.toLinearMap)
      map_add' := by intros; ext; simp [LinearMap.toMatrix'_apply]
      map_smul' := by intros; ext; simp [LinearMap.toMatrix'_apply] }
  have hd : ContinuousOn (fun t => Matrix.of.symm (Matrix.diagonal (fun j => L j t))) (Ici a) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    by_cases h : i = j
    · subst j
      simpa using hL i
    · simpa [Matrix.diagonal_apply, h] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Ici a))
  exact (hd.locallyIntegrableOn measurableSet_Ici).add
    (B.toContinuousLinearMap.locallyIntegrableOn_comp hR.locallyIntegrableOn)

private theorem act (t : ℝ) (v : Fin n → ℂ) (j : Fin n) :
    (coefficient L R t *ᵥ v) j = L j t * v j + R t v j := by
  rw [coefficient, Matrix.add_mulVec, LinearMap.toMatrix'_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private theorem unscale (hL : ∀ j, ContinuousOn (L j) (Ici a))
    (hT : a ≤ T) (k : Fin n) (z : ℝ → Fin n → ℂ)
    (hz : LocallyACOn (Ici T) z)
    (hd : ∀ᵐ t ∂volume.restrict (Ici T), HasDerivAt z
      (fun j => (L j t - L k t) * z t j + R t (z t) j) t) :
    ACSolution univ (fun t v => coefficient L R t *ᵥ v) (Ici T)
      (fun t => Complex.exp (∫ u in a..t, L k u) • z t) := by
  let p := fun t => ∫ u in a..t, L k u
  have hp : PrimitiveOn (Ici a) p (L k) := by
    apply ACVector.primitive_rebase (s := a) self_mem_Ici
    intro t ht
    refine ⟨ContinuousOn.intervalIntegrable ((hL k).mono ?_), by simp [p]⟩
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  obtain ⟨ha, hb⟩ := regular (ACVector.primitive_local hp (Ici_subset_Ici.mpr hT)).1
  refine ⟨halfLine T, fun _ _ => trivial, ?_, ?_⟩
  · intro u v huv
    apply (ACVector.ac_coordinates (LinearEquiv.refl ℝ (Fin n → ℂ))).mpr
    intro j
    exact ACRules.bilinearAC (ContinuousLinearMap.mul ℝ ℂ)
      (ACRules.smoothComp (g := Complex.exp) (ha u v huv)
        (fun _ _ => Complex.contDiff_exp.contDiffAt))
      ((ACVector.ac_coordinates (LinearEquiv.refl ℝ (Fin n → ℂ))).mp (hz u v huv) j)
  filter_upwards [hb, hd] with t ht hzt
  apply hasDerivAt_pi.mpr
  intro j
  convert ht.cexp.mul (hasDerivAt_pi.mp hzt j) using 1
  rw [act, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, p]
  ring

private theorem extendTail (ivp : D02_08.Spec.globalIVP)
    (hA : LocallyIntegrableOn (fun t => Matrix.of.symm (coefficient L R t)) (Ici a))
    (hT : a ≤ T) {x : ℝ → Fin n → ℂ}
    (hx : ACSolution univ (fun t v => coefficient L R t *ᵥ v) (Ici T) x) :
    ∃ y, ACSolution univ (fun t v => coefficient L R t *ᵥ v) (Ici a) y ∧ EqOn y x (Ici T) := by
  have H (s : ℝ) (hs : a ≤ s) (hsT : s ≤ T) := by
    have hb : LocallyIntegrableOn (fun _ : ℝ => (0 : Fin n → ℂ)) (Ici s) :=
      continuousOn_const.locallyIntegrableOn measurableSet_Ici
    have h := ivp (A := coefficient L R) (halfLine s)
      (hA.mono_set (Ici_subset_Ici.mpr hs)) hb T hsT (x T)
    simp only [add_zero] at h
    exact h
  obtain ⟨y, ⟨hy, _, hyT⟩, _⟩ := H a le_rfl hT
  obtain ⟨w, _, hw⟩ := H T hT le_rfl
  have sub := Ici_subset_Ici.mpr hT
  have hr : ACSolution univ (fun t v => coefficient L R t *ᵥ v) (Ici T) y :=
    ⟨halfLine T, fun _ _ => trivial, fun u v h => hy.2.2.1 u v (h.trans sub),
      ae_restrict_of_ae_restrict_of_subset sub hy.2.2.2⟩
  exact ⟨y, hy, (hw y ⟨hr, self_mem_Ici, hyT⟩).trans (hw x ⟨hx, self_mem_Ici, rfl⟩).symm⟩

theorem separatedColumn_conditional (ivp : D02_08.Spec.globalIVP) : Spec.separatedColumn := by
  intro n L R a hL hR k C S hC hs
  obtain ⟨T, hT, _, F, hF, _, z, hz⟩ := levinsonOperator L R k a C S hC hL hR hs
  obtain ⟨ha, hd, hl⟩ := normalizedColumn L R k a C S hC hL hR hs T hT z
    (by simpa only [hz] using hF z)
  obtain ⟨y, hy, he⟩ := extendTail ivp (localCoeff hL hR) hT (unscale hL hT k _ ha hd)
  refine ⟨y, hy, hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [he ht, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

private theorem invertibleSomewhere (y : Fin n → ℝ → Fin n → ℂ)
    (hy : ∀ k, Matched L R a k (y k)) : ∃ t ∈ Ici a, IsUnit (columns y t) := by
  let D := fun t => Matrix.diagonal (fun k => Complex.exp (-(∫ u in a..t, L k u)))
  let Z := fun t => columns y t * D t
  have h : Tendsto Z atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    simpa only [Z, D, Matrix.mul_diagonal, columns, Matrix.of_apply, Matrix.one_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using tendsto_pi_nhds.mp (hy k).2 i
  have hd : Tendsto (fun t => (Z t).det) atTop (𝓝 1) := by
    have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det) :=
      continuous_id.matrix_det
    simpa only [Function.comp_def, Matrix.det_one] using (hc.tendsto 1).comp h
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop a).and (hd.eventually_ne one_ne_zero)).exists
  refine ⟨t, ht, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  rw [show Z t = columns y t * D t from rfl, Matrix.det_mul] at hn
  exact left_ne_zero_of_mul hn

theorem fundamentalColumns_conditional (ivp : D02_08.Spec.globalIVP)
    (tr : D02_08.Spec.transport) (bc : D02_08.Spec.basisChange) :
    Spec.fundamentalColumns := by
  intro n L R a hL hR hs
  constructor
  · apply Classical.skolem.mp
    intro k
    obtain ⟨C, S, hC, hsep⟩ := hs k
    exact separatedColumn_conditional ivp L R a hL hR k C S hC hsep
  intro y hy
  have ha := localCoeff hL hR
  let X := fun t => U (Ici a) (coefficient L R) t a
  have hx : Fundamental (Ici a) (coefficient L R) X :=
    (tr (A := coefficient L R) (halfLine a) ha a self_mem_Ici).1
  have repr (k : Fin n) : ∃ v, ∀ t ∈ Ici a, X t *ᵥ v = y k t := by
    have hm : (fun t : Ici a => y k t) ∈ solutions (Ici a) (coefficient L R) :=
      ⟨y k, (hy k).1, fun _ => rfl⟩
    rw [← hx.2] at hm
    obtain ⟨v, hv⟩ := hm
    exact ⟨v, fun t ht => congrFun hv ⟨t, ht⟩⟩
  choose v hv using repr
  let B := Matrix.of (fun i k => v k i)
  have he : EqOn (columns y) (fun t => X t * B) (Ici a) := by
    intro t ht
    ext i k
    exact congrFun (hv k t ht).symm i
  obtain ⟨t, ht, hu⟩ := invertibleSomewhere y hy
  rw [he ht] at hu
  apply ((bc (A := coefficient L R) (halfLine a) ha X hx).2 (columns y)).mpr
  refine ⟨B, (Matrix.isUnit_iff_isUnit_det _).mpr ?_, he⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.det_mul] at hd
  exact isUnit_of_mul_isUnit_right hd

end FourVolumes.EQ02.D03_05

theorem _root_.«FourVolumes».«EQ02».«D03_05».«fundamentalColumns» : _root_.«FourVolumes».«EQ02».«D03_05».«Spec».«fundamentalColumns» :=
  @_root_.«FourVolumes».«EQ02».«D03_05».«fundamentalColumns_conditional» (@_root_.«FourVolumes».«EQ02».«D02_08».«globalIVP») (@_root_.«FourVolumes».«EQ02».«D02_08».«transport») (@_root_.«FourVolumes».«EQ02».«D02_08».«basisChange»)
theorem _root_.«FourVolumes».«EQ02».«D03_05».«separatedColumn» : _root_.«FourVolumes».«EQ02».«D03_05».«Spec».«separatedColumn» :=
  @_root_.«FourVolumes».«EQ02».«D03_05».«separatedColumn_conditional» (@_root_.«FourVolumes».«EQ02».«D02_08».«globalIVP»)
