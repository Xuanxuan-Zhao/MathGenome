import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgerySpatialChart
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryFundamental
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace IndexGeometry.TOP08.Surgery.SpatialChart
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec NormalMapSpec NormalSpec
open P202Specs.RelativeFundamentalClass Fundamental Topology Filter
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

private lemma compress {n : ℕ} {s : Set (V n)} (hs : s ∈ 𝓝 0) :
    ∃ k : V n → V n, IsOpenEmbedding k ∧ (∀ v, k v ∈ s) ∧ k 0 = 0 ∧
      ContDiff ℝ 1 k ∧ HasFDerivAt k (ContinuousLinearMap.id ℝ _) 0 := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let a := r / (Real.pi / 2)
  have ha : 0 < a := by unfold a; positivity
  let f := fun t : ℝ => a * Real.arctan (a⁻¹ * t)
  have hf : IsOpenEmbedding f :=
    (Homeomorph.mulLeft₀ a ha.ne').isOpenEmbedding.comp
      ((Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl).comp
        (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha.ne')).isOpenEmbedding)
  let k := fun v : V n => fun i => f (v i)
  refine ⟨k,IsOpenEmbedding.piMap (A := fun _ : Fin n => ℝ) (B := fun _ => ℝ)
    (f := fun _ => f) (fun _ => hf),?_,?_,?_,?_⟩
  · intro v
    apply hsub
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    intro i
    simp only [k,f,Real.norm_eq_abs,abs_mul,abs_of_pos ha]
    exact (mul_lt_mul_of_pos_left (abs_lt.mpr (Real.arctan_mem_Ioo _)) ha).trans_eq
      (div_mul_cancel₀ r (by positivity))
  · ext i
    simp [k,f]
  · apply contDiff_pi.mpr
    intro i
    exact contDiff_const.mul (contDiff_const.mul (ContinuousLinearMap.proj i : V n →L[ℝ] ℝ).contDiff).arctan
  · apply hasFDerivAt_pi''
    intro i
    have h := (((ContinuousLinearMap.proj i : V n →L[ℝ] ℝ).hasFDerivAt
      (x := 0)).const_smul a⁻¹).arctan.const_smul a
    simp [smul_smul,ha.ne'] at h
    exact h

private lemma param {n d : ℕ} (M : Manifold) (u : M → V d) (hu : Embedded M u)
    (hn : M.dim = n) (x : Interior (bd M)) (b : Frame M x.val) :
    ∃ g : C(V n, Interior (bd M)), IsOpenEmbedding g ∧ g 0 = x ∧
      let f := fun v => u (g v).val
      ContDiffAt ℝ 1 f 0 ∧ Function.Injective (fderiv ℝ f 0) ∧
      ∀ i, fderiv ℝ f 0 (Pi.basisFun ℝ (Fin n) (Fin.cast hn i)) =
        derivative M u x.val (b i) := by
  subst n
  obtain ⟨c,hx,hc⟩ := adapted_exists M x
  let e := extChartAt M.model x.val
  let L : V M.dim ≃L[ℝ] V M.dim := b.equivFun.symm.toContinuousLinearEquiv
  let T := L.toHomeomorph.trans (Homeomorph.addRight (e x.val))
  let U := (Homeomorph.Set.univ (V M.dim)).symm
  let W := T.trans U
  have hW : W 0 = c x := by
    apply Subtype.ext
    change L 0 + e x.val = _
    rw [map_zero,zero_add]
    exact (hc x hx).2.symm
  have hs : W ⁻¹' c.target ∈ 𝓝 0 :=
    W.continuous.continuousAt.preimage_mem_nhds
      (by rw [hW]; exact c.open_target.mem_nhds (c.map_source hx))
  obtain ⟨k,hk,hmem,hk0,hkd,hk'⟩ := compress hs
  let j := fun v => (⟨W (k v),hmem v⟩ : c.target)
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j c.open_target.isOpenEmbedding_subtypeVal
      (W.isOpenEmbedding.comp hk)
  have hg : IsOpenEmbedding (fun v => c.symm (W (k v))) :=
    c.symm.isOpenEmbedding_restrict.comp hj
  let g : C(V M.dim, Interior (bd M)) := ⟨_,hg.continuous⟩
  refine ⟨g,hg,?_,?_⟩
  · change c.symm (W (k 0)) = x
    rw [hk0,hW,c.left_inv hx]
  let t := fun v => L (k v) + e x.val
  have ht0 : t 0 = e x.val := by simp [t,hk0]
  have ht : ContDiff ℝ 1 t := (L.contDiff.comp hkd).add contDiff_const
  have ht' : HasFDerivAt t L.toContinuousLinearMap 0 :=
    (L.toContinuousLinearMap.hasFDerivAt.comp 0 hk').add_const _
  have heq : (fun v => u (g v).val) = (u ∘ e.symm) ∘ t := by
    funext v
    have hct : W (k v) ∈ c.target := hmem v
    have hgs : g v ∈ c.source := c.map_target hct
    have hv : e (g v).val = t v := by
      rw [show e (g v).val = (c (g v)).val from (hc _ hgs).2.symm]
      exact congrArg Subtype.val (c.right_inv hct)
    have hv' : (g v).val ∈ e.source := by
      rw [show e = extChartAt M.model x.val from rfl,extChartAt_source]
      exact (hc _ hgs).1
    simp only [Function.comp_apply,← hv,e.left_inv hv']
  have hin : M.model.IsInteriorPoint x.val := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact x.property
  have hn : e.target ∈ 𝓝 (e x.val) :=
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hin)
  have he : ContMDiffAt 𝓘(ℝ,V M.dim) M.model ∞ e.symm (e x.val) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x.val).contMDiffAt hn
  have hf : ContDiffAt ℝ 1 (u ∘ e.symm) (t 0) := by
    rw [ht0]
    exact ((hu.1 _).comp _ he).contDiffAt.of_le (by simp)
  have hd : fderiv ℝ (u ∘ e.symm) (t 0) = mfderiv M.model 𝓘(ℝ,V d) u x.val := by
    rw [ht0,(hu.1.mdifferentiable (by simp) x.val).mfderiv_abuse,
      fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hin)]
    rfl
  dsimp only
  rw [heq,((hf.differentiableAt one_ne_zero).hasFDerivAt.comp 0 ht').fderiv,hd]
  refine ⟨hf.comp 0 ht.contDiffAt,(hu.2.2 x.val).comp L.injective,?_⟩
  intro i
  change derivative M u x.val (b.equivFun.symm (Pi.basisFun ℝ (Fin M.dim) i)) = _
  rw [Pi.basisFun_apply,Module.Basis.equivFun_symm_apply]
  simp [Pi.single_apply]

theorem exists_param {n : ℕ} {X : TopCat.{0}} {A : Oriented X} (R : Representative n A)
    (_hn : 2 ≤ n) (x : Interior (bd R.M)) (b : Frame R.M x.val) :
    ∃ g : C(V n, Interior (bd R.M)), IsOpenEmbedding g ∧ g 0 = x ∧
      let f := fun v => R.b.emb (g v).val
      ContDiffAt ℝ 1 f 0 ∧ Function.Injective (fderiv ℝ f 0) ∧
      ∀ i, fderiv ℝ f 0 (Pi.basisFun ℝ (Fin n) (Fin.cast R.dim i)) =
        derivative R.M R.b.emb x.val (b i) :=
  param R.M R.b.emb R.b.regular R.dim x b

end IndexGeometry.TOP08.Surgery.SpatialChart
