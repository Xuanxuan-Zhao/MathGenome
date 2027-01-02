import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Avoidance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Filter Set
namespace IndexGeometry.GEO12.Support.Avoidance
open MeanFlow Geometry
set_option maxHeartbeats 800000
variable {M N : Manifold} {m : ℕ}

private lemma second_nonneg {f g : ℝ → ℝ} {d : ℝ}
    (h : ∀ t, f 0 ≤ f t) (hg : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (hd : HasDerivAt g d 0) : 0 ≤ d := by
  have h0 : g 0 = 0 := (show IsLocalMin f 0 from Eventually.of_forall h).hasDerivAt_eq_zero
    hg.self_of_nhds
  by_contra! hn
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt f (g t) t ∧ g t < 0 := by
    filter_upwards [hg.filter_mono nhdsWithin_le_nhds,
      (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually (gt_mem_nhds hn),
      self_mem_nhdsWithin] with t ht hs hp
    change slope g 0 t < 0 at hs
    rw [slope_def_field, h0, sub_zero, sub_zero] at hs
    exact ⟨ht, lt_of_not_ge (fun h => hs.not_ge (div_nonneg h (le_of_lt hp)))⟩
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨v, hv, hvu⟩ := exists_between (show 0 < u from hu)
  have hc : ContinuousOn f (Icc 0 v) := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · subst t
      exact hg.self_of_nhds.continuousAt.continuousWithinAt
    exact (hs (show t ∈ Ioo 0 u from ⟨e, ht.2.trans_lt hvu⟩)).1.continuousAt.continuousWithinAt
  obtain ⟨c, hc', eq⟩ := exists_hasDerivAt_eq_slope f g hv hc
    (fun t ht => (hs (show t ∈ Ioo 0 u from ⟨ht.1, ht.2.trans hvu⟩)).1)
  exact (hs (show c ∈ Ioo 0 u from ⟨hc'.1, hc'.2.trans hvu⟩)).2.not_ge
    (eq.symm ▸ div_nonneg (sub_nonneg.mpr (h v)) (sub_nonneg.mpr hv.le) :
      0 ≤ g c)

set_option backward.isDefEq.respectTransparency false in
private lemma in_chart {x y : M} {H : M → Ambient m} {k : Model M → Ambient m}
    (hy : y ∈ (extChartAt M.model x).source)
    (he : H =ᶠ[𝓝 y] k ∘ (extChartAt M.model x))
    (hk : DifferentiableAt ℝ k (extChartAt M.model x y)) (v : Tangent M y) :
    differential H y v = fderiv ℝ k (extChartAt M.model x y) (components x y v) := by
  have hd : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model x) y :=
    mdifferentiableAt_extChartAt (by simpa using hy)
  unfold differential
  rw [he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, Ambient m)),
    mfderiv_comp y (mdifferentiableAt_iff_differentiableAt.mpr hk) hd, mfderiv_eq_fderiv]
  rfl

private def localMap (F : M → Ambient m) (x : M) : Model M → Ambient m :=
  F ∘ (extChartAt M.model x).symm

private lemma chart_smooth {F : M → Ambient m} (h : hypersurface F) (x : M) :
    ContDiffAt ℝ ∞ (localMap F x) (extChartAt M.model x x) := by
  have hi : M.model.IsInteriorPoint x := by
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ M.model.boundary M
    rw [h.2.1]
    simp
  apply contMDiffAt_iff_contDiffAt.mp
  exact (h.2.2.1 _).comp _ ((contMDiffWithinAt_extChartAt_symm_range_self
    (I := M.model) x).contMDiffAt (mem_interior_iff_mem_nhds.mp hi))

private lemma local_eq (F : M → Ambient m) (x y : M)
    (hy : y ∈ (extChartAt M.model x).source) :
    F =ᶠ[𝓝 y] localMap F x ∘ (extChartAt M.model x) := by
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
  exact congrArg F ((extChartAt M.model x).left_inv hz).symm

private def accel (F : M → Ambient m) (x : M) (v w : Tangent M x) :=
  fderiv ℝ (fderiv ℝ (localMap F x)) (extChartAt M.model x x)
    (components x x v) (components x x w)

set_option backward.isDefEq.respectTransparency false in
private lemma form_eq {F : M → Ambient m} (h : hypersurface F) (x : M)
    (ν : Ambient m) (v w : Tangent M x) :
    flowSecondForm F x ν v w = ⟪accel F x v w, ν⟫_ℝ := by
  let e := extChartAt M.model x
  let k := localMap F x
  let l := fun z => fderiv ℝ k z (components x x w)
  have hd : DifferentiableAt ℝ (fderiv ℝ k) (e x) :=
    ((chart_smooth h x).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have he : (fun y => differential F y (extend x w y)) =ᶠ[𝓝 x] l ∘ e := by
    have hc : ContinuousAt e x := continuousAt_extChartAt x
    filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds
      (mem_extChartAt_source x), hc.eventually (((chart_smooth h x).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with y hy hk
    rw [in_chart hy (local_eq F x y hy) (hk.differentiableAt one_ne_zero)]
    have hi := isInvertible_mfderiv_extChartAt hy
    have hw : components x y (extend x w y) = components x x w :=
      (hi.inverse_apply_eq.mp (show (mfderiv M.model 𝓘(ℝ, Model M) e y).inverse
        (components x x w) = extend x w y from rfl)).symm
    rw [hw]
    rfl
  unfold flowSecondForm
  rw [in_chart (mem_extChartAt_source x) he (hd.clm_apply (differentiableAt_const _))]
  unfold l
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [accel, e, k]

set_option backward.isDefEq.respectTransparency false in
private lemma variation {F : M → Ambient m} (h : hypersurface F) (x : M)
    (v : Tangent M x) :
    ∃ (p : ℝ → M) (V : ℝ → Ambient m), p 0 = x ∧ V 0 = differential F x v ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt (fun s => F (p s)) (V t) t) ∧
      HasDerivAt V (accel F x v v) 0 := by
  let e := extChartAt M.model x
  let k := localMap F x
  let w := components x x v
  let z : ℝ → Model M := fun t => e x + t • w
  have hz (t) : HasDerivAt z w t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const w).const_add (e x))
  have h0 : z 0 = e x := by simp [z]
  have hk : ContDiffAt ℝ ∞ k (z 0) := h0.symm ▸ chart_smooth h x
  refine ⟨fun t => e.symm (z t), fun t => fderiv ℝ k (z t) w, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [h0]
    exact e.left_inv (mem_extChartAt_source x)
  · dsimp only; rw [h0]
    exact (in_chart (mem_extChartAt_source x) (local_eq F x x (mem_extChartAt_source x))
      ((chart_smooth h x).differentiableAt (by simp)) v).symm
  · filter_upwards [(hz 0).continuousAt.eventually
      ((hk.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with t ht
    exact (ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hz t)
  · have hd := (hk.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hh := (hd.clm_apply (differentiableAt_const w)).hasFDerivAt.comp_hasDerivAt 0 (hz 0)
    rw [fderiv_clm_apply hd (differentiableAt_const _), h0] at hh
    simpa [Function.comp_def, accel, k, e, w] using hh

variable {F : M → Ambient m} {G : N → Ambient m} {x : M} {y : N}

private lemma normal_first (hf : hypersurface F)
    (h : ∀ u, ‖F x - G y‖ ^ 2 ≤ ‖F u - G y‖ ^ 2) (v : Tangent M x) :
    ⟪F x - G y, differential F x v⟫_ℝ = 0 := by
  obtain ⟨p,V,hp,hv,hd,_⟩ := variation hf x v
  have hm : IsLocalMin (fun t => ‖F (p t) - G y‖ ^ 2) 0 :=
    Eventually.of_forall fun t => by dsimp only; rw [hp]; exact h _
  have eq := hm.hasDerivAt_eq_zero (hd.self_of_nhds.sub_const (G y)).norm_sq
  rw [hp, hv] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

private lemma compare_accel (hf : hypersurface F) (hg : hypersurface G)
    (h : ∀ u v, ‖F x - G y‖ ^ 2 ≤ ‖F u - G v‖ ^ 2)
    (v : Tangent M x) (w : Tangent N y) (he : differential F x v = differential G y w) :
    ⟪accel G y w w, F x - G y⟫_ℝ ≤ ⟪accel F x v v, F x - G y⟫_ℝ := by
  obtain ⟨p,V,hp,hv,hd,ha⟩ := variation hf x v
  obtain ⟨q,W,hq,hw,hd',ha'⟩ := variation hg y w
  have H := second_nonneg (f := fun t => ‖F (p t) - G (q t)‖ ^ 2)
    (fun t => by rw [hp,hq]; exact h _ _) ((hd.and hd').mono
      (fun t ht => (ht.1.sub ht.2).norm_sq))
    (((hd.self_of_nhds.sub hd'.self_of_nhds).inner ℝ (ha.sub ha')).const_mul 2)
  simp only [Pi.sub_apply,hp,hq,hv,hw,he,sub_self,inner_zero_left,add_zero,inner_sub_right] at H
  rw [real_inner_comm _ (accel G _ _ _), real_inner_comm _ (accel F _ _ _)]
  linarith

open scoped RealInnerProductSpace
open Module

private lemma inverse_gram {ι V E : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : Type} [Fintype κ] (b : Basis ι ℝ V) (A : V ≃ₗ[ℝ] E)
    (e : OrthonormalBasis κ ℝ E) :
    (Matrix.of fun i j => ⟪A (b i), A (b j)⟫_ℝ)⁻¹ =
    Matrix.of fun i j => ∑ k, b.repr (A.symm (e k)) i * b.repr (A.symm (e k)) j := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi (k : κ) :
      ∑ l, ⟪A (b i), A (b l)⟫_ℝ *
        (b.repr (A.symm (e k)) l * b.repr (A.symm (e k)) j) =
      (e.repr (A (b i))) k * b.repr (A.symm (e k)) j := by
    simp only [← mul_assoc, ← Finset.sum_mul, OrthonormalBasis.repr_apply_apply]
    congr 1
    rw [real_inner_comm (A (b i)) (e k)]
    conv => rhs; rw [← A.apply_symm_apply (e k),
      ← b.sum_repr (A.symm (e k)), map_sum, inner_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, real_inner_smul_right, mul_comm]
  simp_rw [hi]
  have h := congrArg (fun z => b.repr (A.symm z) j) (e.sum_repr (A (b i)))
  simpa [map_sum, map_smul, Finsupp.sum_apply, Module.Basis.repr_self_apply,
    Finsupp.single_apply, Matrix.one_apply] using h

private abbrev plane (ν : Ambient m) := (Submodule.span ℝ ({ν} : Set (Ambient m)))ᗮ

set_option backward.isDefEq.respectTransparency false in
private lemma identify (hf : hypersurface F) {ν : Ambient m} (hn : unitNormal F x ν) :
    ∃ A : Tangent M x ≃ₗ[ℝ] plane ν, ∀ v, (A v).val = differential F x v := by
  let L : Tangent M x →ₗ[ℝ] Ambient m :=
    (mfderiv M.model 𝓘(ℝ, Ambient m) F x).toLinearMap
  let A := L.codRestrict (plane ν) (fun v =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((real_inner_comm _ _).trans (hn.2 v)))
  have hin : Function.Injective A := fun u v h => hf.2.2.2 x (congrArg Subtype.val h)
  have hν : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [hn.1]; norm_num)
  have hr : finrank ℝ (Tangent M x) = finrank ℝ (plane ν) := by
    have hh := (Submodule.span ℝ ({ν} : Set (Ambient m))).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hν, finrank_euclideanSpace_fin] at hh
    rw [finrank_eq_card_basis (basis x), Fintype.card_fin, hf.1]
    unfold plane
    omega
  exact ⟨LinearEquiv.ofBijective A ⟨hin,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hin⟩, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
private lemma expand_accel (ν : Ambient m) (v : Tangent M x) :
    ⟪accel F x v v, ν⟫_ℝ =
    ∑ i, ∑ j, ((basis x).repr v i * (basis x).repr v j) *
      ⟪accel F x (basis x i) (basis x j), ν⟫_ℝ := by
  conv => lhs; rw [← (basis x).sum_repr v]
  simp only [accel, components, map_sum, map_smul, sum_apply,
    smul_apply, sum_inner, real_inner_smul_left, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private lemma mean_trace (hf : hypersurface F) {ν : Ambient m}
    (A : Tangent M x ≃ₗ[ℝ] plane ν) (ha : ∀ v, (A v).val = differential F x v)
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (plane ν)) :
    scalarMean F x ν =
      ∑ k, ⟪accel F x (A.symm (e k)) (A.symm (e k)), ν⟫_ℝ := by
  have he : inducedGram F x (basis x) =
      Matrix.of fun i j => ⟪A (basis x i), A (basis x j)⟫_ℝ := by
    ext i j
    simp only [inducedGram, Matrix.of_apply, ← ha]
    rfl
  unfold scalarMean
  dsimp only
  rw [he, inverse_gram (basis x) A e]
  simp only [Matrix.of_apply, Finset.sum_mul, form_eq hf]
  conv => rhs; enter [2,k]; rw [expand_accel]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma velocity_sign (hf : hypersurface F) (hg : hypersurface G)
    (h : ∀ u v, ‖F x - G y‖ ^ 2 ≤ ‖F u - G v‖ ^ 2)
    {U V : Ambient m}
    (hu : ∀ ν, unitNormal F x ν → ⟪U, ν⟫_ℝ = scalarMean F x ν)
    (hv : ∀ ν, unitNormal G y ν → ⟪V, ν⟫_ℝ = scalarMean G y ν) :
    0 ≤ ⟪F x - G y, U - V⟫_ℝ := by
  by_cases hz : F x - G y = 0
  · simp [hz]
  let ν := ‖F x - G y‖⁻¹ • (F x - G y)
  have hν : ‖ν‖ = 1 := by
    simp [ν, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hn : unitNormal F x ν := by
    refine ⟨hν, fun v => ?_⟩
    unfold ν
    rw [real_inner_comm, real_inner_smul_left,
      normal_first hf (fun u => h u y), mul_zero]
  have hn' : unitNormal G y ν := by
    refine ⟨hν, fun w => ?_⟩
    have hh : ∀ v, ‖G y - F x‖ ^ 2 ≤ ‖G v - F x‖ ^ 2 := fun v => by
      rw [norm_sub_rev, norm_sub_rev (G v)]
      exact h x v
    unfold ν
    rw [real_inner_comm, real_inner_smul_left, ← neg_sub (G y), inner_neg_left,
      normal_first hg hh, neg_zero, mul_zero]
  obtain ⟨A,ha⟩ := identify hf hn
  obtain ⟨B,hb⟩ := identify hg hn'
  let e := stdOrthonormalBasis ℝ (plane ν)
  have hc : ⟪V, ν⟫_ℝ ≤ ⟪U, ν⟫_ℝ := by
    rw [hu ν hn,hv ν hn',mean_trace hf A ha e,mean_trace hg B hb e]
    apply Finset.sum_le_sum
    intro k _
    unfold ν
    rw [real_inner_smul_right, real_inner_smul_right]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply compare_accel hf hg h
    rw [← ha, ← hb, A.apply_symm_apply, B.apply_symm_apply]
  have hp := sub_nonneg.mpr hc
  rw [← inner_sub_left, real_inner_comm] at hp
  unfold ν at hp
  rw [real_inner_smul_left] at hp
  exact nonneg_of_mul_nonneg_right hp (inv_pos.mpr (norm_pos_iff.mpr hz))

private lemma left_min {a t d : ℝ} {f : ℝ → ℝ} (ht : a < t)
    (hm : ∀ s ∈ Icc a t, f t ≤ f s) (hd : HasDerivWithinAt f d (Icc a t) t) :
    d ≤ 0 := by
  have hl : 𝓝[<] t ≤ 𝓝[Icc a t \ {t}] t := by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact ⟨⟨hs.1.le,hs.2.le⟩,hs.2.ne⟩
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left hl)
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm s ⟨hs.1.le, hs.2.le⟩))
    (sub_nonpos.mpr hs.2.le)

private lemma compact_comparison {X : Type} [TopologicalSpace X] [CompactSpace X]
    (D : ℝ → X → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ univ))
    (hs : ∀ t ∈ Icc a b, ∀ p, (∀ q, D t p ≤ D t q) →
      ∃ d, 0 ≤ d ∧ HasDerivWithinAt (fun s => D s p) d (Icc a t) t)
    {r : ℝ} (hr : ∀ p, r ≤ D a p) (q : X) : r ≤ D b q := by
  have he : ∀ ε : ℝ, 0 < ε → r + ε * a ≤ D b q + ε * b := by
    intro ε hε
    let W : ℝ × X → ℝ := fun p => D p.1 p.2 + ε * p.1
    have hw : ContinuousOn W (Icc a b ×ˢ univ) :=
      hc.add (continuousOn_const.mul continuous_fst.continuousOn)
    obtain ⟨⟨t,p⟩,⟨ht,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
      ⟨(b,q), ⟨hab,le_rfl⟩,mem_univ q⟩ hw
    have h (s : ℝ) (u : X) (hu : s ∈ Icc a b) :
        D t p + ε * t ≤ D s u + ε * s := hm (show (s,u) ∈ Icc a b ×ˢ univ from ⟨hu,trivial⟩)
    change t ∈ Icc a b at ht
    rcases ht.1.eq_or_lt with e | e
    · subst t
      exact (add_le_add_left (hr p) _).trans (h b q ⟨hab,le_rfl⟩)
    obtain ⟨d,hd,hD⟩ := hs t ht p fun u => by linarith [h t u ht]
    have hlin : HasDerivWithinAt (fun s => ε * s) ε (Icc a t) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ε).hasDerivWithinAt
        (s := Icc a t)
    have hle := left_min e (f := fun s => D s p + ε * s)
      (fun s hst => h s p ⟨hst.1,hst.2.trans ht.2⟩) (hD.add hlin)
    linarith
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (ht.mul_const a)) (tendsto_const_nhds.add (ht.mul_const b))
    (eventually_mem_nhdsWithin.mono (fun ε hε => he ε hε))

private lemma time_diff {I : Set ℝ} {P : ℝ → M → Ambient m} (hp : closedMCF I P)
    {t : ℝ} (ht : t ∈ I) (u : M) :
    HasDerivWithinAt (fun s => P s u) (derivWithin (fun s => P s u) I t) I t := by
  have hi : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞ (fun s => (s,u)) :=
    (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (@id ℝ) from contMDiff_id).prodMk
      (show ContMDiff 𝓘(ℝ, ℝ) M.model ∞ (fun _ : ℝ => u) from contMDiff_const)
  have hh := hp.2.2.2.1.comp hi.contMDiffOn (s := I) (fun _ h => ⟨h,trivial⟩)
  exact ((contMDiffWithinAt_iff_contDiffWithinAt.mp (hh t ht)).differentiableWithinAt
    (by simp)).hasDerivWithinAt

theorem distanceBound : Specs.IndexGeometry.GEO12.Avoidance.distanceBound := by
  intro M N m I J F G hf hg a b hai haj hbi hbj hab r hr u v
  let _ : CompactSpace M := hf.1.1
  let _ : CompactSpace N := hg.1.1
  have hi := hf.2.1.out hai hbi
  have hj := hg.2.1.out haj hbj
  let D : ℝ → M × N → ℝ := fun t p => ‖F t p.1 - G t p.2‖ ^ 2
  have hc : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ univ) := by
    have h₁ : ContinuousOn (fun p : ℝ × M × N => F p.1 p.2.1) (Icc a b ×ˢ univ) :=
      hf.2.2.2.1.continuousOn.comp
        (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ h => ⟨hi h.1,trivial⟩)
    have h₂ : ContinuousOn (fun p : ℝ × M × N => G p.1 p.2.2) (Icc a b ×ˢ univ) :=
      hg.2.2.2.1.continuousOn.comp
        (continuous_fst.prodMk continuous_snd.snd).continuousOn (fun _ h => ⟨hj h.1,trivial⟩)
    exact (h₁.sub h₂).norm.pow 2
  by_cases h : r ≤ 0
  · exact h.trans dist_nonneg
  have h0 (p : M × N) : r ^ 2 ≤ D a p := by
    have he := hr p.1 p.2
    rw [dist_eq_norm] at he
    exact pow_le_pow_left₀ (le_of_not_ge h) he _
  rw [dist_eq_norm]
  suffices r ^ 2 ≤ D b (u,v) by
    exact le_of_sq_le_sq this (norm_nonneg _)
  refine compact_comparison D hab hc ?_ h0 (u,v)
  rintro t ht ⟨x,y⟩ hm
  obtain ⟨hF,hU⟩ := hf.2.2.2.2 t (hi ht)
  obtain ⟨hG,hV⟩ := hg.2.2.2.2 t (hj ht)
  have hs := velocity_sign hF hG (x := x) (y := y) (fun i j => hm (i,j)) (hU x) (hV y)
  have dF := (time_diff hf (hi ht) x).mono (hf.2.1.out hai (hi ht))
  have dG := (time_diff hg (hj ht) y).mono (hg.2.1.out haj (hj ht))
  exact ⟨_,mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs,(dF.sub dG).norm_sq⟩

private lemma preserve_disjoint {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetricSpace E] {f f' : X → E} {g g' : Y → E}
    (hf : Continuous f) (hg : Continuous g) (hn : Disjoint (range f) (range g))
    (hd : ∀ r : ℝ, (∀ x y, r ≤ dist (f x) (g y)) → ∀ x y, r ≤ dist (f' x) (g' y)) :
    Disjoint (range f') (range g') := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have hc : Continuous (fun p : X × Y => dist (f p.1) (g p.2)) :=
    (hf.comp continuous_fst).dist (hg.comp continuous_snd)
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMinOn ⟨(x,y),trivial⟩ hc.continuousOn
  have hpos : 0 < dist (f p.1) (g p.2) := dist_pos.mpr fun eq =>
    Set.disjoint_left.mp hn ⟨p.1,eq⟩ ⟨p.2,rfl⟩
  have hle := hd (dist (f p.1) (g p.2)) (fun i j => hm (mem_univ (i,j))) x y
  rw [he,dist_self] at hle
  exact hpos.not_ge hle

theorem disjoint : Specs.IndexGeometry.GEO12.Avoidance.disjoint := by
  intro M N m I J F G hf hg a b hai haj hbi hbj hab hn
  let _ : CompactSpace M := hf.1.1
  let _ : CompactSpace N := hg.1.1
  exact preserve_disjoint (hf.2.2.2.2 a hai).1.2.2.1.continuous
    (hg.2.2.2.2 a haj).1.2.2.1.continuous hn (distanceBound hf hg hai haj hbi hbj hab)

end IndexGeometry.GEO12.Support.Avoidance
