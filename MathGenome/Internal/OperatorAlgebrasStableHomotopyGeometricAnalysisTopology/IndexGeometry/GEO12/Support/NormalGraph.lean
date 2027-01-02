import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.StripCorrection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.StripInverse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicRoughSystem
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.SMul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Pullback
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Parabolic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Real
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NormalGraph
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter
namespace IndexGeometry.GEO12.NormalGraph
open MeanFlow

variable {M N : Manifold} {m : ℕ} {I J : Set ℝ} {a b : ℝ}
open Module
open scoped InnerProductSpace

private lemma orthogonal_line {V : Type} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] Ambient m) (hinj : Function.Injective L) (hd : finrank ℝ V = m) :
    finrank ℝ (LinearMap.range L)ᗮ = 1 := by
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [LinearMap.finrank_range_of_inj hinj, hd, finrank_euclideanSpace_fin]

private lemma tangent_rank (x : M) : finrank ℝ (Tangent M x) = M.dim := by
  rw [finrank_eq_card_basis (Geometry.basis x), Fintype.card_fin]

theorem exists_unitNormal {f : M → Ambient m} (hf : hypersurface f) (x : M) :
    ∃ ν, unitNormal f x ν := by
  let L : Tangent M x →ₗ[ℝ] Ambient m := (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap
  have hd := orthogonal_line L (hf.2.2.2 x) ((tangent_rank x).trans hf.1)
  have : Nontrivial (LinearMap.range L)ᗮ := finrank_pos_iff.mp (by rw [hd]; decide : 0 < finrank ℝ (LinearMap.range L)ᗮ)
  obtain ⟨ν,hν⟩ := exists_norm_eq (LinearMap.range L)ᗮ (zero_le_one : (0:ℝ) ≤ 1)
  exact ⟨ν.val, hν, fun v => ν.property _ ⟨v,rfl⟩⟩

/-- The correction has the sign appropriate for precomposition by the
flow of X. Its uniqueness allows construction without a global normal. -/
theorem correction {f : M → Ambient m} (hf : hypersurface f) (x : M) (w : Ambient m)
    (hw : ∀ ν, unitNormal f x ν → ⟪w, ν⟫_ℝ = scalarMean f x ν) :
    ∃! X : Tangent M x, w + differential f x X = meanVector f x := by
  classical
  let L : Tangent M x →ₗ[ℝ] Ambient m := (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap
  have hinj : Function.Injective L := hf.2.2.2 x
  have hd := orthogonal_line L hinj ((tangent_rank x).trans hf.1)
  have hn := exists_unitNormal hf x
  let ν := hn.choose
  have hν : unitNormal f x ν := hn.choose_spec
  have hmem : ν ∈ (LinearMap.range L)ᗮ := by
    rintro _ ⟨v,rfl⟩
    exact hν.2 v
  have hne : ν ≠ 0 := norm_ne_zero_iff.mp (hν.1.trans_ne one_ne_zero)
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hd hmem hne
  have hm : meanVector f x - w ∈ LinearMap.range L := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range L), he,
      Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hw ν hν]
    unfold meanVector
    rw [dite_eq_left hn]
    change ⟪scalarMean f x ν • ν, ν⟫_ℝ - scalarMean f x ν = 0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν.1]
    simp
  obtain ⟨X,hX⟩ := hm
  have h : w + differential f x X = meanVector f x :=
    (add_comm _ _).trans (eq_sub_iff_add_eq.mp hX)
  exact ⟨X,h,fun Y hY => hinj (add_left_cancel (hY.trans h.symm))⟩


set_option maxHeartbeats 350000 in
theorem inverseGram_posDef_at {f : M → Ambient m} (x : M) (hf : Function.Injective (differential f x))
    (e : Frame M x) : Matrix.PosDef (inducedGram f x e)⁻¹ := by
  let L : Tangent M x →ₗ[ℝ] Ambient m := (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap
  have h : Function.Injective L := hf
  have hi : LinearIndependent ℝ (L ∘ e) :=
    e.linearIndependent.map (by rw [LinearMap.ker_eq_bot.mpr h]; exact disjoint_bot_right)
  have he : inducedGram f x e = Matrix.gram ℝ (L ∘ e) := by ext i j; rfl
  rw [he]
  exact (Matrix.posDef_gram_of_linearIndependent hi).inv

theorem inverseGram_posDef {f : M → Ambient m} (hf : hypersurface f)
    (x : M) (e : Frame M x) : Matrix.PosDef (inducedGram f x e)⁻¹ :=
  inverseGram_posDef_at x (hf.2.2.2 x) e

/-- On a compact time segment the entire moving image is compact. -/
lemma compact_track {F : ℝ → M → Ambient m} (h : closedMCF I F)
    (hs : Icc a b ⊆ I) :
    IsCompact ((fun z : ℝ × M => (z.1, F z.1 z.2)) '' (Icc a b ×ˢ univ)) := by
  let := h.1.1
  exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (continuousOn_fst.prodMk (h.2.2.2.1.continuousOn.mono (prod_mono hs Subset.rfl)))

lemma closed_inclusion {F : ℝ → M → Ambient m} {G : ℝ → N → Ambient m}
    (hf : closedMCF I F) (hg : closedMCF J G) (hi : Icc a b ⊆ I) (hj : Icc a b ⊆ J) :
    IsClosed ({t | range (F t) ⊆ range (G t)} ∩ Icc a b) := by
  let K := (fun z : ℝ × N => (z.1, G z.1 z.2)) '' (Icc a b ×ˢ univ)
  have hk : IsClosed K := (compact_track hg hj).isClosed
  let D := {t : Icc a b | ∀ x : M, (t.val, F t.val x) ∈ K}
  have hd : IsClosed D := by
    unfold D
    rw [ofPred_forall]
    refine isClosed_iInter fun x => hk.preimage (f := fun t : Icc a b => (t.val, F t.val x))
      (continuous_subtype_val.prodMk ?_)
    exact hf.2.2.2.1.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk (continuous_const (y := x))) (fun t => ⟨hi t.property, trivial⟩)
  have he : {t | range (F t) ⊆ range (G t)} ∩ Icc a b = Subtype.val '' D := by
    ext t
    constructor
    · rintro ⟨h, ht⟩
      refine ⟨⟨t, ht⟩, fun x => ?_, rfl⟩
      obtain ⟨y, hy⟩ := h (mem_range_self x)
      exact ⟨(t,y), ⟨ht,trivial⟩, Prod.ext rfl hy⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, t.property⟩
      rintro _ ⟨x,rfl⟩
      obtain ⟨⟨s,y⟩, _, he⟩ := ht x
      obtain ⟨rfl, hy⟩ := Prod.mk.inj he
      exact ⟨y,hy⟩
  rw [he]
  exact isClosed_Icc.isClosedMap_subtype_val _ hd

theorem uniqueness_of_local {F : ℝ → M → Ambient m} {G : ℝ → N → Ambient m}
    (ha : IsLeast I a) (ha' : IsLeast J a) (hf : closedMCF I F) (hg : closedMCF J G)
    (h0 : range (F a) = range (G a))
    (restart : ∀ s t, s < t → Icc s t ⊆ I ∩ J → range (F s) = range (G s) →
      ∀ᶠ u in 𝓝[>] s, range (F u) = range (G u)) :
    ∀ t ∈ I ∩ J, range (F t) = range (G t) := by
  intro t ht
  have hi := hf.2.1.out ha.1 ht.1
  have hj := hg.2.1.out ha'.1 ht.2
  have hc : IsClosed ({s | range (F s) = range (G s)} ∩ Icc a t) := by
    convert (closed_inclusion hf hg hi hj).inter (closed_inclusion hg hf hj hi) using 1
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, Set.Subset.antisymm_iff]
    tauto
  apply hc.Icc_subset_of_forall_mem_nhdsWithin h0 _ (right_mem_Icc.mpr (ha.2 ht.1))
  rintro s ⟨hs,hst⟩
  exact restart s t hst.2 ((Icc_subset_Icc_left hst.1).trans (subset_inter hi hj)) hs

open Parabolic.Systems

theorem principal_positive {f : M → Ambient m} (hf : hypersurface f)
    (x : M) (e : Frame M x) :
    Positive (M := M) (fun i j => (inducedGram f x e)⁻¹ i j) := by
  have h := inverseGram_posDef hf x e
  constructor
  · intro i j
    simpa using (congrFun (congrFun h.1 j) i)
  · intro ξ hξ
    have hh := h.dotProduct_mulVec_pos hξ
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum] at hh
    simpa only [quad, mul_comm, mul_left_comm, mul_assoc] using hh

/-- In a local normal frame, once the second derivatives of the graph
are split, only the first-jet remainder receives an angle denominator. -/
theorem graph_speed_iff {f : M → Ambient m} (x : M) (ν₀ ν : Ambient m)
    (ut : ℝ) (U B : Fin M.dim → Fin M.dim → ℝ)
    (ha : 0 < ⟪ν₀,ν⟫_ℝ)
    (hs : ∀ i j, flowSecondForm f x ν (Geometry.basis x i) (Geometry.basis x j) =
      ⟪ν₀,ν⟫_ℝ * U i j + B i j) :
    ⟪ut • ν₀, ν⟫_ℝ = scalarMean f x ν ↔
    ut = (∑ i, ∑ j, (inducedGram f x (Geometry.basis x))⁻¹ i j * U i j) +
      (∑ i, ∑ j, (inducedGram f x (Geometry.basis x))⁻¹ i j * B i j) / ⟪ν₀,ν⟫_ℝ := by
  rw [real_inner_smul_left]
  conv_rhs => rw [← mul_left_inj' ha.ne', add_mul, div_mul_cancel₀ _ ha.ne']
  unfold scalarMean
  dsimp only
  simp_rw [hs, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  simp only [mul_comm, mul_assoc, mul_left_comm]

lemma scalarMean_zero_dim {f : M → Ambient 0} (hf : hypersurface f) (x : M)
    (ν : Ambient 0) : scalarMean f x ν = 0 := by
  have : IsEmpty (Fin M.dim) := by rw [hf.1]; infer_instance
  simp [scalarMean]

lemma meanVector_zero_dim {f : M → Ambient 0} (hf : hypersurface f) (x : M) :
    meanVector f x = 0 := by
  unfold meanVector
  split
  · rw [scalarMean_zero_dim hf, zero_smul]
  · rfl

theorem stationary_zero_dim {F : ℝ → M → Ambient 0} (h : smoothMCF I F)
    (ha : a ∈ I) (hb : b ∈ I) : F a = F b := by
  funext x
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Ambient 0) ∞ (fun t => F t x) I :=
    h.2.2.1.comp (f := fun t => (t,x))
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun t ht => ⟨ht,trivial⟩)
  refine (convex_iff_ordConnected.mpr h.1).is_const_of_fderivWithin_eq_zero
    (hc.contDiffOn.differentiableOn (by simp)) ?_ ha hb
  intro t ht
  obtain ⟨hf,hs⟩ := h.2.2.2 t ht
  obtain ⟨X,hX,_⟩ := correction hf x _ (hs x)
  have : Subsingleton (Tangent M x) := finrank_zero_iff.mp ((tangent_rank x).trans hf.1)
  rw [Subsingleton.elim X 0, meanVector_zero_dim hf] at hX
  simp only [differential, map_zero] at hX
  change derivWithin (fun s => F s x) I t + (0 : Ambient 0) = 0 at hX
  rw [add_zero] at hX
  rw [← norm_eq_zero, ← norm_derivWithin_eq_norm_fderivWithin, hX, norm_zero]

theorem shortTime_zero_dim (f : M → Ambient 0) (h : Closed M) (hf : hypersurface f)
    (he : Topology.IsEmbedding f) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ ∃ F : ℝ → M → Ambient 0, F a = f ∧ closedMCF (Icc a b) F ∧
      (∀ t ∈ Icc a b, Topology.IsEmbedding (F t)) ∧ normalParametrization (Icc a b) F := by
  have hab := lt_add_one a
  refine ⟨a+1, hab, fun _ => f, rfl,
    ⟨h, inferInstance, ⟨a, left_mem_Icc.mpr hab.le, a+1, right_mem_Icc.mpr hab.le, hab.ne⟩, ?_, ?_⟩, fun _ _ => he, ?_⟩
  · exact (hf.2.2.1.comp contMDiff_snd).contMDiffOn
  · intro t ht
    refine ⟨hf, fun x ν _ => ?_⟩
    simp [scalarMean_zero_dim hf]
  · intro t ht x
    rw [meanVector_zero_dim hf]
    exact (hasDerivAt_const t (f x)).hasDerivWithinAt

theorem uniqueness_zero_dim {F : ℝ → M → Ambient 0} {G : ℝ → N → Ambient 0}
    (ha : a ∈ I) (ha' : a ∈ J) (hf : smoothMCF I F) (hg : smoothMCF J G)
    (h0 : range (F a) = range (G a)) : ∀ t ∈ I ∩ J, range (F t) = range (G t) := by
  intro t ht
  rw [stationary_zero_dim hf ht.1 ha, stationary_zero_dim hg ht.2 ha', h0]

open Geometry IndexGeometry.GEO12.Pullback

set_option maxHeartbeats 600000 in
lemma moving_derivative {F : ℝ → M → Ambient m} (hf : smoothMCF I F) {t : ℝ}
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) {c : ℝ → M}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) M.model c I t) :
    derivWithin (fun s => F s (c s)) I t = derivWithin (fun s => F s (c t)) I t +
      differential (F t) (c t) (velocity c I t) := by
  have hm := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu
  have hi : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id I t :=
    mdifferentiableAt_id.mdifferentiableWithinAt
  have hk : MDifferentiableWithinAt 𝓘(ℝ, ℝ) M.model (fun _ => c t) I t :=
    mdifferentiableAt_const.mdifferentiableWithinAt
  let D := mfderivWithin (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m)
    (Function.uncurry F) (I ×ˢ univ) (t,c t)
  have hD := hf.2.2.1.mdifferentiableOn (by simp) (t,c t) ⟨ht,trivial⟩
  have h1 := mfderivWithin_comp t (f := fun s => (id s,c s)) hD
    (hi.prodMk hc) (fun s hs => ⟨hs,trivial⟩) hm
  have h2 := mfderivWithin_comp t (f := fun s => (id s,c t)) hD
    (hi.prodMk hk) (fun s hs => ⟨hs,trivial⟩) hm
  have hi' : MDifferentiableWithinAt M.model M.model id univ (c t) :=
    mdifferentiableAt_id.mdifferentiableWithinAt
  have hk' : MDifferentiableWithinAt M.model 𝓘(ℝ, ℝ) (fun _ => t) univ (c t) :=
    mdifferentiableAt_const.mdifferentiableWithinAt
  have h3 := mfderivWithin_comp (c t) (f := fun y => (t,id y)) hD
    (hk'.prodMk hi') (fun y _ => ⟨ht,trivial⟩) (uniqueMDiffWithinAt_univ M.model)
  rw [mfderivWithin_prodMk hi hc hm, mfderivWithin_id hm, mfderivWithin_eq_fderivWithin] at h1
  rw [mfderivWithin_prodMk hi hk hm, mfderivWithin_id hm, mfderivWithin_const,
    mfderivWithin_eq_fderivWithin] at h2
  rw [mfderivWithin_prodMk hk' hi' (uniqueMDiffWithinAt_univ M.model),
    mfderivWithin_id (uniqueMDiffWithinAt_univ M.model), mfderivWithin_const,
    mfderivWithin_univ] at h3
  have e1 : derivWithin (fun s => F s (c s)) I t = D (1, velocity c I t) :=
    DFunLike.congr_fun h1 (1 : ℝ)
  have e2 : derivWithin (fun s => F s (c t)) I t = D (1,0) :=
    DFunLike.congr_fun h2 (1 : ℝ)
  have e3 : differential (F t) (c t) (velocity c I t) = D (0,velocity c I t) :=
    DFunLike.congr_fun h3 (velocity c I t)
  rw [e1,e2,e3]
  exact (congrArg D (show ((1, velocity c I t) : ℝ × Tangent M (c t)) =
    (1,0) + (0,velocity c I t) by simp)).trans (map_add D _ _)

/-- Pointwise canonical, with arbitrary zero extension off the strip. -/
def cancellingField {F : ℝ → M → Ambient m} (hf : smoothMCF I F) :
    ℝ → TangentField M := by
  classical
  exact fun t x => if ht : t ∈ I then
    (correction (hf.2.2.2 t ht).1 x _ ((hf.2.2.2 t ht).2 x)).exists.choose else 0

lemma cancellingField_eq {F : ℝ → M → Ambient m} (hf : smoothMCF I F)
    {t : ℝ} (ht : t ∈ I) (x : M) :
    derivWithin (fun s => F s x) I t + differential (F t) x (cancellingField hf t x) =
      meanVector (F t) x := by
  unfold cancellingField
  rw [dite_eq_left ht]
  exact (correction (hf.2.2.2 t ht).1 x _ ((hf.2.2.2 t ht).2 x)).exists.choose_spec

/-- Integrate the correction and compute the full derivative in the
original geometric coordinates, including both endpoints. -/
theorem integrate_correction {F : ℝ → M → Ambient m} (hab : a < b)
    (hf : closedMCF (Icc a b) F)
    (hX : SmoothFieldOnStrip (Icc a b) (cancellingField hf.2)) :
    ∃ φ : ℝ → Auto M, Generates (Icc a b) (cancellingField hf.2) φ ∧
      (∀ x : M, φ a x = x) ∧ Family (Icc a b) (fun t => (φ t).symm) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
        (fun z : ℝ × M => F z.1 (φ z.1 z.2)) (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∀ x : M, HasDerivWithinAt (fun s => F s (φ s x))
        (meanVector (F t) (φ t x)) (Icc a b) t := by
  obtain ⟨φ,hφ,ha,hi⟩ := Pullback.existence M hf.1.2 a b hab _
    hX (.inl hf.1.1) a (left_mem_Icc.mpr hab.le)
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
      (fun z : ℝ × M => F z.1 (φ z.1 z.2)) (Icc a b ×ˢ univ) :=
    hf.2.2.2.1.comp (f := fun z : ℝ × M => (z.1,φ z.1 z.2))
      (contMDiff_fst.contMDiffOn.prodMk hφ.1) (fun z hz => ⟨hz.1,trivial⟩)
  refine ⟨φ,hφ,ha,hi,hs,?_⟩
  intro t ht x
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (fun s => φ s x) (Icc a b) :=
    hφ.1.comp (f := fun s => (s,x)) (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun s h => ⟨h,trivial⟩)
  have hd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Ambient m) ∞ (fun s => F s (φ s x)) (Icc a b) :=
    hs.comp (f := fun s => (s,x)) (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun s h => ⟨h,trivial⟩)
  have he := moving_derivative hf.2 ht (uniqueDiffOn_Icc hab t ht)
    (hc.mdifferentiableOn (by simp) t ht)
  rw [hφ.2 t ht x, cancellingField_eq hf.2 ht] at he
  rw [← he]
  exact (hd.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt

lemma meanVector_orthogonal (f : M → Ambient m) (x : M) (v : Tangent M x) :
    ⟪differential f x v, meanVector f x⟫_ℝ = 0 := by
  unfold meanVector
  split
  · rename_i hn
    rw [real_inner_smul_right, hn.choose_spec.2 v, mul_zero]
  · exact inner_zero_right _

/-- The tangent correction is smooth up to both ends of a closed time interval. -/
theorem smooth_cancellingField {F : ℝ → M → Ambient m} (hab : a < b)
    (hf : closedMCF (Icc a b) F) :
    SmoothFieldOnStrip (Icc a b) (cancellingField hf.2) := by
  apply StripCorrection.smooth_correction hab hf
  intro t ht x v
  rw [cancellingField_eq hf.2 ht]
  exact meanVector_orthogonal _ _ _

/-- This expression involves only first derivatives in space and time
and is independent of any choice of local unit normal. -/
theorem cancellingField_coordinates {F : ℝ → M → Ambient m} (hf : smoothMCF I F)
    {t : ℝ} (ht : t ∈ I) (x : M) (e : Frame M x) :
    e.equivFun (cancellingField hf t x) =
      ((inducedGram (F t) x e)⁻¹).mulVec (fun i =>
        -⟪differential (F t) x (e i), derivWithin (fun s => F s x) I t⟫_ℝ) := by
  let L : Tangent M x →ₗ[ℝ] Ambient m := (mfderiv M.model 𝓘(ℝ, Ambient m) (F t) x).toLinearMap
  let X := cancellingField hf t x
  let := (Matrix.isUnit_nonsing_inv_iff.mp (inverseGram_posDef (hf.2.2.2 t ht).1 x e).isUnit).invertible
  symm
  apply Matrix.inv_mulVec_eq_vec
  funext i
  have hz := meanVector_orthogonal (F t) x (e i)
  rw [← cancellingField_eq hf ht x, inner_add_right] at hz
  refine (neg_eq_of_add_eq_zero_right hz).trans ?_
  change ⟪L (e i), L X⟫_ℝ = ∑ j, ⟪L (e i), L (e j)⟫_ℝ * e.equivFun X j
  conv_lhs => rw [← e.sum_equivFun X]
  rw [map_sum, inner_sum]
  simp only [map_smul, real_inner_smul_right, mul_comm]

open Transport.Native

section Invariance
variable {f : M → Ambient m} {x : M} {ν : Ambient m}

/-- Differentiate a Euclidean-valued map along a field. -/
def alongField (f : M → Ambient m) (X : TangentField M) (y : M) :=
  differential f y (X y)

lemma alongField_diff (hf : ContMDiffAt M.model 𝓘(ℝ, Ambient m) ∞ f x) {X : TangentField M} (hX : DiffField x X) :
    MDifferentiableAt M.model 𝓘(ℝ, Ambient m) (alongField f X) x := by
  have ht := hf.contMDiffAt_tangentMap
    (X := (⟨x, X x⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace (Ambient m) 𝓘(ℝ, Ambient m)
    (n := ∞)).mdifferentiable (by simp) _).comp x
      ((ht.mdifferentiableAt (by simp)).comp x hX)

def normalDerivative (f : M → Ambient m) (x : M) (ν : Ambient m)
    (v : Tangent M x) (X : TangentField M) : ℝ :=
  ⟪mvfderiv M.model (alongField f X) x v, ν⟫_ℝ

theorem normalDerivative_tensorial (hf : ContMDiffAt M.model 𝓘(ℝ, Ambient m) ∞ f x) (hn : unitNormal f x ν)
    (v : Tangent M x) :
    TensorialAt M.model (Model M) (V := Tangent M) (normalDerivative f x ν v) x where
  smul := by
    intro a X ha hX
    have he : alongField f (a • X) = a • alongField f X := by
      funext y
      exact map_smul (mvfderiv M.model f y) (a y) (X y)
    unfold normalDerivative
    rw [he, mvfderiv_smul ha (alongField_diff hf hX)]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left,
      show ⟪alongField f X x, ν⟫_ℝ = 0 from hn.2 _, mul_zero, add_zero, smul_eq_mul]
  add := by
    intro X Y hX hY
    have he : alongField f (X + Y) = alongField f X + alongField f Y := by
      funext y
      exact map_add (mvfderiv M.model f y) (X y) (Y y)
    unfold normalDerivative
    rw [he, mvfderiv_add (alongField_diff hf hX) (alongField_diff hf hY),
      add_apply, inner_add_left]

lemma normalDerivative_eq (hf : ContMDiffAt M.model 𝓘(ℝ, Ambient m) ∞ f x) (hn : unitNormal f x ν)
    (v : Tangent M x) {X : TangentField M} (hX : DiffField x X) :
    normalDerivative f x ν v X = flowSecondForm f x ν v (X x) :=
  (normalDerivative_tensorial hf hn v).pointwise hX
    (TensorCalculus.diff_extend (X x)) (extend_self x _).symm

def secondRight (hf : ContMDiffAt M.model 𝓘(ℝ, Ambient m) ∞ f x) (hn : unitNormal f x ν) (v : Tangent M x) :=
  TensorialAt.mkHom _ x (normalDerivative_tensorial hf hn v)

lemma secondRight_apply (hf : ContMDiffAt M.model 𝓘(ℝ, Ambient m) ∞ f x) (hn : unitNormal f x ν)
    (v w : Tangent M x) : secondRight hf hn v w = flowSecondForm f x ν v w := by
  have h := TensorialAt.mkHom_apply (normalDerivative_tensorial hf hn v)
    (TensorCalculus.diff_extend w)
  rw [extend_self] at h
  exact h


def dPush (φ : Diffeomorph N.model M.model N M ∞) (y : N) :=
  φ.mfderivToContinuousLinearEquiv (by simp) y

lemma differential_comp (hf : hypersurface f) (φ : Diffeomorph N.model M.model N M ∞) (x : N) (v : Tangent N x) :
    differential (f ∘ φ) x v = differential f (φ x) (dPush φ x v) :=
  mfderiv_comp_apply x (hf.2.2.1.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _) v

lemma hypersurface_comp (hf : hypersurface f) (φ : Auto M) : hypersurface (f ∘ φ) := by
  refine ⟨hf.1,hf.2.1,hf.2.2.1.comp φ.contMDiff,?_⟩
  intro y v w h
  rw [differential_comp hf, differential_comp hf] at h
  exact (push φ y).injective (hf.2.2.2 _ h)

lemma unitNormal_comp {x : N} (hf : hypersurface f) (φ : Diffeomorph N.model M.model N M ∞) :
    unitNormal (f ∘ φ) x ν ↔ unitNormal f (φ x) ν := by
  unfold unitNormal
  simp_rw [differential_comp hf]
  refine and_congr_right fun _ => ⟨?_, fun h v => h _⟩
  intro h v
  obtain ⟨w, rfl⟩ := (dPush φ x).surjective v
  exact h w

open VectorField

lemma along_pullback (hf : hypersurface f) (φ : Diffeomorph N.model M.model N M ∞) (X : TangentField M) :
    alongField (f ∘ φ) (mpullback N.model M.model φ X) = alongField f X ∘ φ := by
  funext y
  unfold alongField
  rw [differential_comp hf, mpullback_apply]
  exact congrArg (differential f (φ y))
    ((φ.isInvertible_mfderiv (x := y) (by simp)).inverse_apply_eq.mp rfl).symm

theorem secondForm_comp {x : N} (hf : hypersurface f) (φ : Diffeomorph N.model M.model N M ∞) (hn : unitNormal f (φ x) ν)
    (v w : Tangent N x) :
    flowSecondForm (f ∘ φ) x ν v w =
      flowSecondForm f (φ x) ν (dPush φ x v) (dPush φ x w) := by
  let X := extend (φ x) (dPush φ x w)
  have hX : DiffField (φ x) X := TensorCalculus.diff_extend _
  have hY : DiffField x (mpullback N.model M.model φ X) :=
    hX.mpullback_vectorField φ.contMDiff.contMDiffAt
      (φ.isInvertible_mfderiv (x := x) (by simp)) (by simp)
  have hw : mpullback N.model M.model φ X x = w := by
    rw [mpullback_apply, (φ.isInvertible_mfderiv (x := x) (by simp)).inverse_apply_eq]
    exact extend_self _ _
  have he := normalDerivative_eq (hf.2.2.1.comp φ.contMDiff).contMDiffAt ((unitNormal_comp hf φ).mpr hn) v hY
  rw [hw] at he
  rw [← he]
  unfold normalDerivative
  rw [along_pullback hf]
  exact congrArg (fun z : Ambient m => ⟪z,ν⟫_ℝ)
    (mfderiv_comp_apply x (alongField_diff hf.2.2.1.contMDiffAt hX) (φ.mdifferentiable (by simp) x) v)


def dualFrame (f : M → Ambient m) (x : M) (e : Frame M x) (i : Fin M.dim) : Tangent M x :=
  ∑ j, (inducedGram f x e)⁻¹ i j • e j

lemma dualFrame_coord (hf : Function.Injective (differential f x)) (e : Frame M x) (v : Tangent M x)
    (i : Fin M.dim) :
    ⟪differential f x (dualFrame f x e i), differential f x v⟫_ℝ = e.equivFun v i := by
  let L := mvfderiv M.model f x
  let G := inducedGram f x e
  let := (Matrix.isUnit_nonsing_inv_iff.mp (inverseGram_posDef_at x hf e).isUnit).invertible
  have he : (fun j => ⟪L (e j), L v⟫_ℝ) = G.mulVec (e.equivFun v) := by
    funext j
    change ⟪L (e j), L v⟫_ℝ = ∑ k, ⟪L (e j), L (e k)⟫_ℝ * e.equivFun v k
    conv_lhs => rw [← e.sum_equivFun v]
    rw [map_sum, inner_sum]
    simp only [map_smul, real_inner_smul_right, mul_comm]
  change ⟪L (∑ j, G⁻¹ i j • e j), L v⟫_ℝ = _
  rw [map_sum, sum_inner]
  simp only [map_smul, real_inner_smul_left]
  exact congrFun (Matrix.inv_mulVec_eq_vec he) i

lemma dualFrame_decomp (hf : Function.Injective (differential f x)) (e : Frame M x) (v : Tangent M x) :
    ∑ j, ⟪differential f x (e j), differential f x v⟫_ℝ • dualFrame f x e j = v := by
  unfold dualFrame
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (e.sum_equivFun v)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, ← dualFrame_coord hf]
  congr 1
  let L := mvfderiv M.model f x
  change _ = ⟪L (∑ j, (inducedGram f x e)⁻¹ i j • e j), L v⟫_ℝ
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (inducedGram f x e)⁻¹ j i = (inducedGram f x e)⁻¹ i j :=
    (inverseGram_posDef_at x hf e).isHermitian.apply i j
  rw [map_smul, real_inner_smul_left, hs, mul_comm]
  rfl


lemma trace_dual (hf : ContMDiffAt M.model 𝓘(ℝ, Ambient m) ∞ f x) (hn : unitNormal f x ν) (e : Frame M x) :
    (∑ i, ∑ j, (inducedGram f x e)⁻¹ i j * flowSecondForm f x ν (e i) (e j)) =
      ∑ i, flowSecondForm f x ν (e i) (dualFrame f x e i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← secondRight_apply hf hn, dualFrame, map_sum]
  simp only [map_smul, smul_eq_mul, secondRight_apply]

lemma trace_frame (hi : Function.Injective (differential f x)) (hf : ContMDiffAt M.model 𝓘(ℝ, Ambient m) ∞ f x) (hn : unitNormal f x ν) (e : Frame M x) :
    (∑ i, ∑ j, (inducedGram f x e)⁻¹ i j * flowSecondForm f x ν (e i) (e j)) =
      scalarMean f x ν := by
  unfold scalarMean
  dsimp only
  rw [trace_dual hf hn, trace_dual hf hn]
  let b := basis x
  have h (i : Fin M.dim) :
      flowSecondForm f x ν (e i) (dualFrame f x e i) =
      ∑ j, e.equivFun (b j) i * flowSecondForm f x ν (e i) (dualFrame f x b j) := by
    rw [← secondRight_apply hf hn]
    conv_lhs => rw [← dualFrame_decomp hi b (dualFrame f x e i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, real_inner_comm, dualFrame_coord hi, smul_eq_mul, secondRight_apply]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let D := mvfderiv M.model (alongField f (extend x (dualFrame f x b j))) x
  change (∑ i, e.equivFun (b j) i * ⟪D (e i),ν⟫_ℝ) = ⟪D (b j),ν⟫_ℝ
  conv_rhs => rw [← e.sum_equivFun (b j)]
  rw [map_sum, sum_inner]
  simp only [map_smul, real_inner_smul_left]

lemma trace_reindex {V : Type} [AddCommGroup V] [Module ℝ V] {n k : ℕ}
    (h : n = k) (e : Module.Basis (Fin n) ℝ V) (g B : V → V → ℝ) :
    (∑ i, ∑ j, (Matrix.of fun i j => g (e i) (e j))⁻¹ i j * B (e i) (e j)) =
    let b := e.reindex (finCongr h)
    ∑ i, ∑ j, (Matrix.of fun i j => g (b i) (b j))⁻¹ i j * B (b i) (b j) := by
  subst k
  simp [Module.Basis.reindex_apply]

theorem scalarMean_change {x : N} (hf : hypersurface f)
    (φ : Diffeomorph N.model M.model N M ∞) (hd : N.dim = M.dim)
    (hn : unitNormal f (φ x) ν) :
    scalarMean (f ∘ φ) x ν = scalarMean f (φ x) ν := by
  let e := (basis x).map (dPush φ x).toLinearEquiv
  rw [← trace_frame (hf.2.2.2 _) hf.2.2.1.contMDiffAt hn (e.reindex (finCongr hd))]
  unfold scalarMean inducedGram
  dsimp only
  simp_rw [differential_comp hf, secondForm_comp hf φ hn]
  exact trace_reindex hd e (fun u v => ⟪differential f (φ x) u,differential f (φ x) v⟫_ℝ)
    (flowSecondForm f (φ x) ν)

theorem scalarMean_comp (hf : hypersurface f) (φ : Auto M) (hn : unitNormal f (φ x) ν) :
    scalarMean (f ∘ φ) x ν = scalarMean f (φ x) ν :=
  scalarMean_change hf φ rfl hn

theorem meanVector_comp (hf : hypersurface f) (φ : Auto M) (x : M) :
    meanVector (f ∘ φ) x = meanVector f (φ x) := by
  classical
  have hp : unitNormal (f ∘ φ) x = unitNormal f (φ x) :=
    funext fun _ => propext (unitNormal_comp hf φ)
  have hn := exists_unitNormal hf (φ x)
  unfold meanVector
  simp only [hp, dite_eq_left hn, scalarMean_comp hf φ hn.choose_spec]

lemma pairing_meanVector {F : ℝ → M → Ambient m} (hf : smoothMCF I F) {t : ℝ}
    (ht : t ∈ I) (hn : unitNormal (F t) x ν) :
    ⟪meanVector (F t) x,ν⟫_ℝ = scalarMean (F t) x ν := by
  rw [← cancellingField_eq hf ht x, inner_add_left, hn.2, add_zero]
  exact (hf.2.2.2 t ht).2 x ν hn

/-- A geometric solution with a strip-smooth correction admits a normal
parametrization with the same initial map and the same images. -/
theorem normalGauge {F : ℝ → M → Ambient m} (hab : a < b)
    (hf : closedMCF (Icc a b) F)
    (hX : SmoothFieldOnStrip (Icc a b) (cancellingField hf.2)) :
    ∃ φ : ℝ → Auto M, Family (Icc a b) φ ∧ (∀ x : M, φ a x = x) ∧
      closedMCF (Icc a b) (fun t => F t ∘ φ t) ∧
      normalParametrization (Icc a b) (fun t => F t ∘ φ t) := by
  obtain ⟨φ,hφ,h0,_,hs,hd⟩ := integrate_correction hab hf hX
  refine ⟨φ,hφ.1,h0,⟨hf.1,hf.2.1,hf.2.2.1,hs,?_⟩,?_⟩
  · intro t ht
    have h := (hf.2.2.2.2 t ht).1
    refine ⟨hypersurface_comp h (φ t),?_⟩
    intro y μ hn
    have hm := (unitNormal_comp h (φ t)).mp hn
    change ⟪derivWithin (fun s => F s (φ s y)) (Icc a b) t, μ⟫_ℝ =
      scalarMean (F t ∘ φ t) y μ
    rw [(hd t ht y).derivWithin (uniqueDiffOn_Icc hab t ht), scalarMean_comp h _ hm]
    exact pairing_meanVector hf.2 ht hm
  · intro t ht y
    dsimp only
    rw [meanVector_comp (hf.2.2.2.2 t ht).1]
    exact hd t ht y

theorem normalSolution {F : ℝ → M → Ambient m} (hab : a < b)
    (hf : closedMCF (Icc a b) F) (he : ∀ t ∈ Icc a b, Topology.IsEmbedding (F t))
    (hX : SmoothFieldOnStrip (Icc a b) (cancellingField hf.2)) :
    ∃ G : ℝ → M → Ambient m, G a = F a ∧ closedMCF (Icc a b) G ∧
      (∀ t ∈ Icc a b, Topology.IsEmbedding (G t)) ∧ normalParametrization (Icc a b) G ∧
      ∀ t, range (G t) = range (F t) := by
  obtain ⟨φ,_,h0,hg,hn⟩ := normalGauge hab hf hX
  refine ⟨fun t => F t ∘ φ t, funext fun y => congrArg (F a) (h0 y), hg,
    fun t ht => (he t ht).comp (φ t).toHomeomorph.isEmbedding, hn, ?_⟩
  exact fun t => (φ t).surjective.range_comp _


lemma alongField_smooth (hf : hypersurface f) {U : Set M} (ho : IsOpen U)
    {X : TangentField M} (hX : VectorFieldOn M U X) :
    ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (alongField f X) U := by
  intro y hy
  have ht := hf.2.2.1.contMDiffAt.contMDiffAt_tangentMap
    (X := (⟨y, X y⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace (Ambient m) 𝓘(ℝ, Ambient m)
    (n := ∞)).contMDiffAt.comp y (ht.comp y
      (hX.contMDiffAt (ho.mem_nhds hy)))).contMDiffWithinAt

lemma inner_smooth {U : Set M} {g h : M → Ambient m}
    (hg : ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ g U)
    (hh : ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ h U) :
    ScalarOn M U (fun y => ⟪g y,h y⟫_ℝ) :=
  (contDiff_inner (𝕜 := ℝ) (E := Ambient m) (n := ∞)).contMDiff.comp_contMDiffOn
    (hg.prodMk_space hh)

def inducedMetric (hf : hypersurface f) : RiemannianMetric M where
  g y := (innerₗ (Ambient m)).compl₁₂ (mvfderiv M.model f y).toLinearMap
    (mvfderiv M.model f y).toLinearMap
  symm y v w := real_inner_comm (differential f y w) (differential f y v)
  positive y v hv := by
    have h : differential f y v ≠ 0 := by
      intro he
      exact hv (hf.2.2.2 y (he.trans (map_zero (mvfderiv M.model f y)).symm))
    exact real_inner_self_pos.mpr h
  smooth _ ho _ _ hX hY := inner_smooth (alongField_smooth hf ho hX) (alongField_smooth hf ho hY)

def tangentPart (hf : hypersurface f) (z : Ambient m) : TangentField M :=
  fun y => sharp (inducedMetric hf) y ((innerₗ (Ambient m) z).comp
    (mvfderiv M.model f y).toLinearMap)

lemma tangentPart_pair (hf : hypersurface f) (z : Ambient m) (y : M) (v : Tangent M y) :
    (inducedMetric hf).g y v (tangentPart hf z y) = ⟪z,differential f y v⟫_ℝ :=
  TensorCalculus.metricDual M (inducedMetric hf) y ((innerₗ (Ambient m) z).comp
    (mvfderiv M.model f y).toLinearMap) v

lemma tangentPart_smooth (hf : hypersurface f) (z : Ambient m) :
    VectorFieldOn M univ (tangentPart hf z) := by
  apply TensorCalculus.smooth_of_metric (inducedMetric hf) isOpen_univ
  intro B ho _ Z hZ
  simp_rw [tangentPart_pair]
  exact inner_smooth contMDiffOn_const (alongField_smooth hf ho hZ)

def normalPart (hf : hypersurface f) (z : Ambient m) (y : M) : Ambient m :=
  z - alongField f (tangentPart hf z) y

lemma normalPart_smooth (hf : hypersurface f) (z : Ambient m) :
    ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ (normalPart hf z) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_const.sub (alongField_smooth hf isOpen_univ (tangentPart_smooth hf z))

lemma normalPart_orthogonal (hf : hypersurface f) (z : Ambient m) (y : M) (v : Tangent M y) :
    ⟪differential f y v, normalPart hf z y⟫_ℝ = 0 := by
  rw [normalPart, inner_sub_right, sub_eq_zero, real_inner_comm]
  exact (tangentPart_pair hf z y v).symm

lemma normalPart_self (hf : hypersurface f) (hn : unitNormal f x ν) :
    normalPart hf ν x = ν := by
  have he : tangentPart hf ν x = 0 := by
    apply metric_ext (inducedMetric hf)
    intro i
    rw [tangentPart_pair, real_inner_comm, hn.2, map_zero]
  unfold normalPart alongField
  rw [he, show differential f x 0 = 0 from map_zero (mvfderiv M.model f x), sub_zero]


def normalPatch (hf : hypersurface f) (a : M) : Set M :=
  {y | normalPart hf (exists_unitNormal hf a).choose y ≠ 0}

lemma normalPatch_open (hf : hypersurface f) (a : M) : IsOpen (normalPatch hf a) :=
  isOpen_ne_fun (normalPart_smooth hf _).continuous continuous_const

lemma normalPatch_mem (hf : hypersurface f) (a : M) : a ∈ normalPatch hf a := by
  have hn := (exists_unitNormal hf a).choose_spec
  change normalPart hf _ a ≠ 0
  rw [normalPart_self hf hn]
  exact norm_ne_zero_iff.mp (hn.1.trans_ne one_ne_zero)

/-- Values off the patch are pointwise unit normals, so coordinates are
linear equivalences on every fiber as required by SmoothBundle. -/
def localNormal (hf : hypersurface f) (a y : M) : Ambient m := by
  classical
  let w := normalPart hf (exists_unitNormal hf a).choose y
  exact if y ∈ normalPatch hf a then ‖w‖⁻¹ • w else (exists_unitNormal hf y).choose

lemma localNormal_unit (hf : hypersurface f) (a y : M) :
    unitNormal f y (localNormal hf a y) := by
  unfold localNormal
  dsimp only
  split
  · rename_i hy
    have h : normalPart hf (exists_unitNormal hf a).choose y ≠ 0 := hy
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    · intro v
      rw [real_inner_smul_right, normalPart_orthogonal, mul_zero]
  · exact (exists_unitNormal hf y).choose_spec

lemma localNormal_smooth (hf : hypersurface f) (a : M) :
    ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (localNormal hf a) (normalPatch hf a) := by
  let w := normalPart hf (exists_unitNormal hf a).choose
  have hw : ContMDiff M.model 𝓘(ℝ, Ambient m) ∞ w := normalPart_smooth hf _
  have hn : ScalarOn M (normalPatch hf a) (fun y => ‖w y‖) := by
    intro y hy
    exact (((contDiffAt_norm ℝ (n := ∞) (show w y ≠ 0 from hy)).contMDiffAt).comp y
      (hw y)).contMDiffWithinAt
  apply ((hn.inv₀ fun y hy => norm_ne_zero_iff.mpr hy).smul hw.contMDiffOn).congr
  intro y hy
  simp only [localNormal, ite_eq_left hy, w]
  rfl


abbrev normalSpace (f : M → Ambient m) (y : M) : Submodule ℝ (Ambient m) :=
  (LinearMap.range (mvfderiv M.model f y).toLinearMap)ᗮ

lemma normal_mem (hn : unitNormal f x ν) : ν ∈ normalSpace f x := by
  rintro _ ⟨v,rfl⟩
  exact hn.2 v

lemma normal_reconstruct (hf : hypersurface f) (hn : unitNormal f x ν)
    (u : normalSpace f x) : ⟪ν,u.val⟫_ℝ • ν = u.val := by
  have hd : finrank ℝ (normalSpace f x) = 1 :=
    orthogonal_line (mvfderiv M.model f x).toLinearMap (hf.2.2.2 x) ((tangent_rank x).trans hf.1)
  have hne : ν ≠ 0 := norm_ne_zero_iff.mp (hn.1.trans_ne one_ne_zero)
  have hu := (le_of_eq (eq_span_singleton_of_mem_of_finrank_eq_one hd (normal_mem hn) hne)) u.property
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hu
  rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hn.1]
  simp

def normalCoord (hf : hypersurface f) (a y : M) :
    normalSpace f y ≃ₗ[ℝ] (Fin 1 → ℝ) where
  toFun u _ := ⟪localNormal hf a y,u.val⟫_ℝ
  invFun v := ⟨v 0 • localNormal hf a y,
    (normalSpace f y).smul_mem _ (normal_mem (localNormal_unit hf a y))⟩
  map_add' u v := by
    funext i
    exact inner_add_right _ u.val v.val
  map_smul' c u := by
    funext i
    exact real_inner_smul_right _ _ _
  left_inv u := Subtype.ext (normal_reconstruct hf (localNormal_unit hf a y) u)
  right_inv v := by
    funext i
    change ⟪localNormal hf a y,v 0 • localNormal hf a y⟫_ℝ = v i
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, (localNormal_unit hf a y).1,
      Subsingleton.elim i 0]
    simp

def normalBundle (hf : hypersurface f) : SmoothBundle M ℝ where
  rank := 1
  fiber y := normalSpace f y
  patch := normalPatch hf
  opened := normalPatch_open hf
  covers := normalPatch_mem hf
  coord := normalCoord hf
  transition a b v i := by
    have ha := (localNormal_smooth hf a).mono (inter_subset_left (t := normalPatch hf b))
    have hb := (localNormal_smooth hf b).mono (inter_subset_right (s := normalPatch hf a))
    have hc : ScalarOn M (normalPatch hf a ∩ normalPatch hf b) (fun _ => v 0) := contMDiffOn_const
    exact inner_smooth ha (hc.smul hb)

theorem section_iff (hf : hypersurface f) {U : Set M} (ho : IsOpen U)
    (s : ∀ y, normalSpace f y) :
    (normalBundle hf).SectionOn U s ↔
      ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (fun y => (s y).val) U := by
  constructor
  · intro h y hy
    have hn := (localNormal_smooth hf y).mono (inter_subset_right (s := U))
    have hh : ScalarOn M (U ∩ normalPatch hf y) (fun z => ⟪localNormal hf y z,(s z).val⟫_ℝ) :=
      h y (0 : Fin 1)
    have he : (fun z => ⟪localNormal hf y z,(s z).val⟫_ℝ • localNormal hf y z) =
        (fun z => (s z).val) := funext fun z => normal_reconstruct hf (localNormal_unit hf y z) _
    rw [← he]
    exact ((hh.smul hn).contMDiffAt ((ho.inter (normalPatch_open hf y)).mem_nhds
      ⟨hy,normalPatch_mem hf y⟩)).contMDiffWithinAt
  · intro h a i
    exact inner_smooth ((localNormal_smooth hf a).mono inter_subset_right)
      (h.mono inter_subset_left)


abbrev NormalSection (f : M → Ambient m) := ∀ y, normalSpace f y

def readNormal (s : NormalSection f) (y : M) : Ambient m := (s y).val

def normalD (s : NormalSection f) (y : M) : Tangent M y →ₗ[ℝ] normalSpace f y :=
  (normalSpace f y).orthogonalProjectionOnto.toLinearMap.comp
    (mvfderiv M.model (readNormal s) y).toLinearMap

lemma normalD_coord (hf : hypersurface f) (s : NormalSection f) (a y : M)
    (v : Tangent M y) (i : Fin 1) :
    normalCoord hf a y (normalD s y v) i =
      ⟪localNormal hf a y,differential (readNormal s) y v⟫_ℝ := by
  let u : normalSpace f y := ⟨localNormal hf a y,normal_mem (localNormal_unit hf a y)⟩
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u
    (differential (readNormal s) y v)

lemma normalD_smooth (hf : hypersurface f) {U : Set M} (ho : IsOpen U)
    (s : NormalSection f) (X : TangentField M)
    (hs : (normalBundle hf).SectionOn U s) (hX : VectorFieldOn M U X) :
    (normalBundle hf).SectionOn U (fun y => normalD s y (X y)) := by
  have hd : ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (alongField (readNormal s) X) U := by
    intro y hy
    have h : ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (readNormal s) U :=
      (section_iff hf ho s).mp hs
    have ht := (h.contMDiffAt (ho.mem_nhds hy)).contMDiffAt_tangentMap
      (X := (⟨y, X y⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
    exact ((contMDiff_snd_tangentBundle_modelSpace (Ambient m) 𝓘(ℝ, Ambient m)
      (n := ∞)).contMDiffAt.comp y (ht.comp y
        (hX.contMDiffAt (ho.mem_nhds hy)))).contMDiffWithinAt
  intro a i
  change Fin 1 at i
  change ScalarOn M (U ∩ normalPatch hf a) (fun y => normalCoord hf a y (normalD s y (X y)) i)
  simp_rw [normalD_coord]
  exact inner_smooth ((localNormal_smooth hf a).mono inter_subset_right)
    (hd.mono inter_subset_left)


lemma readNormal_diff (hf : hypersurface f) {U : Set M} (ho : IsOpen U)
    {s : NormalSection f} (hs : (normalBundle hf).SectionOn U s) (hx : x ∈ U) :
    MDifferentiableAt M.model 𝓘(ℝ, Ambient m) (readNormal s) x :=
  (((section_iff hf ho s).mp hs).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)

def normalConnection (hf : hypersurface f) : (normalBundle hf).Connection where
  D s y := {
    toFun := normalD (f := f) s y
    map_add' := fun u v => map_add (normalD s y) u v
    map_smul' := fun r v => map_smul (normalD s y) r v }
  smooth := fun _ ho s X hs hX => normalD_smooth hf ho s X hs hX
  locality := by
    intro U ho s t _ _ h y hy
    have he : readNormal (f := f) s =ᶠ[𝓝 y] readNormal t := by
      filter_upwards [ho.mem_nhds hy] with z hz
      unfold readNormal
      rw [h z hz]
    apply LinearMap.ext
    intro v
    exact congrArg (normalSpace f y).orthogonalProjectionOnto
      (DFunLike.congr_fun (he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, Ambient m))) v)
  add := by
    intro U ho s t hs ht y hy
    apply LinearMap.ext
    intro v
    let P := (normalSpace f y).orthogonalProjectionOnto
    change P (mvfderiv M.model (readNormal (f := f) s + readNormal t) y v) =
      P (mvfderiv M.model (readNormal s) y v) + P (mvfderiv M.model (readNormal t) y v)
    rw [mvfderiv_add (readNormal_diff hf ho hs hy) (readNormal_diff hf ho ht hy)]
    exact map_add P _ _
  leibniz := by
    intro U ho a s ha hs y hy v
    let P := (normalSpace f y).orthogonalProjectionOnto
    let u : normalSpace f y := s y
    change P (mvfderiv M.model (a • readNormal (f := f) s) y v) =
      mvfderiv M.model a y v • u + a y • P (mvfderiv M.model (readNormal s) y v)
    rw [mvfderiv_smul ((ha.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))
      (readNormal_diff hf ho hs hy)]
    change P (a y • mvfderiv M.model (readNormal (f := f) s) y v +
      mvfderiv M.model a y v • u.val) = _
    have hu : P u.val = u := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u
    rw [map_add, map_smul, map_smul, hu]
    exact add_comm _ _

def normalBackground (hM : Closed M) (hf : hypersurface f) :
    Background (normalBundle hf) where
  closed := hM
  metric := inducedMetric hf
  conn := normalConnection hf
  atlas := (Sobolev.Scale.partition_exists hM (normalBundle hf)).some


lemma localNormal_parallel (hf : hypersurface f) (a : M) (hx : x ∈ normalPatch hf a)
    (v : Tangent M x) :
    ⟪localNormal hf a x, differential (localNormal hf a) x v⟫_ℝ = 0 := by
  let n := localNormal hf a
  let q : Ambient m → ℝ := fun z => ‖z‖ ^ 2
  have hn : MDifferentiableAt M.model 𝓘(ℝ, Ambient m) n x :=
    ((localNormal_smooth hf a).contMDiffAt ((normalPatch_open hf a).mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ, Ambient m) 𝓘(ℝ, ℝ) q (n x) :=
    (hasStrictFDerivAt_norm_sq (n x)).hasFDerivAt.differentiableAt.mdifferentiableAt
  have he : q ∘ n = fun _ => (1 : ℝ) := by
    funext y
    change ‖localNormal hf a y‖ ^ 2 = 1
    rw [(localNormal_unit hf a y).1, one_pow]
  have h := mfderiv_comp_apply x hq hn v
  rw [he, mfderiv_const, mfderiv_eq_fderiv] at h
  unfold q at h
  rw [fderiv_norm_sq_apply] at h
  change (0 : ℝ) = (2 : ℕ) • ⟪n x, differential n x v⟫_ℝ at h
  rw [two_smul] at h
  change ⟪n x, differential n x v⟫_ℝ = 0
  linarith

def height (hf : hypersurface f) (a : M) (s : NormalSection f) (y : M) : ℝ :=
  ⟪localNormal hf a y,readNormal s y⟫_ℝ

lemma normal_expansion (hf : hypersurface f) (a : M) (s : NormalSection f) :
    readNormal s = height hf a s • localNormal hf a :=
  funext fun y => (normal_reconstruct hf (localNormal_unit hf a y) (s y)).symm

lemma height_smooth (hf : hypersurface f) (a : M) {s : NormalSection f} {U : Set M}
    (hs : (normalBundle hf).SectionOn U s) :
    ScalarOn M (U ∩ normalPatch hf a) (height hf a s) := hs a (0 : Fin 1)

lemma normalD_height (hf : hypersurface f) (a : M) {s : NormalSection f} {U : Set M}
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U ∩ normalPatch hf a) (v : Tangent M x) :
    ⟪localNormal hf a x,(normalD s x v).val⟫_ℝ = d (height hf a s) x v := by
  have hu := ((height_smooth hf a hs).contMDiffAt
    ((ho.inter (normalPatch_open hf a)).mem_nhds hx)).mdifferentiableAt (by simp)
  have hn := ((localNormal_smooth hf a).contMDiffAt
    ((normalPatch_open hf a).mem_nhds hx.2)).mdifferentiableAt (by simp)
  change normalCoord hf a x (normalD s x v) 0 = _
  rw [normalD_coord, normal_expansion hf a s]
  change ⟪localNormal hf a x, mvfderiv M.model (height hf a s • localNormal hf a) x v⟫_ℝ = _
  rw [mvfderiv_smul hu hn]
  change ⟪localNormal hf a x, height hf a s x • differential (localNormal hf a) x v +
    d (height hf a s) x v • localNormal hf a x⟫_ℝ = _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    localNormal_parallel hf a hx.2, real_inner_self_eq_norm_sq, (localNormal_unit hf a x).1]
  simp


def graph (f : M → Ambient m) (s : NormalSection f) (y : M) : Ambient m :=
  f y + readNormal s y

lemma graph_smooth (hf : hypersurface f) {s : NormalSection f} {U : Set M} (ho : IsOpen U)
    (hs : (normalBundle hf).SectionOn U s) :
    ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (graph f s) U :=
  hf.2.2.1.contMDiffOn.add ((section_iff hf ho s).mp hs)

lemma graph_deriv (hf : hypersurface f) (a : M) {s : NormalSection f} {U : Set M}
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U ∩ normalPatch hf a) (v : Tangent M x) :
    differential (graph f s) x v = differential f x v +
      (height hf a s x • differential (localNormal hf a) x v +
        d (height hf a s) x v • localNormal hf a x) := by
  have hu := ((height_smooth hf a hs).contMDiffAt
    ((ho.inter (normalPatch_open hf a)).mem_nhds hx)).mdifferentiableAt (by simp)
  have hn := ((localNormal_smooth hf a).contMDiffAt
    ((normalPatch_open hf a).mem_nhds hx.2)).mdifferentiableAt (by simp)
  change mvfderiv M.model (f + readNormal s) x v = _
  rw [mvfderiv_add (hf.2.2.1.mdifferentiable (by simp) x) (readNormal_diff hf ho hs hx.1),
    normal_expansion hf a s, mvfderiv_smul hu hn]
  rfl

lemma smooth_along {U : Set M} (ho : IsOpen U)
    (hg : ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ f U)
    {Y : TangentField M} (hY : VectorFieldOn M U Y) :
    ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (alongField f Y) U := by
  intro y hy
  have ht := (hg.contMDiffAt (ho.mem_nhds hy)).contMDiffAt_tangentMap
    (X := (⟨y, Y y⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace (Ambient m) 𝓘(ℝ, Ambient m)
    (n := ∞)).contMDiffAt.comp y (ht.comp y
      (hY.contMDiffAt (ho.mem_nhds hy)))).contMDiffWithinAt

/-- All terms other than the second derivative of the scalar height. -/
def graphLower (f n : M → Ambient m) (Y : TangentField M) (x : M) (v : Tangent M x)
    (u p q : ℝ) : Ambient m :=
  differential (alongField f Y) x v +
    (u • differential (alongField n Y) x v + p • differential n x (Y x) +
      q • differential n x v)

set_option maxHeartbeats 600000 in
theorem graph_second (hf : hypersurface f) (a : M) {s : NormalSection f} {U : Set M}
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U ∩ normalPatch hf a) {Y : TangentField M} (hY : VectorFieldOn M U Y)
    (v : Tangent M x) :
    let u := height hf a s
    let n := localNormal hf a
    differential (alongField (graph f s) Y) x v =
      graphLower f n Y x v (u x) (d u x v) (d u x (Y x)) +
      d (fun y => d u y (Y y)) x v • n x := by
  intro u n
  let q := fun y => d u y (Y y)
  have hV := ho.inter (normalPatch_open hf a)
  have hmem := hV.mem_nhds hx
  have hY' := hY.mono (inter_subset_left (t := normalPatch hf a))
  have hu : ScalarOn M (U ∩ normalPatch hf a) u := height_smooth hf a hs
  have hn : ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ n (U ∩ normalPatch hf a) :=
    (localNormal_smooth hf a).mono inter_subset_right
  have hq : ScalarOn M (U ∩ normalPatch hf a) q := directional_smooth hV hu hY'
  have hdu := (hu.contMDiffAt hmem).mdifferentiableAt (by simp)
  have hdq := (hq.contMDiffAt hmem).mdifferentiableAt (by simp)
  have hdn := (hn.contMDiffAt hmem).mdifferentiableAt (by simp)
  have hdf := ((alongField_smooth hf ho hY).contMDiffAt (ho.mem_nhds hx.1)).mdifferentiableAt
    (by simp)
  have hdY := ((smooth_along hV hn hY').contMDiffAt hmem).mdifferentiableAt (by simp)
  have he : alongField (graph f s) Y =ᶠ[𝓝 x]
      alongField f Y + (u • alongField n Y + q • n) := by
    filter_upwards [hmem] with y hy
    exact graph_deriv hf a ho hs hy (Y y)
  have he' : mvfderiv M.model (alongField (graph f s) Y) x =
      mvfderiv M.model (alongField f Y + (u • alongField n Y + q • n)) x :=
    he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, Ambient m))
  change mvfderiv M.model (alongField (graph f s) Y) x v = _
  rw [he', mvfderiv_add hdf ((hdu.smul hdY).add (hdq.smul hdn)),
    mvfderiv_add (hdu.smul hdY) (hdq.smul hdn), mvfderiv_smul hdu hdY, mvfderiv_smul hdq hdn]
  change differential (alongField f Y) x v +
    (u x • differential (alongField n Y) x v + d u x v • differential n x (Y x) +
      (q x • differential n x v + d q x v • n x)) = _
  unfold graphLower
  simp only [add_assoc]
  rfl


open Parabolic.Reference

lemma first_height (hM : Closed M) (hf : hypersurface f) (a : M)
    {s : NormalSection f} {U : Set M} (ho : IsOpen U)
    (hs : (normalBundle hf).SectionOn U s) (hx : x ∈ U ∩ normalPatch hf a)
    (v : Tangent M x) :
    (normalBundle hf).coord a x (first (normalConnection hf) s x v) (0 : Fin 1) =
      d (height hf a s) x v := by
  have h := first_cov (normalBackground hM hf) ho hx.1 hs v
  change first (normalConnection hf) s x v = normalD s x v at h
  rw [h]
  exact normalD_height hf a ho hs hx v

set_option maxHeartbeats 500000 in
lemma second_height (hM : Closed M) (hf : hypersurface f) (a : M)
    {s : NormalSection f} {U : Set M} (ho : IsOpen U)
    (hs : (normalBundle hf).SectionOn U s) (hx : x ∈ U)
    (hp : U ⊆ Sobolev.patch (normalBundle hf) a) (i j : Ix M) :
    let u := height hf a s
    (normalBundle hf).coord a x
        (second (inducedMetric hf) (normalConnection hf) a s x i j) (0 : Fin 1) =
      d (fun y => d u y (axis a y j)) x (axis a x i) -
        d u x (leviCivita (inducedMetric hf) (coordField a j) x (axis a x i)) := by
  intro u
  have hy : VectorFieldOn M U (coordField a j) :=
    (extend_smooth a (basis a j)).mono fun _ h => (hp h).1
  let t : NormalSection f := fun y => normalD s y (axis a y j)
  have ht : (normalBundle hf).SectionOn U t := normalD_smooth hf ho s _ hs hy
  have he : height hf a t =ᶠ[𝓝 x] fun y => d u y (axis a y j) := by
    filter_upwards [ho.mem_nhds hx] with y h
    exact normalD_height hf a ho hs ⟨h,(hp h).2⟩ _
  have hd : d (height hf a t) x (axis a x i) =
      d (fun y => d u y (axis a y j)) x (axis a x i) :=
    DFunLike.congr_fun (he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, ℝ))) _
  have hc := cov_second (normalBackground hM hf) ho hx hs hy (axis a x i)
  change first (normalConnection hf) (fun y => first (normalConnection hf) s y (axis a y j))
    x (axis a x i) = normalD t x (axis a x i) at hc
  unfold second
  rw [map_sub]
  have hc' := congrArg (fun w : normalSpace f x => ⟪localNormal hf a x,w.val⟫_ℝ) hc
  have ha := hc'.trans ((normalD_height hf a ho ht ⟨hx,(hp hx).2⟩ _).trans hd)
  have hb := first_height hM hf a ho hs ⟨hx,(hp hx).2⟩
    (leviCivita (inducedMetric hf) (coordField a j) x (axis a x i))
  exact congrArg₂ (fun r q : ℝ => r - q) ha hb


open Sobolev
abbrev NormalJet (hf : hypersurface f) := Jet (normalBundle hf)

def jetBase (hf : hypersurface f) (a : M) (z : NormalJet hf) :=
  (chart a).symm z.1

def jetColumn (hf : hypersurface f) (a : M) (z : NormalJet hf) (i : Ix M) : Ambient m :=
  let y := jetBase hf a z
  let n := localNormal hf a
  differential f y (axis a y i) +
    (z.2.2.1 (0 : Fin 1) • differential n y (axis a y i) +
      z.2.2.2 i (0 : Fin 1) • n y)

def jetRemainder (hf : hypersurface f) (a : M) (z : NormalJet hf) (i j : Ix M) : Ambient m :=
  let y := jetBase hf a z
  let n := localNormal hf a
  let p := fun k => z.2.2.2 k (0 : Fin 1)
  let γ := leviCivita (inducedMetric hf) (coordField a j) y (axis a y i)
  graphLower f n (coordField a j) y (axis a y i) (z.2.2.1 (0 : Fin 1)) (p i) (p j) +
    (∑ k, components a y γ k * p k) • n y

lemma jetColumn_eq (hM : Closed M) (hf : hypersurface f) (a : M)
    {s : NormalSection f} {U : Set M} (ho : IsOpen U)
    (hs : (normalBundle hf).SectionOn U s) (hx : x ∈ U)
    (hp : x ∈ patch (normalBundle hf) a) (t : ℝ) (i : Ix M) :
    jetColumn hf a (jet (normalConnection hf) a t s x) i =
      differential (graph f s) x (axis a x i) := by
  unfold jetColumn jetBase jet
  dsimp only
  rw [(chart a).left_inv hp.1, first_height hM hf a ho hs ⟨hx,hp.2⟩]
  exact (graph_deriv hf a ho hs ⟨hx,hp.2⟩ _).symm

lemma d_components (a : M) (hx : x ∈ (chart a).source) (g : M → ℝ) (v : Tangent M x) :
    ∑ k, components a x v k * d g x (axis a x k) = d g x v := by
  let L := mvfderiv M.model g x
  change (∑ k, components a x v k * L (axis a x k)) = L v
  conv_rhs => rw [← Localization.Bundle.MetricFormula.lift_components hx v]
  unfold Localization.Bundle.MetricFormula.lift
  simp only [map_sum, map_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
theorem graph_second_jet (hM : Closed M) (hf : hypersurface f) (a : M)
    {s : NormalSection f} {U : Set M} (ho : IsOpen U)
    (hs : (normalBundle hf).SectionOn U s) (hx : x ∈ U)
    (hp : U ⊆ patch (normalBundle hf) a) (t : ℝ) (i j : Ix M) :
    differential (alongField (graph f s) (coordField a j)) x (axis a x i) =
      jetRemainder hf a (jet (normalConnection hf) a t s x) i j +
      (normalBundle hf).coord a x
        (second (inducedMetric hf) (normalConnection hf) a s x i j) (0 : Fin 1) •
          localNormal hf a x := by
  have hy : VectorFieldOn M U (coordField a j) :=
    (extend_smooth a (basis a j)).mono fun _ h => (hp h).1
  have ha : x ∈ U ∩ normalPatch hf a := ⟨hx,(hp hx).2⟩
  rw [graph_second hf a ho hs ha hy, second_height hM hf a ho hs hx hp]
  unfold jetRemainder jetBase jet
  dsimp only
  rw [(chart a).left_inv (hp hx).1]
  simp_rw [first_height hM hf a ho hs ha]
  rw [d_components a (hp hx).1, add_assoc, ← add_smul, add_sub_cancel]
  rfl


/-- Project the original local normal away from the candidate tangent
columns. Its pairing with the original normal is the squared cosine. -/
def transverse (P : Ix M → Ambient m) (n : Ambient m) : Ambient m :=
  n - ∑ i, ((Matrix.gram ℝ P)⁻¹).mulVec (fun j => ⟪P j,n⟫_ℝ) i • P i

lemma transverse_orthogonal {P : Ix M → Ambient m} (n : Ambient m)
    (hd : (Matrix.gram ℝ P).det ≠ 0) (k : Ix M) :
    ⟪P k, transverse (M := M) P n⟫_ℝ = 0 := by
  unfold transverse
  rw [inner_sub_right, inner_sum, sub_eq_zero]
  have he := congrFun (Matrix.mulVec_mulVec (fun j => ⟪P j,n⟫_ℝ)
      (Matrix.gram ℝ P) (Matrix.gram ℝ P)⁻¹) k
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec] at he
  refine he.symm.trans ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.gram_apply, real_inner_smul_right, mul_comm]

lemma transverse_angle (P : Ix M → Ambient m) (n : Ambient m)
    (hd : (Matrix.gram ℝ P).det ≠ 0) :
    ⟪n, transverse (M := M) P n⟫_ℝ = ‖transverse (M := M) P n‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; unfold transverse
  rw [inner_sub_left, sum_inner]
  simp only [real_inner_smul_left, transverse_orthogonal (M := M) n hd, mul_zero,
    Finset.sum_const_zero, sub_zero]

def jetTransverse (hf : hypersurface f) (a : M) (z : NormalJet hf) :=
  transverse (M := M) (jetColumn hf a z) (localNormal hf a (jetBase hf a z))

def graphSystem (hf : hypersurface f) : QuasilinearData (normalBundle hf) where
  allowed a := {z | z.1 ∈ domain (normalBundle hf) a univ ∧
    (Matrix.gram ℝ (jetColumn hf a z)).det ≠ 0 ∧ jetTransverse hf a z ≠ 0}
  A a z i j := (Matrix.gram ℝ (jetColumn hf a z))⁻¹ i j
  B a z _ := ∑ i, ∑ j, (Matrix.gram ℝ (jetColumn hf a z))⁻¹ i j *
    (⟪jetRemainder hf a z i j, jetTransverse hf a z⟫_ℝ / ‖jetTransverse hf a z‖ ^ 2)

lemma graphSystem_positive (hf : hypersurface f) (a : M) (z : NormalJet hf)
    (hz : z ∈ (graphSystem hf).allowed a) :
    Positive (M := M) ((graphSystem hf).A a z) := by
  have h := ((Matrix.posSemidef_gram ℝ (jetColumn hf a z)).posDef_iff_det_ne_zero.mpr hz.2.1).inv
  constructor
  · intro i j
    simpa [graphSystem] using (congrFun (congrFun h.1 j) i)
  · intro ξ hξ
    have hh := h.dotProduct_mulVec_pos hξ
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum] at hh
    simpa only [graphSystem, quad, mul_comm, mul_left_comm, mul_assoc] using hh

lemma zero_section (hf : hypersurface f) :
    (normalBundle hf).SectionOn univ (0 : NormalSection f) := by
  apply (section_iff hf isOpen_univ _).mpr
  exact contMDiffOn_const (c := (0 : Ambient m))

lemma zero_admissible (hM : Closed M) (hf : hypersurface f) (t : ℝ) :
    admissible (normalBackground hM hf) (graphSystem hf) t 0 := by
  intro y
  let z := jet (normalConnection hf) y t (0 : NormalSection f) y
  have hp : y ∈ patch (normalBundle hf) y :=
    ⟨mem_extChartAt_source y,normalPatch_mem hf y⟩
  have hg : graph f 0 = f := by
    funext w
    exact add_zero (f w)
  have hc (i : Ix M) : jetColumn hf y z i = differential f y (basis y i) := by
    rw [jetColumn_eq hM hf y isOpen_univ (zero_section hf) (mem_univ y) hp, hg]
    unfold axis coordField
    rw [extend_self]
  have he : Matrix.gram ℝ (jetColumn hf y z) = inducedGram f y (basis y) := by
    ext i j
    rw [Matrix.gram_apply, hc, hc]
    rfl
  refine ⟨⟨y,⟨hp,mem_univ y⟩,rfl⟩,?_,?_⟩
  · change (Matrix.gram ℝ (jetColumn hf y z)).det ≠ 0
    rw [he]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_nonsing_inv_iff.mp (inverseGram_posDef hf y (basis y)).isUnit))
  · change jetTransverse hf y z ≠ 0
    have hy : jetBase hf y z = y := (chart y).left_inv hp.1
    have hn := localNormal_unit hf y y
    have hzero : (fun j => ⟪jetColumn hf y z j,localNormal hf y y⟫_ℝ) = 0 := by
      funext j
      rw [hc]
      exact hn.2 _
    unfold jetTransverse transverse
    rw [hy,hzero,Matrix.mulVec_zero]
    simpa using norm_ne_zero_iff.mp (hn.1.trans_ne one_ne_zero)


open Localization.Charts

section JetSmooth
variable {hf : hypersurface f} {a : M} {z : NormalJet hf}

lemma jet_eval (hM : Closed M) (hz : z.1 ∈ domain (normalBundle hf) a univ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V}
    (hg : ContMDiffOn M.model 𝓘(ℝ, V) ∞ g (patch (normalBundle hf) a)) :
    ContDiffAt ℝ ∞ (fun w : NormalJet hf => g (jetBase hf a w)) z := by
  have hc : ContDiffOn ℝ ∞ (g ∘ (chart a).symm) (domain (normalBundle hf) a univ) :=
    (hg.comp ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
      (fun _ h => (domain_target h).1)) (fun _ h => (domain_target h).2)).contDiffOn
  exact (hc.contDiffAt ((domain_open hM a).mem_nhds hz)).comp z contDiffAt_fst

lemma jetValue_smooth (hf : hypersurface f) (z : NormalJet hf) :
    ContDiffAt ℝ ∞ (fun w : NormalJet hf => w.2.2.1 (0 : Fin 1)) z := by
  have h : ContDiff ℝ ∞ (fun w : NormalJet hf => w.2.2.1) := contDiff_snd.snd.fst
  exact ((contDiff_apply ℝ _ _).comp h).contDiffAt

lemma jetSlope_smooth (hf : hypersurface f) (z : NormalJet hf) (i : Ix M) :
    ContDiffAt ℝ ∞ (fun w : NormalJet hf => w.2.2.2 i (0 : Fin 1)) z := by
  have h : ContDiff ℝ ∞ (fun w : NormalJet hf => w.2.2.2) := contDiff_snd.snd.snd
  exact ((contDiff_apply ℝ _ _).comp ((contDiff_apply ℝ _ i).comp h)).contDiffAt

lemma patch_open (hf : hypersurface f) (a : M) : IsOpen (patch (normalBundle hf) a) :=
  (isOpen_extChartAt_source a).inter (normalPatch_open hf a)

lemma patch_field (hf : hypersurface f) (a : M) (i : Ix M) :
    VectorFieldOn M (patch (normalBundle hf) a) (coordField a i) :=
  (extend_smooth a (basis a i)).mono inter_subset_left

lemma jetColumn_smooth (hM : Closed M) (hz : z.1 ∈ domain (normalBundle hf) a univ)
    (i : Ix M) : ContDiffAt ℝ ∞ (fun w => jetColumn hf a w i) z := by
  have ho := patch_open hf a
  have hi := patch_field hf a i
  have hn := (localNormal_smooth hf a).mono (inter_subset_right (s := (chart a).source))
  exact (jet_eval hM hz (alongField_smooth hf ho hi)).add
    (((jetValue_smooth hf z).smul (jet_eval hM hz (smooth_along ho hn hi))).add
      ((jetSlope_smooth hf z i).smul (jet_eval hM hz hn)))

set_option maxHeartbeats 600000 in
lemma jetRemainder_smooth (hM : Closed M) (hz : z.1 ∈ domain (normalBundle hf) a univ)
    (i j : Ix M) : ContDiffAt ℝ ∞ (fun w => jetRemainder hf a w i j) z := by
  have ho := patch_open hf a
  have hi := patch_field hf a i
  have hj := patch_field hf a j
  have hn := (localNormal_smooth hf a).mono (inter_subset_right (s := (chart a).source))
  have hc := TensorCalculus.nabla_smooth (inducedMetric hf) ho hi hj
  have hd (k : Ix M) := jet_eval hM hz
    (TensorCalculus.coframe_smooth (x := a) k _ ho inter_subset_left _ hc)
  have hu := jetValue_smooth hf z
  have hp := jetSlope_smooth hf z
  have hdn := smooth_along ho hn hj
  have h0 := jet_eval hM hz (smooth_along ho (alongField_smooth hf ho hj) hi)
  have h1 := hu.smul (jet_eval hM hz (smooth_along ho hdn hi))
  have h2 := (hp i).smul (jet_eval hM hz hdn)
  have h3 := (hp j).smul (jet_eval hM hz (smooth_along ho hn hi))
  exact (h0.add ((h1.add h2).add h3)).add
    ((ContDiffAt.sum (s := Finset.univ) fun k _ => (hd k).mul (hp k)).smul (jet_eval hM hz hn))

end JetSmooth

section JetRegularity
open scoped Matrix.Norms.Operator
variable {hf : hypersurface f} {a : M} {z : NormalJet hf}

lemma jetGram_smooth (hM : Closed M) (hz : z.1 ∈ domain (normalBundle hf) a univ) :
    ContDiffAt ℝ ∞ (fun w => Matrix.gram ℝ (jetColumn hf a w)) z := by
  let L : (Ix M → Ix M → ℝ) →L[ℝ] Matrix (Ix M) (Ix M) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have h : ContDiffAt ℝ ∞ (fun w i j => ⟪jetColumn hf a w i, jetColumn hf a w j⟫_ℝ) z :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (jetColumn_smooth hM hz i).inner ℝ (jetColumn_smooth hM hz j)
  exact L.contDiff.contDiffAt.comp z h

lemma jetInverse_smooth (hM : Closed M) (hz : z.1 ∈ domain (normalBundle hf) a univ)
    (hd : (Matrix.gram ℝ (jetColumn hf a z)).det ≠ 0) (i j : Ix M) :
    ContDiffAt ℝ ∞ (fun w => (Matrix.gram ℝ (jetColumn hf a w))⁻¹ i j) z := by
  let R : Matrix (Ix M) (Ix M) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (Matrix.gram ℝ (jetColumn hf a z)) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have he := R.contDiff.contDiffAt.comp z (ContDiffAt.comp (g := Ring.inverse)
    (f := fun w => Matrix.gram ℝ (jetColumn hf a w)) z hinv (jetGram_smooth hM hz))
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact he

lemma jetTransverse_smooth (hM : Closed M) (hz : z.1 ∈ domain (normalBundle hf) a univ)
    (hd : (Matrix.gram ℝ (jetColumn hf a z)).det ≠ 0) :
    ContDiffAt ℝ ∞ (jetTransverse hf a) z := by
  have hn := jet_eval hM hz ((localNormal_smooth hf a).mono inter_subset_right)
  have hp := jetColumn_smooth hM hz
  unfold jetTransverse transverse Matrix.mulVec dotProduct
  exact hn.sub (ContDiffAt.sum (s := Finset.univ) fun i _ => (ContDiffAt.sum (s := Finset.univ)
    fun j _ => (jetInverse_smooth hM hz hd i j).mul ((hp j).inner ℝ hn)).smul (hp i))

lemma graphSystem_open (hM : Closed M) (hf : hypersurface f) (a : M) :
    IsOpen ((graphSystem hf).allowed a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have h₁ := continuousAt_fst.preimage_mem_nhds ((domain_open hM a).mem_nhds hw.1)
  have h₂ := (jetGram_smooth hM hw.1).continuousAt
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw.2.1)
  have h₃ := (jetTransverse_smooth hM hw.1 hw.2.1).continuousAt.eventually_ne hw.2.2
  filter_upwards [h₁,h₂.preimage_mem_nhds (Units.isOpen.mem_nhds hu),h₃] with y hy hy' hy''
  exact ⟨hy,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hy'),hy''⟩

lemma graphSystem_A (hM : Closed M) (hf : hypersurface f) (a : M) :
    ContDiffOn ℝ ∞ ((graphSystem hf).A a) ((graphSystem hf).allowed a) := by
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => fun w hw =>
    (jetInverse_smooth hM hw.1 hw.2.1 i j).contDiffWithinAt

lemma graphSystem_B (hM : Closed M) (hf : hypersurface f) (a : M) :
    ContDiffOn ℝ ∞ ((graphSystem hf).B a) ((graphSystem hf).allowed a) := by
  refine contDiffOn_pi.mpr fun k w hw => ContDiffAt.contDiffWithinAt ?_
  have ht := jetTransverse_smooth hM hw.1 hw.2.1
  have hne : ‖jetTransverse hf a w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw.2.2)
  exact ContDiffAt.sum (s := Finset.univ) fun i _ => ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (jetInverse_smooth hM hw.1 hw.2.1 i j).mul
      (((jetRemainder_smooth hM hw.1 i j).inner ℝ ht).div (ht.norm_sq ℝ) hne)

end JetRegularity


section Descent
variable {g : M → Ambient m} {a : M} {s : NormalSection f} {U : Set M}

lemma gram_det_iff (g : M → Ambient m) (y : M) (e : Frame M y) :
    (inducedGram g y e).det ≠ 0 ↔ Function.Injective (differential g y) := by
  let L := mvfderiv M.model g y
  constructor
  · intro hd
    have he : (Matrix.gram ℝ (L ∘ e)).det ≠ 0 := hd
    have h := Matrix.linearIndependent_of_det_gram_ne_zero he
    rw [Fintype.linearIndependent_iff] at h
    change Function.Injective L
    intro u v huv
    have hz : L (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have hc : ∑ i, e.equivFun (u-v) i • (L ∘ e) i = 0 := by
      simp only [Function.comp_apply, ← map_smul, ← map_sum, e.sum_equivFun, hz]
    apply sub_eq_zero.mp
    rw [← e.sum_equivFun (u-v)]
    simp only [h _ hc,zero_smul,Finset.sum_const_zero]
  · intro hi
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_nonsing_inv_iff.mp (inverseGram_posDef_at y hi e).isUnit))

lemma jetGram_eq (hM : Closed M) (hf : hypersurface f)
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U) (hp : x ∈ patch (normalBundle hf) a) (t : ℝ) :
    Matrix.gram ℝ (jetColumn hf a (jet (normalConnection hf) a t s x)) =
      inducedGram (graph f s) x (chartBasis a x) := by
  ext i j
  rw [Matrix.gram_apply, jetColumn_eq hM hf a ho hs hx hp, jetColumn_eq hM hf a ho hs hx hp]
  unfold axis
  rw [HeatCoordinateConnection.coord_eq a i x hp.1, HeatCoordinateConnection.coord_eq a j x hp.1]
  rfl

lemma transverse_pair {P : Ix M → Ambient m} {n w : Ambient m}
    (hw : ∀ i, ⟪P i,w⟫_ℝ = 0) :
    ⟪transverse (M := M) P n,w⟫_ℝ = ⟪n,w⟫_ℝ := by
  rw [transverse, inner_sub_left, sum_inner]
  simp only [real_inner_smul_left, hw, mul_zero, Finset.sum_const_zero, sub_zero]

lemma jetTransverse_normal (hM : Closed M) (hf : hypersurface f)
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U) (hp : x ∈ patch (normalBundle hf) a) (t : ℝ)
    (hd : (Matrix.gram ℝ (jetColumn hf a (jet (normalConnection hf) a t s x))).det ≠ 0) :
    jetTransverse hf a (jet (normalConnection hf) a t s x) ∈ normalSpace (graph f s) x := by
  let z := jet (normalConnection hf) a t s x
  let w := jetTransverse hf a z
  have hh (i : Ix M) : ⟪differential (graph f s) x (chartBasis a x i),w⟫_ℝ = 0 := by
    rw [← HeatCoordinateConnection.coord_eq a i x hp.1]
    change ⟪differential (graph f s) x (axis a x i),w⟫_ℝ = 0
    rw [← jetColumn_eq hM hf a ho hs hx hp t]
    exact transverse_orthogonal (M := M) _ hd i
  rintro _ ⟨v,rfl⟩
  let L := mvfderiv M.model (graph f s) x
  change ⟪L v,w⟫_ℝ = 0
  rw [← (chartBasis a x).sum_equivFun v, map_sum, sum_inner]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,real_inner_smul_left]; exact mul_eq_zero_of_right _ (hh i)



def graphRegular (f g : M → Ambient m) (x : M) : Prop :=
  Function.Injective (differential g x) ∧
  ∃ ν, unitNormal g x ν ∧ Function.Injective (fun u : normalSpace f x => ⟪u.val,ν⟫_ℝ)

lemma graphJet_pair (hM : Closed M) (hf : hypersurface f)
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U) (hp : x ∈ patch (normalBundle hf) a) (t : ℝ)
    (hn : unitNormal (graph f s) x ν) :
    ⟪jetTransverse hf a (jet (normalConnection hf) a t s x),ν⟫_ℝ =
      ⟪localNormal hf a x,ν⟫_ℝ := by
  have hy : jetBase hf a (jet (normalConnection hf) a t s x) = x := (chart a).left_inv hp.1
  unfold jetTransverse
  rw [hy, transverse_pair]
  intro i
  rw [jetColumn_eq hM hf a ho hs hx hp]
  exact hn.2 _

lemma normal_pair_injective (hf : hypersurface f) (hn : unitNormal f x ν)
    {w : Ambient m} (h : ⟪ν,w⟫_ℝ ≠ 0) :
    Function.Injective (fun u : normalSpace f x => ⟪u.val,w⟫_ℝ) := by
  intro u v he
  change ⟪u.val,w⟫_ℝ = ⟪v.val,w⟫_ℝ at he
  apply Subtype.ext
  have hu := normal_reconstruct hf hn u
  have hv := normal_reconstruct hf hn v
  rw [← hu, ← hv, real_inner_smul_left, real_inner_smul_left] at he
  exact hu.symm.trans ((congrArg (fun r : ℝ => r • ν) (mul_right_cancel₀ h he)).trans hv)

lemma allowed_iff (hM : Closed M) (hf : hypersurface f)
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U) (hp : x ∈ patch (normalBundle hf) a) (t : ℝ) :
    jet (normalConnection hf) a t s x ∈ (graphSystem hf).allowed a ↔
      graphRegular f (graph f s) x := by
  let z := jet (normalConnection hf) a t s x
  let w := jetTransverse hf a z
  have hg : (Matrix.gram ℝ (jetColumn hf a z)).det ≠ 0 ↔
      Function.Injective (differential (graph f s) x) := by
    rw [jetGram_eq hM hf ho hs hx hp t]
    exact gram_det_iff _ _ _
  constructor
  · rintro ⟨_,hd,hw⟩
    have hn : unitNormal (graph f s) x (‖w‖⁻¹ • w) := by
      constructor
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (show w ≠ 0 from hw))]
      · intro v
        have hm : w ∈ normalSpace (graph f s) x := jetTransverse_normal hM hf ho hs hx hp t hd
        rw [real_inner_smul_right, show ⟪differential (graph f s) x v,w⟫_ℝ = 0 from
          hm _ ⟨v,rfl⟩, mul_zero]
    refine ⟨hg.mp hd,_,hn,normal_pair_injective hf (localNormal_unit hf a x) ?_⟩
    rw [← graphJet_pair hM hf ho hs hx hp t hn]
    change ⟪w,‖w‖⁻¹ • w⟫_ℝ ≠ 0
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    exact mul_ne_zero (inv_ne_zero hne) (pow_ne_zero _ hne)
  · rintro ⟨hi,μ,hμ,hinj⟩
    refine ⟨⟨x,⟨hp,mem_univ x⟩,rfl⟩,hg.mpr hi,?_⟩
    intro hw
    have he := graphJet_pair hM hf ho hs hx hp t hμ
    rw [hw,inner_zero_left] at he
    let u : normalSpace f x := ⟨localNormal hf a x,normal_mem (localNormal_unit hf a x)⟩
    have hu : u = 0 := hinj (he.symm.trans (inner_zero_left μ).symm)
    have hv : localNormal hf a x = 0 := congrArg Subtype.val hu
    exact (norm_ne_zero_iff.mp ((localNormal_unit hf a x).1.trans_ne one_ne_zero)) hv

lemma line_ratio {w : Ambient m} (hd : M.dim = m) (hi : Function.Injective (differential g x))
    (hw : w ∈ normalSpace g x) (hw' : w ≠ 0) (hn : unitNormal g x ν)
    (n r : Ambient m) (ha : ⟪n,w⟫_ℝ = ‖w‖^2) :
    (⟪r,w⟫_ℝ / ‖w‖ ^ 2) * ⟪n,ν⟫_ℝ = ⟪r,ν⟫_ℝ := by
  have hr := orthogonal_line (mvfderiv M.model g x).toLinearMap hi ((tangent_rank x).trans hd)
  have hν := (le_of_eq (eq_span_singleton_of_mem_of_finrank_eq_one hr hw hw')) (normal_mem hn)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hν
  rw [real_inner_smul_right, real_inner_smul_right, ha, mul_left_comm,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hw'))]


def chartHess (hf : hypersurface f) (a : M) (s : NormalSection f) (x : M) (i j : Ix M) :=
  (normalBundle hf).coord a x
    (second (inducedMetric hf) (normalConnection hf) a s x i j) (0 : Fin 1)

def slopeTerm (hf : hypersurface f) (a : M) (z : NormalJet hf) (i j : Ix M) :=
  ⟪jetRemainder hf a z i j,jetTransverse hf a z⟫_ℝ / ‖jetTransverse hf a z‖^2

lemma graph_quasi_coord (hM : Closed M) (hf : hypersurface f) (a : M)
    (t : ℝ) (s : NormalSection f) (x : M) :
    let z := jet (normalConnection hf) a t s x
    (normalBundle hf).coord a x
        (quasiAt (normalBackground hM hf) (graphSystem hf) a t s x) (0 : Fin 1) =
      ∑ i, ∑ j, (graphSystem hf).A a z i j *
        (chartHess hf a s x i j + slopeTerm hf a z i j) := by
  intro z
  let E := normalBundle hf
  let Q := graphSystem hf
  let k : Fin E.rank := ⟨0,show 0 < 1 from Nat.zero_lt_one⟩
  change E.coord a x (principal (inducedMetric hf) (normalConnection hf) a (Q.A a z) s x +
    (E.coord a x).symm (Q.B a z)) k = _
  rw [map_add, LinearEquiv.apply_symm_apply]
  unfold Parabolic.Systems.principal
  simp only [map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.ofReal_real_eq_id, mul_add, Finset.sum_add_distrib]
  rfl

lemma graph_quasi_term (hM : Closed M) (hf : hypersurface f)
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U) (hp : U ⊆ patch (normalBundle hf) a) (t : ℝ)
    (hz : jet (normalConnection hf) a t s x ∈ (graphSystem hf).allowed a)
    (hn : unitNormal (graph f s) x ν) (i j : Ix M) :
    (chartHess hf a s x i j + slopeTerm hf a (jet (normalConnection hf) a t s x) i j) *
      ⟪localNormal hf a x,ν⟫_ℝ =
      flowSecondForm (graph f s) x ν (chartBasis a x i) (chartBasis a x j) := by
  let z := jet (normalConnection hf) a t s x
  have hi := ((allowed_iff hM hf ho hs hx (hp hx) t).mp hz).1
  have hm := jetTransverse_normal hM hf ho hs hx (hp hx) t hz.2.1
  have hy : jetBase hf a z = x := (chart a).left_inv (hp hx).1
  have ha : ⟪localNormal hf a x,jetTransverse hf a z⟫_ℝ = ‖jetTransverse hf a z‖^2 := by
    have he := transverse_angle (M := M) (jetColumn hf a z)
      (localNormal hf a (jetBase hf a z)) hz.2.1
    change ⟪localNormal hf a (jetBase hf a z),jetTransverse hf a z⟫_ℝ = ‖jetTransverse hf a z‖^2 at he
    rw [hy] at he
    exact he
  have hb : slopeTerm hf a z i j * ⟪localNormal hf a x,ν⟫_ℝ =
      ⟪jetRemainder hf a z i j,ν⟫_ℝ :=
    line_ratio hf.1 hi hm hz.2.2 hn _ _ ha
  have hY := diff_of_smooth (patch_open hf a) (hp hx) (patch_field hf a j)
  have hg := (graph_smooth hf ho hs).contMDiffAt (ho.mem_nhds hx)
  rw [← HeatCoordinateConnection.coord_eq a i x (hp hx).1,
    ← HeatCoordinateConnection.coord_eq a j x (hp hx).1, ← normalDerivative_eq hg hn _ hY]
  change (chartHess hf a s x i j + slopeTerm hf a z i j) * _ =
    ⟪differential (alongField (graph f s) (coordField a j)) x (axis a x i),ν⟫_ℝ
  rw [add_mul, hb, graph_second_jet hM hf a ho hs hx hp t, inner_add_left,
    real_inner_smul_left, add_comm]
  rfl

def graphVelocity (hM : Closed M) (hf : hypersurface f) (a : M) (t : ℝ)
    (s : NormalSection f) (x : M) : normalSpace f x :=
  quasiAt (normalBackground hM hf) (graphSystem hf) a t s x

theorem graphVelocity_pair (hM : Closed M) (hf : hypersurface f)
    (ho : IsOpen U) (hs : (normalBundle hf).SectionOn U s)
    (hx : x ∈ U) (hp : x ∈ patch (normalBundle hf) a) (t : ℝ)
    (hz : jet (normalConnection hf) a t s x ∈ (graphSystem hf).allowed a)
    (hn : unitNormal (graph f s) x ν) :
    ⟪(graphVelocity hM hf a t s x).val,ν⟫_ℝ = scalarMean (graph f s) x ν := by
  have hi := ((allowed_iff hM hf ho hs hx hp t).mp hz).1
  have hg := (graph_smooth hf ho hs).contMDiffAt (ho.mem_nhds hx)
  have hs' : (normalBundle hf).SectionOn (U ∩ patch (normalBundle hf) a) s :=
    fun c i => (hs c i).mono fun _ h => ⟨h.1.1,h.2⟩
  have ht := graph_quasi_term hM hf (ho.inter (patch_open hf a)) hs' ⟨hx,hp⟩
    inter_subset_right t hz hn
  let w := graphVelocity hM hf a t s x
  rw [← normal_reconstruct hf (localNormal_unit hf a x) w, real_inner_smul_left,
    ← trace_frame hi hg hn (chartBasis a x)]
  change (normalBundle hf).coord a x
    (quasiAt (normalBackground hM hf) (graphSystem hf) a t s x) (0 : Fin 1) *
    ⟪localNormal hf a x,ν⟫_ℝ = _
  rw [graph_quasi_coord]
  simp only [Finset.sum_mul, mul_assoc, ht]
  have he := jetGram_eq hM hf ho hs hx hp t
  rw [← he]
  rfl

theorem graph_quasilinear (hM : Closed M) (hf : hypersurface f) :
    QuasilinearSystem (normalBackground hM hf) (graphSystem hf) := by
  refine ⟨fun a => ⟨graphSystem_open hM hf a, fun z hz =>
    ⟨hz.1, graphSystem_positive hf a z hz⟩,graphSystem_A hM hf a,graphSystem_B hM hf a⟩,?_⟩
  intro a y hp t v V ho hy hv
  have hp' : y ∈ patch (normalBundle hf) y := ⟨mem_extChartAt_source y,normalPatch_mem hf y⟩
  have he := (allowed_iff hM hf ho hv hy hp t).trans (allowed_iff hM hf ho hv hy hp' t).symm
  refine ⟨he,fun hz => ?_⟩
  obtain ⟨_,μ,hμ,hinj⟩ := (allowed_iff hM hf ho hv hy hp t).mp hz
  exact hinj ((graphVelocity_pair hM hf ho hv hy hp t hz hμ).trans
    (graphVelocity_pair hM hf ho hv hy hp' t (he.mp hz) hμ).symm)

end Descent

open Parabolic.C06_05

theorem graph_existence (hM : Closed M) (hf : hypersurface f) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ ∃ v : Path (normalBundle hf), v a = 0 ∧
      SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 (Icc a b) v :=
  smooth_short_time _ _ _ (graph_quasilinear hM hf) (.inl rfl) a _
    (zero_section hf) (zero_admissible hM hf a)

theorem graph_uniqueness (hM : Closed M) (hf : hypersurface f)
    (hi : I.OrdConnected) (ha : IsLeast I a)
    {v w : Path (normalBundle hf)}
    (hv : SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 I v)
    (hw : SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 I w)
    (he : v a = w a) : EqOn v w I :=
  smooth_uniqueness _ _ _ (graph_quasilinear hM hf) (.inl rfl) _ _ hi ha v w hv hw he


section Evolution
variable {hf : hypersurface f} {v : Path (normalBundle hf)}

lemma path_height (hv : SmoothPath I v) (a : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => height hf a (v p.1) p.2) (I ×ˢ patch (normalBundle hf) a) := by
  have hc : ContMDiffOn M.model 𝓘(ℝ, X M) ∞ (chart a) (patch (normalBundle hf) a) := by
    apply ContMDiffOn.mono _ (show patch _ a ⊆ (chart a).source from inter_subset_left)
    rw [show (chart a).source = _ from extChartAt_source (I := M.model) a]
    exact contMDiffOn_extChartAt
  have hq : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M × ℝ) ∞
      (fun p : ℝ × M => (chart a p.2,p.1)) (I ×ˢ patch (normalBundle hf) a) :=
    (hc.comp contMDiff_snd.contMDiffOn (fun _ h => h.2)).prodMk_space contMDiff_fst.contMDiffOn
  have hm : MapsTo (fun p : ℝ × M => (chart a p.2,p.1)) (I ×ˢ patch (normalBundle hf) a)
      (domain (normalBundle hf) a univ ×ˢ I) := fun p h => ⟨⟨p.2,⟨h.2,trivial⟩,rfl⟩,h.1⟩
  let k : Fin (normalBundle hf).rank := ⟨0,show 0 < 1 from Nat.zero_lt_one⟩
  refine (((contDiffOn_pi.mp (hv a) k).contMDiffOn).comp hq hm).congr ?_
  intro p hp
  dsimp only [Function.comp_apply]
  rw [(chart a).left_inv hp.2.1]
  rfl

lemma graph_path_smooth (hv : SmoothPath I v) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
      (fun p : ℝ × M => graph f (v p.1) p.2) (I ×ˢ univ) := by
  intro p hp
  let a := p.2
  let U := patch (normalBundle hf) a
  have ha : p.2 ∈ U := ⟨mem_extChartAt_source a,normalPatch_mem hf a⟩
  have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
      (fun q : ℝ × M => localNormal hf a q.2) (I ×ˢ U) :=
    (localNormal_smooth hf a).comp contMDiff_snd.contMDiffOn (fun _ h => h.2.2)
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
      (fun q : ℝ × M => graph f (v q.1) q.2) (I ×ˢ U) := by
    apply ((hf.2.2.1.comp contMDiff_snd).contMDiffOn.add ((path_height hv a).smul hn)).congr
    intro q _
    exact congrArg (fun w => f q.2 + w) (congrFun (normal_expansion hf a (v q.1)) q.2)
  apply (hg p ⟨hp.1,ha⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      ((patch_open hf a).mem_nhds ha))] with q hq hu
  exact ⟨hq.1,hu⟩

lemma graph_time_derivative {hM : Closed M}
    (hv : SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 I v)
    {t : ℝ} (ht : t ∈ I) (y : M) :
    HasDerivWithinAt (fun r => graph f (v r) y)
      (graphVelocity hM hf y t (v t) y).val I t := by
  let L : Vec (normalBundle hf) →L[ℝ] Ambient m :=
    ((normalSpace f y).subtype.comp (normalCoord hf y y).symm.toLinearMap).toContinuousLinearMap
  have he (u : (normalBundle hf).fiber y) :
      L ((normalBundle hf).coord y y u) = (show normalSpace f y from u).val :=
    congrArg Subtype.val ((normalCoord hf y y).symm_apply_apply u)
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (sol_deriv hv y t ht)
  simp only [Function.comp_def, he, evolution, Pi.zero_apply, add_zero] at hd
  exact hd.const_add (f y)

theorem graph_flow (hM : Closed M) (hf : hypersurface f) {v : Path (normalBundle hf)}
    (hab : a < b)
    (hv : SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 (Icc a b) v) :
    closedMCF (Icc a b) (fun t => graph f (v t)) := by
  refine ⟨hM,inferInstance,⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩,
    graph_path_smooth hv.1,?_⟩
  intro t ht
  have hs := Parabolic.QuasilinearLocal.smooth_slice hv.1 ht
  have hp (y : M) : y ∈ patch (normalBundle hf) y :=
    ⟨mem_extChartAt_source y,normalPatch_mem hf y⟩
  have had := (hv.2 t ht).1
  refine ⟨⟨hf.1,hf.2.1,contMDiffOn_univ.mp (graph_smooth hf isOpen_univ hs),?_⟩,?_⟩
  · exact fun y => ((allowed_iff hM hf isOpen_univ hs (mem_univ y) (hp y) t).mp (had y)).1
  · intro y μ hμ
    rw [(graph_time_derivative hv ht y).derivWithin (uniqueDiffOn_Icc hab t ht)]
    exact graphVelocity_pair hM hf isOpen_univ hs (mem_univ y) (hp y) t (had y) hμ

theorem immersed_short_time (hM : Closed M) (hf : hypersurface f) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ ∃ F : ℝ → M → Ambient m, F a = f ∧ closedMCF (Icc a b) F := by
  obtain ⟨b,hab,v,h0,hv⟩ := graph_existence hM hf a
  refine ⟨b,hab,fun t => graph f (v t),?_,graph_flow hM hf hab hv⟩
  exact (congrArg (fun s : Field (normalBundle hf) => graph f s) h0).trans (funext fun y => add_zero (f y))

end Evolution


section Tube

open private smooth_inverse_near from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.StripInverse

lemma tube_inverse_euclidean {F n : X M → Ambient m} {p : X M}
    (hd : M.dim = m) (hfs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y) (hns : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ n y)
    (hi : Function.Injective (fderiv ℝ F p)) (hu : ‖n p‖ = 1)
    (ho : ∀ v, ⟪fderiv ℝ F p v,n p⟫_ℝ = 0) :
    ∃ r : Ambient m → X M × ℝ, (∀ᶠ y in 𝓝 (F p), ContDiffAt ℝ ∞ r y) ∧
      (∀ᶠ z : X M × ℝ in 𝓝 (p,0), r (F z.1 + z.2 • n z.1) = z) ∧
      ∀ᶠ y in 𝓝 (F p), F (r y).1 + (r y).2 • n (r y).1 = y := by
  have hf := hfs.self_of_nhds
  have hn := hns.self_of_nhds
  let T : X M × ℝ → Ambient m := fun z => F z.1 + z.2 • n z.1
  let q : X M × ℝ := (p,0)
  have hT : ContDiffAt ℝ ∞ T q :=
    (hf.comp q contDiffAt_fst).add (contDiffAt_snd.smul (hn.comp q contDiffAt_fst))
  have he (z : X M × ℝ) : fderiv ℝ T q z = fderiv ℝ F p z.1 + z.2 • n p := by
    have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (X M) ℝ) q := hasFDerivAt_fst
    have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (X M) ℝ) q := hasFDerivAt_snd
    have h1 : HasFDerivAt F (fderiv ℝ F p) q.1 := (hf.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt n (fderiv ℝ n p) q.1 := (hn.differentiableAt (by simp)).hasFDerivAt
    have h := (h1.comp q hfst).add (hsnd.smul (h2.comp q hfst))
    refine (DFunLike.congr_fun h.fderiv z).trans ?_
    simp [q]
  let L := (fderiv ℝ T q).toLinearMap
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,t⟩ h
    change fderiv ℝ T q (v,t) = 0 at h
    rw [he] at h
    have ht := congrArg (fun u => ⟪u,n p⟫_ℝ) h
    simp only [inner_add_left, ho, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, zero_add, inner_zero_left] at ht
    change t = 0 at ht
    subst t
    simp only [zero_smul, add_zero] at h
    exact Prod.ext (hi (h.trans (map_zero _).symm)) rfl
  have hr : finrank ℝ (X M × ℝ) = finrank ℝ (Ambient m) := by
    rw [finrank_prod,finrank_euclideanSpace_fin]
    simp [X, hd]
  let e := (LinearEquiv.ofBijective L ⟨hL,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hL⟩).toContinuousLinearEquiv
  have hD : HasFDerivAt T (e : X M × ℝ →L[ℝ] Ambient m) q :=
    (hT.differentiableAt (by simp)).hasFDerivAt
  have hq : T q = F p := by simp [T,q]
  have hs : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ T z := by
    filter_upwards [(continuous_fst.tendsto q).eventually hfs,
      (continuous_fst.tendsto q).eventually hns] with z hz hnz
    exact (hz.comp z contDiffAt_fst).add (contDiffAt_snd.smul (hnz.comp z contDiffAt_fst))
  rw [← hq]
  exact smooth_inverse_near hs ⟨e,hD.fderiv.symm⟩

lemma local_tube (hM : Closed M) (hf : hypersurface f) (a : M) :
    ∃ r : Ambient m → X M × ℝ, (∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ r y) ∧
      (∀ᶠ z : M × ℝ in 𝓝 (a,0),
        r (f z.1 + z.2 • localNormal hf a z.1) = (chart a z.1,z.2)) ∧
      ∀ᶠ y in 𝓝 (f a), f ((chart a).symm (r y).1) + (r y).2 • localNormal hf a ((chart a).symm (r y).1) = y := by
  let c := chart a
  have ha : a ∈ patch (normalBundle hf) a := ⟨mem_extChartAt_source a,normalPatch_mem hf a⟩
  have ht : c.target ∈ 𝓝 (c a) := target_nhds (normalBackground hM hf) ha
  have hc : ContMDiffAt 𝓘(ℝ, X M) M.model ∞ c.symm (c a) :=
    (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt ht
  have he : c.symm (c a) = a := c.left_inv ha.1
  have hN := localNormal_unit hf a (c.symm (c a))
  have hn := (localNormal_smooth hf a).contMDiffAt
    ((normalPatch_open hf a).mem_nhds (show c.symm (c a) ∈ normalPatch hf a by rw [he]; exact ha.2))
  have hd := isInvertible_mfderivWithin_extChartAt_symm (I := M.model) (c.map_source ha.1)
  rw [mfderivWithin_of_mem_nhds (mem_of_superset ht (extChartAt_target_subset_range a))] at hd
  have hder (v : X M) : fderiv ℝ (f ∘ c.symm) (c a) v =
      differential f (c.symm (c a)) (mfderiv 𝓘(ℝ, X M) M.model c.symm (c a) v) := by
    have h := mfderiv_comp_apply _ (hf.2.2.1.mdifferentiable (by simp) _)
      (hc.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hcs : ∀ᶠ z in 𝓝 (c a), ContMDiffAt 𝓘(ℝ, X M) M.model ∞ c.symm z :=
    (eventually_eventually_nhds.mpr ht).mono fun _ hz =>
      (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt hz
  have hns : ∀ᶠ z in 𝓝 (c a), ContDiffAt ℝ ∞ (localNormal hf a ∘ c.symm) z := by
    filter_upwards [hcs,hc.continuousAt.preimage_mem_nhds ((normalPatch_open hf a).mem_nhds
      (show c.symm (c a) ∈ normalPatch hf a by rw [he]; exact ha.2))] with z hz hy
    exact (((localNormal_smooth hf a).contMDiffAt ((normalPatch_open hf a).mem_nhds hy)).comp z hz).contDiffAt
  obtain ⟨r,hr,h,hi⟩ := tube_inverse_euclidean hf.1
    (hcs.mono fun z hz => (hf.2.2.1.contMDiffAt.comp z hz).contDiffAt) hns
    (by intro v w h; rw [hder,hder] at h; exact hd.injective (hf.2.2.2 _ h)) hN.1
    (by intro v; rw [hder]; exact hN.2 _)
  have hca : ContinuousAt c a := continuousAt_extChartAt a
  have hm : ContinuousAt (fun z : M × ℝ => (c z.1,z.2)) (a,0) :=
    (hca.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  refine ⟨r,by simpa only [Function.comp_apply,he] using hr,?_,by simpa only [Function.comp_apply,he] using hi⟩
  filter_upwards [hm.eventually h, continuousAt_fst.preimage_mem_nhds
    ((isOpen_extChartAt_source a).mem_nhds ha.1)] with z hz hy
  simpa only [Function.comp_apply,c.left_inv hy] using hz

end Tube


lemma local_retraction (hM : Closed M) (hf : hypersurface f) (a : M) :
    ∃ r : Ambient m → M, ContMDiffAt 𝓘(ℝ, Ambient m) M.model ∞ r (f a) ∧
      ∀ᶠ p : M × Ambient m in 𝓝 (a,0),
        p.2 ∈ normalSpace f p.1 → r (f p.1 + p.2) = p.1 := by
  obtain ⟨r,hr,he,_⟩ := local_tube hM hf a
  have h0 : r (f a) = (chart a a,0) := by
    simpa using he.self_of_nhds
  have ha : a ∈ patch (normalBundle hf) a := ⟨mem_extChartAt_source a,normalPatch_mem hf a⟩
  have ht := target_nhds (normalBackground hM hf) ha
  have hc := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt ht
  refine ⟨fun u => (chart a).symm (r u).1,?_,?_⟩
  · have h : ContMDiffAt 𝓘(ℝ, X M) M.model ∞ (chart a).symm (r (f a)).1 := by
      rw [h0]
      exact hc
    exact h.comp (f := fun u => (r u).1) (f a) hr.self_of_nhds.fst.contMDiffAt
  · have hn := ((localNormal_smooth hf a).contMDiffAt
      ((normalPatch_open hf a).mem_nhds ha.2)).continuousAt
    have hm : Tendsto (fun p : M × Ambient m => (p.1,⟪localNormal hf a p.1,p.2⟫_ℝ))
        (𝓝 (a,0)) (𝓝 (a,0)) := by
      have hn' : ContinuousAt (fun p : M × Ambient m => localNormal hf a p.1) (a,0) :=
        ContinuousAt.comp (f := Prod.fst) (g := localNormal hf a) (x := (a,(0 : Ambient m))) hn continuousAt_fst
      have h : ContinuousAt (fun p : M × Ambient m => (p.1,⟪localNormal hf a p.1,p.2⟫_ℝ))
          (a,0) := continuousAt_fst.prodMk (hn'.inner (𝕜 := ℝ) continuousAt_snd)
      simpa only [ContinuousAt,inner_zero_right] using h
    filter_upwards [hm.eventually he, continuousAt_fst.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha.1)] with p hp hy
    intro hu
    have hh : ⟪localNormal hf a p.1,p.2⟫_ℝ • localNormal hf a p.1 = p.2 :=
      normal_reconstruct hf (localNormal_unit hf a p.1) ⟨p.2,hu⟩
    rw [hh] at hp
    rw [hp]
    exact (chart a).left_inv hy

lemma graph_eventually_embedded (hM : Closed M) (hf : hypersurface f)
    (he : Topology.IsEmbedding f) (ha : a ∈ I) {F : ℝ → M → Ambient m}
    (hF : closedMCF I F) (hi : F a = f)
    (hn : ∀ t ∈ I, ∀ y, F t y - f y ∈ normalSpace f y) :
    ∀ᶠ t in 𝓝[I] a, Topology.IsEmbedding (F t) := by
  let := hM.1
  let t₀ : I := ⟨a,ha⟩
  let H : I × M → Ambient m := fun p => F p.1.val p.2
  have hH : Continuous H := hF.2.2.2.1.continuousOn.comp_continuous
    (f := fun p : I × M => (p.1.val,p.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨p.1.property,trivial⟩)
  let A : I × M × M → I × M := fun p => (p.1,p.2.1)
  let B : I × M × M → I × M := fun p => (p.1,p.2.2)
  have hA : Continuous A := continuous_fst.prodMk continuous_snd.fst
  have hB : Continuous B := continuous_fst.prodMk continuous_snd.snd
  let P : I → M × M → Prop := fun t p => F t.val p.1 = F t.val p.2 → p.1 = p.2
  have hp : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ (univ : Set (M × M)), P t p := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨y,z⟩ _
    by_cases h : y = z
    · subst z
      obtain ⟨r,_,hr⟩ := local_retraction hM hf y
      let R := fun p : I × M => (p.2,H p - f p.2)
      have hR : Continuous R := continuous_snd.prodMk (hH.sub (hf.2.2.1.continuous.comp continuous_snd))
      have h0 : R (t₀,y) = (y,0) := by simp [R,H,t₀,hi]
      have ht : ∀ᶠ p : I × M in 𝓝 (t₀,y), r (H p) = p.2 := by
        have ht : Tendsto R (𝓝 (t₀,y)) (𝓝 (y,0)) := h0 ▸ hR.continuousAt
        filter_upwards [ht.eventually hr] with p h
        have e : r (f p.2 + (H p - f p.2)) = p.2 := h (hn _ p.1.property _)
        rwa [add_sub_cancel] at e
      filter_upwards [(hA.tendsto (t₀,y,y)).eventually ht, (hB.tendsto (t₀,y,y)).eventually ht]
        with p e₁ e₂
      intro h
      exact e₁.symm.trans ((congrArg r h).trans e₂)
    · have hne : (H ∘ A) (t₀,y,z) ≠ (H ∘ B) (t₀,y,z) := by
        change F a y ≠ F a z
        rw [hi]
        exact he.injective.ne h
      filter_upwards [((hH.comp hA).continuousAt.ne_iff_eventually_ne
        (hH.comp hB).continuousAt).mp hne] with p h
      exact fun h' => (h h').elim
  rw [nhdsWithin_eq_map_subtype_coe ha, eventually_map]
  filter_upwards [hp] with t ht
  exact (((hF.2.2.2.2 t.val t.property).1.2.2.1.continuous).isClosedEmbedding
    (fun y z => ht (y,z) trivial)).isEmbedding

theorem embedded_graph_short_time (hM : Closed M) (hf : hypersurface f)
    (he : Topology.IsEmbedding f) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ ∃ v : Path (normalBundle hf), v a = 0 ∧
      SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 (Icc a b) v ∧
      ∀ t ∈ Icc a b, Topology.IsEmbedding (graph f (v t)) := by
  obtain ⟨b,hab,v,h0,hv⟩ := graph_existence hM hf a
  have hi : graph f (v a) = f :=
    (congrArg (fun s : Field (normalBundle hf) => graph f s) h0).trans (funext fun y => add_zero (f y))
  have hn : ∀ t ∈ Icc a b, ∀ y, graph f (v t) y - f y ∈ normalSpace f y := by
    intro t ht y
    change f y + readNormal (v t) y - f y ∈ normalSpace f y
    rw [add_sub_cancel_left]
    exact (show normalSpace f y from v t y).property
  have hp := graph_eventually_embedded hM hf he (left_mem_Icc.mpr hab.le)
    (graph_flow hM hf hab hv) hi hn
  have hsub := hp.and (eventually_mem_set.mpr (self_mem_nhdsWithin :
    Icc a b ∈ 𝓝[Icc a b] a))
  rw [nhdsWithin_Icc_eq_nhdsGE hab] at hsub
  obtain ⟨c,hc,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hsub
  exact ⟨c,hc,v,h0,restrict_sol hc (fun _ hy => (h hy).2) hv,fun _ hy => (h hy).1⟩

theorem embedded_short_time (hM : Closed M) (hf : hypersurface f)
    (he : Topology.IsEmbedding f) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ ∃ F : ℝ → M → Ambient m,
      F a = f ∧ closedMCF (Icc a b) F ∧ (∀ t ∈ Icc a b, Topology.IsEmbedding (F t)) := by
  obtain ⟨b,hab,v,h0,hv,hemb⟩ := embedded_graph_short_time hM hf he a
  exact ⟨b,hab,fun t => graph f (v t),
    (congrArg (fun s : Field (normalBundle hf) => graph f s) h0).trans (funext fun y => add_zero (f y)),
    graph_flow hM hf hab hv,hemb⟩


section Reverse
variable {hf : hypersurface f} {v : Path (normalBundle hf)}

lemma graph_speed (hv : SmoothPath I v) (y : M) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun r => graph f (v r) y)
      (show normalSpace f y from timeDerivative I v t y).val I t := by
  let L : Vec (normalBundle hf) →L[ℝ] Ambient m :=
    ((normalSpace f y).subtype.comp (normalCoord hf y y).symm.toLinearMap).toContinuousLinearMap
  have he (u : (normalBundle hf).fiber y) :
      L ((normalBundle hf).coord y y u) = (show normalSpace f y from u).val :=
    congrArg Subtype.val ((normalCoord hf y y).symm_apply_apply u)
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t
    (((fixed_point_smooth hv y).differentiableOn (by simp)) t ht).hasDerivWithinAt
  simp only [Function.comp_def, he] at hd
  exact hd.const_add (f y)

lemma solution_of_graph (hM : Closed M) (hf : hypersurface f) {v : Path (normalBundle hf)}
    (hu : UniqueDiffOn ℝ I) (hv : SmoothPath I v)
    (hr : ∀ t ∈ I, ∀ y, graphRegular f (graph f (v t)) y)
    (hg : smoothMCF I (fun r => graph f (v r))) :
    SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 I v := by
  refine ⟨hv,fun t ht => ?_⟩
  have hs := Parabolic.QuasilinearLocal.smooth_slice hv ht
  have hp (y : M) : y ∈ patch (normalBundle hf) y :=
    ⟨mem_extChartAt_source y,normalPatch_mem hf y⟩
  have had (y : M) := (allowed_iff hM hf isOpen_univ hs (mem_univ y) (hp y) t).mpr (hr t ht y)
  refine ⟨had,?_⟩
  funext y
  simp only [evolution, Pi.zero_apply, add_zero]
  obtain ⟨_,μ,hμ,hinj⟩ := hr t ht y
  have hs' : ⟪derivWithin (fun r => graph f (v r) y) I t,μ⟫_ℝ =
      scalarMean (graph f (v t)) y μ := (hg.2.2.2 t ht).2 y μ hμ
  rw [(graph_speed hv y ht).derivWithin (hu t ht)] at hs'
  exact hinj (hs'.trans (graphVelocity_pair hM hf isOpen_univ hs (mem_univ y) (hp y)
    t (had y) hμ).symm)

lemma path_of_graph (hf : hypersurface f) {v : Path (normalBundle hf)}
    (hg : smoothMCF I (fun r => graph f (v r))) : SmoothPath I v := by
  intro a
  let E := normalBundle hf
  let D := domain E a univ ×ˢ I
  let Y : X M × ℝ → M := fun p => (chart a).symm p.1
  have hy : ContMDiffOn 𝓘(ℝ, X M × ℝ) M.model ∞ Y D :=
    (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).comp
      contDiff_fst.contMDiff.contMDiffOn (fun _ h => (domain_target h.1).1)
  have hn : ContDiffOn ℝ ∞ (fun p => localNormal hf a (Y p)) D :=
    ((localNormal_smooth hf a).comp hy (fun _ h => (domain_target h.1).2.2)).contDiffOn
  have hc : ContMDiffOn 𝓘(ℝ, X M × ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun p => (p.2,Y p)) D := contDiff_snd.contMDiff.contMDiffOn.prodMk hy
  have hG : ContDiffOn ℝ ∞ (fun p => graph f (v p.2) (Y p)) D :=
    (hg.2.2.1.comp hc (fun _ h => ⟨h.2,trivial⟩)).contDiffOn
  have hF : ContDiffOn ℝ ∞ (fun p => f (Y p)) D := (hf.2.2.1.comp_contMDiffOn hy).contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  apply (hn.inner ℝ (hG.sub hF)).congr
  intro p _
  change ⟪localNormal hf a (Y p),readNormal (v p.2) (Y p)⟫_ℝ =
    ⟪localNormal hf a (Y p), f (Y p) + readNormal (v p.2) (Y p) - f (Y p)⟫_ℝ
  rw [add_sub_cancel_left]

end Reverse


open Parabolic.QuasilinearLocal

lemma smoothMCF_restrict {F : ℝ → M → Ambient m} (h : smoothMCF I F)
    (hab : a < b) (hi : Icc a b ⊆ I) : smoothMCF (Icc a b) F := by
  refine ⟨inferInstance,⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩,
    h.2.2.1.mono (prod_mono hi Subset.rfl),?_⟩
  intro t ht
  refine ⟨(h.2.2.2 t (hi ht)).1,?_⟩
  intro y μ hμ
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Ambient m) ∞ (fun s => F s y) I :=
    h.2.2.1.comp (f := fun s => (s,y)) (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ hs => ⟨hs,trivial⟩)
  have hd := hc.contDiffOn.differentiableOn (by simp) t (hi ht)
  rw [(hd.hasDerivWithinAt.mono hi).derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact (h.2.2.2 t (hi ht)).2 y μ hμ

theorem graph_regular_short (hM : Closed M) (hf : hypersurface f)
    {v : Path (normalBundle hf)} (hab : a < b) (hv : SmoothPath (Icc a b) v) (h0 : v a = 0) :
    ∃ c ∈ Ioc a b, ∀ t ∈ Icc a c, ∀ y, graphRegular f (graph f (v t)) y := by
  let := hM.1
  let E := normalBundle hf
  let G := normalBackground hM hf
  let J := Icc a b
  let t₀ : J := ⟨a,left_mem_Icc.mpr hab.le⟩
  have hp : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ (univ : Set M), graphRegular f (graph f (v t.val)) y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have hy : y ∈ patch E y := ⟨mem_extChartAt_source y,E.covers y⟩
    let U : Set (J × M) := Prod.snd ⁻¹' patch E y
    have hU : U ∈ 𝓝 (t₀,y) := continuousAt_snd.preimage_mem_nhds ((patch_open hf y).mem_nhds hy)
    have hc : ContinuousOn (fun p : J × M => (chart y p.2,p.1.val)) U :=
      ((continuousOn_extChartAt _).comp continuous_snd.continuousOn
        (fun _ h => h.1)).prodMk (continuous_subtype_val.comp continuous_fst).continuousOn
    have hj := (smooth_jets G (uniqueDiffOn_Icc hab) hv y).1.continuousOn
    have he : ContinuousOn (fun p : J × M => jet G.conn y p.1.val (v p.1.val) p.2) U := by
      apply (hj.comp hc (fun p h => ⟨⟨p.2,⟨h,trivial⟩,rfl⟩,p.1.property⟩)).congr
      exact fun p h => congrArg (jet G.conn y p.1.val (v p.1.val)) ((chart y).left_inv h.1).symm
    have hinit : jet G.conn y t₀.val (v t₀.val) y ∈ (graphSystem hf).allowed y := by
      change jet G.conn y a (v a) y ∈ _
      rw [h0]
      exact zero_admissible hM hf a y
    filter_upwards [hU,(he.continuousAt hU).preimage_mem_nhds
      ((graphSystem_open hM hf y).mem_nhds hinit)] with p h₁ h₂
    exact (allowed_iff hM hf isOpen_univ (smooth_slice hv p.1.property)
      (mem_univ p.2) (a := y) h₁ p.1.val).mp h₂
  have h : ∀ᶠ t in 𝓝[Icc a b] a, ∀ y ∈ (univ : Set M), graphRegular f (graph f (v t)) y := by
    rw [nhdsWithin_eq_map_subtype_coe t₀.property, eventually_map]
    exact hp
  have hall := h.and (eventually_mem_set.mpr (self_mem_nhdsWithin : J ∈ 𝓝[J] a))
  rw [nhdsWithin_Icc_eq_nhdsGE hab] at hall
  obtain ⟨c,hc,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hall
  exact ⟨c,⟨hc,(hs (right_mem_Icc.mpr hc.le)).2.2⟩, fun t ht y => (hs ht).1 y trivial⟩

theorem graph_motion_solution (hM : Closed M) (hf : hypersurface f)
    {v : Path (normalBundle hf)} (hab : a < b) (h0 : v a = 0)
    (hg : smoothMCF (Icc a b) (fun t => graph f (v t))) :
    ∃ c ∈ Ioc a b, SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 (Icc a c) v := by
  obtain ⟨c,hc,hr⟩ := graph_regular_short hM hf hab (path_of_graph hf hg) h0
  have hs := smoothMCF_restrict hg hc.1 (Icc_subset_Icc_right hc.2)
  exact ⟨c,hc,solution_of_graph hM hf (uniqueDiffOn_Icc hc.1) (path_of_graph hf hs) hr hs⟩

/-- Local graph representation of an embedded motion over any chosen
parametrization of the same initial image. -/
def GraphRepresentation : Prop :=
  ∀ {M N : Manifold} {m : ℕ} (f : M → Ambient m) (hf : hypersurface f),
  Closed M → Topology.IsEmbedding f → ∀ {a b : ℝ}, a < b →
  ∀ G : ℝ → N → Ambient m, closedMCF (Icc a b) G →
    (∀ t ∈ Icc a b, Topology.IsEmbedding (G t)) → range (G a) = range f →
    ∃ c ∈ Ioc a b, ∃ v : Path (normalBundle hf), v a = 0 ∧
      smoothMCF (Icc a c) (fun t => graph f (v t)) ∧
      ∀ t ∈ Icc a c, range (G t) = range (graph f (v t))

theorem uniqueness_of_graph_representation (h : GraphRepresentation) :
    Specs.IndexGeometry.GEO12.NormalGraph.uniqueness := by
  intro M N m I J a F G ha ha' hf hg he he' h0
  apply uniqueness_of_local ha ha' hf hg h0
  intro s t hst hi hsame
  have hs := hi (left_mem_Icc.mpr hst.le)
  have hF : closedMCF (Icc s t) F :=
    ⟨hf.1,smoothMCF_restrict hf.2 hst (fun _ hu => (hi hu).1)⟩
  have hG : closedMCF (Icc s t) G :=
    ⟨hg.1,smoothMCF_restrict hg.2 hst (fun _ hu => (hi hu).2)⟩
  have hfs := (hf.2.2.2.2 s hs.1).1
  obtain ⟨u,hu,v,hv0,hv,hv'⟩ := h (F s) hfs hf.1 (he s hs.1) hst F hF
    (fun r hr => he r (hi hr).1) rfl
  obtain ⟨w,hw,z,hz0,hz,hz'⟩ := h (F s) hfs hf.1 (he s hs.1) hst G hG
    (fun r hr => he' r (hi hr).2) hsame.symm
  obtain ⟨p,hp,hp'⟩ := graph_motion_solution hf.1 hfs hu.1 hv0 hv
  obtain ⟨q,hq,hq'⟩ := graph_motion_solution hf.1 hfs hw.1 hz0 hz
  have hl := lt_min hp.1 hq.1
  have heq := graph_uniqueness hf.1 hfs ordConnected_Icc (isLeast_Icc hl.le)
    (restrict_sol hl (Icc_subset_Icc_right (min_le_left p q)) hp')
    (restrict_sol hl (Icc_subset_Icc_right (min_le_right p q)) hq') (hv0.trans hz0.symm)
  filter_upwards [Ioc_mem_nhdsGT hl] with r hr
  have hr' : r ∈ Icc s (min p q) := ⟨hr.1.le,hr.2⟩
  rw [hv' r (Icc_subset_Icc_right ((min_le_left p q).trans hp.2) hr'),
    hz' r (Icc_subset_Icc_right ((min_le_right p q).trans hq.2) hr'), heq hr']

theorem shortTime_of_strip
    (h : ∀ {M : Manifold} {m : ℕ} {f : M → Ambient m} (hM : Closed M) (hf : hypersurface f)
      {a b : ℝ} (hab : a < b) {v : Path (normalBundle hf)} (h0 : v a = 0)
      (hv : SmoothSolution (normalBackground hM hf) (graphSystem hf) 0 (Icc a b) v),
      SmoothFieldOnStrip (Icc a b) (cancellingField (graph_flow hM hf hab hv).2)) :
    Specs.IndexGeometry.GEO12.NormalGraph.shortTime := by
  intro M m f hM hf he a
  obtain ⟨b,hab,v,h0,hv,hemb⟩ := embedded_graph_short_time hM hf he a
  obtain ⟨G,hi,hg,hge,hn,_⟩ := normalSolution hab (graph_flow hM hf hab hv)
    hemb (h hM hf hab h0 hv)
  have hfa : graph f (v a) = f :=
    (congrArg (fun s : Field (normalBundle hf) => graph f s) h0).trans (funext fun y => add_zero (f y))
  exact ⟨b,hab,G,hi.trans hfa,hg,hge,hn⟩


/-- D04.05. Integrating the correction of the embedded graph flow gives
the normal velocity with the prescribed initial parametrization. -/
theorem shortTime : Specs.IndexGeometry.GEO12.NormalGraph.shortTime := by
  apply shortTime_of_strip
  intro M m f hM hf a b hab v _ hv
  exact smooth_cancellingField hab (graph_flow hM hf hab hv)

/-- Two sufficiently short normal displacements with the same endpoint have
the same footpoint, uniformly over the compact initial manifold. -/
theorem tube_injective (hM : Closed M) (hf : hypersurface f)
    (he : Topology.IsEmbedding f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : M, ∀ u v : Ambient m, ‖u‖ < ε → ‖v‖ < ε →
      u ∈ normalSpace f x → v ∈ normalSpace f y → f x + u = f y + v → x = y := by
  let := hM.1
  let D := Ambient m × Ambient m
  let A : D × M × M → M × Ambient m := fun p => (p.2.1,p.1.1)
  let B : D × M × M → M × Ambient m := fun p => (p.2.2,p.1.2)
  have hA : Continuous A := continuous_snd.fst.prodMk continuous_fst.fst
  have hB : Continuous B := continuous_snd.snd.prodMk continuous_fst.snd
  let H : M × Ambient m → Ambient m := fun p => f p.1 + p.2
  have hH : Continuous H := (he.continuous.comp continuous_fst).add continuous_snd
  have hp : ∀ᶠ d : D in 𝓝 0, ∀ p ∈ (univ : Set (M × M)),
      d.1 ∈ normalSpace f p.1 → d.2 ∈ normalSpace f p.2 →
      f p.1 + d.1 = f p.2 + d.2 → p.1 = p.2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨x,y⟩ _
    by_cases h : x = y
    · subst y
      obtain ⟨r,_,hr⟩ := local_retraction hM hf x
      filter_upwards [((hA.tendsto (0,x,x)).eventually hr),
        ((hB.tendsto (0,x,x)).eventually hr)] with p h₁ h₂
      intro hu hv eq
      exact (h₁ hu).symm.trans ((congrArg r eq).trans (h₂ hv))
    · have hne : (H ∘ A) (0,x,y) ≠ (H ∘ B) (0,x,y) := by
        change f x + 0 ≠ f y + 0
        simpa using he.injective.ne h
      filter_upwards [((hH.comp hA).continuousAt.ne_iff_eventually_ne
        (hH.comp hB).continuousAt).mp hne] with p h
      exact fun _ _ eq => (h eq).elim
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨ε,hε,fun x y u v hu hv => h (a := (u,v)) ?_ (x,y) trivial⟩
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
  exact max_lt hu hv


/-- A uniform tubular projection, smooth near the initial image. -/
theorem tube_projection [Nonempty M] (hM : Closed M) (hf : hypersurface f)
    (he : Topology.IsEmbedding f) :
    ∃ π : Ambient m → M, ∀ x : M, π (f x) = x ∧
      (∀ᶠ z in 𝓝 (f x), ContMDiffAt 𝓘(ℝ, Ambient m) M.model ∞ π z) ∧
      ∀ᶠ z in 𝓝 (f x), z - f (π z) ∈ normalSpace f (π z) := by
  classical
  obtain ⟨ε,hε,hu⟩ := tube_injective hM hf he
  let P := fun (z : Ambient m) (x : M) =>
    ‖z - f x‖ < ε ∧ z - f x ∈ normalSpace f x
  let π := fun z => Classical.epsilon (P z)
  have hπ (z x) (hx : P z x) : π z = x := by
    have h : P z (π z) := Classical.epsilon_spec (show ∃ y, P z y from ⟨x,hx⟩)
    exact hu _ _ _ _ h.1 hx.1 h.2 hx.2 (by simp)
  refine ⟨π,fun x => ⟨hπ _ x (by simp [P,hε]),?_⟩⟩
  obtain ⟨r,hr,hl,hi⟩ := local_tube hM hf x
  have h0 : r (f x) = (chart x x,0) := by simpa using hl.self_of_nhds
  let g := fun z => (chart x).symm (r z).1
  have hg : ∀ᶠ z in 𝓝 (f x), ContMDiffAt 𝓘(ℝ, Ambient m) M.model ∞ g z := by
    have hx : x ∈ patch (normalBundle hf) x := ⟨mem_extChartAt_source x,normalPatch_mem hf x⟩
    have ht : (chart x).target ∈ 𝓝 (r (f x)).1 := by
      rw [h0]
      exact target_nhds (normalBackground hM hf) hx
    filter_upwards [hr,hr.self_of_nhds.fst.continuousAt.eventually
      (eventually_mem_nhds_iff.mpr ht)] with z hz htz
    exact ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x).contMDiffAt htz).comp
      (f := fun u => (r u).1) z hz.fst.contMDiffAt
  have hsmall : ∀ᶠ z in 𝓝 (f x), ‖z - f (g z)‖ < ε := by
    apply (continuousAt_id.sub (he.continuous.continuousAt.comp hg.self_of_nhds.continuousAt)).norm.eventually
      (gt_mem_nhds _)
    simpa [g,h0,(chart x).left_inv (mem_extChartAt_source x)] using hε
  have hp : ∀ᶠ z in 𝓝 (f x), P z (g z) := by
    filter_upwards [hi,hsmall] with z hz hs
    refine ⟨hs,?_⟩
    change f (g z) + (r z).2 • localNormal hf x (g z) = z at hz
    rw [show z - f (g z) = (r z).2 • localNormal hf x (g z) from (sub_eq_iff_eq_add.mpr ((add_comm _ _).trans hz).symm)]
    exact Submodule.smul_mem _ _ (normal_mem (localNormal_unit hf x _))
  have hEq : π =ᶠ[𝓝 (f x)] g := hp.mono fun z hz => hπ z _ hz
  refine ⟨?_,?_⟩
  · filter_upwards [hg,eventually_eventually_nhds.mpr hEq] with z hz heq
    exact hz.congr_of_eventuallyEq heq
  filter_upwards [hp,hEq] with z hz eq
  rw [eq]
  exact hz.2


lemma lift_smooth (hM : Closed M) (hf : hypersurface f) (he : Topology.IsEmbedding f)
    {g : N → Ambient m} (hg : hypersurface g) {u : N → M} (hu : ∀ y, f (u y) = g y) :
    ContMDiff N.model M.model ∞ u := by
  intro y
  letI : Nonempty M := ⟨u y⟩
  obtain ⟨π,hπ⟩ := tube_projection hM hf he
  have h : ContMDiffAt 𝓘(ℝ, Ambient m) M.model ∞ π (g y) := by
    rw [← hu]
    exact (hπ _).2.1.self_of_nhds
  have e : u = π ∘ g := by
    ext z
    rw [Function.comp_apply,← hu,(hπ _).1]
  rw [e]
  exact h.comp y hg.2.2.1.contMDiffAt

theorem initial_diffeomorph (hM : Closed M) (hf : hypersurface f) (he : Topology.IsEmbedding f)
    {g : N → Ambient m} (hN : Closed N) (hg : hypersurface g) (he' : Topology.IsEmbedding g)
    (hr : range g = range f) :
    ∃ φ : Diffeomorph N.model M.model N M ∞, ∀ y, f (φ y) = g y := by
  have hu : ∀ y, ∃ x, f x = g y := fun y => show g y ∈ range f by rw [← hr]; exact ⟨y,rfl⟩
  have hv : ∀ x, ∃ y, g y = f x := fun x => show f x ∈ range g by rw [hr]; exact ⟨x,rfl⟩
  choose u hu using hu
  choose v hv using hv
  let e : N ≃ M := {
    toFun := u
    invFun := v
    left_inv := fun y => he'.injective ((hv _).trans (hu y))
    right_inv := fun x => he.injective ((hu _).trans (hv x)) }
  exact ⟨⟨e,lift_smooth hM hf he hg hu,lift_smooth hN hg he' hf hv⟩,hu⟩


/-- Tangential terms in the velocity drop out even for a moving change
of parametrization from a different closed manifold. -/
theorem change_parameters {G : ℝ → N → Ambient m} (hg : smoothMCF I G)
    (hM : Closed M) (hd : M.dim = m) (hu : UniqueDiffOn ℝ I)
    (φ : ℝ → Diffeomorph M.model N.model M N ∞)
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) N.model ∞
      (fun p : ℝ × M => φ p.1 p.2) (I ×ˢ univ)) :
    smoothMCF I (fun t => G t ∘ φ t) := by
  refine ⟨hg.1,hg.2.1,hg.2.2.1.comp (f := fun z : ℝ × M => (z.1,φ z.1 z.2))
    (contMDiff_fst.contMDiffOn.prodMk hs) (fun z hz => ⟨hz.1,trivial⟩),?_⟩
  intro t ht
  have h := (hg.2.2.2 t ht).1
  refine ⟨⟨hd,hM.2,h.2.2.1.comp (φ t).contMDiff,?_⟩,?_⟩
  · intro y v w he
    rw [differential_comp h,differential_comp h] at he
    exact (dPush (φ t) y).injective (h.2.2.2 _ he)
  intro y μ hn
  have hm := (unitNormal_comp h (φ t)).mp hn
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ (fun s => φ s y) I :=
    hs.comp (f := fun s => (s,y)) (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun s h => ⟨h,trivial⟩)
  change ⟪derivWithin (fun s => G s (φ s y)) I t,μ⟫_ℝ = scalarMean (G t ∘ φ t) y μ
  rw [moving_derivative hg ht (hu t ht) (hc.mdifferentiableOn (by simp) t ht),
    inner_add_left, hm.2, add_zero, scalarMean_change h (φ t) (hd.trans h.1.symm) hm]
  exact (hg.2.2.2 t ht).2 _ _ hm

/-- Only the restriction of a motion to the time interval enters the equation,
including in the one-sided derivatives at its endpoints. -/
lemma smoothMCF_congr {F H : ℝ → M → Ambient m} (hF : smoothMCF I F)
    (he : EqOn H F I) : smoothMCF I H := by
  refine ⟨hF.1,hF.2.1,hF.2.2.1.congr (fun p hp => congrFun (he hp.1) p.2),?_⟩
  intro t ht
  rw [he ht]
  refine ⟨(hF.2.2.2 t ht).1,?_⟩
  intro y μ hμ
  have h : EqOn (fun s => H s y) (fun s => F s y) I :=
    fun _ hs => congrFun (he hs) y
  rw [derivWithin_congr h (h ht)]
  exact (hF.2.2.2 t ht).2 y μ hμ

/-- A neighborhood condition on the initial image persists for a uniform
short time by compactness of the parameter manifold. -/
lemma short_time_in_neighborhood {G : ℝ → N → Ambient m} {P : Ambient m → Prop}
    (hab : a < b) (hg : closedMCF (Icc a b) G)
    (hp : ∀ y : N, ∀ᶠ z in 𝓝 (G a y), P z) :
    ∃ d ∈ Ioc a b, ∀ t ∈ Icc a d, ∀ y : N, P (G t y) := by
  letI := hg.1.1
  have h : ∀ᶠ t in 𝓝 a, ∀ y ∈ (univ : Set N), t ∈ Icc a b → P (G t y) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have hc := hg.2.2.2.1.continuousOn (a,y) ⟨left_mem_Icc.mpr hab.le,trivial⟩
    exact (eventually_nhdsWithin_iff.mp (hc.tendsto.eventually (hp y))).mono
      fun _ hz ht => hz ⟨ht,trivial⟩
  have hs : ∀ᶠ t in 𝓝[≥] a, t ∈ Icc a b ∧ ∀ y : N, P (G t y) := by
    filter_upwards [Icc_mem_nhdsGE hab,h.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact ⟨ht,fun y => ht' y trivial ht⟩
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hs
  exact ⟨d,⟨hd,(hd' (right_mem_Icc.mpr hd.le)).1.2⟩,fun _ ht => (hd' ht).2⟩

/-- Inverting the projected motion puts each point over its own initial
footpoint. The initial diffeomorphism accounts for different parameter spaces. -/
theorem normal_lift (hM : Closed M) (hf : hypersurface f) (he : Topology.IsEmbedding f)
    {G : ℝ → N → Ambient m} (hab : a < b) (hg : closedMCF (Icc a b) G)
    (he' : Topology.IsEmbedding (G a)) (hr : range (G a) = range f) :
    ∃ c ∈ Ioc a b, ∃ φ : ℝ → Diffeomorph M.model N.model M N ∞,
      G a ∘ φ a = f ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) N.model ∞
        (fun p : ℝ × M => φ p.1 p.2) (Icc a c ×ˢ univ) ∧
      ∀ t ∈ Icc a c, ∀ x : M, G t (φ t x) - f x ∈ normalSpace f x := by
  obtain ⟨e,heq⟩ := initial_diffeomorph hM hf he hg.1
    (hg.2.2.2.2 a (left_mem_Icc.mpr hab.le)).1 he' hr
  cases isEmpty_or_nonempty M with
  | inl hempty =>
    exact ⟨b,⟨hab,le_rfl⟩,fun _ => e.symm,funext fun x => isEmptyElim x,
      (e.symm.contMDiff.comp contMDiff_snd).contMDiffOn,fun _ _ x => isEmptyElim x⟩
  | inr hnonempty =>
    obtain ⟨π,hπ⟩ := tube_projection hM hf he
    have hπe (y : N) : π (G a y) = e y := by rw [← heq,(hπ _).1]
    obtain ⟨d,hd,hn⟩ := short_time_in_neighborhood
      (P := fun z => z - f (π z) ∈ normalSpace f (π z)) hab hg (by
        intro y
        rw [← heq]
        exact (hπ _).2.2)
    have hg' : closedMCF (Icc a d) G :=
      ⟨hg.1,smoothMCF_restrict hg.2 hd.1 (Icc_subset_Icc_right hd.2)⟩
    obtain ⟨c,hc,φ,hφ,hs⟩ := StripInverse.inverse_family (π := π) hM hg.1 hd.1 hg'
      (by intro y; rw [← heq]; exact (hπ _).2.1) e hπe
    refine ⟨c,⟨hc.1,hc.2.trans hd.2⟩,φ,?_,hs,?_⟩
    · funext x
      have hi := hφ a (left_mem_Icc.mpr hc.1.le) x
      rw [hπe] at hi
      exact (heq _).symm.trans (congrArg f hi)
    · intro t ht x
      have hu := hn t (Icc_subset_Icc_right hc.2 ht) (φ t x)
      rwa [hφ t ht x] at hu

/-- A short embedded motion is a path of normal graphs with the same
images, starting at the zero section. -/
theorem graph_representation : GraphRepresentation := by
  intro M N m f hf hM he a b hab G hg he' hr
  obtain ⟨c,hc,φ,hi,hs,hn⟩ := normal_lift hM hf he hab hg
    (he' a (left_mem_Icc.mpr hab.le)) hr
  have hH := change_parameters (smoothMCF_restrict hg.2 hc.1 (Icc_subset_Icc_right hc.2))
    hM hf.1 (uniqueDiffOn_Icc hc.1) φ hs
  let v : Path (normalBundle hf) := fun t x =>
    (normalSpace f x).orthogonalProjectionOnto (G t (φ t x) - f x)
  have hv (t : ℝ) (ht : t ∈ Icc a c) : graph f (v t) = G t ∘ φ t := by
    funext x
    let u : normalSpace f x := ⟨G t (φ t x) - f x,hn t ht x⟩
    change f x + ((normalSpace f x).orthogonalProjectionOnto u.val).val = G t (φ t x)
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact add_sub_cancel _ _
  refine ⟨c,hc,v,?_,smoothMCF_congr hH (fun t ht => hv t ht),?_⟩
  · funext x
    change (normalSpace f x).orthogonalProjectionOnto ((G a ∘ φ a) x - f x) = 0
    rw [hi,sub_self,map_zero]
  · intro t ht
    rw [hv t ht]
    exact ((φ t).surjective.range_comp _).symm

/-- D04.05. Comparison in a common normal bundle at every restart gives
uniqueness of the images on the entire common time interval. -/
theorem uniqueness : Specs.IndexGeometry.GEO12.NormalGraph.uniqueness :=
  uniqueness_of_graph_representation graph_representation

end Invariance
end IndexGeometry.GEO12.NormalGraph
