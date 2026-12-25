import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ManifoldBundles
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Collars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EuclideanRetraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedEuclideanTangent
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Bundle
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import Mathlib.Topology.MetricSpace.Thickening
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.ManifoldBundles

open JointGeometry.Smooth JointGeometry.UniversalBundle
open Specs.JointGeometry.GEO13_ManifoldBundles
open Specs.Geo06.CollarDouble (Double copy)
open SmoothManifolds.ModelData
open Set Topology
open scoped Matrix

universe u

open private continuous_matrixBlock from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

theorem blockSumPullback : blockSumPullbackType.{u} := by
  intro X _ n m ι κ _ _ _ _ f g
  refine ⟨(continuous_matrixBlock.comp (f.continuous.prodMk g.continuous)).subtype_mk _, ?_⟩
  have hmem (x : X) (v : (ι ⊕ κ) → ℝ) :
      v ∈ plane (blockSum (f x) (g x)) ↔
        v ∘ Sum.inl ∈ plane (f x) ∧ v ∘ Sum.inr ∈ plane (g x) := by
    rw [memPlane, memPlane, memPlane]
    have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext i
      cases i <;> rfl
    conv_lhs =>
      change Matrix.fromBlocks (f x).val 0 0 (g x).val *ᵥ v = v
      rw [← hv, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
    exact ⟨fun h => ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩,
      fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
  refine ⟨{
    toFun := fun z => ⟨(z.val.1, Sum.elim z.val.2.1 z.val.2.2),
      (hmem _ _).mpr z.property⟩
    invFun := fun z => ⟨(z.val.1, z.val.2 ∘ Sum.inl, z.val.2 ∘ Sum.inr),
      (hmem _ _).mp z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun z => Subtype.ext (Prod.ext rfl (funext fun i => by cases i <;> rfl))
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ => rfl⟩
  · apply Continuous.subtype_mk
    refine (continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun i => ?_)
    cases i with
    | inl j =>
      exact (continuous_apply j).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    | inr j =>
      exact (continuous_apply j).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  · apply Continuous.subtype_mk
    refine (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_))
    · exact (continuous_apply (Sum.inl j)).comp (continuous_snd.comp continuous_subtype_val)
    · exact (continuous_apply (Sum.inr j)).comp (continuous_snd.comp continuous_subtype_val)

theorem neighborhoodRetract : neighborhoodRetractType.{u} := by
  intro n a M _ _ S
  obtain ⟨_, _, T, hClosed, _, hCopy, _, _, _⟩ := JointGeometry.Collars.smoothDoubleExists S
  obtain ⟨r, hr, hrCopy⟩ := JointGeometry.Collars.doubleRetraction S
  obtain ⟨_, e, _, _, _, _, Q, eQ, _, _, _, _, _, U, hU, hQU, R, hR, hFix, _⟩ :=
    Geo06.EuclideanRetraction.exists_euclidean_retraction.{u,0,0} T hClosed.2
  have hRc : Continuous R := continuous_iff_continuousAt.mpr (fun x => (hR x).1)
  let k : C(range e, U) :=
    ⟨fun p => ⟨p.val, hQU p.property⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨_, U, hU, ⟨k ∘ eQ ∘ copy S true,
    k.continuous.comp (eQ.continuous.comp (hCopy true).continuous)⟩,
    ⟨r ∘ eQ.symm ∘ R, hr.comp (eQ.symm.continuous.comp hRc)⟩, ?_⟩
  intro p
  change r (eQ.symm (R (k (eQ (copy S true p))))) = p
  rw [show R (k (eQ (copy S true p))) = eQ (copy S true p) from hFix _,
    eQ.symm_apply_apply]
  exact hrCopy true p

open SmoothManifolds.TangentBundleData (projection)
open SmoothManifolds.ProductData
open SmoothManifolds (productChart_source productChart_val)
open Filter
set_option linter.style.haveILetI false
open scoped ContDiff

open private product_chart_mem
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

theorem productTangent : productTangentType.{u} := by
  classical
  intro n m a b k M N _ _ S T C P hP B D A
  obtain ⟨hs, ht, hE⟩ := SmoothManifolds.differential_product S T C P hP
  choose E hEs hEt using hE
  letI := A.topology
  letI := B.topology
  letI := D.topology
  let F : (Σ p, Tangent P p) ≃ ((Σ p, Tangent S p) × (Σ p, Tangent T p)) :=
    { toFun := fun z => (⟨z.1.1, (E z.1 z.2).1⟩, ⟨z.1.2, (E z.1 z.2).2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), (E (z.1.1, z.2.1)).symm (z.1.2, z.2.2)⟩
      left_inv := fun ⟨p, v⟩ => by simp
      right_inv := fun ⟨⟨p, v⟩, ⟨q, w⟩⟩ => by simp }
  have hF : Continuous F :=
    (continuous_iff_continuousAt.mpr
      (fun z => (SmoothManifolds.TangentBundle.map_smooth P S A B Prod.fst hs _ hEs z).1)).prodMk
    (continuous_iff_continuousAt.mpr
      (fun z => (SmoothManifolds.TangentBundle.map_smooth P T A D Prod.snd ht _ hEt z).1))
  refine ⟨E, hEs, hEt, ⟨F, hF, ?_⟩, fun _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨e, he, hze⟩ := S.smoothStructure.property.1.1 z.1.1
  obtain ⟨d, hd, hzd⟩ := T.smoothStructure.property.1.1 z.2.1
  let c := productChart C e d
  have hc := product_chart_mem S T C P hP e d he hd
  obtain ⟨ϕ, hϕ⟩ := SmoothManifolds.TangentBundle.locallyTrivial S B e he
  obtain ⟨ψ, hψ⟩ := SmoothManifolds.TangentBundle.locallyTrivial T D d hd
  obtain ⟨χ, hχ⟩ := SmoothManifolds.TangentBundle.locallyTrivial P A c hc
  have hB : Continuous (projection S) := continuous_iff_continuousAt.mpr
    (fun x => (SmoothManifolds.TangentBundle.projection_smooth S B x).1)
  have hD : Continuous (projection T) := continuous_iff_continuousAt.mpr
    (fun x => (SmoothManifolds.TangentBundle.projection_smooth T D x).1)
  let U := (projection S ⁻¹' e.source) ×ˢ (projection T ⁻¹' d.source)
  have hU : IsOpen U := (e.open_source.preimage hB).prod (d.open_source.preimage hD)
  refine (show ContinuousOn F.symm U from ?_).continuousAt (hU.mem_nhds ⟨hze, hzd⟩)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let f : U → e.source × Euclidean n := fun x => ϕ ⟨x.val.1, x.property.1⟩
  let g : U → d.source × Euclidean m := fun x => ψ ⟨x.val.2, x.property.2⟩
  have hf : Continuous f := ϕ.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  have hg : Continuous g := ψ.continuous.comp
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let H : U → c.source × Euclidean (n + m) := fun x =>
    (⟨((f x).1.val, (g x).1.val), by
      simpa only [c, productChart_source, mem_prod] using
        And.intro (f x).1.property (g x).1.property⟩,
      C.linearEquiv ((f x).2, (g x).2))
  have hH : Continuous H :=
    (((continuous_subtype_val.comp hf.fst).prodMk
      (continuous_subtype_val.comp hg.fst)).subtype_mk _).prodMk
      (C.linearEquiv.continuous.comp (hf.snd.prodMk hg.snd))
  refine (continuous_subtype_val.comp (χ.symm.continuous.comp hH)).congr ?_
  intro x
  change (χ.symm (H x)).val = F.symm x.val
  have hp : (x.val.1.1, x.val.2.1) ∈ c.source := by
    rw [show c.source = e.source ×ˢ d.source from productChart_source C e d]
    exact ⟨x.property.1, x.property.2⟩
  let y : projection P ⁻¹' c.source := ⟨F.symm x.val, hp⟩
  suffices heq : H x = χ y by rw [heq, χ.symm_apply_apply]
  let p := (x.val.1.1, x.val.2.1)
  let v := (E p).symm (x.val.1.2, x.val.2.2)
  have h₁ := hϕ ⟨x.val.1, x.property.1⟩
  have h₂ := hψ ⟨x.val.2, x.property.2⟩
  apply Prod.ext
  · exact Subtype.ext (Prod.ext (h₁.1.trans (congrArg Prod.fst (hχ y).1).symm)
      (h₂.1.trans (congrArg Prod.snd (hχ y).1).symm))
  · change C.linearEquiv ((f x).2, (g x).2) = (χ y).2
    rw [(hχ y).2]
    change C.linearEquiv ((f x).2, (g x).2) = A.fiberCoordinates.equiv c hc p hp v
    apply C.linearEquiv.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    let L : Euclidean (n + m) →L[ℝ] Euclidean n :=
      (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean m)).comp
        C.linearEquiv.symm.toContinuousLinearMap
    let K : Euclidean (n + m) →L[ℝ] Euclidean m :=
      (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean m)).comp
        C.linearEquiv.symm.toContinuousLinearMap
    have j₁ := SmoothManifolds.differential_jacobian P S Prod.fst hs p _ (hEs p)
      c e hc he hp x.property.1 _ _ (A.fiberCoordinates.isCoordinates c hc p hp)
      (B.fiberCoordinates.isCoordinates e he p.1 x.property.1)
      univ L isOpen_univ (mem_univ _) L.contDiff.contDiffOn
      (Eventually.of_forall fun y => by simp [L, c, productChart_val]) v
    have j₂ := SmoothManifolds.differential_jacobian P T Prod.snd ht p _ (hEt p)
      c d hc hd hp x.property.2 _ _ (A.fiberCoordinates.isCoordinates c hc p hp)
      (D.fiberCoordinates.isCoordinates d hd p.2 x.property.2)
      univ K isOpen_univ (mem_univ _) K.contDiff.contDiffOn
      (Eventually.of_forall fun y => by simp [K, c, productChart_val]) v
    apply Prod.ext
    · rw [h₁.2]
      change _ = L (A.fiberCoordinates.equiv c hc p hp v)
      simpa only [L.fderiv, LinearMap.comp_apply, LinearMap.fst_apply, v,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using j₁
    · rw [h₂.2]
      change _ = K (A.fiberCoordinates.equiv c hc p hp v)
      simpa only [K.fderiv, LinearMap.comp_apply, LinearMap.snd_apply, v,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using j₂

open P202.Cellular (AbstractSimplicialComplex)
open Convexity

private theorem finiteRealizationEmbedding {V : Type} [Finite V]
    (K : AbstractSimplicialComplex V) :
    IsEmbedding (fun z : K.Realization => z.val) := by
  classical
  have hc : Continuous (fun z : K.Realization => z.val) := by
    change Continuous[⨆ s : K.Simplex,
      TopologicalSpace.coinduced (K.simplexChart s) inferInstance,
      (inferInstance : TopologicalSpace (StdSimplex ℝ V))] (fun z : K.Realization => z.val)
    rw [continuous_iSup_dom]
    intro s
    rw [continuous_coinduced_dom]
    exact StdSimplex.continuous_map ℝ (Subtype.val : s.1 → V)
  haveI : CompactSpace K.Realization := by
    apply isCompact_univ_iff.mp
    rw [show (univ : Set K.Realization) = ⋃ s : K.Simplex, range (K.simplexChart s) by
      ext z
      exact ⟨fun _ => mem_iUnion.mpr ⟨⟨z.val.weights.support, z.property⟩,
        (P202.Topology.simplicialChart_range K _ z).mpr (Finset.Subset.refl _)⟩, fun _ => trivial⟩]
    exact isCompact_iUnion (fun s => isCompact_range (P202.Topology.simplicialChartContinuous K s))
  haveI : T2Space (StdSimplex ℝ V) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).t2Space
  exact (Continuous.isClosedEmbedding (X := K.Realization) hc Subtype.val_injective).isEmbedding

/-- Continuous barycentric coordinates with nearby vertices factor a map
through the finite complex of vertex sets lying in common small balls. -/
private theorem retract_of_barycentric_coordinates
    {X : Type u} [TopologicalSpace X] {q k : ℕ} {U : Set (Euclidean q)}
    (i : C(X, U)) (r : C(U, X)) (hri : Function.LeftInverse r i)
    (δ : ℝ) (hδ : 0 < δ)
    (hU : Metric.thickening δ (range fun x => (i x).val) ⊆ U)
    (v : Fin k → Euclidean q) (w : X → Fin k → ℝ)
    (hc : ∀ j, Continuous (fun x => w x j))
    (hn : ∀ x j, 0 ≤ w x j) (hs : ∀ x, ∑ j, w x j = 1)
    (he : ∀ x, ∑ j, w x j • v j = (i x).val)
    (hd : ∀ x j, w x j ≠ 0 → dist (v j) (i x).val ≤ δ / 2) :
    ∃ (K : AbstractSimplicialComplex (Fin k))
      (j : C(X, K.Realization)) (s : C(K.Realization, X)), Function.LeftInverse s j := by
  classical
  let K : AbstractSimplicialComplex (Fin k) :=
    { simplices := {t | t.Nonempty ∧ ∃ x : X, ∀ j ∈ t, dist (v j) (i x).val ≤ δ / 2}
      nonempty := fun _ h => h.1
      face := fun h hsub hn => ⟨hn, h.2.imp fun x hx j hj => hx j (hsub hj)⟩ }
  let W (x : X) : StdSimplex ℝ (Fin k) :=
    ⟨Finsupp.equivFunOnFinite.symm (w x), hn x, by
      exact (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).trans (hs x)⟩
  have hW : Continuous W := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous_iff.mpr
    exact continuous_pi hc
  let J : C(X, K.Realization) := ⟨fun x => ⟨W x, by
      have hw : (W x).weights.support.Nonempty := by
        by_contra! hn
        have hz : (W x).weights = 0 := Finsupp.support_eq_empty.mp
          hn
        have ht := (W x).total
        simp [hz] at ht
      exact ⟨hw, x, fun j hj => hd x j (Finsupp.mem_support_iff.mp hj)⟩⟩,
    by apply (finiteRealizationEmbedding K).continuous_iff.mpr; exact hW⟩
  let A (z : K.Realization) : Euclidean q := ∑ j, z.val.weights j • v j
  have hA : Continuous A :=
    continuous_finsetSum _ fun j _ => ((StdSimplex.continuous_weights_apply ℝ j).comp
      (finiteRealizationEmbedding K).continuous).smul continuous_const
  have hAU (z : K.Realization) : A z ∈ U := by
    obtain ⟨_, x, hx⟩ := z.property
    have ht : ∑ j, z.val.weights j = 1 := by
      simp [← Finsupp.sum_fintype z.val.weights (fun _ a => a) (fun _ => rfl), z.val.total]
    have heq : A z - (i x).val = ∑ j, z.val.weights j • (v j - (i x).val) := by
      simp [A, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht]
    apply hU
    rw [Metric.thickening_eq_biUnion_ball]
    refine mem_iUnion₂.mpr ⟨_, mem_range_self x, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, heq]
    calc
      _ ≤ ∑ j, ‖z.val.weights j • (v j - (i x).val)‖ := norm_sum_le _ _
      _ ≤ ∑ j, z.val.weights j * (δ / 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (z.val.weights_nonneg j)]
        by_cases hj : z.val.weights j = 0
        · simp [hj]
        · exact mul_le_mul_of_nonneg_left
            (by simpa only [dist_eq_norm] using hx j (Finsupp.mem_support_iff.mpr hj))
            (z.val.weights_nonneg j)
      _ = δ / 2 := by rw [← Finset.sum_mul, ht, one_mul]
      _ < δ := by linarith
  refine ⟨K, J, r.comp ⟨fun z => ⟨A z, hAU z⟩, hA.subtype_mk _⟩, fun x => ?_⟩
  exact (congrArg r (Subtype.ext (he x))).trans (hri x)

/-- Affine weights for the simplex with vertices the positive coordinate vectors
and the negative all-ones vector, translated and scaled to a given center. -/
private noncomputable def localWeight {q : ℕ} (R : ℝ) (c y : Euclidean q) (j : Option (Fin q)) : ℝ :=
  let a := (1 - ∑ l, (y l - c l) / R) / ((q : ℝ) + 1)
  j.elim a (fun l => (y l - c l) / R + a)

private def localVertex {q : ℕ} (R : ℝ) (c : Euclidean q) (j : Option (Fin q)) :
    Euclidean q :=
  fun l => c l + j.elim (-R) (fun k => if l = k then R else 0)

private theorem sum_localWeight {q : ℕ} (R : ℝ) (c y : Euclidean q) :
    ∑ j, localWeight R c y j = 1 := by
  simp only [Fintype.sum_option, localWeight, Option.elim_none, Option.elim_some,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem localWeight_nonneg {q : ℕ} {R : ℝ} (hR : 0 < R)
    {c y : Euclidean q} (h : dist y c < R / (2 * ((q : ℝ) + 1)))
    (j : Option (Fin q)) : 0 ≤ localWeight R c y j := by
  let t : ℝ := 1 / (2 * ((q : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have he : R * t = R / (2 * ((q : ℝ) + 1)) := by simp [t, div_eq_mul_inv]
  have hb (l : Fin q) : |(y l - c l) / R| ≤ t := by
    have hdist := (dist_pi_lt_iff (show 0 < R / (2 * ((q : ℝ) + 1)) by positivity)).mp h l
    rw [Real.dist_eq, ← he] at hdist
    rw [abs_div, abs_of_pos hR]
    exact (div_le_iff₀ hR).mpr (by linarith)
  have hsum : ∑ l, (y l - c l) / R ≤ (q : ℝ) * t := by
    simpa using (Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin q))) =>
      (le_abs_self _).trans (hb l))
  have hqt : ((q : ℝ) + 1) * t = 1 / 2 := by
    dsimp [t]
    field_simp
  have ha : t ≤ (1 - ∑ l, (y l - c l) / R) / ((q : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  cases j with
  | none => exact ht.le.trans ha
  | some l =>
    change 0 ≤ (y l - c l) / R + _
    linarith [(abs_le.mp (hb l)).1]

private theorem localWeight_reconstruct {q : ℕ} {R : ℝ} (hR : 0 < R)
    (c y : Euclidean q) : ∑ j, localWeight R c y j • localVertex R c j = y := by
  classical
  ext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, localVertex, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_localWeight, one_mul, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, localWeight]
  field_simp
  ring

private theorem localVertex_distance {q : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (c : Euclidean q) (j : Option (Fin q)) : dist (localVertex R c j) c ≤ R := by
  apply (dist_pi_le_iff hR).mpr
  intro l
  cases j with
  | none => simp [localVertex, abs_of_nonneg hR]
  | some k => by_cases h : l = k <;>
      simp [localVertex, h, abs_of_nonneg hR, hR]

theorem finiteComplexRetract : finiteComplexRetractType.{u} := by
  classical
  intro n a M _ _ S
  obtain ⟨q, U, hU, i, r, hri⟩ := neighborhoodRetract S
  let I : M → Euclidean q := fun x => (i x).val
  have hI : Continuous I := continuous_subtype_val.comp i.continuous
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range hI).exists_thickening_subset_open hU
    (fun _ ⟨x, hx⟩ => hx ▸ (i x).property)
  let R := δ / 4
  let ρ := R / (2 * ((q : ℝ) + 1))
  have hR : 0 < R := by dsimp [R]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρR : ρ ≤ R := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  obtain ⟨centers, _, hfinite, hcover⟩ := (isCompact_range hI).finite_cover_balls hρ
  letI : Fintype centers := hfinite.fintype
  let η (x : M) (c : centers) := max 0 (ρ - dist (I x) c.val)
  have hη (x : M) : 0 < ∑ c, η x c := by
    obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp (hcover (mem_range_self x))
    have hpos : 0 < η x ⟨c, hc⟩ :=
      lt_of_lt_of_le (sub_pos.mpr hcx) (le_max_right _ _)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := η x)
      (fun j _ => le_max_left _ _) (Finset.mem_univ (⟨c, hc⟩ : centers)))
  let α (x : M) (c : centers) := η x c / ∑ d, η x d
  have hsumα (x : M) : ∑ c, α x c = 1 := by
    simp [α, ← Finset.sum_div, (hη x).ne']
  have hcα (c : centers) : Continuous (fun x => α x c) := by
    have h₁ (d : centers) : Continuous (fun x => η x d) :=
      continuous_const.max (continuous_const.sub (hI.dist continuous_const))
    exact (h₁ c).div (continuous_finsetSum _ fun d _ => h₁ d) (fun x => (hη x).ne')
  let V := centers × Option (Fin q)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let w (x : M) (j : V) := α x j.1 * localWeight R j.1.val (I x) j.2
  let v (j : V) := localVertex R j.1.val j.2
  have hs (x : M) : ∑ j, w x j = 1 := by
    simp only [w, V, Fintype.sum_prod_type, ← Finset.mul_sum, sum_localWeight, mul_one, hsumα]
  have hrec (x : M) : ∑ j, w x j • v j = I x := by
    simp only [w, v, V, Fintype.sum_prod_type, mul_smul, ← Finset.smul_sum,
      localWeight_reconstruct hR, ← Finset.sum_smul, hsumα, one_smul]
  refine ⟨_, retract_of_barycentric_coordinates i r hri δ hδ hδU (v ∘ e.symm)
      (fun x j => w x (e.symm j)) ?_ ?_ ?_ ?_ ?_⟩
  · intro j
    let b := e.symm j
    have hw : Continuous (fun x => localWeight R b.1.val (I x) b.2) := by
      have hcoord (l : Fin q) : Continuous (fun x => (I x l - b.1.val l) / R) :=
        (((continuous_apply l).comp hI).sub continuous_const).div_const R
      have ha := ((continuous_const : Continuous (fun _ : M => (1 : ℝ))).sub
        (continuous_finsetSum Finset.univ fun l _ =>
        hcoord l)).div_const ((q : ℝ) + 1)
      unfold localWeight
      cases hopt : b.2 with
      | none => exact ha
      | some l => exact (hcoord l).add ha
    exact (hcα b.1).mul hw
  · intro x j
    unfold w
    by_cases h : η x (e.symm j).1 = 0
    · simp [α, h]
    · apply mul_nonneg (div_nonneg (le_max_left _ _) (hη x).le)
      apply localWeight_nonneg hR
      dsimp [η] at h
      by_contra! he
      exact h (max_eq_left (sub_nonpos.mpr he))
  · intro x
    rw [← hs x]
    exact e.symm.sum_comp (w x)
  · intro x
    change _ = I x
    rw [← hrec x]
    exact e.symm.sum_comp fun j => w x j • v j
  · intro x j hj
    let b := e.symm j
    have hb : dist (I x) b.1.val < ρ := by
      by_contra! h
      apply hj
      have hz : η x b.1 = 0 := max_eq_left (sub_nonpos.mpr h)
      simp [w, ← show b = e.symm j from rfl, α, hz]
    calc
      _ ≤ dist (v b) b.1.val + dist b.1.val (I x) := dist_triangle _ _ _
      _ ≤ R + R := add_le_add (localVertex_distance hR.le _ _)
        ((dist_comm b.1.val (I x)).trans_le (hb.le.trans hρR))
      _ = δ / 2 := by dsimp [R]; ring

open SmoothManifolds.EmbeddedData
open SmoothManifolds.FiniteRegularityData
open SmoothManifolds.MapData (LocalCoordinateExtension)
open SmoothManifolds.EuclideanTubular (finrank_add_finrank_dotOrthogonal)
open SmoothManifolds.EuclideanTubular.NormalFrames (coordinateDerivative_local_extension)
open SmoothManifolds.DifferentialData
open Geo06.EmbeddedEuclideanTangent

open private gram_isUnit frameProjector_condition from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem gramProjector_plane {n q : ℕ} (G : Matrix (Fin q) (Fin n) ℝ)
    (hG : Function.Injective G.mulVec) :
    let P : Grassmannian n q := ⟨G * (Gᵀ * G)⁻¹ * Gᵀ,
      by simpa using frameProjector_condition G hG⟩
    plane P = LinearMap.range G.toLin' := by
  intro P
  have hfix (v : Fin n → ℝ) : P.val *ᵥ (G *ᵥ v) = G *ᵥ v := by
    change (G * (Gᵀ * G)⁻¹ * Gᵀ) *ᵥ (G *ᵥ v) = G *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ Gᵀ G, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (gram_isUnit G hG), Matrix.mul_one]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨((Gᵀ * G)⁻¹ * Gᵀ) *ᵥ v, ?_⟩
    change G *ᵥ (((Gᵀ * G)⁻¹ * Gᵀ) *ᵥ v) = (G * (Gᵀ * G)⁻¹ * Gᵀ) *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨v, rfl⟩
    exact (memPlane P _).mpr (hfix v)

private theorem normal_projector_eq {n q : ℕ} (P : Grassmannian n q)
    (Q : Grassmannian (q - n) q)
    (hQ : plane Q = SmoothManifolds.EuclideanTubularData.dotOrthogonal (plane P)) :
    Q.val = 1 - P.val := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext i
  change (Q.val *ᵥ v) i = ((1 - P.val) *ᵥ v) i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hv : v - P.val *ᵥ v ∈ plane Q := by
    rw [hQ]
    intro w hw
    simpa [dotProduct_comm] using orthogonalProjection P w v hw
  have hp : Q.val *ᵥ (P.val *ᵥ v) = 0 := by
    let w := Q.val *ᵥ (P.val *ᵥ v)
    have hw : w ∈ plane Q := ⟨_, rfl⟩
    have hw' : w ⬝ᵥ (P.val *ᵥ v) = 0 := by
      rw [hQ] at hw
      simpa [dotProduct_comm] using hw _ (show P.val *ᵥ v ∈ plane P from ⟨v, rfl⟩)
    have h := orthogonalProjection Q w (P.val *ᵥ v) hw
    rw [dotProduct_sub, hw', zero_sub, neg_eq_zero] at h
    exact dotProduct_self_eq_zero.mp h
  have h := (memPlane Q _).mp hv
  rw [Matrix.mulVec_sub, hp, sub_zero] at h
  exact congrFun h i

theorem embeddedBundleClassification : embeddedBundleClassificationType := by
  classical
  intro n q a M _ S B T hT j hj
  have hj₁ := SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ j (by simp) hj.1
  have hf p (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source) :
      LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (e y).val) j p :=
    (hj.1 p).2 e he (euclideanChart q) hT hp (mem_univ _)
  have hd p (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source) :
      Function.Injective (coordinateDerivative e j p) :=
    (SmoothManifolds.MapClasses.chart_invariants S T j hj₁ p e (euclideanChart q)
      he hT hp (mem_univ _)).2.1.mp (hj.2.2.1 p)
  have hfull : HasFullRankParametrizations S j := by
    intro p e he hp
    obtain ⟨U, hU, hx, F, hF, heq⟩ := hf p e he hp
    have heqD : coordinateDerivative e j p = fderiv ℝ F (e p).val :=
      SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e j p hp _
        ⟨F, ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt, heq⟩
    refine ⟨U, F, ⟨hU, hx, hF, heq⟩, ?_⟩
    rw [← heqD, LinearMap.finrank_range_of_inj (hd p e he hp)]
    simp [Euclidean]
  obtain ⟨R⟩ := Geo06.TangentBundleRealization.exists_tangentRealization S B
  obtain ⟨D⟩ := exists_euclideanProductBundle S q
  obtain ⟨J⟩ := exists_imageBundle S j hfull T hT B R D
  let L := Specs.Geo06.TangentDifferential.differentialValue S T j J.smooth
  have hL p := Geo06.TangentDifferential.differential_spec S T j J.smooth p
  have hrange (p : M) : ambientTangent S j p = LinearMap.range (J.linearMap p) := by
    rw [J.isDifferential]
    exact ambientTangentEqDifferential S T hT j J.smooth p _ _ (hL p) (J.isAmbientCoords p)
  have hrank (p : M) : Module.finrank ℝ (ambientTangent S j p) = n := by
    rw [hrange]
    exact J.rank p
  choose τ hτ using fun p => plane_exists (ambientTangent S j p) (hrank p)
  have hτc : Continuous τ := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
    obtain ⟨U, F, V, hU, hF, hV, hpV, hVe, hVU, _, hDeq⟩ :=
      coordinateDerivative_local_extension e j p hp (hf p e he hp)
    let G (y : M) : Matrix (Fin q) (Fin n) ℝ :=
      LinearMap.toMatrix' (fderiv ℝ F (e y).val).toLinearMap
    have hec : ContinuousAt (fun y : M => (e y).val) p :=
      (continuous_subtype_val.continuousAt).comp (f := fun y : M => e y) (e.continuousAt hp)
    have hDF : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U :=
      hF.fderiv_of_isOpen hU (by simp)
    have hDerivative : ContinuousAt (fun y => fderiv ℝ F (e y).val) p :=
      (hDF.continuousOn.continuousAt
        (hU.mem_nhds (hVU hpV))).comp (f := fun y : M => (e y).val) hec
    have hG : ContinuousAt G p := by
      have hmat : Continuous (fun L : Euclidean n →L[ℝ] Euclidean q =>
          LinearMap.toMatrix' L.toLinearMap) := by
        apply continuous_matrix
        intro i l
        simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
        have hev : Continuous (fun L : Euclidean n →L[ℝ] Euclidean q =>
            L (Pi.single l 1)) := continuous_id.clm_apply continuous_const
        exact (continuous_apply i).comp hev
      exact hmat.continuousAt.comp hDerivative
    have hinj (y : M) (hy : y ∈ V) : Function.Injective (G y).mulVec := by
      change Function.Injective (LinearMap.toMatrix' (fderiv ℝ F (e y).val).toLinearMap).toLin'
      rw [Matrix.toLin'_toMatrix']
      have hDy := hDeq hy
      change coordinateDerivative e j y = fderiv ℝ F (e y).val at hDy
      rw [← hDy]
      exact hd y e he (hVe hy)
    let gram (A : Matrix (Fin q) (Fin n) ℝ) := Aᵀ * A
    have hGram : Continuous gram := continuous_id.matrix_transpose.matrix_mul continuous_id
    have hInv : ContinuousAt (fun y => (gram (G y))⁻¹) p := by
      apply (continuousAt_matrix_inv (gram (G p)) ?_).comp (f := fun y => gram (G y))
        (hGram.continuousAt.comp (f := G) hG)
      simpa only [Ring.inverse_eq_inv'] using
        (continuousAt_inv₀ (gram_isUnit _ (hinj p hpV)).ne_zero)
    have htG : ContinuousAt (fun y => (G y)ᵀ) p := continuous_id.matrix_transpose.continuousAt.comp (f := G) hG
    have hmul : Continuous (fun a : Matrix (Fin q) (Fin n) ℝ ×
        Matrix (Fin n) (Fin n) ℝ => a.1 * a.2) :=
      continuous_fst.matrix_mul continuous_snd
    have hmul' : Continuous (fun a : Matrix (Fin q) (Fin n) ℝ ×
        Matrix (Fin n) (Fin q) ℝ => a.1 * a.2) :=
      continuous_fst.matrix_mul continuous_snd
    have hcont := hmul'.continuousAt.comp ((hmul.continuousAt.comp (hG.prodMk hInv)).prodMk htG)
    apply hcont.congr
    filter_upwards [hV.mem_nhds hpV] with y hy
    let P : Grassmannian n q := ⟨G y * ((G y)ᵀ * G y)⁻¹ * (G y)ᵀ,
      by simpa using frameProjector_condition _ (hinj y hy)⟩
    have hP : plane P = ambientTangent S j y := by
      rw [gramProjector_plane (G y) (hinj y hy)]
      change LinearMap.range (LinearMap.toMatrix' (fderiv ℝ F (e y).val).toLinearMap).toLin' = _
      rw [Matrix.toLin'_toMatrix']
      have hDy := hDeq hy
      change coordinateDerivative e j y = fderiv ℝ F (e y).val at hDy
      rw [← hDy, hrange]
      ext w
      have hformula (v : Tangent S y) :
          J.linearMap y v = coordinateDerivative e j y
            (B.fiberCoordinates.equiv e he y (hVe hy) v) := by
        rw [J.isDifferential]
        exact SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative
          S T j J.smooth y _ (hL y) e (euclideanChart q) he hT (hVe hy) (mem_univ _)
          _ _ (B.fiberCoordinates.isCoordinates e he y (hVe hy)) (J.isAmbientCoords y) v
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨(B.fiberCoordinates.equiv e he y (hVe hy)).symm v, by simp [hformula]⟩
      · rintro ⟨v, rfl⟩
        exact ⟨_, (hformula v).symm⟩
    exact congrArg Subtype.val (projector_ext_of_plane (hP.trans (hτ y).symm))
  have hnrank (p : M) : Module.finrank ℝ (normalFiber S j p) = q - n := by
    have h := finrank_add_finrank_dotOrthogonal (ambientTangent S j p)
    rw [hrank] at h
    change n + Module.finrank ℝ (normalFiber S j p) = q at h
    omega
  choose ν hν using fun p => plane_exists (normalFiber S j p) (hnrank p)
  have hνc : Continuous ν := by
    apply Continuous.subtype_mk
    have hEq (p : M) : (ν p).val = 1 - (τ p).val :=
      normal_projector_eq (τ p) (ν p) (by rw [hν, hτ]; rfl)
    exact (continuous_const.sub (continuous_subtype_val.comp hτc)).congr (fun p => (hEq p).symm)
  refine ⟨⟨τ, hτc⟩, ⟨ν, hνc⟩, L, J.ambientCoords, hL, J.isAmbientCoords, hτ, hν, ?_⟩
  letI := B.topology
  letI := R.space.topology
  letI := D.space.topology
  letI := J.space.topology
  let t := D.space.bundle.trivialization ()
  have hbase : t.baseSet = univ := (D.space.bundle.trivialization_baseSet ()).trans D.domain
  let d := t.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by rw [t.source_eq, hbase, preimage_univ])
    (by rw [t.target_eq, hbase, univ_prod_univ])
  have hdval (z : Bundle.TotalSpace (Euclidean q) (fun _ : M => Euclidean q)) :
      d z = (z.proj, z.snd) :=
    Prod.ext (t.coe_fst (t.mem_source.mpr (hbase.symm ▸ mem_univ _))) (D.coordinates _ _)
  let b : (Σ p, Tangent S p) ≃ₜ Bundle.TotalSpace (Euclidean n) (Tangent S) :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.proj, z.snd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_iff_continuousAt.mpr fun z => (R.smooth_from_original z).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun z => (R.smooth_to_original z).1 }
  let e : Bundle.TotalSpace (Euclidean n) (Tangent S) ≃ₜ
      Bundle.TotalSpace (Euclidean n) (fun p => LinearMap.range (J.linearMap p)) :=
    { toFun := fun z => ⟨z.proj, J.equiv z.proj z.snd⟩
      invFun := fun z => ⟨z.proj, (J.equiv z.proj).symm z.snd⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := continuous_iff_continuousAt.mpr fun z => (J.smooth_forward z).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun z => (J.smooth_inverse z).1 }
  let g : (Σ p, Tangent S p) → M × Euclidean q := fun z => (z.1, J.linearMap z.1 z.2)
  have hg : IsEmbedding g := by
    have h := d.isEmbedding.comp (J.inclusion_embedding.comp (e.isEmbedding.comp b.isEmbedding))
    convert h using 1
    funext z
    change g z = d ⟨z.1, (J.equiv z.1 z.2).val⟩
    rw [hdval, J.equiv_apply]
  have hgr : range g = {z : M × Euclidean q | z.2 ∈ plane (τ z.1)} := by
    ext z
    rw [mem_ofPred_eq, hτ, hrange]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.2, rfl⟩
    · rintro ⟨v, hv⟩
      exact ⟨⟨z.1, v⟩, Prod.ext rfl hv⟩
  exact ⟨hg.toHomeomorph.trans (Homeomorph.setCongr hgr),
    fun z => Prod.ext rfl (congrArg (fun A => A z.2) (J.isDifferential z.1))⟩

open SmoothManifolds.BoundaryData
open SmoothManifolds.TangentBundle (locallyTrivial projection_smooth)
open private faceEmbedding_drop
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary

private noncomputable def insertZero (n : ℕ) : Euclidean n →L[ℝ] Euclidean (n + 1) :=
  (show Euclidean n →ₗ[ℝ] Euclidean (n + 1) from
    { toFun := fun v => Fin.snoc v 0
      map_add' := fun v w => by
        ext i
        exact Fin.lastCases (by simp) (fun j => by simp) i
      map_smul' := fun r v => by
        ext i
        exact Fin.lastCases (by simp) (fun j => by simp) i }).toContinuousLinearMap

private theorem boundaryJacobian {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold (n + 1) .halfSpace M) (A : TangentBundle S)
    (B : Manifold n .euclidean (boundary S)) (D : TangentBundle B)
    (hB : IsSmoothMap B S Subtype.val) (p : boundary S)
    (L : Tangent B p →ₗ[ℝ] Tangent S p.val) (hL : IsDifferential B S Subtype.val p L)
    (c : ModelChart (n + 1) .halfSpace M) (hc : c ∈ S.smoothStructure.val)
    (b : ModelChart n .euclidean (boundary S)) (hb : b ∈ B.smoothStructure.val)
    (hface : IsFaceRestriction S c b) (hp : p.val ∈ c.source)
    (v : Tangent B p) :
    A.fiberCoordinates.equiv c hc p.val hp (L v) =
      insertZero n (D.fiberCoordinates.equiv b hb p (hface.1.symm ▸ hp) v) := by
  have hp' : p ∈ b.source := hface.1.symm ▸ hp
  have hg : (fun x : boundary S => insertZero n (b x).val) =ᶠ[𝓝 p]
      (fun x => (c x.val).val) := by
    filter_upwards [(c.open_source.preimage continuous_subtype_val).mem_nhds hp] with x hx
    have hxb : x ∈ b.source := hface.1.symm ▸ hx
    have heq : (b x).val = Fin.init (c x.val).val := funext (hface.2.2 x hxb)
    change Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (b x).val 0 = _
    rw [heq]
    exact congrArg Subtype.val (faceEmbedding_drop _ ((SmoothManifolds.intrinsicBoundary_iff_chart
      S c hc x.val hx).mp x.property))
  simpa only [ContinuousLinearMap.fderiv] using
    SmoothManifolds.differential_jacobian B S Subtype.val hB p L hL b c hb hc hp' hp _ _
      (D.fiberCoordinates.isCoordinates b hb p hp') (A.fiberCoordinates.isCoordinates c hc p.val hp)
      univ (insertZero n) isOpen_univ (mem_univ _) (insertZero n).contDiff.contDiffOn hg v

theorem boundaryTangent : boundaryTangentType.{u} := by
  classical
  intro n a M _ _ S A
  obtain ⟨B, hB, hCharts⟩ := inducedBoundaryExists S
  obtain ⟨D⟩ := tangentBundleExists B
  refine ⟨B, D, hB, hCharts, ?_⟩
  letI := A.topology
  letI := D.topology
  letI := pullbackTopology A.topology (Subtype.val : boundary S → M)
  by_cases hEmpty : IsEmpty (boundary S)
  · letI := hEmpty
    let E (p : boundary S) : (Tangent B p × ℝ) ≃ₗ[ℝ] Tangent S p.val := isEmptyElim p
    exact ⟨E, fun p => isEmptyElim p,
      ⟨⟨Equiv.equivOfIsEmpty _ _, continuous_empty_function _, continuous_empty_function _⟩,
        fun z => False.elim (hEmpty.false z.1.1)⟩⟩
  cases n with
  | zero =>
    exact (hEmpty (by rw [boundaryZero S]; infer_instance)).elim
  | succ n =>
    cases a with
    | euclidean =>
      exact (hEmpty (by
        have he : boundary S = ∅ := SmoothManifolds.intrinsicBoundary_euclidean S
        rw [he]
        infer_instance)).elim
    | halfSpace =>
      obtain ⟨X, hX⟩ := SmoothManifolds.Collars.exists_inward_field S A
      choose L hL using fun p => (SmoothManifolds.differential_exists B S Subtype.val hB p).exists
      let K (p : boundary S) : (Tangent B p × ℝ) →ₗ[ℝ] Tangent S p.val :=
        (L p).coprod (LinearMap.id.smulRight (X.val p.val))
      have hChart (p : boundary S) : ∃ (c : ModelChart (n + 1) .halfSpace M)
          (hc : c ∈ S.smoothStructure.val) (b : ModelChart n .euclidean (boundary S))
          (hb : b ∈ B.smoothStructure.val), p.val ∈ c.source ∧ IsFaceRestriction S c b := by
        obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
        obtain ⟨b, hb, hf⟩ := hCharts c hc ⟨⟨p, hp⟩⟩
        exact ⟨c, hc, b, hb, hp, hf⟩
      have hK (p : boundary S) (c : ModelChart (n + 1) .halfSpace M)
          (hc : c ∈ S.smoothStructure.val) (b : ModelChart n .euclidean (boundary S))
          (hb : b ∈ B.smoothStructure.val) (hp : p.val ∈ c.source)
          (hf : IsFaceRestriction S c b) (z : Tangent B p × ℝ) :
          A.fiberCoordinates.equiv c hc p.val hp (K p z) =
            insertZero n (D.fiberCoordinates.equiv b hb p (hf.1.symm ▸ hp) z.1) +
              z.2 • A.fiberCoordinates.equiv c hc p.val hp (X.val p.val) := by
        simp only [K, LinearMap.coprod_apply, LinearMap.smulRight_apply, LinearMap.id_coe,
          id_eq, map_add, map_smul]
        rw [boundaryJacobian S A B D hB p (L p) (hL p) c hc b hb hf hp]
      have hBij (p : boundary S) : Function.Bijective (K p) := by
        obtain ⟨c, hc, b, hb, hp, hf⟩ := hChart p
        let F := A.fiberCoordinates.equiv c hc p.val hp
        let G := D.fiberCoordinates.equiv b hb p (hf.1.symm ▸ hp)
        let w := F (X.val p.val)
        have hw : 0 < w (Fin.last n) := hX p c hc hp
        constructor
        · intro x y hxy
          have heq := congrArg F hxy
          change F (K p x) = F (K p y) at heq
          rw [hK p c hc b hb hp hf, hK p c hc b hb hp hf] at heq
          have hs : x.2 = y.2 := by
            have h := congrFun heq (Fin.last n)
            change (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (G x.1) (0 : ℝ)) (Fin.last n) + x.2 * w (Fin.last n) =
              (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (G y.1) (0 : ℝ)) (Fin.last n) + y.2 * w (Fin.last n) at h
            exact mul_right_cancel₀ hw.ne' (by simpa only [Fin.snoc_last, zero_add] using h)
          apply Prod.ext _ hs
          apply G.injective
          funext i
          have h := congrFun heq i.castSucc
          change (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (G x.1) (0 : ℝ)) i.castSucc + x.2 * w i.castSucc =
            (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (G y.1) (0 : ℝ)) i.castSucc + y.2 * w i.castSucc at h
          simpa only [Fin.snoc_castSucc, hs, add_right_cancel_iff] using h
        · intro z
          let t := F z (Fin.last n) / w (Fin.last n)
          refine ⟨(G.symm (Fin.init (F z - t • w)), t), F.injective ?_⟩
          change F (K p _) = _
          rw [hK p c hc b hb hp hf]
          change Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (G (G.symm _)) (0 : ℝ) + t • w = F z
          rw [G.apply_symm_apply]
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · change Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (Fin.init (F z - t • w)) (0 : ℝ) (Fin.last n) +
              t * w (Fin.last n) = _
            rw [Fin.snoc_last, zero_add, div_mul_cancel₀ _ hw.ne']
          · change Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (Fin.init (F z - t • w)) (0 : ℝ) j.castSucc +
              t * w j.castSucc = _
            rw [Fin.snoc_castSucc]
            exact sub_add_cancel _ _
      let E (p : boundary S) := LinearEquiv.ofBijective (K p) (hBij p)
      have hEL p : (E p).toLinearMap.comp (LinearMap.inl ℝ _ _) = L p := by
        apply LinearMap.ext
        intro v
        change L p v + (0 : ℝ) • X.val p.val = L p v
        simp
      refine ⟨E, fun p => hEL p ▸ hL p, ?_⟩
      let e : ((Σ p, Tangent B p) × ℝ) ≃ (Σ p : boundary S, Tangent S p.val) :=
        { toFun := fun z => ⟨z.1.1, E z.1.1 (z.1.2, z.2)⟩
          invFun := fun z => (⟨z.1, ((E z.1).symm z.2).1⟩, ((E z.1).symm z.2).2)
          left_inv := fun ⟨⟨p, v⟩, t⟩ => by simp
          right_inv := fun ⟨p, z⟩ => by simp }
      have hPr : Continuous (projection B) :=
        continuous_iff_continuousAt.mpr fun x => (projection_smooth B D x).1
      have hPair : Continuous (fun z : (Σ p : boundary S, Tangent S p.val) =>
          (z.1, (⟨z.1.val, z.2⟩ : Σ p, Tangent S p))) := continuous_induced_dom
      have hPr' : Continuous (fun z : (Σ p : boundary S, Tangent S p.val) => z.1) :=
        continuous_fst.comp hPair
      have hLift : Continuous (fun z : (Σ p : boundary S, Tangent S p.val) =>
          (⟨z.1.val, z.2⟩ : Σ p, Tangent S p)) :=
        continuous_snd.comp hPair
      refine ⟨⟨e, ?_, ?_⟩, fun _ => rfl⟩
      · apply continuous_induced_rng.mpr
        apply (hPr.comp continuous_fst).prodMk
        apply continuous_iff_continuousAt.mpr
        intro z
        obtain ⟨c, hc, b, hb, hp, hf⟩ := hChart z.1.1
        obtain ⟨ϕ, hϕ⟩ := locallyTrivial B D b hb
        obtain ⟨ψ, hψ⟩ := locallyTrivial S A c hc
        let U : Set ((Σ p, Tangent B p) × ℝ) := (projection B ∘ Prod.fst) ⁻¹' b.source
        have hU : IsOpen U := b.open_source.preimage (hPr.comp continuous_fst)
        have hz : z ∈ U := by
          change z.1.1 ∈ b.source
          rw [hf.1]
          exact hp
        refine (show ContinuousOn _ U from ?_).continuousAt (hU.mem_nhds hz)
        apply continuousOn_iff_continuous_domRestrict.mpr
        have hsrc (x : U) : x.val.1.1.val ∈ c.source := by
          change x.val.1.1 ∈ Subtype.val ⁻¹' c.source
          rw [← hf.1]
          exact x.property
        let f : U → b.source × Euclidean n := fun x => ϕ ⟨x.val.1, x.property⟩
        have hfc : Continuous f := ϕ.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
        let w (x : U) := SmoothManifolds.TangentBundle.chartFiber A c hc
          ⟨x.val.1.1.val, X.val x.val.1.1.val⟩
        have hw : Continuous w := by
          apply continuous_iff_continuousAt.mpr
          intro x
          have h := (SmoothManifolds.TangentBundle.chartFiber_smoothAt S A S
            (fun p => ⟨p, X.val p⟩) x.val.1.1.val c hc (hsrc x) (X.smooth _)).1
          exact h.comp (f := fun x : U => x.val.1.1.val)
            (continuous_subtype_val.continuousAt.comp (f := fun x : U => x.val.1.1)
              ((hPr.comp continuous_fst).comp continuous_subtype_val).continuousAt)
        let g : U → c.source × Euclidean (n + 1) := fun x =>
          (⟨x.val.1.1.val, hsrc x⟩,
            insertZero n (f x).2 + x.val.2 • w x)
        have hgc : Continuous g :=
          ((continuous_subtype_val.comp ((hPr.comp continuous_fst).comp
            continuous_subtype_val)).subtype_mk _).prodMk
            (((insertZero n).continuous.comp hfc.snd).add
              ((continuous_snd.comp continuous_subtype_val).smul hw))
        refine (continuous_subtype_val.comp (ψ.symm.continuous.comp hgc)).congr ?_
        intro x
        let y : projection S ⁻¹' c.source :=
          ⟨⟨x.val.1.1.val, (e x.val).2⟩, hsrc x⟩
        change (ψ.symm (g x)).val = ⟨x.val.1.1.val, (e x.val).2⟩
        suffices heq : g x = ψ y by rw [heq, ψ.symm_apply_apply]
        apply Prod.ext
        · exact Subtype.ext (hψ y).1.symm
        · have hwx : w x = A.fiberCoordinates.equiv c hc x.val.1.1.val (hsrc x)
                (X.val x.val.1.1.val) :=
            SmoothManifolds.TangentBundle.chartFiber_eq S A c hc _ (hsrc x)
          have hfx := (hϕ ⟨x.val.1, x.property⟩).2
          change insertZero n (f x).2 + x.val.2 • w x = (ψ y).2
          rw [hwx, (hψ y).2]
          change insertZero n (f x).2 + x.val.2 • _ =
            A.fiberCoordinates.equiv c hc x.val.1.1.val (hsrc x) (K x.val.1.1 (x.val.1.2, x.val.2))
          have h := hK x.val.1.1 c hc b hb (hsrc x) hf (x.val.1.2, x.val.2)
          rw [h]
          exact congrArg (fun v => insertZero n v + x.val.2 •
            A.fiberCoordinates.equiv c hc x.val.1.1.val (hsrc x) (X.val x.val.1.1.val)) hfx
      · apply continuous_iff_continuousAt.mpr
        intro z
        obtain ⟨c, hc, b, hb, hp, hf⟩ := hChart z.1
        obtain ⟨ϕ, hϕ⟩ := locallyTrivial B D b hb
        obtain ⟨ψ, hψ⟩ := locallyTrivial S A c hc
        let U := (Subtype.val ∘ fun z : (Σ p : boundary S, Tangent S p.val) => z.1) ⁻¹' c.source
        have hU : IsOpen U := c.open_source.preimage (continuous_subtype_val.comp hPr')
        refine (show ContinuousOn e.symm U from ?_).continuousAt (hU.mem_nhds hp)
        apply continuousOn_iff_continuous_domRestrict.mpr
        let lift (x : U) : projection S ⁻¹' c.source := ⟨⟨x.val.1.val, x.val.2⟩, x.property⟩
        let f : U → c.source × Euclidean (n + 1) := fun x => ψ (lift x)
        have hfc : Continuous f :=
          ψ.continuous.comp ((hLift.comp continuous_subtype_val).subtype_mk _)
        let w (x : U) := SmoothManifolds.TangentBundle.chartFiber A c hc
          ⟨x.val.1.val, X.val x.val.1.val⟩
        have hw : Continuous w := by
          apply continuous_iff_continuousAt.mpr
          intro x
          have h := (SmoothManifolds.TangentBundle.chartFiber_smoothAt S A S
            (fun p => ⟨p, X.val p⟩) x.val.1.val c hc x.property (X.smooth _)).1
          exact h.comp (f := fun x : U => x.val.1.val)
            (continuous_subtype_val.continuousAt.comp (f := fun x : U => x.val.1)
              (hPr'.comp continuous_subtype_val).continuousAt)
        have hwpos (x : U) : 0 < w x (Fin.last n) := by
          unfold w
          rw [SmoothManifolds.TangentBundle.chartFiber_eq S A c hc
            ⟨x.val.1.val, X.val x.val.1.val⟩ x.property]
          exact hX x.val.1 c hc x.property
        let t (x : U) := (f x).2 (Fin.last n) / w x (Fin.last n)
        have htc : Continuous t :=
          ((continuous_apply _).comp hfc.snd).div ((continuous_apply _).comp hw)
            (fun x => (hwpos x).ne')
        let g : U → b.source × Euclidean n := fun x =>
          (⟨x.val.1, hf.1.symm ▸ x.property⟩, Fin.init ((f x).2 - t x • w x))
        have hgc : Continuous g :=
          ((hPr'.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_pi fun i => (continuous_apply i.castSucc).comp
              (hfc.snd.sub (htc.smul hw)))
        refine ((continuous_subtype_val.comp (ϕ.symm.continuous.comp hgc)).prodMk htc).congr ?_
        intro x
        let v := (E x.val.1).symm x.val.2
        let y : projection B ⁻¹' b.source := ⟨⟨x.val.1, v.1⟩, hf.1.symm ▸ x.property⟩
        have heq : (f x).2 = insertZero n (ϕ y).2 + v.2 • w x := by
          have hwx : w x = A.fiberCoordinates.equiv c hc x.val.1.val x.property (X.val x.val.1.val) :=
            SmoothManifolds.TangentBundle.chartFiber_eq S A c hc
              ⟨x.val.1.val, X.val x.val.1.val⟩ x.property
          have hkv : K x.val.1 v = x.val.2 := (E x.val.1).apply_symm_apply x.val.2
          have h := hK x.val.1 c hc b hb x.property hf v
          rw [hkv] at h
          rw [hwx, (hϕ y).2]
          exact (hψ (lift x)).2.trans h
        have ht : t x = v.2 := by
          have h := congrFun heq (Fin.last n)
          change (f x).2 (Fin.last n) =
            Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (ϕ y).2 (0 : ℝ) (Fin.last n) + v.2 * w x (Fin.last n) at h
          simp only [Fin.snoc_last, zero_add] at h
          exact (div_eq_iff (hwpos x).ne').mpr h
        have hg : g x = ϕ y := by
          apply Prod.ext
          · exact Subtype.ext (hϕ y).1.symm
          · change Fin.init ((f x).2 - t x • w x) = (ϕ y).2
            rw [ht, heq, add_sub_cancel_right]
            exact Fin.init_snoc _ _
        change ((ϕ.symm (g x)).val, t x) = e.symm x.val
        rw [hg, ϕ.symm_apply_apply, ht]
        rfl

end JointGeometry.ManifoldBundles
