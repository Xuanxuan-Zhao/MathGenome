import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAreaDiscrete
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSurfaceVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAreaMaximizer
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal Pointwise
universe u
namespace A056.Geometry
open private areaAt from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOffsetDerivative
open private slice_eq nonfacet from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_04
open private normals_inj full_dir from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type} [Fintype ι] {m : ℕ}
local notation "S" => Metric.sphere (0 : V) 1

private lemma optimalAreas (u : ι → V) (w a : ι → ℝ) (K : ConvexBody V)
    (hd : 2 ≤ Module.finrank ℝ V) (hinj : Function.Injective u) (hu : ∀ i, ‖u i‖ = 1)
    (ha : ∀ i, 0 < a i) (hn : ∑ i, w i * a i = 1)
    (he : (K : Set V) = rowPolyhedron u a) (hi : (interior (K : Set V)).Nonempty)
    (hmax : ∀ b : ι → ℝ, (∀ i, 0 ≤ b i) → ∑ i, w i * b i = 1 →
        volume (rowPolyhedron u b) ≤ volume (K : Set V)) (i : ι) :
    areaAt u a i = ((Module.finrank ℝ V : ℝ) * volume.real (K : Set V)) * w i := by
  classical
  let A := areaAt u a
  let F (b : ι → ℝ) := volume.real (rowPolyhedron u b)
  let L := ∑ j, A j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)
  obtain ⟨hD,hE⟩ := offsetDerivative u a hd hinj hu
    (he ▸ K.isCompact.isBounded) (he ▸ hi)
  change HasFDerivAt F L a at hD
  change _ = ∑ j, a j * A j at hE
  let e : ι → ℝ := fun j => if i = j then 1 else 0
  let v := e - w i • a
  have hv : ∑ j, w j * v j = 0 := by
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      (fun j => mul_left_comm (w j) (w i) (a j)), ← Finset.mul_sum, hn]
    simp [e]
  let b (t : ℝ) := a + t • v
  have hb : b 0 = a := by simp [b]
  have hb' : HasDerivAt b v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a)
  have der := (show HasFDerivAt F L (b 0) by rw [hb]; exact hD).comp_hasDerivAt 0 hb'
  have hm : IsLocalMax (F ∘ b) 0 := by
    have pos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < b t j := by
      apply eventually_all.mpr
      intro j
      exact (continuousAt_const.eventually_lt ((continuous_apply j).continuousAt.comp hb'.continuousAt))
        (by simpa [hb] using ha j)
    filter_upwards [pos] with t ht
    change F (b t) ≤ F (b 0)
    rw [hb]
    unfold F Measure.real
    rw [← he]
    apply ENNReal.toReal_mono K.isCompact.measure_ne_top
    apply hmax _ (fun j => (ht j).le)
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      (fun j => mul_left_comm (w j) t (v j)), ← Finset.mul_sum, hv, hn, mul_zero, add_zero]
  have hzero : L v = 0 := hm.hasDerivAt_eq_zero der
  have hLa : L a = (Module.finrank ℝ V : ℝ) * volume.real (K : Set V) := by
    rw [he, hE]
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hLe : L e = A i := by
    simp [L, sum_apply, smul_apply, e]
  rw [show v = e - w i • a from rfl, map_sub, map_smul, hLa, hLe, smul_eq_mul] at hzero
  exact (sub_eq_zero.mp hzero).trans (mul_comm _ _)

private lemma measureOfRows (u : ι → V) (w a : ι → ℝ) (K : ConvexBody V)
    (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (hinj : Function.Injective u) (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ i, 0 < w i)
    (he : (K : Set V) = rowPolyhedron u a) (hi : (interior (K : Set V)).Nonempty)
    (c : ℝ) (hc : 0 < c) (hA : ∀ i, areaAt u a i = c * w i) :
    facetNormals K = Set.range u ∧ (∀ i, bodySupport K (u i) = a i) ∧
    (mixedAreaMeasure (fun _ : Fin m => K) : Measure S) =
      ENNReal.ofReal c • ∑ i, ENNReal.ofReal (w i) • Measure.dirac
        (⟨u i, by simpa [Metric.mem_sphere] using hu i⟩ : S) := by
  classical
  have hp : IsPolytope (K : Set V) := ⟨⟨ι,inferInstance,u,a,he⟩,K.isCompact.isBounded⟩
  have hs (i : ι) : bodySupport K (u i) = a i := by
    have pos : 0 < areaAt u a i := (hA i).symm ▸ mul_pos hc (hw i)
    let T := {y : (ℝ ∙ u i)ᗮ | (y : V) + a i • u i ∈ rowPolyhedron u a}
    have ne : T.Nonempty := by
      by_contra hn
      change 0 < volume.real T at pos
      simp [Set.not_nonempty_iff_eq_empty.mp hn] at pos
    obtain ⟨y,hy⟩ := ne
    have hy' : (y : V) + a i • u i ∈ K := by rw [← SetLike.mem_coe, he]; exact hy
    apply le_antisymm
    · obtain ⟨x,hx,ex⟩ := (support_max K (u i)).1
      change ⟪x, u i⟫ = bodySupport K (u i) at ex
      rw [← ex, real_inner_comm]
      exact (show x ∈ rowPolyhedron u a by rw [← he]; exact hx) i
    · have h := inner_le_bodySupport hy' (u i)
      rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at h
      simpa using h
  have face (i : ι) : volume.real (translatedFace K (u i) (hu i)) = c * w i := by
    rw [← slice_eq, hs, ← hA]
    unfold areaAt
    rw [← he]
    rfl
  have mem (i : ι) : u i ∈ facetNormals K := by
    by_contra hn
    exact (mul_pos hc (hw i)).ne' ((face i).symm.trans (nonfacet K hi _ (hu i) hn))
  have eq : facetNormals K = Set.range u := by
    refine Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr mem)
    obtain ⟨J,hJ⟩ := delete_redundant_rows (P := (K : Set V)) (a := u) (b := a)
      (fun x => ⟨fun hx => ⟨subset_affineSpan ℝ _ hx,he ▸ hx⟩, fun hx => he.symm ▸ hx.2⟩)
    intro z hz
    obtain ⟨i,_,ei⟩ := (facet_bijection hp.1 K.nonempty hJ).surjOn hz.2
    refine ⟨i, normals_inj (full_dir hi) (mem i) hz ?_⟩
    rw [← ei]
    ext x
    simp only [supportFace, Set.mem_ofPred_eq, hs, real_inner_comm x (u i)]
    rfl
  refine ⟨eq,hs,?_⟩
  let e : ι ≃ facetNormals K := Equiv.ofBijective (fun i => ⟨u i,mem i⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun z => by
      obtain ⟨i,hi⟩ := (show z.val ∈ Set.range u by rw [← eq]; exact z.property)
      exact ⟨i,Subtype.ext hi⟩⟩
  let : Fintype (facetNormals K) := Fintype.ofEquiv ι e
  rw [surface_poly hd hm K hp hi, finsum_eq_sum_of_fintype, ← Equiv.sum_comp e,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, ← ENNReal.ofReal_mul hc.le, ← face i]
  rfl

theorem surfaceMeasure_smul (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (K : ConvexBody V) (t : ℝ≥0) :
    (mixedAreaMeasure (fun _ : Fin m => (t : ℝ) • K) : Measure S) =
      ENNReal.ofReal ((t : ℝ) ^ m) •
        (mixedAreaMeasure (fun _ : Fin m => K) : Measure S) := by
  let P (s : Finset (Fin m)) := fun i => if i ∈ s then (t : ℝ) • K else K
  have aux (s : Finset (Fin m)) :
      mixedAreaMeasure (P s) = t ^ s.card • mixedAreaMeasure (fun _ : Fin m => K) := by
    induction s using Finset.induction_on with
    | empty => simp [P]
    | @insert i s hi ih =>
      have h := mixedAreaMeasure_smul hd hm (P s) i t
      have e : Function.update (P s) i ((t : ℝ) • P s i) = P (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [P,hi]
        · simp [P,hj]
      rw [e] at h
      rw [h, ih, Finset.card_insert_of_notMem hi, pow_succ', mul_smul]
  have e : mixedAreaMeasure (fun _ : Fin m => (t : ℝ) • K) =
      t ^ m • mixedAreaMeasure (fun _ : Fin m => K) := by
    simpa [P] using aux Finset.univ
  rw [e, FiniteMeasure.toMeasure_smul, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  rfl

private lemma scaleRows (u : ι → V) (a : ι → ℝ) (K : ConvexBody V)
    (he : (K : Set V) = rowPolyhedron u a) (hi : (interior (K : Set V)).Nonempty)
    {t : ℝ} (ht : 0 < t) :
    IsPolytope ((t • K : ConvexBody V) : Set V) ∧
    (interior ((t • K : ConvexBody V) : Set V)).Nonempty := by
  refine ⟨⟨⟨ι,inferInstance,u,t • a,?_⟩,(t • K).isCompact.isBounded⟩,?_⟩
  · rw [ConvexBody.coe_smul, he]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hy i) ht.le
    · intro hx
      refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
      intro i
      rw [real_inner_smul_right, inv_mul_le_iff₀ ht]
      exact hx i
  · rw [ConvexBody.coe_smul, interior_smul₀ ht.ne']
    obtain ⟨x,hx⟩ := hi
    exact ⟨_,x,hx,rfl⟩

theorem areaDiscrete : GAreaDiscreteSpec.areaDiscrete.{u} := by
  intro V _ _ _ _ _ ι _ m u w hd hm hinj hu hs hw hz μ
  have hn : 2 ≤ Module.finrank ℝ V := by omega
  refine (show ∀ p q : Prop, (p → q) → p → p ∧ q from
    fun _ _ f h => ⟨h,f h⟩) _ _ ?_ ?_
  · intro h
    obtain ⟨a,K,ha,hwa,he,hi,hmax,_⟩ := areaMaximizer u w hn hinj hu hs hw hz
    obtain ⟨_,_,_,t,_,_,hp,hint,hmass⟩ := h a K ha hwa he hi hmax
    exact ⟨t • K,hp,hint,hmass⟩
  intro a K ha hwa he h0 hmax c
  have hi : (interior (K : Set V)).Nonempty := ⟨0,h0⟩
  have hc : 0 < c := by
    have hp := (volume_pos_iff_interior_nonempty _ K.isCompact K.convex).mpr hi
    exact mul_pos (by exact_mod_cast (show 0 < Module.finrank ℝ V by omega))
      (ENNReal.toReal_pos hp.ne' K.isCompact.measure_ne_top)
  obtain ⟨hf,hsup,hmeasure⟩ := measureOfRows u w a K hd hm hinj hu hw he hi c hc
    (optimalAreas u w a K hn hinj hu ha hwa he hi hmax)
  change (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1)) = ENNReal.ofReal c • μ at hmeasure
  refine ⟨hf,hsup,hmeasure,?_⟩
  let t : ℝ := c⁻¹ ^ (m : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hc) _
  have ht' : t ^ m * c = 1 := by
    rw [show t ^ m = c⁻¹ from Real.rpow_inv_natCast_pow (inv_pos.mpr hc).le (by omega),
      inv_mul_cancel₀ hc.ne']
  obtain ⟨hp,hint⟩ := scaleRows u a K he hi ht
  refine ⟨t,ht,ht',hp,hint,?_⟩
  have e : (mixedAreaMeasure (fun _ : Fin m => t • K) : Measure (Metric.sphere (0 : V) 1)) =
      ENNReal.ofReal (t ^ m) • (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1)) :=
    surfaceMeasure_smul hd hm K ⟨t,ht.le⟩
  rw [e,hmeasure,smul_smul,← ENNReal.ofReal_mul (pow_nonneg ht.le _),ht',
    ENNReal.ofReal_one,one_smul]

end A056.Geometry
