import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CollarIsotopyTracks
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InwardBoundaryFlowout
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Geo06.CollarIsotopyTracks

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.CollarData SmoothManifolds.ProductData
  SmoothManifolds.RegularDomainData SmoothManifolds.TangentBundleData
  SmoothManifolds.VectorFieldData SmoothManifolds.Collars
open Specs.Geo06.InwardBoundaryFlowout Specs.Geo06.CollarIsotopyTracks
open Set Filter Topology
open scoped ContDiff

universe u v

private theorem empty_tracks {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (c₀ c₁ : SmoothCollar S)
    (h : intrinsicBoundary S = ∅) :
    HasCollarTracks S c₀ c₁ := by
  have := collarSource_isEmpty S h
  have : IsEmpty (intrinsicBoundary S) :=
    ⟨fun q => isEmptyElim (α := CollarSource S) (q, timeZero)⟩
  let A : Set (CollarSource S × ℝ) := ∅
  let V : Set (M × ℝ) := ∅
  refine ⟨A, V, isOpen_empty, isOpen_empty, fun q => isEmptyElim q,
    ?_, (Homeomorph.empty (X := ↑A) (Y := ↑V)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h, V]
  · intro x
    exact isEmptyElim x
  · intro q
    exact isEmptyElim q
  · intro x
    exact isEmptyElim x
  · intro x
    exact isEmptyElim x
  · intro e d he hd x
    exact isEmptyElim x
  · intro e d he hd x
    exact isEmptyElim x

private noncomputable def snocEquiv (n : ℕ) :
    (Euclidean n × ℝ) ≃L[ℝ] Euclidean (n + 1) :=
  ({ toFun z := Fin.snoc z.1 z.2
     invFun z := (Fin.init z, z (Fin.last n))
     left_inv z := by ext <;> simp
     right_inv := Fin.snoc_init_self
     map_add' x y := by
       funext i
       refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
     map_smul' r x := by
       funext i
       refine Fin.lastCases ?_ (fun j => ?_) i <;> simp } :
       (Euclidean n × ℝ) ≃ₗ[ℝ] Euclidean (n + 1)).toContinuousLinearEquiv

private noncomputable def parameterProduct (n : ℕ) :
    ProductCoordinates (n + 1) .halfSpace 1 .euclidean .halfSpace where
  linearEquiv :=
    ({ toFun z := Fin.snoc (Fin.snoc (Fin.init z.1) (z.2 0)) (z.1 (Fin.last n))
       invFun z := (Fin.snoc (Fin.init (Fin.init z)) (z (Fin.last (n + 1))),
         fun _ => Fin.init z (Fin.last n))
       left_inv z := by
         apply Prod.ext
         · simp
         · funext i
           rw [Subsingleton.elim i 0]
           simp
       right_inv z := by simp
       map_add' x y := by
         funext i
         refine Fin.lastCases ?_ (fun j => ?_) i
         · simp
         · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Fin.init]
       map_smul' r x := by
         funext i
         refine Fin.lastCases ?_ (fun j => ?_) i
         · simp
         · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Fin.init] } :
         (Euclidean (n + 1) × Euclidean 1) ≃ₗ[ℝ] Euclidean (n + 1 + 1)).toContinuousLinearEquiv
  mem_model z := by
    change 0 ≤ (Fin.snoc (Fin.snoc (Fin.init z.1) (z.2 0)) (z.1 (Fin.last n)) :
      Euclidean (n + 1 + 1)) (Fin.last (n + 1)) ↔ 0 ≤ z.1 (Fin.last n) ∧ True
    simp

private theorem parameterProduct_apply (n : ℕ) (z : Euclidean (n + 1) × Euclidean 1) :
    (parameterProduct n).linearEquiv z =
      Fin.snoc (Fin.snoc (Fin.init z.1) (z.2 0)) (z.1 (Fin.last n)) := rfl

private def nonnegativeTime (t : CollarTime) : ↥(Ici (0 : ℝ)) := ⟨t.val, t.property.1⟩

private theorem nonnegativeTime_openEmbedding : IsOpenEmbedding nonnegativeTime := by
  have h : IsEmbedding nonnegativeTime :=
    (IsEmbedding.of_comp_iff (g := Subtype.val) IsEmbedding.subtypeVal).mp
      (IsEmbedding.subtypeVal (p := fun z => z ∈ Ico (0 : ℝ) 1))
  refine ⟨h, ?_⟩
  convert isOpen_Iio.preimage
    (continuous_subtype_val : Continuous (Subtype.val : ↥(Ici (0 : ℝ)) → ℝ)) using 1
  ext t
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property.2,
    fun ht => ⟨⟨t.val, t.property, ht⟩, rfl⟩⟩

private noncomputable def collarTimeInclusion :
    OpenPartialHomeomorph CollarTime ↥(Ici (0 : ℝ)) :=
  letI : Nonempty CollarTime := ⟨timeZero⟩
  nonnegativeTime_openEmbedding.toOpenPartialHomeomorph nonnegativeTime

private def collarMap {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (c : SmoothCollar S) : CollarSource S → M :=
  Subtype.val ∘ c.toHomeomorph

private theorem collarMap_openEmbedding {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} (c : SmoothCollar S) :
    IsOpenEmbedding (collarMap c) :=
  c.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.isOpenEmbedding

private noncomputable def collarSourceChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (n + 1) .halfSpace M}
    (b : ModelChart n .euclidean (intrinsicBoundary S)) :
    OpenPartialHomeomorph (CollarSource S) (HalfSpace (n + 1)) :=
  ((OpenPartialHomeomorph.refl (intrinsicBoundary S)).prod collarTimeInclusion).trans
    (boundaryTimeChart S b)

private instance halfSpace_nonempty (n : ℕ) : Nonempty (HalfSpace (n + 1)) :=
  ⟨⟨0, by simp [halfSpaceSet]⟩⟩

private noncomputable def collarChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (n + 1) .halfSpace M} (c : SmoothCollar S)
    (b : ModelChart n .euclidean (intrinsicBoundary S)) :
    ModelChart (n + 1) .halfSpace M :=
  (collarSourceChart b).lift_openEmbedding (collarMap_openEmbedding c)

private theorem collarSourceChart_source {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (n + 1) .halfSpace M}
    {e : ModelChart (n + 1) .halfSpace M} {b : ModelChart n .euclidean (intrinsicBoundary S)}
    (hb : IsFaceRestriction S e b) (x : CollarSource S) :
    x ∈ (collarSourceChart b).source ↔ x.1.val ∈ e.source := by
  have h : collarTimeInclusion.source = univ :=
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  rw [collarSourceChart, OpenPartialHomeomorph.trans_source, boundaryTimeChart_source hb,
    OpenPartialHomeomorph.prod_source, h]
  change (x.1 ∈ (OpenPartialHomeomorph.refl _).source ∧ x.2 ∈ univ) ∧
    (x.1.val ∈ e.source ∧ nonnegativeTime x.2 ∈ univ) ↔ _
  simp

private theorem collarChart_source {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (n + 1) .halfSpace M} (c : SmoothCollar S)
    {e : ModelChart (n + 1) .halfSpace M} {b : ModelChart n .euclidean (intrinsicBoundary S)}
    (hb : IsFaceRestriction S e b) (x : CollarSource S) :
    collarMap c x ∈ (collarChart c b).source ↔ x.1.val ∈ e.source := by
  rw [collarChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  rw [(collarMap_openEmbedding c).injective.mem_set_image]
  exact collarSourceChart_source hb x

private theorem collarChart_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (n + 1) .halfSpace M} (c : SmoothCollar S)
    {e : ModelChart (n + 1) .halfSpace M} {b : ModelChart n .euclidean (intrinsicBoundary S)}
    (hb : IsFaceRestriction S e b) (x : CollarSource S) (hx : x.1.val ∈ e.source) :
    ((collarChart c b) (collarMap c x)).val = collarCoordinates e x := by
  change (((collarSourceChart b).lift_openEmbedding (collarMap_openEmbedding c))
    (collarMap c x)).val = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply, collarSourceChart,
    OpenPartialHomeomorph.trans_apply]
  exact boundaryTimeChart_apply hb (x.1, nonnegativeTime x.2) hx

private theorem collarChart_mem {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (n + 1) .halfSpace M} (c : SmoothCollar S)
    {e : ModelChart (n + 1) .halfSpace M} (he : e ∈ S.smoothStructure.val)
    {b : ModelChart n .euclidean (intrinsicBoundary S)} (hb : IsFaceRestriction S e b) :
    collarChart c b ∈ S.smoothStructure.val := by
  let A := S.smoothStructure.val
  have hA := S.smoothStructure.property.1
  have hmax : maximalExtension (⊤ : ℕ∞) A = A :=
    S.smoothStructure.property.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hA)
      (SmoothManifolds.subset_maximalExtension hA)
  change collarChart c b ∈ A
  rw [← hmax]
  intro d hd
  have hlocal (p : M) (hp : p ∈ (collarChart c b).source) :
      ∃ (x : CollarSource S), x.1.val ∈ e.source ∧ collarMap c x = p := by
    rw [collarChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact ⟨x, (collarSourceChart_source hb x).mp hx, rfl⟩
  apply SmoothManifolds.contDiffCompatible_of_germs
  · intro p hp hpd
    obtain ⟨x, hx, rfl⟩ := hlocal p hp
    have hf := c.smooth_forward e d he hd x hx hpd
    have hh : (fun y : CollarSource S => ((collarChart c b) (collarMap c y)).val)
        =ᶠ[𝓝 x] collarCoordinates e := by
      filter_upwards [((e.open_source).preimage
        (continuous_subtype_val.comp continuous_fst)).mem_nhds hx] with y hy
      exact collarChart_apply c hb y hy
    obtain ⟨U, hU, hUx, F, hF, hEq⟩ := hf
    refine ⟨U, hU, ?_, F, hF, ?_⟩
    · change ((collarChart c b) (collarMap c x)).val ∈ U
      rw [collarChart_apply c hb x hx]
      exact hUx
    · rw [← (collarMap_openEmbedding c).map_nhds_eq x]
      exact (hh.fun_comp F).trans hEq
  · intro p hpd hp
    obtain ⟨x, hx, rfl⟩ := hlocal p hp
    have hdx : (c.toHomeomorph x).val ∈ d.source := hpd
    obtain ⟨U, hU, hUx, F, hF, hEq⟩ := c.smooth_inverse d e hd he
      (c.toHomeomorph x) hdx (by simpa using hx)
    refine ⟨U, hU, hUx, F, hF, ?_⟩
    rw [← (collarMap_openEmbedding c).map_nhds_eq x]
    change ∀ᶠ y in 𝓝 x, F (d (collarMap c y)).val = ((collarChart c b) (collarMap c y)).val
    have hEq' := hEq.comp_tendsto (c.toHomeomorph.continuous.continuousAt (x := x))
    filter_upwards [hEq', (e.open_source.preimage
      (continuous_subtype_val.comp continuous_fst)).mem_nhds hx] with y hy hye
    refine hy.trans ?_
    change collarCoordinates e (c.toHomeomorph.symm (c.toHomeomorph y)) = _
    rw [c.toHomeomorph.symm_apply_apply, collarChart_apply c hb y hye]


private theorem realLine_atlas :
    IsContDiffAtlas (⊤ : ℕ∞) ({realChart} : Set (ModelChart 1 .euclidean ℝ)) := by
  refine ⟨fun p => ⟨realChart, mem_singleton _, mem_univ p⟩, ?_⟩
  rintro e he d hd
  rcases mem_singleton_iff.mp he with rfl
  rcases mem_singleton_iff.mp hd with rfl
  apply SmoothManifolds.contDiffCompatible_of_germs <;>
    exact fun p _ _ => SmoothManifolds.LocalCoordinateExtension.self _ (fun y => (realChart y).val) p

section Product

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold (n + 1) .halfSpace M}
  {P : SmoothManifold (n + 1 + 1) .halfSpace (M × ℝ)}
  {U : Set (M × ℝ)} {hU : IsOpen U} {R : SmoothManifold (n + 1 + 1) .halfSpace U}

private theorem productChart_mem (hP : P.smoothStructure.val =
    maximalExtension (⊤ : ℕ∞) (productAtlas (parameterProduct n) S.smoothStructure.val {realChart}))
    {e : ModelChart (n + 1) .halfSpace M} (he : e ∈ S.smoothStructure.val) :
    productChart (parameterProduct n) e realChart ∈ P.smoothStructure.val := by
  rw [hP]
  exact SmoothManifolds.subset_maximalExtension
    (SmoothManifolds.productAtlas_isContDiffAtlas (parameterProduct n) _ _ _
      S.smoothStructure.property.1 realLine_atlas) ⟨e, he, realChart, mem_singleton _, rfl⟩

private theorem productBoundary (hP : P.smoothStructure.val =
    maximalExtension (⊤ : ℕ∞) (productAtlas (parameterProduct n) S.smoothStructure.val {realChart})) :
    intrinsicBoundary P = intrinsicBoundary S ×ˢ (univ : Set ℝ) := by
  ext p
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p.1
  let d := productChart (parameterProduct n) e realChart
  have hd := productChart_mem hP he
  have hdp : p ∈ d.source := by
    rw [SmoothManifolds.productChart_source]
    exact ⟨hp, mem_univ _⟩
  rw [SmoothManifolds.intrinsicBoundary_iff_chart P d hd p hdp]
  change (d p).val (Fin.last (n + 1)) = 0 ↔ _
  rw [SmoothManifolds.productChart_val, parameterProduct_apply, Fin.snoc_last]
  exact (SmoothManifolds.intrinsicBoundary_iff_chart S e he p.1 hp).symm.trans
    (by simp)

private noncomputable def restrictedProductChart
    (hU : IsOpen U) (h : Nonempty U) (e : ModelChart (n + 1) .halfSpace M) :
    ModelChart (n + 1 + 1) .halfSpace U :=
  (productChart (parameterProduct n) e realChart).subtypeRestr (s := ⟨U, hU⟩) h

private theorem restrictedProductChart_mem
    (hP : P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas (parameterProduct n) S.smoothStructure.val {realChart}))
    (hR : R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas P.smoothStructure.val U hU))
    (h : Nonempty U) {e : ModelChart (n + 1) .halfSpace M} (he : e ∈ S.smoothStructure.val) :
    restrictedProductChart hU h e ∈ R.smoothStructure.val := by
  rw [hR]
  exact SmoothManifolds.subset_maximalExtension (SmoothManifolds.openSubsetAtlas_isContDiffAtlas
    _ _ P.smoothStructure.property.1 U hU)
    ⟨h, _, productChart_mem hP he, rfl⟩

private theorem restrictedProductChart_source
    (hU : IsOpen U) (h : Nonempty U) (e : ModelChart (n + 1) .halfSpace M) (p : U) :
    p ∈ (restrictedProductChart hU h e).source ↔ p.val.1 ∈ e.source := by
  simp [restrictedProductChart, realChart]

private theorem restrictedProductChart_apply
    (hU : IsOpen U) (h : Nonempty U) (e : ModelChart (n + 1) .halfSpace M) (p : U) :
    ((restrictedProductChart hU h e) p).val =
      Fin.snoc (Fin.snoc (Fin.init (e p.val.1).val) p.val.2) ((e p.val.1).val (Fin.last n)) :=
  rfl

end Product

private theorem curve_derivative_changeChart
    {k : ℕ} {a : ModelKind} {N : Type v} [TopologicalSpace N]
    {T : SmoothManifold k a N} (B : TangentBundleStructure T)
    {I : Set ℝ} {γ : ℝ → N} {t : ℝ}
    (hg : ContinuousWithinAt γ I t) (ht : t ∈ I)
    {e d : ModelChart k a N} (he : e ∈ T.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hp : γ t ∈ e.source) (hpd : γ t ∈ d.source) (v : SmoothManifolds.TangentData.TangentSpace T (γ t))
    (hv : HasDerivWithinAt (fun s => (e (γ s)).val)
      (B.fiberCoordinates.equiv e he (γ t) hp v) I t) :
    HasDerivWithinAt (fun s => (d (γ s)).val)
      (B.fiberCoordinates.equiv d hd (γ t) hpd v) I t := by
  obtain ⟨O, hO, htO, F, hF, hEq⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (T.smoothStructure.property.1.2 e he d hd) hp hpd
  have hf := ((hF.contDiffAt (hO.mem_nhds htO)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hv
  have hvel := SmoothManifolds.TangentBundle.transition_jacobian T B.fiberCoordinates e d he hd
    (γ t) hp hpd O F hO htO hF hEq v
  rw [← hvel] at hf
  exact hf.congr_of_eventuallyEq_of_mem (hEq.comp_tendsto hg).symm ht

private noncomputable def blend (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 1)

private theorem blend_contDiff : ContDiff ℝ (⊤ : ℕ∞) blend :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem blend_bounds (s : ℝ) : blend s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem blend_zero : blend 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

private theorem blend_one : blend 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)


section CollarLines

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold (n + 1) .halfSpace M} {U : Set (M × ℝ)}

private def collarLinePoint (c : SmoothCollar S) (q : intrinsicBoundary S)
    (s : ℝ) (t : CollarTime) : M × ℝ := (collarMap c (q, t), s)

private theorem collarLinePoint_continuous (c : SmoothCollar S) (q : intrinsicBoundary S) (s : ℝ) :
    Continuous (collarLinePoint c q s) := by
  have h : Continuous (fun t : CollarTime => collarMap c (q, t)) :=
    (collarMap_openEmbedding c).continuous.comp (continuous_const.prodMk continuous_id)
  exact h.prodMk continuous_const

private def collarLineDomain (c : SmoothCollar S) (q : intrinsicBoundary S) (s : ℝ)
    (U : Set (M × ℝ)) : Set CollarTime := collarLinePoint c q s ⁻¹' U

private noncomputable def collarLine (c : SmoothCollar S) (q : intrinsicBoundary S)
    (s : ℝ) (p : U) : ℝ → U :=
  Function.extend (fun a : collarLineDomain c q s U => a.val.val)
    (fun a => ⟨collarLinePoint c q s a.val, a.property⟩) (fun _ => p)

private theorem collarLine_eq (c : SmoothCollar S) (q : intrinsicBoundary S)
    (s : ℝ) (p : U) (t : collarLineDomain c q s U) :
    collarLine c q s p t.val.val = ⟨collarLinePoint c q s t.val, t.property⟩ := by
  apply Function.Injective.extend_apply
  exact Subtype.val_injective.comp Subtype.val_injective

private theorem collarLine_continuousOn (c : SmoothCollar S) (q : intrinsicBoundary S)
    (s : ℝ) (p : U) :
    ContinuousOn (collarLine c q s p) (Subtype.val '' collarLineDomain c q s U) := by
  let f : collarLineDomain c q s U → ℝ := fun t => t.val.val
  have he : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have h : Continuous (collarLine c q s p ∘ f) := by
    have hc := (collarLinePoint_continuous c q s).comp
      (continuous_subtype_val : Continuous (Subtype.val : collarLineDomain c q s U → CollarTime))
    have hc : Continuous (fun z : collarLineDomain c q s U =>
        (⟨collarLinePoint c q s z.val, z.property⟩ : U)) := hc.subtype_mk _
    exact hc.congr (fun z => (collarLine_eq c q s p z).symm)
  have hrange : range f = Subtype.val '' collarLineDomain c q s U := by
    ext t
    exact ⟨fun ⟨z, hz⟩ => ⟨z.val, z.property, hz⟩, fun ⟨z, hz, hzt⟩ => ⟨⟨z, hz⟩, hzt⟩⟩
  rw [← hrange]
  rw [continuousOn_iff_continuous_domRestrict]
  exact (h.comp he.toHomeomorph.symm.continuous).congr (fun y =>
    congrArg (collarLine c q s p) (congrArg Subtype.val (he.toHomeomorph.apply_symm_apply y)))

private theorem collarLine_uniqueDiff {c : SmoothCollar S} {q : intrinsicBoundary S}
    {s : ℝ} (hU : IsOpen U) (t : collarLineDomain c q s U) :
    UniqueDiffWithinAt ℝ (Subtype.val '' collarLineDomain c q s U) t.val.val := by
  have ho : IsOpen (collarLineDomain c q s U) := hU.preimage (collarLinePoint_continuous c q s)
  have hnear : Subtype.val '' collarLineDomain c q s U ∈ 𝓝[Ici (0 : ℝ)] t.val.val := by
    change _ ∈ 𝓝[Ici (0 : ℝ)] (nonnegativeTime t.val).val
    rw [← map_nhds_subtype_val (nonnegativeTime t.val), mem_map]
    apply Filter.mem_of_superset
      ((nonnegativeTime_openEmbedding.isOpenMap _ ho).mem_nhds (mem_image_of_mem _ t.property))
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  have h : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t.val.val :=
    (uniqueDiffWithinAt_Ici _).mono (Ici_subset_Ici.mpr t.val.property.1)
  exact (h.inter' hnear).mono inter_subset_right

private def timeUnit (n : ℕ) : Euclidean (n + 1 + 1) := Pi.single (Fin.last (n + 1)) 1

private theorem collarLine_derivative {c : SmoothCollar S} {q : intrinsicBoundary S}
    {s : ℝ} (p : U) (hU : IsOpen U)
    {e : ModelChart (n + 1) .halfSpace M} {b : ModelChart n .euclidean (intrinsicBoundary S)}
    (hb : IsFaceRestriction S e b) (hq : q.val ∈ e.source)
    (t : collarLineDomain c q s U) :
    HasDerivWithinAt (fun r =>
      ((restrictedProductChart hU ⟨p⟩ (collarChart c b)) (collarLine c q s p r)).val)
      (timeUnit n) (Subtype.val '' collarLineDomain c q s U) t.val.val := by
  let z : Euclidean (n + 1) := Fin.snoc (Fin.init (e q.val).val) s
  have hd : HasDerivAt (fun r : ℝ => Fin.snoc z r) (timeUnit n) t.val.val := by
    have h := (snocEquiv (n + 1)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t.val.val
      ((hasDerivAt_const t.val.val z).prodMk (hasDerivAt_id t.val.val))
    change HasDerivAt (fun r => Fin.snoc z r) (snocEquiv (n + 1) (0, 1)) t.val.val at h
    have hu : snocEquiv (n + 1) (0, 1) = timeUnit n := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocEquiv, timeUnit]
    simpa only [hu] using h
  apply hd.hasDerivWithinAt.congr
  · rintro r ⟨r', hr', rfl⟩
    rw [collarLine_eq c q s p ⟨r', hr'⟩, restrictedProductChart_apply]
    change (Fin.snoc (Fin.snoc (Fin.init ((collarChart c b) (collarMap c (q, r'))).val) s)
      (((collarChart c b) (collarMap c (q, r'))).val (Fin.last n)) : Euclidean (n + 1 + 1)) = _
    rw [collarChart_apply c hb (q, r') hq]
    change (Fin.snoc (Fin.snoc (Fin.init (Fin.snoc (Fin.init (e q.val).val) _)) s)
      ((Fin.snoc (Fin.init (e q.val).val) _) (Fin.last n)) : Euclidean (n + 1 + 1)) = _
    rw [Fin.init_snoc, Fin.snoc_last]
  · rw [collarLine_eq c q s p t, restrictedProductChart_apply]
    change (Fin.snoc (Fin.snoc (Fin.init ((collarChart c b) (collarMap c (q, t.val))).val) s)
      (((collarChart c b) (collarMap c (q, t.val))).val (Fin.last n)) : Euclidean (n + 1 + 1)) = _
    rw [collarChart_apply c hb (q, t.val) hq]
    change (Fin.snoc (Fin.snoc (Fin.init (Fin.snoc (Fin.init (e q.val).val) _)) s)
      ((Fin.snoc (Fin.init (e q.val).val) _) (Fin.last n)) : Euclidean (n + 1 + 1)) = _
    rw [Fin.init_snoc, Fin.snoc_last]

end CollarLines


section CollarField

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold (n + 1) .halfSpace M}
  {P : SmoothManifold (n + 1 + 1) .halfSpace (M × ℝ)}
  {U : Set (M × ℝ)} {hU : IsOpen U} {R : SmoothManifold (n + 1 + 1) .halfSpace U}

/-- The coordinate time vector of a collar lifts to a smooth vertical field on
an open part of the product with the parameter line. -/
private theorem exists_collar_field
    (hP : P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas (parameterProduct n) S.smoothStructure.val {realChart}))
    (hR : R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas P.smoothStructure.val U hU))
    (B : TangentBundleStructure R) (c : SmoothCollar S)
    (hUc : ∀ p : U, p.val.1 ∈ c.neighborhood) :
    ∃ X : SmoothField B, IsStrictlyInward X ∧
      (∀ (q : intrinsicBoundary S) (s : ℝ) (p : U) (t : collarLineDomain c q s U)
        (d : ModelChart (n + 1 + 1) .halfSpace U) (hd : d ∈ R.smoothStructure.val)
        (htd : collarLine c q s p t.val.val ∈ d.source),
        HasDerivWithinAt (fun r => (d (collarLine c q s p r)).val)
          (B.fiberCoordinates.equiv d hd _ htd (X.val (collarLine c q s p t.val.val)))
          (Subtype.val '' collarLineDomain c q s U) t.val.val) ∧
      (∀ (p : U) (e : ModelChart (n + 1) .halfSpace M)
        (he : e ∈ S.smoothStructure.val) (hp : p.val.1 ∈ e.source),
        let d := restrictedProductChart hU ⟨p⟩ e
        (B.fiberCoordinates.equiv d (restrictedProductChart_mem hP hR ⟨p⟩ he)
          p ((restrictedProductChart_source hU ⟨p⟩ e p).mpr hp) (X.val p))
            ((Fin.last n).castSucc) = 0) := by
  classical
  let A := {e : ModelChart (n + 1 + 1) .halfSpace U // e ∈ R.smoothStructure.val}
  let adapted (d : A) : Prop :=
    ∃ (e : ModelChart (n + 1) .halfSpace M) (_he : e ∈ S.smoothStructure.val)
      (b : ModelChart n .euclidean (intrinsicBoundary S)) (_hb : IsFaceRestriction S e b)
      (h : Nonempty U), d.val = restrictedProductChart hU h (collarChart c b)
  obtain ⟨_, _, hface⟩ := SmoothManifolds.exists_boundary_smoothManifold S
  have cover (p : U) : ∃ d : A, adapted d ∧ p ∈ d.val.source := by
    let y := c.toHomeomorph.symm ⟨p.val.1, hUc p⟩
    obtain ⟨e, he, hy⟩ := S.smoothStructure.property.1.1 y.1.val
    obtain ⟨b, hbD, hb⟩ := hface e he ⟨⟨y.1, hy⟩⟩
    have hc : collarMap c y = p.val.1 :=
      congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p.val.1, hUc p⟩)
    refine ⟨⟨_, restrictedProductChart_mem hP hR ⟨p⟩ (collarChart_mem c he hb)⟩,
      ⟨e, he, b, hb, ⟨p⟩, rfl⟩, ?_⟩
    apply (restrictedProductChart_source hU ⟨p⟩ _ p).mpr
    rw [← hc]
    exact (collarChart_source c hb y).mpr hy
  let k (p : U) : A := (cover p).choose
  have hk (p : U) : adapted (k p) ∧ p ∈ (k p).val.source := (cover p).choose_spec
  let X : Section R := fun p =>
    (B.fiberCoordinates.equiv (k p).val (k p).property p (hk p).2).symm (timeUnit n)
  have hX (p : U) :
      B.fiberCoordinates.equiv (k p).val (k p).property p (hk p).2 (X p) = timeUnit n :=
    LinearEquiv.apply_symm_apply _ _
  have hline (q : intrinsicBoundary S) (s : ℝ) (p : U) (t : collarLineDomain c q s U)
      (d : A) (ha : adapted d) (htd : collarLine c q s p t.val.val ∈ d.val.source) :
      HasDerivWithinAt (fun r => (d.val (collarLine c q s p r)).val) (timeUnit n)
        (Subtype.val '' collarLineDomain c q s U) t.val.val := by
    obtain ⟨e, he, b, hb, h, hd⟩ := ha
    rw [hd, collarLine_eq c q s p t] at htd
    have hq := (collarChart_source c hb (q, t.val)).mp
      ((restrictedProductChart_source hU h _ _).mp htd)
    rw [hd]
    exact collarLine_derivative p hU hb hq t
  have hvel (q : intrinsicBoundary S) (s : ℝ) (p : U) (t : collarLineDomain c q s U)
      (d : A) (htd : collarLine c q s p t.val.val ∈ d.val.source) :
      HasDerivWithinAt (fun r => (d.val (collarLine c q s p r)).val)
        (B.fiberCoordinates.equiv d.val d.property _ htd (X (collarLine c q s p t.val.val)))
        (Subtype.val '' collarLineDomain c q s U) t.val.val := by
    let y := collarLine c q s p t.val.val
    have ht := mem_image_of_mem (f := (Subtype.val : CollarTime → ℝ)) t.property
    apply curve_derivative_changeChart B ((collarLine_continuousOn c q s p) _ ht) ht
      (k y).property d.property (hk y).2 htd (X y)
    rw [hX y]
    exact hline q s p t (k y) (hk y).1 (hk y).2
  have hcoords (p : U) (d : A) (ha : adapted d) (hp : p ∈ d.val.source) :
      B.fiberCoordinates.equiv d.val d.property p hp (X p) = timeUnit n := by
    let y := c.toHomeomorph.symm ⟨p.val.1, hUc p⟩
    have hpt : collarLinePoint c y.1 p.val.2 y.2 = p.val := by
      apply Prod.ext
      · exact congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p.val.1, hUc p⟩)
      · rfl
    let t : collarLineDomain c y.1 p.val.2 U := ⟨y.2, hpt ▸ p.property⟩
    have hy : collarLine c y.1 p.val.2 p t.val.val = p :=
      (collarLine_eq c y.1 _ p t).trans (Subtype.ext hpt)
    have hpd : collarLine c y.1 p.val.2 p t.val.val ∈ d.val.source := by rw [hy]; exact hp
    have hu := collarLine_uniqueDiff hU t
    have hv := ((hvel y.1 p.val.2 p t d hpd).derivWithin hu).symm.trans
      ((hline y.1 p.val.2 p t d ha hpd).derivWithin hu)
    revert hv
    generalize collarLine c y.1 p.val.2 p t.val.val = z at hy hpd ⊢
    cases hy
    exact id
  have hXs : letI := B.topology
      IsSmoothMap R B.manifold (fun p => ⟨p, X p⟩) := by
    intro p
    have hsmooth : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) R.smoothStructure.val
        (fun _ => timeUnit n) p := by
      refine ⟨continuousAt_const, fun e _ _ => ?_⟩
      exact ⟨univ, isOpen_univ, mem_univ _, fun _ => timeUnit n, contDiffOn_const, EventuallyEq.rfl⟩
    exact SmoothManifolds.VectorFields.section_smoothAt_of_coordinates R B X p
      (k p).val (k p).property (hk p).2 (k p).val.source (k p).val.open_source (hk p).2
      Subset.rfl (fun _ => timeUnit n) hsmooth
      (fun q hq => (hcoords q (k p) (hk p).1 hq).symm)
  refine ⟨⟨X, hXs⟩, ?_, (fun q s p t d hd ht => hvel q s p t ⟨d, hd⟩ ht), ?_⟩
  · intro q d hd hq
    obtain ⟨r, hr, hscale⟩ := SmoothManifolds.boundary_transition_positive R q
      (k q.val).val d (k q.val).property hd (hk q.val).2 hq
      (B.fiberCoordinates.equiv _ _ _ _) (B.fiberCoordinates.equiv _ _ _ _)
      (B.fiberCoordinates.isCoordinates _ _ _ _) (B.fiberCoordinates.isCoordinates _ _ _ _)
    change 0 < B.fiberCoordinates.equiv d hd q.val hq (X q.val) (Fin.last (n + 1))
    rw [hscale, hX]
    simpa [timeUnit] using hr
  · intro p e he hp
    let d := restrictedProductChart hU ⟨p⟩ e
    let hd := restrictedProductChart_mem hP hR ⟨p⟩ he
    let y := c.toHomeomorph.symm ⟨p.val.1, hUc p⟩
    have hpt : collarLinePoint c y.1 p.val.2 y.2 = p.val := by
      apply Prod.ext
      · exact congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p.val.1, hUc p⟩)
      · rfl
    let t : collarLineDomain c y.1 p.val.2 U := ⟨y.2, hpt ▸ p.property⟩
    have hy : collarLine c y.1 p.val.2 p t.val.val = p :=
      (collarLine_eq c y.1 _ p t).trans (Subtype.ext hpt)
    have hpd : collarLine c y.1 p.val.2 p t.val.val ∈ d.source :=
      by rw [hy]; exact (restrictedProductChart_source hU ⟨p⟩ e p).mpr hp
    have hv := hvel y.1 p.val.2 p t ⟨d, hd⟩ hpd
    let D : Euclidean (n + 1 + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n).castSucc
    have hD := D.hasFDerivAt.comp_hasDerivWithinAt t.val.val hv
    have heq : EqOn (fun r => D (d (collarLine c y.1 p.val.2 p r)).val)
        (fun _ => p.val.2) (Subtype.val '' collarLineDomain c y.1 p.val.2 U) := by
      rintro r ⟨z, hz, rfl⟩
      change D (d (collarLine c y.1 p.val.2 p z.val)).val = p.val.2
      rw [collarLine_eq c y.1 p.val.2 p ⟨z, hz⟩]
      change ((d _).val) (Fin.last n).castSucc = _
      rw [restrictedProductChart_apply, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    have hs := (hasDerivWithinAt_const t.val.val
      (Subtype.val '' collarLineDomain c y.1 p.val.2 U) p.val.2).congr heq
      (heq (mem_image_of_mem _ t.property))
    have hu := collarLine_uniqueDiff hU t
    have hh := (hD.derivWithin hu).symm.trans (hs.derivWithin hu)
    change D (B.fiberCoordinates.equiv d hd _ hpd (X (collarLine c y.1 p.val.2 p t.val.val))) = 0 at hh
    revert hh
    generalize collarLine c y.1 p.val.2 p t.val.val = z at hy hpd ⊢
    cases hy
    exact id

end CollarField


section Interpolation

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold (n + 1) .halfSpace M}
  {P : SmoothManifold (n + 1 + 1) .halfSpace (M × ℝ)}
  {U : Set (M × ℝ)} {hU : IsOpen U} {R : SmoothManifold (n + 1 + 1) .halfSpace U}

private theorem smooth_parameter_weight
    (hP : P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas (parameterProduct n) S.smoothStructure.val {realChart}))
    (hR : R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas P.smoothStructure.val U hU))
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    SmoothScalar R (fun p => w p.val.2) := by
  intro p
  have hh : Continuous (fun p : U => w p.val.2) :=
    hw.continuous.comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨(continuous_pi (fun (_ : Fin 1) => hh)).continuousAt, ?_⟩
  intro d hd hp
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p.val.1
  let e' := restrictedProductChart hU ⟨p⟩ e
  have h' := SmoothManifolds.chartContDiffAt_of_compatible
    (R.smoothStructure.property.1.2 d hd e' (restrictedProductChart_mem hP hR ⟨p⟩ he))
    hp ((restrictedProductChart_source hU ⟨p⟩ e p).mpr hpe)
  obtain ⟨O, hO, hpO, F, hF, hEq⟩ := h'
  refine ⟨O, hO, hpO, (fun x _ => w (F x (Fin.last n).castSucc)), ?_, ?_⟩
  · apply contDiffOn_pi.mpr
    intro i
    let D : Euclidean (n + 1 + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n).castSucc
    exact hw.contDiffOn.comp (D.contDiff.contDiffOn.comp hF (mapsTo_univ _ _)) (mapsTo_univ _ _)
  · filter_upwards [hEq] with q hq
    change F (d q).val = (e' q).val at hq
    rw [hq]
    simp [e', restrictedProductChart_apply]

private noncomputable def interpolateFields
    (hP : P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas (parameterProduct n) S.smoothStructure.val {realChart}))
    (hR : R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas P.smoothStructure.val U hU))
    {B : TangentBundleStructure R} (X₀ X₁ : SmoothField B) : SmoothField B where
  val p := (1 - blend p.val.2) • X₀.val p + blend p.val.2 • X₁.val p
  smooth := by
    let := B.topology
    have h₀ := (SmoothManifolds.TangentBundle.operations_smooth R B R id X₀.val X₀.val
      (fun p => 1 - blend p.val.2)).2 X₀.smooth
      (smooth_parameter_weight hP hR (contDiff_const.sub blend_contDiff))
    have h₁ := (SmoothManifolds.TangentBundle.operations_smooth R B R id X₁.val X₁.val
      (fun p => blend p.val.2)).2 X₁.smooth (smooth_parameter_weight hP hR blend_contDiff)
    exact (SmoothManifolds.TangentBundle.operations_smooth R B R id _ _ (fun _ => 0)).1 h₀ h₁

private theorem interpolate_inward {B : TangentBundleStructure R}
    (X₀ X₁ : SmoothField B)
    (hP : P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas (parameterProduct n) S.smoothStructure.val {realChart}))
    (hR : R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas P.smoothStructure.val U hU))
    (h₀ : IsStrictlyInward X₀) (h₁ : IsStrictlyInward X₁) :
    IsStrictlyInward (interpolateFields hP hR X₀ X₁) := by
  intro q e he hq
  have h₀ := h₀ q e he hq
  have h₁ := h₁ q e he hq
  change 0 < _ at h₀ h₁
  change 0 < B.fiberCoordinates.equiv e he q.val hq
    ((1 - blend q.val.val.2) • X₀.val q.val + blend q.val.val.2 • X₁.val q.val)
      (Fin.last (n + 1))
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hlo, hhi⟩ := blend_bounds q.val.val.2
  by_cases h : blend q.val.val.2 = 0
  · simpa [h] using h₀
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hhi) h₀.le)
      (mul_pos (lt_of_le_of_ne hlo (Ne.symm h)) h₁)

private theorem endpoint_field_integral
    {B : TangentBundleStructure R} {X Y : SmoothField B} {c : SmoothCollar S}
    (hY : ∀ (q : intrinsicBoundary S) (s : ℝ) (p : U) (t : collarLineDomain c q s U)
      (d : ModelChart (n + 1 + 1) .halfSpace U) (hd : d ∈ R.smoothStructure.val)
      (htd : collarLine c q s p t.val.val ∈ d.source),
        HasDerivWithinAt (fun r => (d (collarLine c q s p r)).val)
          (B.fiberCoordinates.equiv d hd _ htd (Y.val (collarLine c q s p t.val.val)))
          (Subtype.val '' collarLineDomain c q s U) t.val.val)
    {q : intrinsicBoundary S} {s b : ℝ} {p : U}
    (heq : ∀ z : U, z.val.2 = s → X.val z = Y.val z)
    (hseg : Icc 0 b ⊆ Subtype.val '' collarLineDomain c q s U) :
    IsIntegralOn X (Icc 0 b) (collarLine c q s p) := by
  refine ⟨(collarLine_continuousOn c q s p).mono hseg, ?_⟩
  intro r hr d hd hrd
  obtain ⟨z, hz, rfl⟩ := hseg hr
  have hparam : (collarLine c q s p z.val).val.2 = s := by
    rw [collarLine_eq c q s p ⟨z, hz⟩]
    rfl
  rw [heq _ hparam]
  exact (hY q s p ⟨z, hz⟩ d hd hrd).mono hseg

end Interpolation


section TrackDomain

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private def scaleTime (t : CollarTime) (v : ↥(Icc (0 : ℝ) 1)) : CollarTime :=
  ⟨v.val * t.val, mul_nonneg v.property.1 t.property.1,
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right v.property.2 t.property.1)
      t.property.2⟩

private def trackInitialSegment (c₀ c₁ : SmoothCollar S) (U : Set (M × ℝ)) :
    Set (CollarSource S × ℝ) :=
  {x | ∀ v : ↥(Icc (0 : ℝ) 1),
    (collarMap c₀ (x.1.1, scaleTime x.1.2 v), x.2) ∈ U ∧
    (collarMap c₁ (x.1.1, scaleTime x.1.2 v), x.2) ∈ U}

private theorem trackInitialSegment_open (c₀ c₁ : SmoothCollar S) {U : Set (M × ℝ)}
    (hU : IsOpen U) : IsOpen (trackInitialSegment c₀ c₁ U) := by
  let T := ↥(Icc (0 : ℝ) 1)
  have : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (c : SmoothCollar S) (y : (CollarSource S × ℝ) × T) : M × ℝ :=
    (collarMap c (y.1.1.1, scaleTime y.1.1.2 y.2), y.1.2)
  have h (c : SmoothCollar S) : Continuous (f c) := by
    have ht : Continuous (fun y : (CollarSource S × ℝ) × T => scaleTime y.1.1.2 y.2) := by
      have h₁ : Continuous (fun y : (CollarSource S × ℝ) × T => (show ↥(Icc (0 : ℝ) 1) from y.2).val) :=
        continuous_subtype_val.comp continuous_snd
      have h₂ : Continuous (fun y : (CollarSource S × ℝ) × T => y.1.1.2.val) := by fun_prop
      exact (h₁.mul h₂).subtype_mk _
    exact ((collarMap_openEmbedding c).continuous.comp
      ((by fun_prop : Continuous fun y : (CollarSource S × ℝ) × T => y.1.1.1).prodMk ht))
      |>.prodMk (by fun_prop)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact isCompact_univ.eventually_forall_of_forall_eventually
    (K := (univ : Set T)) (P := fun z v => f c₀ (z,v) ∈ U ∧ f c₁ (z,v) ∈ U)
    (fun v _ => ((hU.preimage (h c₀)).inter (hU.preimage (h c₁))).mem_nhds (hx v))
    |>.mono (fun _ hz v => hz v trivial)

private theorem trackInitialSegment_zero (c₀ c₁ : SmoothCollar S) {U : Set (M × ℝ)}
    (hU : intrinsicBoundary S ×ˢ (univ : Set ℝ) ⊆ U)
    (q : intrinsicBoundary S) (s : ℝ) :
    ((q, timeZero), s) ∈ trackInitialSegment c₀ c₁ U := by
  intro v
  have hzero : scaleTime timeZero v = timeZero := Subtype.ext (mul_zero _)
  simpa only [hzero, collarMap, Function.comp_apply, c₀.zero_section, c₁.zero_section]
    using And.intro (hU ⟨q.property, mem_univ s⟩) (hU ⟨q.property, mem_univ s⟩)

private theorem trackInitialSegment_mem (c₀ c₁ : SmoothCollar S) {U : Set (M × ℝ)}
    {x : CollarSource S × ℝ} (hx : x ∈ trackInitialSegment c₀ c₁ U)
    (r : ℝ) (hr : r ∈ Icc 0 x.1.2.val) :
    let t : CollarTime := ⟨r, hr.1, hr.2.trans_lt x.1.2.property.2⟩
    (collarMap c₀ (x.1.1, t), x.2) ∈ U ∧ (collarMap c₁ (x.1.1, t), x.2) ∈ U := by
  intro t
  obtain ⟨v, hv⟩ : ∃ v : ↥(Icc (0 : ℝ) 1), scaleTime x.1.2 v = t := by
    by_cases he : x.1.2.val = 0
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, Subtype.ext ?_⟩
      exact (zero_mul _).trans ((le_antisymm (hr.2.trans_eq he) hr.1).symm)
    · have hpos : 0 < x.1.2.val := lt_of_le_of_ne x.1.2.property.1 (Ne.symm he)
      refine ⟨⟨r / x.1.2.val, div_nonneg hr.1 hpos.le, (div_le_one hpos).mpr hr.2⟩,
        Subtype.ext (div_mul_cancel₀ _ he)⟩
  simpa only [hv] using hx v

private def collarInputEmbedding {Q : Type v} [TopologicalSpace Q]
    (E : Q ≃ₜ intrinsicBoundary S × ℝ) :
    CollarSource S × ℝ → Q × ↥(Ici (0 : ℝ)) :=
  fun x => (E.symm (x.1.1, x.2), nonnegativeTime x.1.2)

private theorem collarInput_isOpenEmbedding {Q : Type v} [TopologicalSpace Q]
    (E : Q ≃ₜ intrinsicBoundary S × ℝ) : IsOpenEmbedding (collarInputEmbedding E) := by
  let swap : (CollarSource S × ℝ) ≃ₜ (intrinsicBoundary S × ℝ) × CollarTime :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (E.symm.isOpenEmbedding.prodMap nonnegativeTime_openEmbedding).comp swap.isOpenEmbedding

end TrackDomain

section CoordinateConversion

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold (n + 1) .halfSpace M}
  {P : SmoothManifold (n + 1 + 1) .halfSpace (M × ℝ)}
  {U : Set (M × ℝ)} {hU : IsOpen U} {R : SmoothManifold (n + 1 + 1) .halfSpace U}

private def swapCoordinates (z : Euclidean (n + 1 + 1)) : Euclidean (n + 1 + 1) :=
  Fin.snoc (Fin.snoc (Fin.init (Fin.init z)) (z (Fin.last (n + 1)))) (Fin.init z (Fin.last n))

private theorem swapCoordinates_snoc (v : Euclidean n) (t s : ℝ) :
    swapCoordinates (Fin.snoc (Fin.snoc v t) s) = Fin.snoc (Fin.snoc v s) t := by
  simp [swapCoordinates]

private theorem swapCoordinates_swap (z : Euclidean (n + 1 + 1)) :
    swapCoordinates (swapCoordinates z) = z := by
  simp only [swapCoordinates, Fin.init_snoc, Fin.snoc_last, Fin.snoc_init_self]

private theorem swapCoordinates_contDiff : ContDiff ℝ (⊤ : ℕ∞)
    (swapCoordinates (n := n)) := by
  have hi (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Fin.init : Euclidean (m + 1) → Euclidean m) :=
    contDiff_pi.mpr (fun i =>
      (ContinuousLinearMap.proj (R := ℝ) i.castSucc : Euclidean (m + 1) →L[ℝ] ℝ).contDiff)
  exact (snocEquiv (n + 1)).contDiff.comp
    (((snocEquiv n).contDiff.comp (((hi n).comp (hi (n + 1))).prodMk
      (ContinuousLinearMap.proj (R := ℝ) (Fin.last (n + 1))).contDiff)).prodMk
        ((ContinuousLinearMap.proj (R := ℝ) (Fin.last n)).contDiff.comp (hi (n + 1))))

private theorem restrictedProductChart_swap
    (hU : IsOpen U) (h : Nonempty U) (e : ModelChart (n + 1) .halfSpace M) (p : U) :
    ((restrictedProductChart hU h e) p).val = swapCoordinates (Fin.snoc (e p.val.1).val p.val.2) := by
  rw [restrictedProductChart_apply, ← Fin.snoc_init_self (e p.val.1).val, swapCoordinates_snoc]
  simp only [Fin.init_snoc, Fin.snoc_last]

private theorem flowCoordinates_swap (hU : IsOpen U) (h : Nonempty U)
    (e : ModelChart (n + 1) .halfSpace M) (q : intrinsicBoundary R) (t : CollarTime)
    (p : intrinsicBoundary S) (hp : p.val = q.val.val.1) :
    coordinates (restrictedProductChart hU h e) (q, t.val) =
      swapCoordinates (Fin.snoc (collarCoordinates e (p, t)) q.val.val.2) := by
  have hj : coordinates (restrictedProductChart hU h e) (q, t.val) =
      Fin.snoc (Fin.init ((restrictedProductChart hU h e) q.val).val) t.val := rfl
  rw [hj, restrictedProductChart_apply, Fin.init_snoc]
  change Fin.snoc (Fin.snoc (Fin.init (e q.val.val.1).val) q.val.val.2) t.val =
    swapCoordinates (Fin.snoc (Fin.snoc (Fin.init (e p.val).val) t.val) q.val.val.2)
  rw [swapCoordinates_snoc, hp]

private theorem swap_extension {Y : Type v} [TopologicalSpace Y]
    {f g : Y → Euclidean (n + 1 + 1)} {x : Y}
    (h : LocalCoordinateExtension (⊤ : ℕ∞) (swapCoordinates ∘ f) (swapCoordinates ∘ g) x) :
    LocalCoordinateExtension (⊤ : ℕ∞) f g x := by
  obtain ⟨O, hO, hx, H, hH, heq⟩ := h
  refine ⟨swapCoordinates ⁻¹' O, hO.preimage swapCoordinates_contDiff.continuous, hx,
    swapCoordinates ∘ H ∘ swapCoordinates, ?_, ?_⟩
  · exact swapCoordinates_contDiff.contDiffOn.comp
      (hH.comp swapCoordinates_contDiff.contDiffOn (mapsTo_preimage _ _)) (mapsTo_univ _ _)
  · filter_upwards [heq] with y hy
    change swapCoordinates (H (swapCoordinates (f y))) = g y
    change H (swapCoordinates (f y)) = swapCoordinates (g y) at hy
    rw [hy, swapCoordinates_swap]

end CoordinateConversion


section FlowoutTrack

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold (n + 1) .halfSpace M}
  {P : SmoothManifold (n + 1 + 1) .halfSpace (M × ℝ)}
  {U : Set (M × ℝ)} {hU : IsOpen U} {R : SmoothManifold (n + 1 + 1) .halfSpace U}

private theorem track_from_flowout
    (c₀ c₁ : SmoothCollar S) (q₀ : intrinsicBoundary S)
    (hU₀ : intrinsicBoundary S ×ˢ (univ : Set ℝ) ⊆ U)
    (hP : P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas (parameterProduct n) S.smoothStructure.val {realChart}))
    (hR : R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas P.smoothStructure.val U hU))
    {B : TangentBundleStructure R} {X : SmoothField B}
    (E : intrinsicBoundary R ≃ₜ intrinsicBoundary S × ℝ)
    (hE : ∀ q, ((E q).1.val, (E q).2) = q.val.val)
    {W : Set (intrinsicBoundary R × ℝ)} {F : W → U} (hF : IsFlowout X W F)
    (hD : HasDiffeomorphicRestriction W F)
    (hparam : ∀ w : W, (F w).val.2 = (E w.val.1).2)
    (hend : ∀ (x : CollarSource S × ℝ), x ∈ trackInitialSegment c₀ c₁ U →
      ∀ w : W, E w.val.1 = (x.1.1, x.2) → w.val.2 = x.1.2.val →
      (x.2 = 0 → (F w).val.1 = collarMap c₀ x.1) ∧
      (x.2 = 1 → (F w).val.1 = collarMap c₁ x.1)) :
    HasCollarTracks S c₀ c₁ := by
  classical
  obtain ⟨A, V, hA, hV, hAz, _, H, hHF, hHs⟩ := hD
  let qR := E.symm (q₀, 0)
  let w₀ : W := ⟨(qR, 0), hF.zero_mem qR⟩
  let a₀ : A := ⟨w₀, hAz qR w₀.property⟩
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty V := ⟨H a₀⟩
  have : Nonempty (CollarSource S × ℝ) := ⟨((q₀, timeZero), 0)⟩
  let L := collarInputEmbedding E
  let i : A → intrinsicBoundary R × ↥(Ici (0 : ℝ)) :=
    nonnegativeDomainMap W hF.isRelativelyOpen.1 ∘ Subtype.val
  let j : V → M × ℝ := Subtype.val ∘ (Subtype.val : V → U)
  have hL : IsOpenEmbedding L := collarInput_isOpenEmbedding E
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.comp
      (nonnegativeDomainMap_isOpenEmbedding W hF.isRelativelyOpen.1 hF.isRelativelyOpen.2)
      hA.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal
  let l := hL.toOpenPartialHomeomorph L
  let i' := hi.toOpenPartialHomeomorph i
  let j' := hj.toOpenPartialHomeomorph j
  let good := trackInitialSegment c₀ c₁ U
  let K := (((l.trans i'.symm).trans H.toOpenPartialHomeomorph).trans j').restrOpen good
    (trackInitialSegment_open c₀ c₁ hU)
  have hsource (x : CollarSource S × ℝ) : x ∈ K.source ↔ L x ∈ range i ∧ x ∈ good := by
    change x ∈ (((l.trans i'.symm).trans H.toOpenPartialHomeomorph).trans j').source ∩ good ↔ _
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.symm_source, l, i', j', IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
      Homeomorph.toOpenPartialHomeomorph_source, mem_univ, true_and, and_true]
  let K' := K.toHomeomorphSourceTarget
  let aAt (x : K.source) : A := i'.symm (L x.val)
  have haAt (x : K.source) : i (aAt x) = L x.val :=
    hi.toOpenPartialHomeomorph_right_inv i ((hsource x.val).mp x.property).1
  have haAtcont : Continuous aAt := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : L x.val ∈ i'.target := by
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ((hsource x.val).mp x.property).1
    have h : Continuous (fun z : K.source => L z.val) :=
      hL.continuous.comp continuous_subtype_val
    exact ContinuousAt.comp (f := fun z : K.source => L z.val)
      (i'.symm.continuousAt hx) h.continuousAt
  have hk (x : K.source) : (K' x).val = j (H (aAt x)) := by
    change K x.val = _
    simp only [K, OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.trans_apply,
      l, j', IsOpenEmbedding.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_apply]
    rfl
  have haBase (x : K.source) : E (aAt x).val.val.1 = (x.val.1.1, x.val.2) := by
    have he := congrArg (fun y => E y.1) (haAt x)
    exact he.trans (E.apply_symm_apply _)
  have haTime (x : K.source) : (aAt x).val.val.2 = x.val.1.2.val :=
    congrArg (fun y => y.2.val) (haAt x)
  have hImg (x : K.source) : (K' x).val = (F (aAt x).val).val :=
    (hk x).trans (congrArg Subtype.val (hHF (aAt x)))
  have hparam' (x : K.source) : (K' x).val.2 = x.val.2 := by
    rw [hImg, hparam, haBase]
  have hz (q : intrinsicBoundary S) (s : ℝ) : ((q, timeZero), s) ∈ K.source := by
    let q' := E.symm (q, s)
    let w : W := ⟨(q', 0), hF.zero_mem q'⟩
    exact (hsource _).mpr ⟨⟨⟨w, hAz q' w.property⟩, rfl⟩,
      trackInitialSegment_zero c₀ c₁ hU₀ q s⟩
  have hzero (q : intrinsicBoundary S) (s : ℝ) (hx : ((q, timeZero), s) ∈ K.source) :
      (K' ⟨((q, timeZero), s), hx⟩).val = (q.val, s) := by
    let x : K.source := ⟨((q, timeZero), s), hx⟩
    have htime : (aAt x).val.val.2 = 0 := haTime x
    have hw : (aAt x).val = ⟨((aAt x).val.val.1, 0), hF.zero_mem _⟩ :=
      Subtype.ext (Prod.ext rfl htime)
    change (K' x).val = _
    rw [hImg, hw, hF.zero, ← hE, haBase]
  let vAt (y : K.target) : V := j'.symm y.val
  have hvRange (y : K.target) : y.val ∈ range j :=
    ⟨H (aAt (K'.symm y)), (hk (K'.symm y)).symm.trans (congrArg Subtype.val (K'.apply_symm_apply y))⟩
  have hvAt (y : K.target) : j (vAt y) = y.val :=
    hj.toOpenPartialHomeomorph_right_inv j (hvRange y)
  have hvAtcont : Continuous vAt := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hy : y.val ∈ j'.target := by
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact hvRange y
    exact (j'.symm.continuousAt hy).comp continuousAt_subtype_val
  have hback (y : K.target) : H.symm (vAt y) = aAt (K'.symm y) := by
    apply H.injective
    apply hj.injective
    rw [H.apply_symm_apply, hvAt, ← hk, K'.apply_symm_apply]
  have hfirst (x : K.source) :
      (E (aAt x).val.val.1).1.val = (aAt x).val.val.1.val.val.1 :=
    congrArg Prod.fst (hE (aAt x).val.val.1)
  have hsecond (x : K.source) : x.val.2 = (aAt x).val.val.1.val.val.2 := by
    rw [← congrArg Prod.snd (hE (aAt x).val.val.1), haBase]
  have hbsource (x : K.source) : x.val.1.1.val = (aAt x).val.val.1.val.val.1 := by
    simpa only [haBase] using hfirst x
  have hbcoords (e : ModelChart (n + 1) .halfSpace M) (h : Nonempty U) (x : K.source) :
      coordinates (restrictedProductChart hU h e) (aAt x).val.val =
        swapCoordinates (Fin.snoc (collarCoordinates e x.val.1) x.val.2) := by
    have hx := flowCoordinates_swap hU h e (aAt x).val.val.1 x.val.1.2 x.val.1.1 (hbsource x)
    rw [← hsecond x] at hx
    have he : ((aAt x).val.val.1, x.val.1.2.val) = (aAt x).val.val :=
      Prod.ext rfl (haTime x).symm
    rwa [he] at hx
  refine ⟨K.source, K.target, K.open_source, K.open_target, hz, ?_, K', hparam', hzero,
    ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h := (K' ⟨((⟨y.1, hy.1⟩, timeZero), y.2), hz ⟨y.1, hy.1⟩ y.2⟩).property
    rw [hzero] at h
    exact h
  · intro x hx
    rw [hImg]
    exact (hend x.val ((hsource x.val).mp x.property).2 (aAt x).val (haBase x) (haTime x)).1 hx
  · intro x hx
    rw [hImg]
    exact (hend x.val ((hsource x.val).mp x.property).2 (aAt x).val (haBase x) (haTime x)).2 hx
  · intro e d he hd x hxe hxd
    let h : Nonempty U := ⟨F (aAt x).val⟩
    let e' := restrictedProductChart hU h e
    let d' := restrictedProductChart hU h d
    have hxe' : (aAt x).val.val.1.val ∈ e'.source := by
      apply (restrictedProductChart_source hU h e _).mpr
      rwa [← hbsource x]
    have hxd' : F (aAt x).val ∈ d'.source := by
      apply (restrictedProductChart_source hU h d _).mpr
      rwa [← hImg x]
    have hh := hF.smooth e' d' (restrictedProductChart_mem hP hR h he)
      (restrictedProductChart_mem hP hR h hd) (aAt x).val hxe' hxd'
    have hh := SmoothManifolds.LocalCoordinateExtension.precomp
      (h := fun y : K.source => (aAt y).val) hh
      ((continuous_subtype_val.comp haAtcont).continuousAt (x := x)) rfl
    apply swap_extension
    have hs : (swapCoordinates ∘ fun z : K.source =>
        Fin.snoc (collarCoordinates e z.val.1) z.val.2) =
        (fun z : K.source => coordinates e' (aAt z).val.val) :=
      funext (fun z => (hbcoords e h z).symm)
    have ht : (swapCoordinates ∘ fun z : K.source =>
        Fin.snoc (d (K' z).val.1).val (K' z).val.2) =
        (fun z : K.source => (d' (F (aAt z).val)).val) := by
      funext z
      change swapCoordinates (Fin.snoc (d (K' z).val.1).val (K' z).val.2) = _
      rw [hImg z]
      exact (restrictedProductChart_swap hU h d _).symm
    rw [hs, ht]
    exact hh
  · intro d e hd he y hyd hye
    let h : Nonempty U := ⟨(vAt y).val⟩
    let e' := restrictedProductChart hU h e
    let d' := restrictedProductChart hU h d
    have hyd' : (vAt y).val ∈ d'.source := by
      apply (restrictedProductChart_source hU h d _).mpr
      change (j (vAt y)).1 ∈ d.source
      rwa [hvAt]
    have hye' : (H.symm (vAt y)).val.val.1.val ∈ e'.source := by
      rw [hback]
      apply (restrictedProductChart_source hU h e _).mpr
      rwa [← hbsource]
    have hh := hHs d' e' (restrictedProductChart_mem hP hR h hd)
      (restrictedProductChart_mem hP hR h he) (vAt y) hyd' hye'
    have hh := SmoothManifolds.LocalCoordinateExtension.precomp (h := vAt)
      hh hvAtcont.continuousAt rfl
    apply swap_extension
    have hs : (swapCoordinates ∘ fun z : K.target =>
        Fin.snoc (d z.val.1).val z.val.2) = (fun z : K.target => (d' (vAt z).val).val) := by
      funext z
      have hx := restrictedProductChart_swap hU h d (vAt z).val
      change _ = swapCoordinates (Fin.snoc (d (j (vAt z)).1).val (j (vAt z)).2) at hx
      rw [hvAt] at hx
      exact hx.symm
    have ht : (swapCoordinates ∘ fun z : K.target =>
        Fin.snoc (collarCoordinates e (K'.symm z).val.1) (K'.symm z).val.2) =
        (fun z : K.target => coordinates e' (H.symm (vAt z)).val.val) := by
      funext z
      change _ = coordinates e' (H.symm (vAt z)).val.val
      rw [hback, hbcoords]
      rfl
    rw [hs, ht]
    exact hh

end FlowoutTrack

section Endpoints

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold (n + 1) .halfSpace M}
  {U : Set (M × ℝ)} {R : SmoothManifold (n + 1 + 1) .halfSpace U}

private theorem flowout_agrees_collar
    {B : TangentBundleStructure R} {X Y : SmoothField B} {c : SmoothCollar S}
    {W : Set (intrinsicBoundary R × ℝ)} {F : W → U} (hF : IsFlowout X W F)
    (hY : ∀ (q : intrinsicBoundary S) (s : ℝ) (p : U) (t : collarLineDomain c q s U)
      (d : ModelChart (n + 1 + 1) .halfSpace U) (hd : d ∈ R.smoothStructure.val)
      (htd : collarLine c q s p t.val.val ∈ d.source),
        HasDerivWithinAt (fun r => (d (collarLine c q s p r)).val)
          (B.fiberCoordinates.equiv d hd _ htd (Y.val (collarLine c q s p t.val.val)))
          (Subtype.val '' collarLineDomain c q s U) t.val.val)
    (w : W) (x : CollarSource S × ℝ)
    (hB : (x.1.1.val, x.2) = w.val.1.val.val) (ht : w.val.2 = x.1.2.val)
    (heq : ∀ p : U, p.val.2 = x.2 → X.val p = Y.val p)
    (hseg : ∀ r (hr : r ∈ Icc 0 x.1.2.val),
      (collarMap c (x.1.1, ⟨r, hr.1, hr.2.trans_lt x.1.2.property.2⟩), x.2) ∈ U) :
    (F w).val.1 = collarMap c x.1 := by
  let b := x.1.2.val
  have hzero : collarLinePoint c x.1.1 x.2 timeZero = w.val.1.val.val := by
    unfold collarLinePoint collarMap
    rw [Function.comp_apply, c.zero_section]
    exact hB
  have hz : collarLinePoint c x.1.1 x.2 timeZero ∈ U :=
    hzero.symm ▸ w.val.1.val.property
  let z : collarLineDomain c x.1.1 x.2 U := ⟨timeZero, hz⟩
  let u : collarLineDomain c x.1.1 x.2 U :=
    ⟨x.1.2, hseg b ⟨x.1.2.property.1, le_rfl⟩⟩
  let γ := collarLine c x.1.1 x.2 w.val.1.val
  have hγ0 : γ 0 = w.val.1.val :=
    (collarLine_eq c x.1.1 x.2 w.val.1.val z).trans (Subtype.ext hzero)
  have hγb : (γ b).val.1 = collarMap c x.1 :=
    congrArg (fun p : U => p.val.1) (collarLine_eq c x.1.1 x.2 w.val.1.val u)
  by_cases hb : 0 < b
  · have hseg' : Icc 0 b ⊆ Subtype.val '' collarLineDomain c x.1.1 x.2 U := by
      intro r hr
      exact ⟨⟨r, hr.1, hr.2.trans_lt x.1.2.property.2⟩, hseg r hr, rfl⟩
    have hγ := endpoint_field_integral hY heq hseg'
      (p := w.val.1.val)
    have hf := hF.agrees w b γ hb (ht.symm ▸ (show b ∈ Icc 0 b from ⟨hb.le, le_rfl⟩)) hγ hγ0
    rw [hf, ht]
    exact hγb
  · have hb₀ : b = 0 := le_antisymm (le_of_not_gt hb) x.1.2.property.1
    have hw : w = ⟨(w.val.1, 0), hF.zero_mem _⟩ :=
      Subtype.ext (Prod.ext rfl (ht.trans hb₀))
    rw [hw, hF.zero, ← hγ0, ← hb₀]
    exact hγb

end Endpoints

private def boundaryProdHomeomorph {n : ℕ} {M : Type u} [TopologicalSpace M]
    {a : ModelKind} (S : SmoothManifold n a M) :
    ↥(intrinsicBoundary S ×ˢ (univ : Set ℝ)) ≃ₜ intrinsicBoundary S × ℝ :=
  { toFun := fun p => (⟨p.val.1, p.property.1⟩, p.val.2)
    invFun := fun p => ⟨(p.1.val, p.2), p.1.property, mem_univ _⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private theorem collar_tracks_halfSpace {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M) (c₀ c₁ : SmoothCollar S) :
    HasCollarTracks S c₀ c₁ := by
  classical
  by_cases hb : intrinsicBoundary S = ∅
  · exact empty_tracks S c₀ c₁ hb
  obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.mpr hb
  let q₀ : intrinsicBoundary S := ⟨p₀, hp₀⟩
  let C := parameterProduct n
  let A := productAtlas C S.smoothStructure.val {realChart}
  have hA := SmoothManifolds.productAtlas_isContDiffAtlas C _ _ _
    S.smoothStructure.property.1 realLine_atlas
  have : T2Space M := S.topologicalManifold.hausdorff
  have : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let P : SmoothManifold (n + 1 + 1) .halfSpace (M × ℝ) :=
    ⟨⟨inferInstance, inferInstance, A, hA.1⟩, ⟨_, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩
  have hP : P.smoothStructure.val = maximalExtension (⊤ : ℕ∞) A := rfl
  have hPb := productBoundary hP
  let U : Set (M × ℝ) := (c₀.neighborhood ∩ c₁.neighborhood) ×ˢ univ
  have hU : IsOpen U := (c₀.isOpen_neighborhood.inter c₁.isOpen_neighborhood).prod isOpen_univ
  have hU₀ : intrinsicBoundary S ×ˢ (univ : Set ℝ) ⊆ U :=
    fun _ h => ⟨⟨c₀.boundary_subset h.1, c₁.boundary_subset h.1⟩, h.2⟩
  have hUb : intrinsicBoundary P ⊆ U := hPb ▸ hU₀
  obtain ⟨R, _, hR, _, _⟩ := Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold P U hU
  obtain ⟨B⟩ := SmoothManifolds.TangentBundle.exists_bundle R
  obtain ⟨X₀, hin₀, hX₀, hpar₀⟩ := exists_collar_field hP hR B c₀ (fun p => p.property.1.1)
  obtain ⟨X₁, hin₁, hX₁, hpar₁⟩ := exists_collar_field hP hR B c₁ (fun p => p.property.1.2)
  let X := interpolateFields hP hR X₀ X₁
  have hin : IsStrictlyInward X := interpolate_inward X₀ X₁ hP hR hin₀ hin₁
  have hparameter (p : U) (e : ModelChart (n + 1) .halfSpace M)
      (he : e ∈ S.smoothStructure.val) :
      let d := (productChart C e realChart).subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩
      ∀ (hd : d ∈ R.smoothStructure.val) (hp : p ∈ d.source),
        (C.linearEquiv.symm (B.fiberCoordinates.equiv d hd p hp (X.val p))).2 = 0 := by
    intro d hd hp
    have hpe : p.val.1 ∈ e.source := (restrictedProductChart_source hU ⟨p⟩ e p).mp hp
    let v := B.fiberCoordinates.equiv d hd p hp (X.val p)
    have hzero : v (Fin.last n).castSucc = 0 := by
      change (B.fiberCoordinates.equiv d hd p hp
        ((1 - blend p.val.2) • X₀.val p + blend p.val.2 • X₁.val p)) (Fin.last n).castSucc = 0
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hz₀ : B.fiberCoordinates.equiv d hd p hp (X₀.val p) (Fin.last n).castSucc = 0 :=
        hpar₀ p e he hpe
      have hz₁ : B.fiberCoordinates.equiv d hd p hp (X₁.val p) (Fin.last n).castSucc = 0 :=
        hpar₁ p e he hpe
      simp [hz₀, hz₁]
    funext i
    rw [Subsingleton.elim i 0]
    change (C.linearEquiv.symm v).2 0 = 0
    have hv := congrArg (fun z : Euclidean (n + 1 + 1) => z (Fin.last n).castSucc)
      (C.linearEquiv.apply_symm_apply v)
    change ((parameterProduct n).linearEquiv (C.linearEquiv.symm v)) (Fin.last n).castSucc =
      v (Fin.last n).castSucc at hv
    rwa [parameterProduct_apply, Fin.snoc_castSucc, Fin.snoc_last, hzero] at hv
  obtain ⟨E, hE, _, W, F, hF, hD, hpar⟩ :=
    Geo06.InwardBoundaryFlowout.parameter_flowout_on_open S C P hP U hU R hR hUb B X hin hparameter
  let E' := E.trans ((Homeomorph.setCongr hPb).trans (boundaryProdHomeomorph S))
  have hE' (q : intrinsicBoundary R) : ((E' q).1.val, (E' q).2) = q.val.val := hE q
  have hpar' (w : W) : (F w).val.2 = (E' w.val.1).2 := hpar w
  apply track_from_flowout c₀ c₁ q₀ hU₀ hP hR E' hE' hF hD hpar'
  intro x hx w hw ht
  have hw' : (x.1.1.val, x.2) = w.val.1.val.val :=
    (congrArg (fun z : intrinsicBoundary S × ℝ => (z.1.val, z.2)) hw).symm.trans (hE' w.val.1)
  constructor
  · intro hs
    apply flowout_agrees_collar hF hX₀ w x hw' ht
    · intro p hp
      change (1 - blend p.val.2) • X₀.val p + blend p.val.2 • X₁.val p = X₀.val p
      simp [hp, hs, blend_zero]
    · intro r hr
      exact (trackInitialSegment_mem c₀ c₁ hx r hr).1
  · intro hs
    apply flowout_agrees_collar hF hX₁ w x hw' ht
    · intro p hp
      change (1 - blend p.val.2) • X₀.val p + blend p.val.2 • X₁.val p = X₁.val p
      simp [hp, hs, blend_one]
    · intro r hr
      exact (trackInitialSegment_mem c₀ c₁ hx r hr).2

/-- A joint smooth collar germ over the full parameter line, with the
prescribed endpoint collars. -/
theorem collar_tracks : collar_tracksType.{u} := by
  intro n a M _ S c₀ c₁
  cases n with
  | zero => exact empty_tracks S c₀ c₁ (Geo06.IntrinsicBoundary.intrinsicBoundary_zero S)
  | succ n =>
    cases a with
    | euclidean => exact empty_tracks S c₀ c₁ (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean S)
    | halfSpace => exact collar_tracks_halfSpace S c₀ c₁

end Geo06.CollarIsotopyTracks
