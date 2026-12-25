import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeTransverseGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeSmoothing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Collars
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ParametricTransversality
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Partitions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Batteries.Tactic.OpenPrivate

open Set Topology Filter
open scoped ContDiff
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MapData SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
open SmoothManifolds.TangentData SmoothManifolds.TransversePreimageData
open Specs.Geo06.ParametricTransversality
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TransverseInverseImage (TransverseAt)
open Specs.Geo06.TangentDifferential (differentialValue)

namespace JointGeometry.RelativeTransverse

universe u

private theorem exists_off_chart_null {j : ℕ} {b : ModelKind} {P : Type u}
    [TopologicalSpace P] (A : SmoothManifold j b P) {bad W : Set P}
    (hb : Specs.Geo06.ManifoldChartNullSets.NullInChartsValue A.smoothStructure.val bad)
    (hW : IsOpen W) (hne : W.Nonempty) : ∃ p ∈ W, p ∉ bad := by
  by_contra! h
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, hc, hpc⟩ := A.smoothStructure.property.1.1 p
  have hopen : IsOpen (c '' (W ∩ c.source)) :=
    c.isOpen_image_of_subset_source (hW.inter c.open_source) inter_subset_right
  have hnonempty : (c '' (W ∩ c.source)).Nonempty :=
    ⟨c p, p, ⟨hp, hpc⟩, rfl⟩
  have hpos := Geo06.ManifoldChartNullSets.model_open_volume_pos hopen hnonempty
  have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume)
    (show Subtype.val '' (c '' (W ∩ c.source)) ⊆
        (fun p => (c p).val) '' (bad ∩ c.source) from by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨h x hx.1, hx.2⟩, rfl⟩)
  exact (not_lt_of_ge (hle.trans_eq (hb c hc))) hpos

/-- Arbitrarily small good parameters for a smooth family whose total and
boundary maps are transverse. The source can be an open submanifold. -/
theorem exists_goodParameter {m j k l : ℕ} {a b c d q : ModelKind}
    {X P Y : Type u} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (A : SmoothManifold j b P)
    (T : SmoothManifold k c Y) (Q : SmoothManifold (m + j) q (X × P))
    {Z : Set Y} (R : SmoothManifold l d Z) (F : P × X → Y)
    (ha : intrinsicBoundary A = ∅) (ht : intrinsicBoundary T = ∅)
    (hr : intrinsicBoundary R = ∅) (hQ : IsFamilyProduct S A Q)
    (hi : IsSmoothEmbedding R T Subtype.val)
    (hs : IsSmoothMap Q T (fun z => F (z.2, z.1)))
    (hSface : IsContDiffAtlas ⊤ (boundaryAtlas S.smoothStructure.val))
    (hQface : IsContDiffAtlas ⊤ (boundaryAtlas Q.smoothStructure.val))
    (hfull : ∀ z (hz : F (z.2, z.1) ∈ Z),
      TransverseAt Q.smoothStructure.property.1.1 T.smoothStructure.property.1.1
        R.smoothStructure.property.1.1 (fun y => F (y.2, y.1)) z hz)
    (hface : ∀ (z : atlasBoundary Q.smoothStructure.val) (hz : F (z.val.2, z.val.1) ∈ Z),
      TransverseAt hQface.1 T.smoothStructure.property.1.1 R.smoothStructure.property.1.1
        (fun y => F (y.val.2, y.val.1)) z hz)
    {W : Set P} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ p ∈ W, GoodParameter S T R.smoothStructure.property.1.1 hSface.1 F p := by
  have hRb := (Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary R).trans hr
  have hi' := (Geo06.ManifoldMapClasses.smoothEmbedding_iff_pinned R T Subtype.val).mpr hi
  obtain ⟨bad, hbad, _, hgood⟩ :=
    Geo06.ParametricTransversality.parametric_transversality S A T Q Z
      R.smoothStructure.val F ⊤ le_top ha ht hQ R.smoothStructure.property.1
      hRb hi' hs hSface hQface hfull hface (Or.inl le_top)
  obtain ⟨p, hp, hpbad⟩ := exists_off_chart_null A hbad hW hne
  exact ⟨p, hp, hgood p hpbad⟩

open private smooth_transverseAt_subatlas_iff from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.TransverseInverseImage
open private atlas_one from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank

private theorem transverse_from_face_atlas {m k l : ℕ} {a b c : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) {Z : Set Y}
    (R : SmoothManifold l c Z) (f : X → Y) (hf : IsSmoothMap S T f)
    (hi : IsSmoothMap R T Subtype.val)
    (U : SmoothManifold (m - 1) .euclidean (atlasBoundary S.smoothStructure.val))
    (hU : U.smoothStructure.val = maximalExtension ⊤ (boundaryAtlas S.smoothStructure.val))
    (hui : IsSmoothMap U S Subtype.val)
    (hSb : IsContDiffAtlas ⊤ (boundaryAtlas S.smoothStructure.val))
    (ht : ∀ x (hx : f x.val ∈ Z), TransverseAt hSb.1
      T.smoothStructure.property.1.1 R.smoothStructure.property.1.1
      (fun q => f q.val) x hx) :
    IsTransverse U T R (fun q => f q.val) := by
  have hsub : boundaryAtlas S.smoothStructure.val ⊆ U.smoothStructure.val := by
    rw [hU]
    exact SmoothManifolds.subset_maximalExtension hSb
  have hUf : IsSmoothMap U T (fun q => f q.val) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1
      Subtype.val f hui hf
  have hr : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
  intro x hx
  exact (smooth_transverseAt_subatlas_iff U T R (atlas_one hr hSb)
    (atlas_one hr T.smoothStructure.property.1) (atlas_one hr R.smoothStructure.property.1)
    hsub subset_rfl subset_rfl hUf hi x hx).mp (ht x hx)

open scoped Module in
/-- A full transverse differential induces the normal quotient isomorphism. -/
theorem exists_normalQuotientEquiv {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (L : E →ₗ[ℝ] G)
    (K : Submodule ℝ E) (J : Submodule ℝ G)
    (hK : K = J.comap L) (htrans : LinearMap.range L ⊔ J = ⊤) :
    ∃ e : (E ⧸ K) ≃ₗ[ℝ] (G ⧸ J), ∀ v : E,
      e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (L v) := by
  let Q := J.mkQ.comp L
  have hker : LinearMap.ker Q = K := by
    change LinearMap.ker (J.mkQ.comp L) = K
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, hK]
  have hsur : Function.Surjective Q := by
    intro q
    obtain ⟨g, rfl⟩ := J.mkQ_surjective q
    have hg : g ∈ LinearMap.range L ⊔ J := htrans ▸ trivial
    obtain ⟨_, ⟨v, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hg
    exact ⟨v, by simpa [Q] using hz⟩
  rw [← hker]
  exact ⟨Q.quotKerEquivOfSurjective hsur, fun _ => rfl⟩

open UniversalBundle RelativeSmoothing

/-- Compactness transfers from the zero locus of the unchanged global map
to the actual inverse image in the open smooth region. -/
theorem isCompact_localZero {M : Type} [TopologicalSpace M] [CompactSpace M]
    {n N : ℕ} (g : C(M, FiniteThom n (Fin N))) {V : Set M}
    (hV : g ⁻¹' zeroSection n N ⊆ V) (gV : V → OpenDisk n N)
    (hgV : ∀ x, (gV x).val = g x.val) :
    IsCompact (gV ⁻¹' openZero n N) := by
  apply Subtype.isCompact_iff.mpr
  have he : Subtype.val '' (gV ⁻¹' openZero n N) = g ⁻¹' zeroSection n N := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (gV y).val ∈ zeroSection n N at hy
      change g y.val ∈ zeroSection n N
      simpa only [hgV y] using hy
    · intro hx
      refine ⟨⟨x, hV hx⟩, ?_, rfl⟩
      change (gV ⟨x, hV hx⟩).val ∈ zeroSection n N
      rwa [hgV]
  rw [he]
  exact ((isClosed_zeroSection n N).preimage g.continuous).isCompact


open scoped Module in
/-- The smooth transverse inverse image with the induced face atlas and
the canonical derivative on its normal quotient fibers. -/
theorem compact_transverse_preimage {m k l : ℕ} {a b c : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) {Z : Set Y}
    (R : SmoothManifold l c Z) (f : X → Y) (hf : IsSmoothMap S T f)
    (hi : IsSmoothEmbedding R T Subtype.val)
    (hTb : intrinsicBoundary T = ∅) (hRb : intrinsicBoundary R = ∅)
    (hSb : IsContDiffAtlas ⊤ (boundaryAtlas S.smoothStructure.val))
    (hfull : ∀ x (hx : f x ∈ Z), TransverseAt S.smoothStructure.property.1.1
      T.smoothStructure.property.1.1 R.smoothStructure.property.1.1 f x hx)
    (hface : ∀ x (hx : f x.val ∈ Z), TransverseAt hSb.1
      T.smoothStructure.property.1.1 R.smoothStructure.property.1.1
      (fun q => f q.val) x hx)
    (hcompact : IsCompact (f ⁻¹' Z)) :
    IsCompact (f ⁻¹' Z) ∧
    ∃ (P : SmoothManifold (m - (k - l)) a (f ⁻¹' Z))
      (hP : IsSmoothEmbedding P S Subtype.val),
      intrinsicBoundary P = Subtype.val ⁻¹' intrinsicBoundary S ∧
      ((f ⁻¹' Z).Nonempty → (m - (k - l)) + (k - l) = m) ∧
      ∀ p : f ⁻¹' Z,
        let L := differentialValue S T f hf p.val
        let J := differentialValue R T Subtype.val hi.1 ⟨f p.val, p.property⟩
        let K := differentialValue P S Subtype.val hP.1 p
        ∃ e : (SmoothManifolds.QuotientData.QuotientFiber
            (E := fun _ : Unit => TangentSpace S p.val) (fun _ => LinearMap.range K) ()) ≃ₗ[ℝ]
            (SmoothManifolds.QuotientData.QuotientFiber
            (E := fun _ : Unit => TangentSpace T (f p.val)) (fun _ => LinearMap.range J) ()),
          ∀ v : TangentSpace S p.val,
            e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (L v) := by
  obtain ⟨U, hU, hUi, hpre⟩ :=
    Geo06.TransverseInverseImage.smooth_transverse_preimage S T Z R f hf hi hTb hRb
  have ht : IsTransverse S T R f := fun x hx =>
    (Geo06.TransverseInverseImage.smooth_transverseAt_iff S T Z R f hf hi.1 x hx).mp
      (hfull x hx)
  have htb := transverse_from_face_atlas S T R f hf hi.1 U hU hUi hSb hface
  obtain ⟨P, P₀, _, _, hb, hdim, hfaceP, _, _, _, hP, _, htan, _⟩ := hpre ht htb
  refine ⟨hcompact, P, hP, ?_, hdim, ?_⟩
  · rw [hb, hfaceP, Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary S]
  · intro p
    dsimp only
    exact exists_normalQuotientEquiv _ _ _ (htan p).2
      (ht p.val p.property _ _ (Geo06.TangentDifferential.differential_spec S T f hf p.val)
        (Geo06.TangentDifferential.differential_spec R T Subtype.val hi.1
          ⟨f p.val, p.property⟩))

/-- No point can become a zero outside a region containing the initial
zero locus if the homotopy is fixed on its complement. -/
theorem zeros_subset_of_fixed_complement {M Y A : Type*} {V : Set M} {Z : Set Y}
    {f : M → Y} {H : A → M → Y} (hf : f ⁻¹' Z ⊆ V)
    (hH : ∀ t x, x ∉ V → H t x = f x) (t : A) :
    H t ⁻¹' Z ⊆ V := by
  intro x hx
  by_contra hv
  exact hv (hf (show f x ∈ Z from (hH t x hv) ▸ hx))


section Disk

open Matrix
open scoped Matrix.Norms.Elementwise

open private exists_disk_of_ne_basepoint diskCoordinates_inj_off_sphere
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeSmoothing
open private continuousSquaredLength from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

/-- The disk representative of a point off the collapsed sphere is unique. -/
noncomputable abbrev diskRepresentative : GeometrySpecs.diskRepresentativeType := @GeometrySpecs.diskRepresentative

theorem diskRepresentative_class {n N : ℕ} (y : OpenDisk n N) :
    diskClass onSphere (diskRepresentative y) = y.val :=
  GeometrySpecs.diskRepresentative_class y

theorem diskRepresentative_interior {n N : ℕ} (y : OpenDisk n N) :
    squaredLength (diskRepresentative y).val.val.2 < 1 :=
  GeometrySpecs.diskRepresentative_interior y


/-- The inverse to the disk quotient on its open disk region is continuous,
as seen by dividing the scaled coordinates by their positive scale. -/
theorem continuous_diskRepresentative {n N : ℕ} :
    Continuous (diskRepresentative : OpenDisk n N → Disk n (Fin N)) := by
  let C : OpenDisk n N → ThomCoordinates N := coordinates ∘ Subtype.val
  have hC : Continuous C := (continuousCoordinates n N).comp continuous_subtype_val
  have hc (y : OpenDisk n N) : C y = diskCoordinates (diskRepresentative y) :=
    congrArg coordinates (diskRepresentative_class y).symm
  have ha (y : OpenDisk n N) : (C y).1 ≠ 0 := by
    rw [hc]
    exact (sub_pos.mpr (diskRepresentative_interior y)).ne'
  have hp (y : OpenDisk n N) :
      (C y).1⁻¹ • (C y).2.1 = (diskRepresentative y).val.val.1.val := by
    rw [hc]
    change (1 - squaredLength (diskRepresentative y).val.val.2)⁻¹ •
      ((1 - squaredLength (diskRepresentative y).val.val.2) • _) = _
    rw [inv_smul_smul₀ (sub_pos.mpr (diskRepresentative_interior y)).ne']
  have hv (y : OpenDisk n N) :
      (C y).1⁻¹ • (C y).2.2 = (diskRepresentative y).val.val.2 := by
    rw [hc]
    change (1 - squaredLength (diskRepresentative y).val.val.2)⁻¹ •
      ((1 - squaredLength (diskRepresentative y).val.val.2) • _) = _
    rw [inv_smul_smul₀ (sub_pos.mpr (diskRepresentative_interior y)).ne']
  have hci := hC.fst.inv₀ ha
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ ?_
  · exact (Continuous.subtype_mk ((hci.smul hC.snd.fst).congr hp) _)
  · exact (hci.smul hC.snd.snd).congr hv

abbrev ParameterDisk : GeometrySpecs.ParameterDiskType := @GeometrySpecs.ParameterDisk

noncomputable abbrev fiberDisplacement : GeometrySpecs.fiberDisplacementType := @GeometrySpecs.fiberDisplacement

noncomputable abbrev perturbDisk : GeometrySpecs.perturbDiskType := @GeometrySpecs.perturbDisk

noncomputable abbrev perturbOpenDisk : GeometrySpecs.perturbOpenDiskType := @GeometrySpecs.perturbOpenDisk

theorem perturbDisk_interior {n N : ℕ} (y : OpenDisk n N) (t : unitInterval)
    (v : ParameterDisk N) : squaredLength (perturbDisk y t v).val.val.2 < 1 :=
  GeometrySpecs.perturbDisk_interior y t v

@[simp] theorem perturbOpenDisk_zero {n N : ℕ} (y : OpenDisk n N) (v : ParameterDisk N) :
    perturbOpenDisk y 0 v = y := by
  apply Subtype.ext
  exact (congrArg (diskClass onSphere) (show perturbDisk y 0 v = diskRepresentative y from
    Subtype.ext (Subtype.ext (Prod.ext rfl (by simp [GeometrySpecs.perturbDisk, GeometrySpecs.fiberDisplacement]))))).trans
    (diskRepresentative_class y)

theorem continuous_perturbOpenDisk {n N : ℕ} :
    Continuous (fun z : OpenDisk n N × unitInterval × ParameterDisk N =>
      perturbOpenDisk z.1 z.2.1 z.2.2) := by
  apply Continuous.subtype_mk
  apply (continuous_quot_mk.comp continuous_inr).comp
  let d := fun z : OpenDisk n N × unitInterval × ParameterDisk N => diskRepresentative z.1
  have hd : Continuous d := continuous_diskRepresentative.comp continuous_fst
  have hp := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).comp hd
  have hu := (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).comp hd
  have ht : Continuous (fun z : OpenDisk n N × unitInterval × ParameterDisk N =>
      (z.2.1 : ℝ)) := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hv : Continuous (fun z : OpenDisk n N × unitInterval × ParameterDisk N =>
      (z.2.2 : Fin N → ℝ)) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact hp.prodMk (hu.add ((ht.mul (continuous_const.sub (continuousSquaredLength.comp hu))
    |>.div_const 2).smul ((continuous_subtype_val.comp hp).matrix_mulVec hv)))

end Disk


section RelativeHomotopy

open scoped Matrix.Norms.Elementwise

abbrev intervalProduct : GeometrySpecs.intervalProductType := @GeometrySpecs.intervalProduct

private theorem continuous_intervalProduct :
    Continuous (fun z : unitInterval × unitInterval => intervalProduct z.1 z.2) :=
  (continuous_subtype_val.comp continuous_fst |>.mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] private theorem intervalProduct_zero_left (s : unitInterval) :
    intervalProduct 0 s = 0 := Subtype.ext (zero_mul _)

@[simp] private theorem intervalProduct_zero_right (s : unitInterval) :
    intervalProduct s 0 = 0 := Subtype.ext (mul_zero _)

variable {M : Type} [TopologicalSpace M] {n N : ℕ}
  (f : C(M, FiniteThom n (Fin N))) {V : Set M}
  (hv : ∀ x ∈ V, f x ≠ basepoint onSphere) (χ : C(M, unitInterval))

noncomputable abbrev relativeFamily : GeometrySpecs.relativeFamilyType := @GeometrySpecs.relativeFamily

theorem relativeFamily_eq_of_notMem (t : unitInterval) (x : M) (v : ParameterDisk N)
    (hx : x ∉ V) : relativeFamily f hv χ (v, t, x) = f x := by
  simp [GeometrySpecs.relativeFamily, hx]

theorem relativeFamily_eq_of_weight_zero (t : unitInterval) (x : M) (v : ParameterDisk N)
    (hx : χ x = 0) : relativeFamily f hv χ (v, t, x) = f x := by
  by_cases hV : x ∈ V <;> simp [GeometrySpecs.relativeFamily, hV, hx]

@[simp] theorem relativeFamily_zero_time (x : M) (v : ParameterDisk N) :
    relativeFamily f hv χ (v, 0, x) = f x := by
  by_cases hV : x ∈ V <;> simp [GeometrySpecs.relativeFamily, hV]

theorem relativeFamily_ne_basepoint (t : unitInterval) (x : V) (v : ParameterDisk N) :
    relativeFamily f hv χ (v, t, x.val) ≠ basepoint onSphere := by
  simpa only [GeometrySpecs.relativeFamily, dite_eq_left x.property] using
    (perturbOpenDisk ⟨f x.val, hv x.val x.property⟩
      (intervalProduct t (χ x.val)) v).property

theorem continuous_relativeFamily (hV : IsOpen V)
    (hs : tsupport (fun x => (χ x : ℝ)) ⊆ V) :
    Continuous (relativeFamily f hv χ) := by
  let X := ParameterDisk N × (unitInterval × M)
  let px : X → M := fun z => z.2.2
  have hpx : Continuous px := continuous_snd.comp continuous_snd
  let U := px ⁻¹' V
  let W := px ⁻¹' (tsupport (fun x => (χ x : ℝ)))ᶜ
  have hU : IsOpen U := hV.preimage hpx
  have hW : IsOpen W := isClosed_closure.isOpen_compl.preimage hpx
  have hcov : U ∪ W = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ U
    · exact Or.inl hz
    · exact Or.inr (fun h => hz (hs h))
  have hcU : ContinuousOn (relativeFamily f hv χ) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let g : U → OpenDisk n N := fun z => ⟨f (px z.val), hv _ z.property⟩
    have hg : Continuous g := (f.continuous.comp (hpx.comp continuous_subtype_val)).subtype_mk _
    let t : U → unitInterval := fun z => intervalProduct z.val.2.1 (χ (px z.val))
    have ht : Continuous t := continuous_intervalProduct.comp
      (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).prodMk
        (χ.continuous.comp (hpx.comp continuous_subtype_val)))
    have hp : Continuous (fun z : U => z.val.1) := continuous_fst.comp continuous_subtype_val
    refine (continuous_subtype_val.comp
      (continuous_perturbOpenDisk.comp (hg.prodMk (ht.prodMk hp)))).congr ?_
    intro z
    have hz : z.val.2.2 ∈ V := z.property
    simp [Set.domRestrict, GeometrySpecs.relativeFamily, hz, g, t, px]
  have hcW : ContinuousOn (relativeFamily f hv χ) W :=
    (f.continuous.comp hpx).continuousOn.congr (by
      intro z hz
      have hzero : (χ (px z) : ℝ) = 0 :=
        Function.notMem_support.mp (fun h => hz (subset_closure h))
      exact relativeFamily_eq_of_weight_zero f hv χ z.2.1 z.2.2 z.1 (Subtype.ext hzero))
  exact continuousOn_univ.mp (hcov ▸ hcU.union_of_isOpen hcW hU hW)

/-- The zero ambient parameter leaves every fiber unchanged. -/
def zeroParameter (N : ℕ) : ParameterDisk N :=
  ⟨0, by simp [squaredLength]⟩

@[simp] theorem perturbOpenDisk_zero_parameter {n N : ℕ} (y : OpenDisk n N) (t : unitInterval) :
    perturbOpenDisk y t (zeroParameter N) = y := by
  apply Subtype.ext
  exact (congrArg (diskClass onSphere) (show perturbDisk y t (zeroParameter N) =
    diskRepresentative y from Subtype.ext (Subtype.ext (Prod.ext rfl (by
      simp [GeometrySpecs.perturbDisk, GeometrySpecs.fiberDisplacement, zeroParameter]))))).trans (diskRepresentative_class y)

@[simp] theorem relativeFamily_zero_parameter (t : unitInterval) (x : M) :
    relativeFamily f hv χ (zeroParameter N, t, x) = f x := by
  by_cases hV : x ∈ V <;> simp [GeometrySpecs.relativeFamily, hV]

/-- A neighborhood of the zero parameter makes the homotopy uniformly
small on the compact source, for all homotopy times. -/
theorem exists_small_relativeFamily [CompactSpace M] (hV : IsOpen V)
    (hs : tsupport (fun x => (χ x : ℝ)) ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set (ParameterDisk N), IsOpen W ∧ zeroParameter N ∈ W ∧
      ∀ v ∈ W, ∀ t x, dist (coordinates (relativeFamily f hv χ (v, t, x)))
        (coordinates (f x)) < ε := by
  let good : Set (ParameterDisk N × (unitInterval × M)) := {z |
    dist (coordinates (relativeFamily f hv χ z)) (coordinates (f z.2.2)) < ε}
  have hgood : IsOpen good := isOpen_lt
    (((continuousCoordinates n N).comp (continuous_relativeFamily f hv χ hV hs)).dist
      ((continuousCoordinates n N).comp (f.continuous.comp (continuous_snd.comp continuous_snd))))
    continuous_const
  have hsub : {zeroParameter N} ×ˢ univ ⊆ good := by
    rintro ⟨v,t,x⟩ ⟨hv', _⟩
    obtain rfl := mem_singleton_iff.mp hv'
    simpa [good] using hε
  obtain ⟨W, G, hW, _, hz, hG, hWG⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hgood hsub
  exact ⟨W, hW, hz (mem_singleton _), fun _ hv' t x => hWG ⟨hv', hG (mem_univ (t,x))⟩⟩

end RelativeHomotopy


section Global

open scoped Matrix.Norms.Elementwise

/-- Package a parameter slice of the global family as a homotopy relative to
the fixed set, with the zero locus confined to the original smooth region. -/
theorem exists_perturbation_homotopy {M : Type} [TopologicalSpace M]
    {n N : ℕ} (f : C(M, FiniteThom n (Fin N))) {V F : Set M}
    (hV : IsOpen V) (hf : f ⁻¹' zeroSection n N ⊆ V)
    (hv : ∀ x ∈ V, f x ≠ basepoint onSphere) (χ : C(M, unitInterval))
    (hs : tsupport (fun x => (χ x : ℝ)) ⊆ V \ F) (v : ParameterDisk N) :
    ∃ (g : C(M, FiniteThom n (Fin N))) (H : f.HomotopyRel g (Vᶜ ∪ F)),
      (∀ t x, H (t, x) = relativeFamily f hv χ (v, t, x)) ∧
      (∀ (x : V), g x.val =
        (perturbOpenDisk ⟨f x.val, hv x.val x.property⟩
          (intervalProduct 1 (χ x.val)) v).val) ∧
      (∀ t : unitInterval, ∀ x : V, H (t, x.val) ≠ basepoint onSphere) ∧
      ∀ t : unitInterval, (fun x => H (t, x)) ⁻¹' zeroSection n N ⊆ V := by
  have hc := continuous_relativeFamily f hv χ hV (hs.trans sdiff_subset)
  let H : C(unitInterval × M, FiniteThom n (Fin N)) :=
    ⟨fun z => relativeFamily f hv χ (v, z), hc.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(M, FiniteThom n (Fin N)) :=
    ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hfix (t : unitInterval) (x : M) (hx : x ∈ Vᶜ ∪ F) : H (t, x) = f x := by
    apply relativeFamily_eq_of_weight_zero f hv χ
    apply Subtype.ext
    apply Function.notMem_support.mp
    intro hx'
    have hin := hs (subset_closure hx')
    exact hx.elim (fun he => he hin.1) hin.2
  let h : f.HomotopyRel g (Vᶜ ∪ F) :=
    { toHomotopy :=
        { toContinuousMap := H
          map_zero_left := fun x => relativeFamily_zero_time f hv χ x v
          map_one_left := fun _ => rfl }
      prop' := hfix }
  refine ⟨g, h, fun _ _ => rfl, ?_, fun t x => relativeFamily_ne_basepoint f hv χ t x v, ?_⟩
  · intro x
    change relativeFamily f hv χ (v, 1, x.val) = _
    simp only [GeometrySpecs.relativeFamily, dite_eq_left x.property]
  · intro t
    exact zeros_subset_of_fixed_complement (H := fun s x => h (s, x)) hf
      (fun s x hx => hfix s x (Or.inl hx)) t

end Global


theorem exists_relativeCutoff {m n N : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    (S : SmoothManifold m a M) (f : C(M, FiniteThom n (Fin N)))
    {V F A : Set M} (hV : IsOpen V) (hF : IsClosed F) (hA : IsOpen A)
    (hK : f ⁻¹' zeroSection n N ⊆ V) (hFA : F ∩ f ⁻¹' zeroSection n N ⊆ A) :
    ∃ χ : C(M, unitInterval),
      SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val
        (fun x => (χ x : ℝ)) ∧
      (∀ x ∈ f ⁻¹' zeroSection n N \ A, χ x = 1) ∧
      tsupport (fun x => (χ x : ℝ)) ⊆ V \ F := by
  have hclosed := ((isClosed_zeroSection n N).preimage f.continuous).sdiff hA
  have hsub : f ⁻¹' zeroSection n N \ A ⊆ V \ F :=
    fun x hx => ⟨hK hx.1, fun hxF => hx.2 (hFA ⟨hxF, hx.1⟩)⟩
  obtain ⟨u, hsm, hu, ⟨W, _, hW, h1⟩, hs⟩ :=
    SmoothManifolds.exists_smooth_cutoff S _ _ hclosed (hV.sdiff hF) hsub
  have hcont : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := (hsm x).1
    exact (continuous_apply (0 : Fin 1)).continuousAt.comp h
  let χ : C(M, unitInterval) := ⟨fun x => ⟨u x, hu x⟩, hcont.subtype_mk _⟩
  exact ⟨χ, hsm, fun x hx => Subtype.ext (h1 (hW hx)), hs⟩

open Matrix in
/-- In Euclidean parameter coordinates the variation of the vector is
surjective onto the fixed plane whenever the cutoff is positive. -/
theorem fiberDisplacement_parameter_derivative {n N : ℕ} (P : Grassmannian n N)
    (u : Fin N → ℝ) (hu : squaredLength u < 1) (t : unitInterval) (ht : 0 < (t : ℝ))
    (v : Fin N → ℝ) :
    ∃ L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ),
      HasFDerivAt (fun w => fiberDisplacement u (P.val *ᵥ w) t) L v ∧
      LinearMap.range L.toLinearMap = plane P := by
  let c := (t : ℝ) * (1 - squaredLength u) / 2
  let L := P.val.toLin'.toContinuousLinearMap
  have hc : c ≠ 0 := (div_pos (mul_pos ht (sub_pos.mpr hu)) (by norm_num)).ne'
  refine ⟨c • L, (L.hasFDerivAt.const_smul c).const_add u, ?_⟩
  ext w
  change (∃ x, c • (P.val *ᵥ x) = w) ↔ ∃ x, P.val *ᵥ x = w
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨c • x, mulVec_smul _ _ _⟩
  · rintro ⟨x, rfl⟩
    refine ⟨c⁻¹ • x, ?_⟩
    rw [mulVec_smul, smul_inv_smul₀ hc]


open SmoothManifolds.BundleOperationsData SmoothManifolds.DifferentialData
open SmoothManifolds.QuotientData

open private tangent_map_smooth from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle

open scoped Module in
private theorem transport_normal_equiv {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] {K K' : Submodule ℝ E} {J J' : Submodule ℝ G}
    {L : E →ₗ[ℝ] G} (hK : K = K') (hJ : J = J')
    (h : ∃ e : (E ⧸ K') ≃ₗ[ℝ] (G ⧸ J'), ∀ v : E,
      e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (L v)) :
    ∃ e : (E ⧸ K) ≃ₗ[ℝ] (G ⧸ J), ∀ v : E,
      e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (L v) := by
  subst K'
  subst J'
  exact h

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 450000 in
/-- A transverse normal quotient identification is a smooth bundle
isomorphism. Smoothness descends through the source quotient projection. -/
theorem transverse_normal_bundle {m k l : ℕ} {a b c : ModelKind} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold k b Y) {Z : Set Y}
    (R : SmoothManifold l c Z) (f : X → Y) (hf : IsSmoothMap S T f)
    (hi : IsSmoothEmbedding R T Subtype.val) (hTb : intrinsicBoundary T = ∅)
    (P : SmoothManifold (m - (k - l)) a (f ⁻¹' Z))
    (hP : IsSmoothEmbedding P S Subtype.val)
    (hquot : ∀ p : f ⁻¹' Z,
      let L := differentialValue S T f hf p.val
      let J := differentialValue R T Subtype.val hi.1 ⟨f p.val, p.property⟩
      let K := differentialValue P S Subtype.val hP.1 p
      ∃ e : (QuotientFiber (E := fun _ : Unit => TangentSpace S p.val)
          (fun _ => LinearMap.range K) ()) ≃ₗ[ℝ]
          (QuotientFiber (E := fun _ : Unit => TangentSpace T (f p.val))
          (fun _ => LinearMap.range J) ()),
        ∀ v : TangentSpace S p.val,
          e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (L v)) :
    HasNormalIdentification S T R f hf P := by
  obtain ⟨A⟩ := SmoothManifolds.BundleOperations.exists_normal P S Subtype.val hP
  obtain ⟨B⟩ := SmoothManifolds.BundleOperations.exists_normal R T Subtype.val hi
  refine ⟨A, B, ?_⟩
  let z : (f ⁻¹' Z) → Z := fun p => ⟨f p.val, p.property⟩
  letI := A.ambientRealization.space.topology
  letI := A.pullback.space.topology
  letI := A.quotient.topology
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  letI := B.quotient.topology
  let L := differentialValue S T f hf
  have hA (p : f ⁻¹' Z) : A.differential p = differentialValue P S Subtype.val hP.1 p :=
    (SmoothManifolds.differential_exists P S Subtype.val hP.1 p).unique (A.isDifferential p)
      (Geo06.TangentDifferential.differential_spec P S Subtype.val hP.1 p)
  have hB (p : Z) : B.differential p = differentialValue R T Subtype.val hi.1 p :=
    (SmoothManifolds.differential_exists R T Subtype.val hi.1 p).unique (B.isDifferential p)
      (Geo06.TangentDifferential.differential_spec R T Subtype.val hi.1 p)
  have hE (p : f ⁻¹' Z) : ∃ e : normalFiber A p ≃ₗ[ℝ] normalFiber B (z p),
      ∀ v : TangentSpace S p.val, e (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (L p.val v) := by
    exact transport_normal_equiv (congrArg LinearMap.range (hA p))
      (congrArg LinearMap.range (hB (z p))) (hquot p)
  choose e he using hE
  refine ⟨e, he, ?_⟩
  have hz : IsSmoothMap P R z := by
    apply SmoothManifolds.TransversePreimage.smooth_subtype_of_smooth_ambient P T Z R hTb hi
    intro p
    exact SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (hP.1 p) (hf p.val)
  obtain ⟨PB⟩ := SmoothManifolds.BundleOperations.exists_pullback B.quotient.bundle P z hz
  refine ⟨PB, ?_⟩
  letI := PB.space.topology
  let AP := A.pullback.space.bundle
  let BP := B.pullback.space.bundle
  let N := B.quotient.bundle
  have hAPtoT := tangent_map_smooth A.ambientRealization B.ambientRealization f hf
  have hbase : IsSmoothMap AP.totalManifold R (fun q => z q.proj) := fun q =>
    SmoothManifolds.manifoldContDiffAt_comp P.smoothStructure.property.1.1
      (AP.projection_smooth q) (hz q.proj)
  have hAPtoBP := SmoothManifolds.BundleOperations.pullback_smooth_lift
    B.ambientRealization.space.bundle B.pullback AP.totalManifold
    (fun q => z q.proj) (fun q => L q.proj.val q.snd) hbase
    (fun q => SmoothManifolds.manifoldContDiffAt_comp
      A.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1
      (A.pullback.canonical_smooth q) (hAPtoT ⟨q.proj.val, q.snd⟩))
  have hAPtoN : IsSmoothMap AP.totalManifold N.totalManifold
      (fun q => ⟨z q.proj, Submodule.Quotient.mk (L q.proj.val q.snd)⟩) :=
    fun q => SmoothManifolds.manifoldContDiffAt_comp
      BP.totalManifold.smoothStructure.property.1.1 (hAPtoBP q)
      (B.quotient.projection_smooth ⟨z q.proj, L q.proj.val q.snd⟩)
  have hAPtoPB := SmoothManifolds.BundleOperations.pullback_smooth_lift N PB
    AP.totalManifold Bundle.TotalSpace.proj
    (fun q => Submodule.Quotient.mk (L q.proj.val q.snd)) AP.projection_smooth hAPtoN
  have hd := A.quotient.descent_smooth PB.space.bundle (fun p => (e p).toLinearMap)
  have hforward := hd (by
    simp only [LinearEquiv.coe_coe, quotientProjection, Submodule.mkQ_apply, he]
    exact hAPtoPB)
  exact ⟨hforward, SmoothManifolds.MetricSplittings.inverse_smooth
    A.quotient.bundle PB.space.bundle e hforward⟩


section SmoothPerturbation

open Matrix SmoothManifolds.FrameData SmoothManifolds.EmbeddedData
open scoped Matrix.Norms.Elementwise

noncomputable abbrev unflatten : GeometrySpecs.unflattenType := @GeometrySpecs.unflatten

theorem contDiff_unflatten {N : ℕ} :
    ContDiff ℝ ∞ (unflatten (N := N)) := by
  refine (contDiff_apply ℝ _ _).prodMk ?_
  refine (contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _).prodMk ?_
  exact contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _

@[simp] theorem unflatten_flatCoordinates {n N : ℕ} (y : OpenDisk n N) :
    unflatten (flatCoordinates y) = coordinates y.val := by
  rcases h : coordinates y.val with ⟨s, P, v⟩
  simp [GeometrySpecs.unflatten, flatCoordinates, h]

private noncomputable def flatten {N : ℕ} (z : ThomCoordinates N) :
    Euclidean (Fintype.card (CoordIndex N)) := fun i =>
  match (Fintype.equivFin (CoordIndex N)).symm i with
  | .inl _ => z.1
  | .inr (.inl (j, k)) => z.2.1 j k
  | .inr (.inr j) => z.2.2 j

private theorem contDiff_flatten {N : ℕ} :
    ContDiff ℝ ∞ (flatten (N := N)) := by
  apply contDiff_pi.mpr
  intro i
  unfold flatten
  split
  · exact contDiff_fst
  · exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) _ _).comp contDiff_snd.fst
  · exact (contDiff_apply ℝ _ _).comp contDiff_snd.snd

/-- Flattening the scaled projector and vector coordinates preserves the
subspace topology of the open bundle in the Thom quotient. -/
theorem isEmbedding_flatCoordinates {n N : ℕ} :
    IsEmbedding (flatCoordinates : OpenDisk n N → Euclidean (Fintype.card (CoordIndex N))) := by
  have hleft : Function.LeftInverse (unflatten (N := N)) flatten := by
    intro p
    rcases p with ⟨s, P, v⟩
    simp [GeometrySpecs.unflatten, flatten]
  exact (hleft.isEmbedding contDiff_unflatten.continuous contDiff_flatten.continuous).comp
    ((coordinates_isClosedEmbedding n N).isEmbedding.comp IsEmbedding.subtypeVal)

noncomputable abbrev displacementCoordinates : GeometrySpecs.displacementCoordinatesType := @GeometrySpecs.displacementCoordinates

open private contDiffAt_mulVec contDiffAt_diskFormula from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeSmoothing

theorem contDiffOn_displacementCoordinates {N : ℕ} :
    ContDiffOn ℝ ∞ (displacementCoordinates (N := N)) {z | z.1.1 ≠ 0} := by
  intro z hz
  have ha : ContDiffAt ℝ ∞ (fun z : ThomCoordinates N × (ℝ × (Fin N → ℝ)) => z.1.1) z :=
    contDiffAt_fst.fst
  have hinv := ha.inv (show z.1.1 ≠ 0 from hz)
  have hp := hinv.smul (contDiffAt_fst.snd.fst : ContDiffAt ℝ ∞ (fun z => z.1.2.1) z)
  have hu := hinv.smul (contDiffAt_fst.snd.snd : ContDiffAt ℝ ∞ (fun z => z.1.2.2) z)
  have hw := hu.add (((contDiffAt_snd.fst.mul ha).div_const 2).smul
    (contDiffAt_mulVec hp contDiffAt_snd.snd))
  exact (contDiffAt_diskFormula hp hw).contDiffWithinAt

theorem coordinates_perturbOpenDisk {n N : ℕ} (y : OpenDisk n N)
    (t : unitInterval) (v : ParameterDisk N) :
    coordinates (perturbOpenDisk y t v).val =
      displacementCoordinates (coordinates y.val, t.val, v.val) := by
  rw [← diskRepresentative_class y]
  have ha := (sub_pos.mpr (diskRepresentative_interior y)).ne'
  change diskCoordinates (perturbDisk y t v) =
    displacementCoordinates (diskCoordinates (diskRepresentative y), ↑t, ↑v)
  simp only [GeometrySpecs.perturbDisk, GeometrySpecs.displacementCoordinates, diskCoordinates, GeometrySpecs.fiberDisplacement,
    inv_smul_smul₀ ha]

/-- Smoothness of the explicit perturbation on the open bundle follows
from its smooth ambient coordinate formula. -/
theorem smooth_perturbOpenDisk {n N m : ℕ} {b : ModelKind} {X : Type}
    [TopologicalSpace X] (S : SmoothManifold m b X) (B : BundleModels n N)
    (y : X → OpenDisk n N) (t : X → unitInterval) (v : X → ParameterDisk N)
    (hy : IsSmoothMap S B.total y)
    (ht : VectorSmooth S.smoothStructure.val (fun x => (t x : ℝ)))
    (hv : VectorSmooth S.smoothStructure.val (fun x => (v x : Fin N → ℝ))) :
    IsSmoothMap S B.total (fun x => perturbOpenDisk (y x) (t x) (v x)) := by
  have hflat : IsSmoothMap S B.ambient (fun x => flatCoordinates (y x)) := fun x =>
    SmoothManifolds.manifoldContDiffAt_comp B.total.smoothStructure.property.1.1
      (hy x) (B.coordinates_embedding.1 (y x))
  have hcoords (x : X) :
      VectorSmoothAt S.smoothStructure.val (fun x => coordinates (y x).val) x := by
    have h₀ : VectorSmoothAt S.smoothStructure.val (fun x => flatCoordinates (y x)) x :=
      ⟨(hflat x).1, fun c hc hx =>
        (hflat x).2 c hc _ B.ambient_chart hx (mem_univ _)⟩
    simpa only [unflatten_flatCoordinates] using h₀.postcomp contDiff_unflatten
  have hopen : IsOpen {z : ThomCoordinates N × (ℝ × (Fin N → ℝ)) | z.1.1 ≠ 0} :=
    isOpen_ne_fun (continuous_fst.comp continuous_fst) continuous_const
  have hf (x : X) : VectorSmoothAt S.smoothStructure.val
      (fun x => flatCoordinates (perturbOpenDisk (y x) (t x) (v x))) x := by
    have hr : (coordinates (y x).val).1 ≠ 0 := by
      rw [← diskRepresentative_class (y x)]
      exact (sub_pos.mpr (diskRepresentative_interior (y x))).ne'
    have h := ((hcoords x).prod ((ht x).prod (hv x))).postcompOn hopen hr
      contDiffOn_displacementCoordinates
    refine (h.postcomp contDiff_flatten).congr (Filter.Eventually.of_forall fun x => ?_)
    change flatten (displacementCoordinates (coordinates (y x).val, (t x).val, (v x).val)) =
      flatten (coordinates (perturbOpenDisk (y x) (t x) (v x)).val)
    rw [coordinates_perturbOpenDisk]
  apply SmoothManifolds.TransversePreimage.smooth_factor_of_immersion S B.total B.ambient
    flatCoordinates B.coordinates_embedding.1 B.coordinates_embedding.2.2.1
  · exact continuous_perturbOpenDisk.comp ((continuous_iff_continuousAt.mpr fun x => (hy x).1).prodMk
      ((continuous_iff_continuousAt.mpr fun x => tendsto_subtype_rng.mpr (ht x).1).prodMk
        (continuous_iff_continuousAt.mpr fun x => tendsto_subtype_rng.mpr (hv x).1)))
  · exact SmoothManifolds.RelativeManifoldApproximation.smoothEuclidean_isSmoothMap S B.ambient B.ambient_chart _ hf

end SmoothPerturbation


section Selection

open scoped Matrix.Norms.Elementwise

open private smoothConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces

/-- Selection and geometric extraction for the explicit relative family.
The two transversality hypotheses are for the total family, before
selection of a single parameter. -/
theorem select_perturbation {M : Type} [TopologicalSpace M] [CompactSpace M]
    {n N m : ℕ} {a q : ModelKind} (B : BundleModels n N)
    (f : C(M, FiniteThom n (Fin N))) {V F : Set M}
    (S : SmoothManifold m a V) (hV : IsOpen V) (hf : f ⁻¹' zeroSection n N ⊆ V)
    (hv : ∀ x ∈ V, f x ≠ basepoint onSphere) (χ : C(M, unitInterval))
    (hs : tsupport (fun x => (χ x : ℝ)) ⊆ V \ F)
    (A : SmoothManifold N .euclidean (ParameterDisk N))
    (Q : SmoothManifold (m + N) q (V × ParameterDisk N))
    (hQ : IsFamilyProduct S A Q)
    (hSb : IsContDiffAtlas ⊤ (boundaryAtlas S.smoothStructure.val))
    (hQb : IsContDiffAtlas ⊤ (boundaryAtlas Q.smoothStructure.val))
    (ε : ℝ) (hε : 0 < ε) :
    let Φ : ParameterDisk N × V → OpenDisk n N := fun z =>
      perturbOpenDisk ⟨f z.2.val, hv z.2.val z.2.property⟩
        (intervalProduct 1 (χ z.2.val)) z.1
    IsSmoothMap Q B.total (fun z => Φ (z.2, z.1)) →
    (∀ z (hz : Φ (z.2, z.1) ∈ openZero n N),
      TransverseAt Q.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 (fun y => Φ (y.2, y.1)) z hz) →
    (∀ (z : atlasBoundary Q.smoothStructure.val) (hz : Φ (z.val.2, z.val.1) ∈ openZero n N),
      TransverseAt hQb.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 (fun y => Φ (y.val.2, y.val.1)) z hz) →
    ∃ (g : C(M, FiniteThom n (Fin N))) (H : f.HomotopyRel g (Vᶜ ∪ F)),
      (∀ t : unitInterval, ∀ x : M,
        dist (coordinates (H (t, x))) (coordinates (f x)) < ε) ∧
      (∀ t : unitInterval, ∀ x : V, H (t, x.val) ≠ basepoint onSphere) ∧
      (∀ t : unitInterval, (fun x => H (t, x)) ⁻¹' zeroSection n N ⊆ V) ∧
      ∃ (gV : V → OpenDisk n N), (∀ x, (gV x).val = g x.val) ∧
        ∃ hg : IsSmoothMap S B.total gV, CompactPreimage S B.total B.zero gV hg := by
  dsimp only
  intro hsm hfull hface
  let Φ : ParameterDisk N × V → OpenDisk n N := fun z =>
    perturbOpenDisk ⟨f z.2.val, hv z.2.val z.2.property⟩
      (intervalProduct 1 (χ z.2.val)) z.1
  obtain ⟨W, hW, hw, hsmall⟩ := exists_small_relativeFamily f hv χ hV (hs.trans sdiff_subset) hε
  obtain ⟨v, hvW, hvg, hvb⟩ := exists_goodParameter S A B.total Q B.zero Φ
    (SmoothManifolds.intrinsicBoundary_euclidean A) B.total_boundary B.zero_boundary
    hQ B.zero_embedding hsm hSb hQb hfull hface hW ⟨_, hw⟩
  obtain ⟨g, H, hre, hgV, havoid, hnoescape⟩ :=
    exists_perturbation_homotopy f hV hf hv χ hs v
  let gV : V → OpenDisk n N := fun x => Φ (v,x)
  have he (x : V) : (gV x).val = g x.val := by
    rw [hgV]

  have hj : IsSmoothMap S Q (fun x => (x,v)) :=
    (hQ.1.1.2.2 S _).mpr ⟨SmoothManifolds.manifoldContDiff_id ⊤ _
      S.smoothStructure.property.1, smoothConstant S A v⟩
  have hg : IsSmoothMap S B.total gV := fun x =>
    SmoothManifolds.manifoldContDiffAt_comp Q.smoothStructure.property.1.1
      (hj x) (hsm (x,v))
  have hk : IsCompact (gV ⁻¹' openZero n N) :=
    isCompact_localZero g (by simpa only [ContinuousMap.HomotopyWith.apply_one] using hnoescape 1)
      gV he
  obtain ⟨_, P, hP, hPb, hdim, hquot⟩ :=
    compact_transverse_preimage S B.total B.zero gV hg B.zero_embedding
      B.total_boundary B.zero_boundary hSb hvg hvb hk
  exact ⟨g, H, fun t x => by rw [hre]; exact hsmall v hvW t x, havoid, hnoescape,
    gV, he, hg, hk, P, hP, hPb, hdim,
    transverse_normal_bundle S B.total B.zero gV hg B.zero_embedding B.total_boundary P hP hquot⟩

end Selection


open private continuousSquaredLength from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

/-- The parameter disk is an open subset of the standard boundaryless
Euclidean manifold, with smooth inclusion into the parameter vector space. -/
theorem exists_parameterAtlas (N : ℕ) :
    ∃ (E : SmoothManifold N .euclidean (Euclidean N))
      (A : SmoothManifold N .euclidean (ParameterDisk N)),
      SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val ∧
      IsSmoothMap A E Subtype.val := by
  obtain ⟨E, hE⟩ := JointGeometry.Smooth.euclideanAtlasExists N
  have ho : IsOpen {v : Fin N → ℝ | squaredLength v < 1} :=
    isOpen_lt continuousSquaredLength continuous_const
  obtain ⟨A, _, _, hi⟩ :=
    SmoothManifolds.exists_openSubset_smoothManifold E _ ho
  exact ⟨E, A, hE, hi⟩


open SmoothManifolds.FrameData in
/-- The product atlas makes the explicit two-variable family smooth on the
open disk-bundle region. -/
theorem smooth_productPerturbation {n N m : ℕ} {a q : ModelKind} {X : Type}
    [TopologicalSpace X] (B : BundleModels n N)
    (S : SmoothManifold m a X)
    (E : SmoothManifold N .euclidean (Euclidean N))
    (A : SmoothManifold N .euclidean (ParameterDisk N))
    (hE : SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val)
    (ha : IsSmoothMap A E Subtype.val)
    (Q : SmoothManifold (m + N) q (X × ParameterDisk N)) (hQ : IsFamilyProduct S A Q)
    (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (χ : X → unitInterval)
    (hχ : VectorSmooth S.smoothStructure.val (fun x => (χ x : ℝ))) :
    IsSmoothMap Q B.total
      (fun z => perturbOpenDisk (f z.1) (intervalProduct 1 (χ z.1)) z.2) := by
  have hfst : IsSmoothMap Q S Prod.fst := hQ.1.1.1
  have hsnd : IsSmoothMap Q A Prod.snd := hQ.1.1.2.1
  have hpa : IsSmoothMap Q E (fun z => z.2.val) := fun z =>
    SmoothManifolds.manifoldContDiffAt_comp A.smoothStructure.property.1.1 (hsnd z) (ha z.2)
  apply smooth_perturbOpenDisk Q B
  · intro z
    exact SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (hfst z) (hf z.1)
  · intro z
    have h := VectorSmoothAt.comp S.smoothStructure.property.1.1 (hχ z.1) (hfst z)
    exact h.congr (Filter.Eventually.of_forall fun w => by simp [GeometrySpecs.intervalProduct])
  · intro z
    exact ⟨(hpa z).1, fun c hc hz => (hpa z).2 c hc _ hE hz (mem_univ _)⟩


/-- A vertical coordinate test for transversality. At a zero of the
perturbed family the differential of the vector coordinate annihilates the
tangent to the zero section, and the parameter directions already yield
its entire normal dimension. -/
theorem range_sup_eq_top_of_vertical_rank {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V]
    (L : U →ₗ[ℝ] V) (D : V →ₗ[ℝ] W) (J : Submodule ℝ V)
    (hJ : J ≤ LinearMap.ker D)
    (hL : Module.finrank ℝ V - Module.finrank ℝ J ≤ Module.finrank ℝ (D.comp L).range) :
    LinearMap.range L ⊔ J = ⊤ := by
  have hm : (D.comp L).range ≤ D.range :=
    fun _ ⟨x, hx⟩ => ⟨L x, hx⟩
  have hr := Submodule.finrank_mono hm
  have hk := Submodule.finrank_mono hJ
  have hrk := D.finrank_range_add_finrank_ker
  have hker : J = LinearMap.ker D :=
    Submodule.eq_of_le_of_finrank_le hJ (by omega)
  have heq : (D.comp L).range = D.range :=
    Submodule.eq_of_le_of_finrank_le hm (by omega)
  apply top_unique
  intro v _
  have hmem : D v ∈ (D.comp L).range := heq.symm ▸ (show D v ∈ D.range from ⟨v, rfl⟩)
  obtain ⟨x, hx⟩ := hmem
  refine Submodule.mem_sup.mpr ⟨L x, ⟨x, rfl⟩, v - L x, ?_, by abel⟩
  rw [hker, LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.mpr hx.symm


section VerticalDerivative
open private diskCoordinates_inj_off_sphere from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeSmoothing

open Matrix

/-- In the quotient coordinates the third block detects zero vectors
on the open disk bundle. -/
theorem mem_openZero_iff_vector_zero {n N : ℕ} (y : OpenDisk n N) :
    y ∈ openZero n N ↔ (diskRepresentative y).val.val.2 = 0 := by
  change y.val ∈ zeroSection n N ↔ _
  constructor
  · rintro ⟨d, hd, he⟩
    have hc := congrArg coordinates (he.trans (diskRepresentative_class y).symm)
    have hd' : d.val.val.2 = 0 := hd
    have ha : (diskCoordinates d).1 ≠ 0 := by simp [diskCoordinates, hd', squaredLength]
    have heq := diskCoordinates_inj_off_sphere ha hc
    simpa only [heq] using hd'
  · intro h
    exact ⟨diskRepresentative y, h, diskRepresentative_class y⟩

/-- At a zero, scaling the vector by the Thom quotient coordinate has
no effect on its first derivative in the parameter directions. -/
theorem scaledVector_parameter_derivative {n N : ℕ} (y : OpenDisk n N)
    (t : unitInterval) (ht : 0 < (t : ℝ)) (v : ParameterDisk N)
    (hy : perturbOpenDisk y t v ∈ openZero n N) :
    let d := diskRepresentative y
    let w := fun p => fiberDisplacement d.val.val.2 (d.val.val.1.val *ᵥ p) t
    ∃ L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ),
      HasFDerivAt (fun p => (1 - squaredLength (w p)) • w p) L v.val ∧
      LinearMap.range L.toLinearMap = plane d.val.val.1 := by
  dsimp only
  let d := diskRepresentative y
  let w := fun p => fiberDisplacement d.val.val.2 (d.val.val.1.val *ᵥ p) t
  have hw0 : w v.val = 0 := by
    change (perturbDisk y t v).val.val.2 = 0
    let z := perturbOpenDisk y t v
    have e : perturbDisk y t v = diskRepresentative z :=
      diskCoordinates_inj_off_sphere (sub_pos.mpr (perturbDisk_interior y t v)).ne'
        (congrArg coordinates (diskRepresentative_class z).symm)
    rw [e]
    exact (mem_openZero_iff_vector_zero z).mp hy
  obtain ⟨L, hL, hR⟩ :=
    fiberDisplacement_parameter_derivative d.val.val.1 d.val.val.2
      (diskRepresentative_interior y) t ht v.val
  have hw : HasFDerivAt w L v.val := hL
  have hs : DifferentiableAt ℝ (fun p => 1 - squaredLength (w p)) v.val := by
    apply (differentiableAt_const (c := (1 : ℝ))).sub
    unfold squaredLength
    exact DifferentiableAt.fun_sum fun i _ =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).differentiableAt).comp
        v.val hw.differentiableAt).pow 2
  refine ⟨L, ?_, hR⟩
  simpa [hw0, squaredLength] using hs.hasFDerivAt.smul hw

end VerticalDerivative


/-- Squaring a cutoff leaves its closed support and its unit locus
unchanged, and makes its first derivative vanish at all of its zeros. -/
theorem exists_squaredRelativeCutoff {m n N : ℕ} {a : ModelKind} {M : Type}
    [TopologicalSpace M] (S : SmoothManifold m a M) (f : C(M, FiniteThom n (Fin N)))
    {V F A : Set M} (hV : IsOpen V) (hF : IsClosed F) (hA : IsOpen A)
    (hK : f ⁻¹' zeroSection n N ⊆ V) (hFA : F ∩ f ⁻¹' zeroSection n N ⊆ A) :
    ∃ (b : C(M, unitInterval)),
      SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val
        (fun x => (b x : ℝ)) ∧
      (∀ x ∈ f ⁻¹' zeroSection n N \ A, b x = 1) ∧
      tsupport (fun x => (b x : ℝ)) ⊆ V \ F ∧
      ∃ χ : C(M, unitInterval),
        SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val
          (fun x => (χ x : ℝ)) ∧ ∀ x, (b x : ℝ) = (χ x : ℝ) * (χ x : ℝ) := by
  obtain ⟨χ, hχ, hχ1, hχs⟩ := exists_relativeCutoff S f hV hF hA hK hFA
  let b : C(M, unitInterval) :=
    ⟨fun x => intervalProduct (χ x) (χ x),
      continuous_intervalProduct.comp (χ.continuous.prodMk χ.continuous)⟩
  refine ⟨b, fun x => SmoothManifolds.ScalarContDiffAt.mul (hχ x) (hχ x), ?_, ?_,
    χ, hχ, fun _ => rfl⟩
  · intro x hx
    apply Subtype.ext
    change (χ x : ℝ) * (χ x : ℝ) = 1
    rw [hχ1 x hx]
    exact one_mul (1 : ℝ)
  · have hsub : Function.support (fun x => (b x : ℝ)) ⊆
        Function.support (fun x => (χ x : ℝ)) := by
      intro x hx h
      change (χ x : ℝ) = 0 at h
      apply hx
      change (χ x : ℝ) * (χ x : ℝ) = 0
      rw [h, zero_mul]
    exact (closure_mono hsub).trans hχs


open SmoothManifolds.FrameData in
/-- Assemble the ordinary product, its face atlas, and smoothness of
the total family from a smooth cutoff on the original compact source. -/
theorem exists_smooth_perturbation_family {n N m : ℕ} {a : ModelKind} {M : Type}
    [TopologicalSpace M] (B : BundleModels n N) (S : SmoothManifold m a M)
    {V : Set M} (hV : IsOpen V) (SV : SmoothManifold m a V)
    (hSV : SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV))
    (fV : V → OpenDisk n N) (hfV : IsSmoothMap SV B.total fV)
    (χ : C(M, unitInterval))
    (hχ : SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val
      (fun x => (χ x : ℝ))) :
    ∃ (A : SmoothManifold N .euclidean (ParameterDisk N)) (q : ModelKind)
      (Q : SmoothManifold (m + N) q (V × ParameterDisk N)),
      IsFamilyProduct SV A Q ∧ IsContDiffAtlas ⊤ (boundaryAtlas Q.smoothStructure.val) ∧
      IsSmoothMap Q B.total
        (fun z => perturbOpenDisk (fV z.1) (intervalProduct 1 (χ z.1.val)) z.2) := by
  obtain ⟨E, A, hE, hA⟩ := exists_parameterAtlas N
  obtain ⟨q, Q, hQ⟩ := Geo06.ParametricTransversality.family_product_exists SV A
    (SmoothManifolds.intrinsicBoundary_euclidean A)
  obtain ⟨R, _, hRatlas, hR⟩ := SmoothManifolds.exists_openSubset_smoothManifold S V hV
  have hi : IsSmoothMap SV S Subtype.val := by
    change ManifoldContDiff ⊤ SV.smoothStructure.val S.smoothStructure.val Subtype.val
    change ManifoldContDiff ⊤ R.smoothStructure.val S.smoothStructure.val Subtype.val at hR
    have hEq : R.smoothStructure.val = SV.smoothStructure.val := hRatlas.trans hSV.symm
    rwa [← hEq]
  refine ⟨A, q, Q, hQ, (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ le_top
    _ Q.smoothStructure.property.1).1, ?_⟩
  apply smooth_productPerturbation B SV E A hE hA Q hQ fV hfV (fun x => χ x.val)
  intro x
  have hx : VectorSmoothAt S.smoothStructure.val (fun y => (χ y : ℝ)) x.val :=
    (SmoothManifolds.scalarContDiffAt_iff ⊤ _ _ x.val).mp (hχ x.val)
  exact VectorSmoothAt.comp (g := (Subtype.val : V → M)) S.smoothStructure.property.1.1 hx (hi x)


section ZeroRetraction

open SmoothManifolds.FrameData
open scoped Matrix.Norms.Elementwise

private noncomputable def zeroDisk {n N : ℕ} (y : OpenDisk n N) : Disk n (Fin N) :=
  ⟨zeroVector (diskRepresentative y).val.val.1, by simp [zeroVector, squaredLength]⟩

/-- The open-bundle projection, expressed as a retraction onto its zero
section inside the finite Thom quotient. -/
noncomputable def zeroRetraction {n N : ℕ} (y : OpenDisk n N) : openZero n N :=
  ⟨⟨diskClass onSphere (zeroDisk y), by
      intro h
      exact basepoint_not_mem_zeroSection n N
        ⟨zeroDisk y, rfl, h⟩⟩, ⟨zeroDisk y, rfl, rfl⟩⟩

@[simp] theorem zeroRetraction_on_zero {n N : ℕ} (y : openZero n N) :
    zeroRetraction y.val = y := by
  apply Subtype.ext
  apply Subtype.ext
  change diskClass onSphere (zeroDisk y.val) = y.val.val
  rw [← diskRepresentative_class y.val]
  congr 1
  exact Subtype.ext (Subtype.ext (Prod.ext rfl ((mem_openZero_iff_vector_zero y.val).mp y.property).symm))

theorem zeroRetraction_coordinates {n N : ℕ} (y : OpenDisk n N) :
    coordinates (zeroRetraction y).val.val =
      (1, (coordinates y.val).1⁻¹ • (coordinates y.val).2.1, 0) := by
  rw [← diskRepresentative_class y]
  have ha := (sub_pos.mpr (diskRepresentative_interior y)).ne'
  change diskCoordinates (zeroDisk y) = (1, (diskCoordinates (diskRepresentative y)).1⁻¹ •
    (diskCoordinates (diskRepresentative y)).2.1, 0)
  simp only [diskCoordinates, inv_smul_smul₀ ha]
  simp [zeroDisk, zeroVector, squaredLength]

/-- The zero section retraction is smooth in any of the indicated embedded
open disk-bundle models. -/
theorem smooth_zeroRetraction {n N : ℕ} (B : BundleModels n N) :
    IsSmoothMap B.total B.zero zeroRetraction := by
  apply SmoothManifolds.TransversePreimage.smooth_subtype_of_smooth_ambient B.total B.total
    (openZero n N) B.zero B.total_boundary B.zero_embedding
  have hcoord (y : OpenDisk n N) : VectorSmoothAt B.total.smoothStructure.val
      (fun y => coordinates y.val) y := by
    have hf := B.coordinates_embedding.1 y
    have hv : VectorSmoothAt B.total.smoothStructure.val flatCoordinates y :=
      ⟨hf.1, fun c hc hy => hf.2 c hc _ B.ambient_chart hy (mem_univ _)⟩
    simpa only [unflatten_flatCoordinates] using hv.postcomp contDiff_unflatten
  have hv (y : OpenDisk n N) : VectorSmoothAt B.total.smoothStructure.val
      (fun y => flatCoordinates (zeroRetraction y).val) y := by
    have ha : (coordinates y.val).1 ≠ 0 := by
      rw [← diskRepresentative_class y]
      exact (sub_pos.mpr (diskRepresentative_interior y)).ne'
    let H : ThomCoordinates N → ThomCoordinates N := fun z => (1, z.1⁻¹ • z.2.1, 0)
    have hH : ContDiffOn ℝ ∞ H {z | z.1 ≠ 0} := fun z hz =>
      (contDiffAt_const.prodMk
        ((contDiffAt_fst.inv (show z.1 ≠ 0 from hz)).smul contDiffAt_snd.fst
          |>.prodMk contDiffAt_const)).contDiffWithinAt
    have hh := (hcoord y).postcompOn (isOpen_ne_fun continuous_fst continuous_const) ha hH
    refine (hh.postcomp contDiff_flatten).congr (Filter.Eventually.of_forall fun z => ?_)
    change flatten (H (coordinates z.val)) = flatten (coordinates (zeroRetraction z).val.val)
    rw [zeroRetraction_coordinates]
  apply SmoothManifolds.TransversePreimage.smooth_factor_of_immersion B.total B.total B.ambient
    flatCoordinates B.coordinates_embedding.1 B.coordinates_embedding.2.2.1
  · apply isEmbedding_flatCoordinates.isInducing.continuous_iff.mpr
    exact continuous_iff_continuousAt.mpr fun y => (hv y).1
  · exact SmoothManifolds.RelativeManifoldApproximation.smoothEuclidean_isSmoothMap
      B.total B.ambient B.ambient_chart _ hv

end ZeroRetraction


/-- The face of the restricted source is the pullback of the original
intrinsic boundary. This identifies the inherited boundary of the zero
locus in a cylinder with its intersections with the cylinder ends. -/
theorem intrinsicBoundary_openRestriction {m : ℕ} {a : ModelKind} {M : Type}
    [TopologicalSpace M] (S : SmoothManifold m a M) {V : Set M} (hV : IsOpen V)
    (R : SmoothManifold m a V)
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV)) :
    intrinsicBoundary R = Subtype.val ⁻¹' intrinsicBoundary S := by
  ext p
  obtain ⟨c, hc, hcp⟩ := S.smoothStructure.property.1.1 p.val
  let d := c.subtypeRestr (s := ⟨V, hV⟩) ⟨p⟩
  have hd : d ∈ R.smoothStructure.val := by
    rw [hR]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
        S.smoothStructure.property.1 V hV) ⟨⟨p⟩, c, hc, rfl⟩
  have hdp : p ∈ d.source := by simpa [d] using hcp
  exact (SmoothManifolds.intrinsicBoundary_iff_chart R d hd p hdp).trans
    (SmoothManifolds.intrinsicBoundary_iff_chart S c hc p.val hcp).symm


section EmbeddedCoordinates

open SmoothManifolds.EmbeddedData

/-- Ambient smooth inverse and forward coordinate formulas yield a smooth
embedded atlas on the existing topological subspace. -/
private theorem embeddedAtlas_of_coordinates {X : Type} [TopologicalSpace X] {k d : ℕ}
    (E : SmoothManifold d .euclidean (Euclidean d)) (hE : euclideanChart d ∈ E.smoothStructure.val)
    (i : X → Euclidean d) (hi : IsEmbedding i)
    (hcover : ∀ x : X, ∃ c : ModelChart k .euclidean X, x ∈ c.source ∧
      ∀ y ∈ c.source,
        LocalCoordinateExtension ⊤ (fun z => (c z).val) i y ∧
        LocalCoordinateExtension ⊤ i (fun z => (c z).val) y) :
    ∃ S : SmoothManifold k .euclidean X, IsSmoothEmbedding S E i := by
  let A : Set (ModelChart k .euclidean X) := {c | ∀ y ∈ c.source,
    LocalCoordinateExtension ⊤ (fun z => (c z).val) i y ∧
      LocalCoordinateExtension ⊤ i (fun z => (c z).val) y}
  have hAc : IsAtlas A := fun x => by
    obtain ⟨c, hx, hc⟩ := hcover x
    exact ⟨c, hc, hx⟩
  have hA : IsContDiffAtlas ⊤ A := by
    refine ⟨hAc, fun c hc e he => ?_⟩
    exact SmoothManifolds.contDiffCompatible_of_germs
      (fun x hx hx' => SmoothManifolds.LocalCoordinateExtension.comp (he x hx').2 (hc x hx).1)
      (fun x hx hx' => SmoothManifolds.LocalCoordinateExtension.comp (hc x hx').2 (he x hx).1)
  let : T2Space X := hi.t2Space
  let : SecondCountableTopology X := hi.secondCountableTopology
  let S : SmoothManifold k .euclidean X :=
    ⟨⟨inferInstance, inferInstance, A, hAc⟩,
      ⟨maximalExtension ⊤ A, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩
  have hsub : A ⊆ S.smoothStructure.val := SmoothManifolds.subset_maximalExtension hA
  have hs : IsSmoothMap S E i := by
    intro x
    obtain ⟨c, hc, hx⟩ := hAc x
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 E.smoothStructure.property.1 i x).mpr
    exact ⟨hi.continuous.continuousAt, c, hsub hc, euclideanChart d, hE, hx,
      mem_univ _, (hc x hx).1⟩
  refine ⟨S, hs, hi.injective, ?_, hi.toHomeomorph, fun _ => rfl⟩
  intro x
  obtain ⟨c, hc, hx⟩ := hAc x
  exact SmoothManifolds.SliceStructures.immersion_of_coordinate_retraction S E i hs x
    c (euclideanChart d) (hsub hc) hE hx (mem_univ _) (hc x hx).2

private theorem local_chart_from_formulas {X : Type} [TopologicalSpace X] {k d : ℕ}
    (i : X → Euclidean d) (hi : IsEmbedding i)
    (x : X) {U : Set (Euclidean d)} {W : Set (Euclidean k)}
    (hU : IsOpen U) (hW : IsOpen W) (hx : i x ∈ U)
    (g : Euclidean d → Euclidean k) (j : Euclidean k → Euclidean d)
    (hg : ContDiffOn ℝ ∞ g U) (hj : ContDiffOn ℝ ∞ j W)
    (hl : ∀ y : X, i y ∈ U → g (i y) ∈ W ∧ j (g (i y)) = i y)
    (hr : ∀ z ∈ W, ∃ y : X, i y ∈ U ∧ i y = j z ∧ g (i y) = z) :
    ∃ c : ModelChart k .euclidean X, x ∈ c.source ∧
      ∀ y ∈ c.source,
        LocalCoordinateExtension ⊤ (fun z => (c z).val) i y ∧
        LocalCoordinateExtension ⊤ i (fun z => (c z).val) y := by
  classical
  let : Nonempty X := ⟨x⟩
  let b : Euclidean k → X := fun z => Function.invFun i (j z)
  have hb (z : Euclidean k) (hz : z ∈ W) : i (b z) = j z := by
    obtain ⟨y, _, he, _⟩ := hr z hz
    exact Function.invFun_eq ⟨y, he⟩
  let e : OpenPartialHomeomorph X (Euclidean k) :=
    { toFun := g ∘ i
      invFun := b
      source := i ⁻¹' U
      target := W
      map_source' := fun y hy => (hl y hy).1
      map_target' := fun z hz => by
        obtain ⟨y, hy, he, _⟩ := hr z hz
        change i (b z) ∈ U
        rwa [hb z hz, ← he]
      left_inv' := fun y hy => hi.injective ((hb _ (hl y hy).1).trans (hl y hy).2)
      right_inv' := fun z hz => by
        obtain ⟨y, _, he, he'⟩ := hr z hz
        change g (i (b z)) = z
        rwa [hb z hz, ← he]
      open_source := hU.preimage hi.continuous
      open_target := hW
      continuousOn_toFun := hg.continuousOn.comp hi.continuous.continuousOn (fun _ hy => hy)
      continuousOn_invFun := hi.isInducing.continuousOn_iff.mpr
        (hj.continuousOn.congr hb) }
  let c : ModelChart k .euclidean X := e.trans (euclideanChart k)
  have hsrc (y : X) : y ∈ c.source ↔ i y ∈ U := by
    change y ∈ e.source ∧ e y ∈ (euclideanChart k).source ↔ _
    simp [e, euclideanChart]
  have hc (y : X) : (c y).val = g (i y) := rfl
  refine ⟨c, (hsrc x).mpr hx, fun y hy => ?_⟩
  have hy' := (hsrc y).mp hy
  refine ⟨⟨W, hW, by change (c y).val ∈ W; rw [hc]; exact (hl y hy').1, j, hj, ?_⟩,
    ⟨U, hU, hy', g, hg, Eventually.of_forall (fun z => (hc z).symm)⟩⟩
  filter_upwards [(hU.preimage hi.continuous).mem_nhds hy'] with z hz
  rw [hc]
  exact (hl z hz).2

end EmbeddedCoordinates


section GraphCoordinates

open Matrix JointGeometry.Grassmann
open scoped Matrix.Norms.Elementwise
open private contDiffAt_changeCoordinates contDiffAt_mulVec contDiffAt_diskFormula
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeSmoothing
open private smoothInvAt smoothMulAt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

private def FiberDim (b : Bool) (n : ℕ) : ℕ := if b then n else 0
private abbrev GraphParameters (n : ℕ) (κ : Type) (b : Bool) :=
  Matrix κ (Fin n) ℝ × (Fin (FiberDim b n) → ℝ)

private def BundleRegion (b : Bool) (n N : ℕ) : Type :=
  if b then OpenDisk n N else openZero n N

private instance (b : Bool) (n N : ℕ) : TopologicalSpace (BundleRegion b n N) :=
  match b with
  | true => inferInstanceAs (TopologicalSpace (OpenDisk n N))
  | false => inferInstanceAs (TopologicalSpace (openZero n N))

private def regionInclusion {n N : ℕ} (b : Bool) : BundleRegion b n N → OpenDisk n N :=
  match b with
  | true => id
  | false => Subtype.val

private theorem isEmbedding_regionInclusion {n N : ℕ} (b : Bool) :
    IsEmbedding (regionInclusion (n := n) (N := N) b) := by
  cases b
  · exact IsEmbedding.subtypeVal
  · exact IsEmbedding.id

private def includeFiber {n : ℕ} (b : Bool) : (Fin (FiberDim b n) → ℝ) → (Fin n → ℝ) :=
  match b with
  | true => id
  | false => fun _ => 0

private def restrictFiber {n : ℕ} (b : Bool) : (Fin n → ℝ) → (Fin (FiberDim b n) → ℝ) :=
  match b with
  | true => id
  | false => fun _ i => Fin.elim0 i

private theorem restrict_includeFiber {n : ℕ} (b : Bool) (v : Fin (FiberDim b n) → ℝ) :
    restrictFiber b (includeFiber b v) = v := by
  cases b
  · exact funext fun i => Fin.elim0 i
  · rfl

private theorem contDiff_includeFiber {n : ℕ} (b : Bool) : ContDiff ℝ ∞ (includeFiber (n := n) b) := by
  cases b
  · exact contDiff_const
  · exact contDiff_id

private theorem contDiff_restrictFiber {n : ℕ} (b : Bool) : ContDiff ℝ ∞ (restrictFiber (n := n) b) := by
  cases b
  · exact contDiff_pi.mpr fun i => Fin.elim0 i
  · exact contDiff_id

private noncomputable def graphMatrix {n N : ℕ} {κ : Type}
    (e : Fin N ≃ Fin n ⊕ κ) (z : ThomCoordinates N) :=
  changeCoordinates e (z.1⁻¹ • z.2.1)

private noncomputable def readGraph {n N : ℕ} {κ : Type} [Fintype κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) (z : ThomCoordinates N) : GraphParameters n κ b :=
  (graphCoordinate (graphMatrix e z), restrictFiber b (fun i => z.1⁻¹ * z.2.2 (e.symm (.inl i))))

private noncomputable def graphVector {n N : ℕ} {κ : Type} [Fintype κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) (p : GraphParameters n κ b) : Fin N → ℝ :=
  (graphFrame p.1 *ᵥ includeFiber b p.2) ∘ e

private noncomputable def writeGraph {n N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) (p : GraphParameters n κ b) : ThomCoordinates N :=
  let v := graphVector b e p
  let s := 1 - squaredLength v
  (s, s • changeCoordinates e.symm (graphProjector p.1), s • v)

private theorem contDiffAt_graphMatrix {n N : ℕ} {κ : Type} [Fintype κ]
    (e : Fin N ≃ Fin n ⊕ κ) {z : ThomCoordinates N} (hz : z.1 ≠ 0) :
    ContDiffAt ℝ ∞ (graphMatrix e) z :=
  contDiffAt_changeCoordinates e ((contDiff_fst.contDiffAt.inv hz).smul
    (contDiff_fst.comp contDiff_snd).contDiffAt)

private theorem contDiffAt_readGraph {n N : ℕ} {κ : Type} [Fintype κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) {z : ThomCoordinates N} (hz : z.1 ≠ 0)
    (hdet : (graphMatrix e z).toBlocks₁₁.det ≠ 0) :
    ContDiffAt ℝ ∞ (readGraph b e) z := by
  have hp := contDiffAt_graphMatrix e hz
  have h₁ : ContDiffAt ℝ ∞ (fun w => (graphMatrix e w).toBlocks₁₁) z := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (.inl i) (.inl j)).contDiffAt.comp z hp
  have h₂ : ContDiffAt ℝ ∞ (fun w => (graphMatrix e w).toBlocks₂₁) z := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (.inr i) (.inl j)).contDiffAt.comp z hp
  refine (smoothMulAt h₂ (smoothInvAt h₁ hdet)).prodMk
    ((contDiff_restrictFiber b).contDiffAt.comp z ?_)
  apply contDiffAt_pi.mpr
  intro i
  exact (contDiff_fst.contDiffAt.inv hz).mul
    ((contDiff_apply ℝ _ (e.symm (.inl i))).contDiffAt.comp z
      (contDiff_snd.comp contDiff_snd).contDiffAt)

private theorem contDiff_graphVector {n N : ℕ} {κ : Type} [Fintype κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) : ContDiff ℝ ∞ (graphVector b e) := by
  have hframe : ContDiff ℝ ∞ (fun p : GraphParameters n κ b => graphFrame p.1) := by
    apply contDiff_pi.mpr
    rintro (i | i)
    · exact contDiff_const
    · exact (contDiff_apply ℝ _ i).comp contDiff_fst
  apply contDiff_pi.mpr
  intro i
  simp only [graphVector, Function.comp_apply]
  simp only [mulVec, dotProduct]
  apply ContDiff.sum
  intro j _
  exact ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (e i) j).comp hframe).mul
    ((contDiff_apply ℝ _ j).comp ((contDiff_includeFiber b).comp contDiff_snd))

private theorem contDiff_writeGraph {n N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) : ContDiff ℝ ∞ (writeGraph b e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact contDiffAt_diskFormula (contDiffAt_changeCoordinates e.symm
    ((smoothGraphProjector (Fin n) κ).contDiffAt.comp p contDiffAt_fst))
    (contDiff_graphVector b e).contDiffAt

private theorem graphVector_inl {n N : ℕ} {κ : Type} [Fintype κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) (p : GraphParameters n κ b) (i : Fin n) :
    graphVector b e p (e.symm (.inl i)) = includeFiber b p.2 i := by
  simp [graphVector, graphFrame, Matrix.fromRows_mulVec]

private theorem unscale_diskCoordinates {n N : ℕ} (y : OpenDisk n N) :
    let z := coordinates y.val
    z.1 ≠ 0 ∧ z.1⁻¹ • z.2.1 = (diskRepresentative y).val.val.1.val ∧
      z.1⁻¹ • z.2.2 = (diskRepresentative y).val.val.2 := by
  dsimp only
  rw [← diskRepresentative_class y]
  have ha := (sub_pos.mpr (diskRepresentative_interior y)).ne'
  exact ⟨ha, inv_smul_smul₀ ha _, inv_smul_smul₀ ha _⟩

private theorem graphMatrix_writeGraph {n N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) (p : GraphParameters n κ b)
    (hp : squaredLength (graphVector b e p) < 1) :
    graphMatrix e (writeGraph b e p) = graphProjector p.1 := by
  unfold graphMatrix writeGraph
  rw [inv_smul_smul₀ (sub_pos.mpr hp).ne']
  ext i j
  simp [changeCoordinates]

private theorem readGraph_writeGraph {n N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) (p : GraphParameters n κ b)
    (hp : squaredLength (graphVector b e p) < 1) :
    readGraph b e (writeGraph b e p) = p := by
  refine Prod.ext ?_ ?_
  · change graphCoordinate (graphMatrix e (writeGraph b e p)) = p.1
    rw [graphMatrix_writeGraph b e p hp, graphCoordinate_projector]
  · have hs := (sub_pos.mpr hp).ne'
    change restrictFiber b (fun i => (1 - squaredLength (graphVector b e p))⁻¹ *
      ((1 - squaredLength (graphVector b e p)) • graphVector b e p) (e.symm (.inl i))) = p.2
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs, one_mul,
      graphVector_inl, restrict_includeFiber]

private theorem exists_writeGraph_point {n N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) (p : GraphParameters n κ b)
    (hp : squaredLength (graphVector b e p) < 1) :
    ∃ x : BundleRegion b n N, coordinates (regionInclusion b x).val = writeGraph b e p := by
  let g : Tautological (Fintype.card (Fin n)) (Fin n ⊕ κ) :=
    ⟨(⟨graphProjector p.1, graphProjector_condition p.1⟩,
      graphFrame p.1 *ᵥ includeFiber b p.2), (graphProjector_fixed_iff _ _).mpr ⟨_, rfl⟩⟩
  let d : Disk n (Fin N) :=
    ⟨changeTotalRank (Fintype.card_fin n) (reindexTotal e.symm g), hp.le⟩
  have hclass : diskClass onSphere d ≠ basepoint onSphere := by
    intro h
    have he := congrArg (fun x : FiniteThom n (Fin N) => (coordinates x).1) h
    exact (sub_pos.mpr hp).ne' he
  let y : OpenDisk n N := ⟨diskClass onSphere d, hclass⟩
  have hy : coordinates y.val = writeGraph b e p := rfl
  cases b
  · have hd : d.val.val.2 = 0 := by
      change (graphFrame p.1 *ᵥ (0 : Fin n → ℝ)) ∘ e = 0
      simp
    exact ⟨⟨y, d, hd, rfl⟩, hy⟩
  · exact ⟨y, hy⟩

private theorem writeGraph_readGraph {n N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Bool) (e : Fin N ≃ Fin n ⊕ κ) (x : BundleRegion b n N)
    (hdet : (graphMatrix e (coordinates (regionInclusion b x).val)).toBlocks₁₁.det ≠ 0) :
    let z := coordinates (regionInclusion b x).val
    squaredLength (graphVector b e (readGraph b e z)) < 1 ∧
      writeGraph b e (readGraph b e z) = z := by
  let y := regionInclusion b x
  let d := diskRepresentative y
  let z := coordinates y.val
  have hscale := unscale_diskCoordinates y
  let P := changeRank (Fintype.card_fin n).symm (reindex e d.val.val.1)
  have hP : graphMatrix e z = P.val := by
    unfold graphMatrix
    rw [hscale.2.1]
    rfl
  have hgraph : graphProjector (graphCoordinate (graphMatrix e z)) = P.val := by
    rw [hP] at hdet ⊢
    exact projector_graphCoordinate P (isUnit_iff_ne_zero.mpr hdet)
  have hvec : (fun i : Fin n => z.1⁻¹ * z.2.2 (e.symm (.inl i))) =
      (d.val.val.2 ∘ e.symm ∘ Sum.inl) := by
    funext i
    exact congrFun hscale.2.2 (e.symm (.inl i))
  have hrestrict :
      includeFiber b (restrictFiber b (d.val.val.2 ∘ e.symm ∘ Sum.inl)) =
        d.val.val.2 ∘ e.symm ∘ Sum.inl := by
    cases b
    · have hv : d.val.val.2 = 0 :=
        (mem_openZero_iff_vector_zero y).mp x.property
      rw [hv]
      rfl
    · rfl
  let v := d.val.val.2 ∘ e.symm
  have hfixed : P.val *ᵥ v = v := (reindexTotal e d.val).property
  have hnew : graphVector b e (readGraph b e z) = d.val.val.2 := by
    change (graphFrame (graphCoordinate (graphMatrix e z)) *ᵥ
      includeFiber b (restrictFiber b (fun i => z.1⁻¹ * z.2.2 (e.symm (.inl i))))) ∘ e = _
    rw [hvec, hrestrict]
    have hfib : graphProjector (graphCoordinate (graphMatrix e z)) *ᵥ v = v := by
      rw [hgraph]
      exact hfixed
    obtain ⟨u, hu⟩ := (graphProjector_fixed_iff _ _).mp hfib
    have hu' : v ∘ Sum.inl = u := by
      rw [← hu]
      simp [graphFrame, Matrix.fromRows_mulVec, Function.comp_def]
    change (graphFrame (graphCoordinate (graphMatrix e z)) *ᵥ (v ∘ Sum.inl)) ∘ e = _
    rw [hu', hu]
    ext j
    simp [v]
  change squaredLength (graphVector b e (readGraph b e z)) < 1 ∧
    writeGraph b e (readGraph b e z) = z
  refine ⟨by rw [hnew]; exact diskRepresentative_interior y, ?_⟩
  have hproj : changeCoordinates e.symm P.val = d.val.val.1.val := by
    ext i j
    simp [P, changeRank, UniversalBundle.reindex, changeCoordinates, Matrix.reindex_apply]
  have hz : z = diskCoordinates d := congrArg coordinates (diskRepresentative_class y).symm
  unfold writeGraph
  rw [hnew]
  change (1 - squaredLength d.val.val.2,
      (1 - squaredLength d.val.val.2) • changeCoordinates e.symm
        (graphProjector (graphCoordinate (graphMatrix e z))),
      (1 - squaredLength d.val.val.2) • d.val.val.2) = z
  rw [hgraph, hproj, hz]
  rfl

end GraphCoordinates


section BundleAtlases

open Matrix JointGeometry.Grassmann SmoothManifolds.EmbeddedData
open scoped Matrix.Norms.Elementwise
open private graphProjector_upperLeft from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private graphGram_isUnit from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private def packGraph {n k : ℕ} {b : Bool} {κ : Type}
    (a : ((κ × Fin n) ⊕ Fin (FiberDim b n)) ≃ Fin k)
    (p : GraphParameters n κ b) : Euclidean k := fun i =>
  match a.symm i with
  | .inl (j, l) => p.1 j l
  | .inr j => p.2 j

private def unpackGraph {n k : ℕ} {b : Bool} {κ : Type}
    (a : ((κ × Fin n) ⊕ Fin (FiberDim b n)) ≃ Fin k)
    (v : Euclidean k) : GraphParameters n κ b :=
  (fun j l => v (a (.inl (j,l))), fun j => v (a (.inr j)))

private theorem packGraph_unpackGraph {n k : ℕ} {b : Bool} {κ : Type}
    (a : ((κ × Fin n) ⊕ Fin (FiberDim b n)) ≃ Fin k) (v : Euclidean k) :
    packGraph a (unpackGraph a v) = v := by
  funext i
  unfold packGraph
  split <;> rename_i h <;> simp [unpackGraph, ← h]

private theorem unpackGraph_packGraph {n k : ℕ} {b : Bool} {κ : Type}
    (a : ((κ × Fin n) ⊕ Fin (FiberDim b n)) ≃ Fin k) (p : GraphParameters n κ b) :
    unpackGraph a (packGraph a p) = p := by
  apply Prod.ext
  · ext j l
    simp [packGraph, unpackGraph]
  · funext j
    simp [packGraph, unpackGraph]

private theorem contDiff_packGraph {n k : ℕ} {b : Bool} {κ : Type} [Fintype κ]
    (a : ((κ × Fin n) ⊕ Fin (FiberDim b n)) ≃ Fin k) : ContDiff ℝ ∞ (packGraph a) := by
  apply contDiff_pi.mpr
  intro i
  unfold packGraph
  split
  · exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) _ _).comp contDiff_fst
  · exact (contDiff_apply ℝ _ _).comp contDiff_snd

private theorem contDiff_unpackGraph {n k : ℕ} {b : Bool} {κ : Type} [Fintype κ]
    (a : ((κ × Fin n) ⊕ Fin (FiberDim b n)) ≃ Fin k) : ContDiff ℝ ∞ (unpackGraph a) := by
  exact (contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _).prodMk
    (contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _)

private theorem bundleRegion_charts (b : Bool) (n N : ℕ) (x : BundleRegion b n N) :
    let k := n * (N - n) + FiberDim b n
    let i : BundleRegion b n N → Euclidean (Fintype.card (CoordIndex N)) :=
      flatCoordinates ∘ regionInclusion b
    ∃ c : ModelChart k .euclidean (BundleRegion b n N), x ∈ c.source ∧
      ∀ y ∈ c.source,
        LocalCoordinateExtension ⊤ (fun z => (c z).val) i y ∧
        LocalCoordinateExtension ⊤ i (fun z => (c z).val) y := by
  classical
  dsimp only
  let i : BundleRegion b n N → Euclidean (Fintype.card (CoordIndex N)) :=
    flatCoordinates ∘ regionInclusion b
  let z := coordinates (regionInclusion b x).val
  let d := diskRepresentative (regionInclusion b x)
  obtain ⟨κ, _, e, he⟩ := chartCover.1 n N d.val.val.1
  have hcard : Fintype.card κ = N - n := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_sum] at h
    omega
  let a : ((κ × Fin n) ⊕ Fin (FiberDim b n)) ≃ Fin (n * (N - n) + FiberDim b n) :=
    Fintype.equivFinOfCardEq (by simp [hcard, Nat.mul_comm])
  let g := packGraph a ∘ readGraph b e ∘ unflatten
  let j := flatten ∘ writeGraph b e ∘ unpackGraph a
  let U₀ : Set (ThomCoordinates N) := {r | 0 < r.1}
  let U₁ : Set (ThomCoordinates N) := U₀ ∩ {r | (graphMatrix e r).toBlocks₁₁.det ≠ 0}
  let U := unflatten ⁻¹' U₁
  let W := {w | squaredLength (graphVector b e (unpackGraph a w)) < 1}
  have ho₀ : IsOpen U₀ := isOpen_lt continuous_const continuous_fst
  have ho₁ : IsOpen U₁ := by
    apply ContinuousOn.isOpen_inter_preimage
      (f := fun r : ThomCoordinates N => (graphMatrix e r).toBlocks₁₁.det) _ ho₀
      (isOpen_ne_fun continuous_id continuous_const)
    intro r hr
    have hm := (contDiffAt_graphMatrix e (ne_of_gt hr)).continuousAt
    have hblock : Continuous (fun P : Matrix (Fin n ⊕ κ) (Fin n ⊕ κ) ℝ => P.toBlocks₁₁) :=
      continuous_matrix (fun i j => continuous_apply_apply (Sum.inl i) (Sum.inl j))
    exact ((continuous_id.matrix_det.comp hblock).continuousAt.comp hm).continuousWithinAt
  have hW : IsOpen W := isOpen_lt
    (continuousSquaredLength.comp ((contDiff_graphVector b e).comp
      (contDiff_unpackGraph a)).continuous) continuous_const
  have hzpos : 0 < z.1 := by
    change 0 < (coordinates (regionInclusion b x).val).1
    rw [← diskRepresentative_class (regionInclusion b x)]
    exact sub_pos.mpr (diskRepresentative_interior _)
  have hzdet : (graphMatrix e z).toBlocks₁₁.det ≠ 0 := by
    unfold graphMatrix
    rw [(unscale_diskCoordinates (regionInclusion b x)).2.1]
    exact he
  have hi : IsEmbedding i := isEmbedding_flatCoordinates.comp (isEmbedding_regionInclusion b)
  apply local_chart_from_formulas i hi x (contDiff_unflatten.continuous.isOpen_preimage _ ho₁)
    hW (show unflatten (i x) ∈ U₁ by exact unflatten_flatCoordinates _ ▸ ⟨hzpos, hzdet⟩)
    g j
  · intro v hv
    have hz : unflatten v ∈ U₁ := hv
    have hr := contDiffAt_readGraph b e (ne_of_gt hz.1) hz.2
    exact ((contDiff_packGraph a).contDiffAt.comp v
      (hr.comp v contDiff_unflatten.contDiffAt)).contDiffWithinAt
  · exact (contDiff_flatten.comp ((contDiff_writeGraph b e).comp
      (contDiff_unpackGraph a))).contDiffOn
  · intro y hy
    have hy' : coordinates (regionInclusion b y).val ∈ U₁ := by
      have h : unflatten (i y) ∈ U₁ := hy
      simpa [i] using h
    obtain ⟨hlen, heq⟩ := writeGraph_readGraph b e y hy'.2
    change squaredLength (graphVector b e (unpackGraph a (packGraph a
        (readGraph b e (unflatten (flatCoordinates (regionInclusion b y))))))) < 1 ∧ _
    refine ⟨by simpa only [unpackGraph_packGraph, unflatten_flatCoordinates] using hlen, ?_⟩
    change flatten (writeGraph b e (unpackGraph a (packGraph a
      (readGraph b e (unflatten (flatCoordinates (regionInclusion b y))))))) = _
    rw [unpackGraph_packGraph, unflatten_flatCoordinates, heq]
    rfl
  · intro w hw
    let p := unpackGraph a w
    have hp : squaredLength (graphVector b e p) < 1 := hw
    obtain ⟨y, hy⟩ := exists_writeGraph_point b e p hp
    refine ⟨y, ?_, congrArg flatten hy, ?_⟩
    · change unflatten (flatCoordinates (regionInclusion b y)) ∈ U₁
      rw [unflatten_flatCoordinates, hy]
      refine ⟨sub_pos.mpr hp, ?_⟩
      change (graphMatrix e (writeGraph b e p)).toBlocks₁₁.det ≠ 0
      rw [graphMatrix_writeGraph b e p hp, graphProjector_upperLeft]
      exact (Matrix.isUnit_nonsing_inv_det _ (graphGram_isUnit _)).ne_zero
    · change packGraph a (readGraph b e (unflatten (flatCoordinates (regionInclusion b y)))) = w
      rw [unflatten_flatCoordinates, hy, readGraph_writeGraph b e p hp]
      exact packGraph_unpackGraph a w

/-- The open part of the finite Thom quotient and its zero section carry
their embedded smooth structures, with dimensions from the graph charts. -/
theorem bundleModels : bundleModelsType := by
  intro n N
  obtain ⟨E, hE⟩ := JointGeometry.Smooth.euclideanAtlasExists (Fintype.card (CoordIndex N))
  obtain ⟨S, hS⟩ := embeddedAtlas_of_coordinates E hE _
    (isEmbedding_flatCoordinates.comp (isEmbedding_regionInclusion (n := n) (N := N) true))
    (bundleRegion_charts true n N)
  obtain ⟨R, hR'⟩ : ∃ R : SmoothManifold (n * (N - n)) .euclidean (openZero n N),
      IsSmoothEmbedding R E (flatCoordinates ∘ Subtype.val) := by
    have h := embeddedAtlas_of_coordinates E hE _
      (isEmbedding_flatCoordinates.comp (isEmbedding_regionInclusion (n := n) (N := N) false))
      (bundleRegion_charts false n N)
    change ∃ Z : SmoothManifold (n * (N - n) + FiberDim false n) .euclidean (openZero n N),
      IsSmoothEmbedding Z E (flatCoordinates ∘ Subtype.val) at h
    have hn : n * (N - n) + FiberDim false n = n * (N - n) := Nat.add_zero _
    rw [hn] at h
    exact h
  change SmoothManifold (n * (N - n) + n) .euclidean (OpenDisk n N) at S
  change IsSmoothEmbedding S E flatCoordinates at hS
  have hsmooth : IsSmoothMap R S Subtype.val :=
    SmoothManifolds.TransversePreimage.smooth_factor_of_immersion R S E flatCoordinates
      hS.1 hS.2.2.1 Subtype.val continuous_subtype_val hR'.1
  refine ⟨E, hE, S, R, SmoothManifolds.intrinsicBoundary_euclidean S,
    SmoothManifolds.intrinsicBoundary_euclidean R, hS, hsmooth, Subtype.val_injective, ?_,
    IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩
  intro x
  obtain ⟨_, hcomp⟩ := Geo06.TangentDifferential.differential_comp_eq R S E Subtype.val
    flatCoordinates hsmooth hS.1 x
  have hinj := (Geo06.ManifoldMapClasses.smooth_tangent_invariants R E _ hR'.1 x).2.1.mp
    (hR'.2.2.1 x)
  rw [hcomp] at hinj
  apply (Geo06.ManifoldMapClasses.smooth_tangent_invariants R S Subtype.val hsmooth x).2.1.mpr
  intro v w hvw
  apply hinj
  exact congrArg (differentialValue S E flatCoordinates hS.1 x.val) hvw

end BundleAtlases

end JointGeometry.RelativeTransverse
