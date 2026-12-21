import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Fields
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentBundleData

namespace GeoEleven.GenomeSections

noncomputable section

set_option linter.style.haveILetI false

open GenomeAtlas GenomeTangent Specs.GeoEleven.GenomeSections

universe uE uM uP uQ

variable {E : Type uE} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "IE" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle IE M
local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "LocalField" => SmoothManifolds.DistributionData.IsLocalField

private theorem families
    (B : TangentBundleStructure S) (U : SmoothManifolds.AtlasData.SmoothManifold (n+n) .euclidean TM)
    {L : ∀ x : M, TangentSpace IE x ≃ₗ[ℝ] TS S x}
    (a : E ≃L[ℝ] Euclidean n)
    (hU : letI : ChartedSpace (E × E) TM :=
        inferInstanceAs (ChartedSpace (ModelProd E E) TM)
      Matches ((a.prodCongr a).trans B.productCoordinates.linearEquiv) U)
    (hB : letI := B.topology
      IsSmoothMap U B.manifold (totalEquiv L) ∧
      IsSmoothMap B.manifold U (totalEquiv L).symm) :
    Families.{uE, uM, uP, uQ} B L := by
  intro P Q _ _ _ _ _ k b R hR p X
  letI : ChartedSpace (E × E) TM := inferInstanceAs (ChartedSpace (ModelProd E E) TM)
  haveI : IsManifold 𝓘(ℝ, E × E) ∞ TM := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (IE).tangent ∞ TM)
  letI := B.topology
  let f : Q → TM := fun q => ⟨p q, X q⟩
  let D := totalEquiv L
  have hmaps := GenomeAtlas.smoothMaps hR hU f
  have hlocal (W : Set Q) (hW : IsOpen W) :
      ContMDiffOn 𝓘(ℝ, P) (IE).tangent ∞ f W ↔
        ManifoldSmoothOn R.smoothStructure.val B.manifold.smoothStructure.val (D ∘ f) W := by
    have hRU : ContMDiffOn 𝓘(ℝ, P) (IE).tangent ∞ f W ↔
        ManifoldSmoothOn R.smoothStructure.val U.smoothStructure.val f W := by
      simpa only [modelWithCornersSelf_prod] using hmaps.2 W hW
    rw [hRU]
    constructor
    · intro hf q hq
      exact SmoothManifolds.manifoldContDiffAt_comp U.smoothStructure.property.1.1
        (hf q hq) (hB.1 (f q))
    · intro hf
      have hcancel : D.symm ∘ (D ∘ f) = f := funext fun q => D.symm_apply_apply (f q)
      rw [← hcancel]
      intro q hq
      exact SmoothManifolds.manifoldContDiffAt_comp B.manifold.smoothStructure.property.1.1
        (hf q hq) (hB.2 (D (f q)))
  refine ⟨?_, hlocal⟩
  change ContMDiff 𝓘(ℝ, P) (IE).tangent ∞ f ↔ IsSmoothMap R B.manifold (D ∘ f)
  rw [← contMDiffOn_univ]
  simpa only [IsSmoothMap, ManifoldSmooth, ManifoldSmoothOn, ManifoldContDiff,
    ManifoldContDiffOn, mem_univ, forall_true_left] using hlocal univ isOpen_univ

private theorem fields (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace IE x ≃ₗ[ℝ] TS S x)
    {a : E ≃L[ℝ] Euclidean n} (hS : Matches a S)
    (hfamily : Families.{uE, uM, uE, uM} B L) :
    FieldEquivalences B L := by
  let send (X : ∀ x : M, TangentSpace IE x) : SmoothManifolds.VectorFieldData.Section S :=
    fun x => L x (X x)
  let receive (Y : SmoothManifolds.VectorFieldData.Section S) (x : M) := (L x).symm (Y x)
  have hsend (Y : SmoothManifolds.VectorFieldData.Section S) : send (receive Y) = Y :=
    funext fun x => (L x).apply_symm_apply (Y x)
  have hreceive (X : ∀ x : M, TangentSpace IE x) : receive (send X) = X :=
    funext fun x => (L x).symm_apply_apply (X x)
  constructor
  · have hg (X : ∀ x : M, TangentSpace IE x) :
        SmoothField IE X ↔
          letI := B.topology
          IsSmoothMap S B.manifold (fun x => ⟨x, send X x⟩) :=
      (hfamily hS id X).1
    refine ⟨{ toFun := fun X => ⟨send X.val, (hg _).mp X.property⟩
              invFun := fun Y => ⟨receive Y.val, (hg _).mpr ?_⟩
              left_inv := ?_
              right_inv := ?_ }, fun _ _ => rfl⟩
    · rw [hsend]
      exact Y.smooth
    · intro X
      exact Subtype.ext (hreceive X.val)
    · intro Y
      cases Y with
      | mk Y hY =>
        simpa only [SmoothManifolds.VectorFieldData.SmoothField.mk.injEq] using hsend Y
  · intro V
    have hl (X : ∀ x : M, TangentSpace IE x) :
        SmoothFieldOn IE X V ↔ LocalField B V (send X) :=
      (hfamily hS id X).2 V V.isOpen
    refine ⟨{ toFun := fun X => ⟨send X.val, (hl _).mp X.property⟩
              invFun := fun Y => ⟨receive Y.val, (hl _).mpr (by rw [hsend]; exact Y.property)⟩
              left_inv := fun X => Subtype.ext (hreceive X.val)
              right_inv := fun Y => Subtype.ext (hsend Y.val) }, fun _ _ => rfl⟩

private theorem openDomains (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace IE x ≃ₗ[ℝ] TS S x)
    {a : E ≃L[ℝ] Euclidean n} (hfamily : Families.{uE, uM, uE, uM} B L) :
    OpenDomains B L a := by
  intro V R hR X
  refine ⟨(hfamily hR Subtype.val X).1, ?_⟩
  intro hX W h T hT
  have hinc : ContMDiff IE IE ∞ (Opens.inclusion h : W → V) := contMDiff_inclusion h
  have ht := hX.comp hinc
  exact ⟨ht, (hfamily hT Subtype.val (fun w => X (Opens.inclusion h w))).1.mp ht,
    fun _ => rfl⟩

private theorem scalarMultiplication (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace IE x ≃ₗ[ℝ] TS S x)
    {a : E ≃L[ℝ] Euclidean n} (hS : Matches a S)
    (hfamily : Families.{uE, uM, uE, uM} B L) :
    ScalarMultiplication B L := by
  intro V r X hr hX
  have hsmul : SmoothFieldOn IE (fun x => r x • X x) V := by
    exact hr.smul_section hX
  have hcomm (x : M) : L x (r x • X x) = r x • L x (X x) := (L x).map_smul _ _
  refine ⟨hsmul, ?_, hcomm⟩
  have ht := ((hfamily hS id (fun x => r x • X x)).2 V V.isOpen).mp hsmul
  simpa only [SmoothManifolds.DistributionData.IsLocalField, id_eq, hcomm] using ht

omit [IsManifold IE ∞ M] in
private theorem comparison_unique (x : M)
    (L K : TangentSpace IE x ≃ₗ[ℝ] TS S x)
    (hL : Evaluates x L) (hK : Evaluates x K) : L = K := by
  ext v : 1
  apply Subtype.ext
  ext g
  obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff S x g.val).mp g.property
  exact (hL v g r hr.symm).trans (hK v g r hr.symm).symm

private theorem fixedCharts (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace IE x ≃ₗ[ℝ] TS S x)
    {a : E ≃L[ℝ] Euclidean n} (hS : Matches a S) (hL : ∀ x, Evaluates x (L x)) :
    FixedCharts B L a := by
  intro c hc he x hx v
  obtain ⟨K, hK, hchart⟩ := GenomeTangent.fiberComparison a S hS
  rw [comparison_unique x (L x) (K x) (hL x) (hK x)]
  exact hchart c hc x hx _ (B.fiberCoordinates.isCoordinates _ _ _ _) v

private theorem familyCoordinates (B : TangentBundleStructure S)
    (L : ∀ x : M, TangentSpace IE x ≃ₗ[ℝ] TS S x)
    {a : E ≃L[ℝ] Euclidean n} (hS : Matches a S)
    (hfamily : Families.{uE, uM, uP, uQ} B L) (hchart : FixedCharts B L a) :
    FamilyCoordinates.{uE, uM, uP, uQ} (M := M) a := by
  intro P Q _ _ _ _ _ k b R hR p X W hX c hc q hq hpq
  letI := B.topology
  let z : Q → TotalSpace S := fun y => ⟨p y, L (p y) (X y)⟩
  have hz : ManifoldSmoothAt R.smoothStructure.val B.manifold.smoothStructure.val z q :=
    ((hfamily hR p X).2 W W.isOpen |>.mp hX) q hq
  have he : chart a c ∈ S.smoothStructure.val := hS.symm ▸ ⟨c, hc, rfl⟩
  have hw := SmoothManifolds.TangentBundle.chartFiber_smoothAt S B R z q
    (chart a c) he hpq hz
  have hp : ContinuousAt p q :=
    ((SmoothManifolds.TangentBundle.projection_smooth S B (z q)).1).comp hz.1
  have hEq : (fun y => SmoothManifolds.TangentBundle.chartFiber B (chart a c) he (z y))
      =ᶠ[𝓝 q] (fun y => a (mfderiv IE IE c (p y) (X y))) := by
    filter_upwards [hp (c.open_source.mem_nhds hpq)] with y hy
    exact (SmoothManifolds.TangentBundle.chartFiber_eq S B (chart a c) he (z y) hy).trans
      (hchart c hc he (p y) hy (X y))
  refine ⟨hw.1.congr hEq, fun d hd hqd => ?_⟩
  obtain ⟨U, hU, hqU, F, hF, heq⟩ := hw.2 d hd hqd
  exact ⟨U, hU, hqU, F, hF, heq.trans hEq⟩

/-- Identify smooth sections by the fiberwise comparison with point derivations. -/
theorem sectionComparison : sectionComparisonType.{uE, uM, uP, uQ} := by
  intro E M _ _ _ _ _ _ _ n a S hS
  obtain ⟨B, U, L, hL, hU, hB⟩ := GenomeTangent.bundleComparison a S hS
  have hcharts := fixedCharts B L hS hL
  refine ⟨B, L, hL, fields B L hS (families B U a hU hB), families B U a hU hB,
    openDomains B L (families B U a hU hB), scalarMultiplication B L hS
      (families B U a hU hB), hcharts, familyCoordinates B L hS (families B U a hU hB) hcharts⟩

end

end GeoEleven.GenomeSections
