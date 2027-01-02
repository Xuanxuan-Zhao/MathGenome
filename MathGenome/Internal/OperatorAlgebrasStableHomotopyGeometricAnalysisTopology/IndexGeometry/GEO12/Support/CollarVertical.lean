import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CollarVertical
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CollarTransport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatNormalBundle
import Batteries.Tactic.OpenPrivate
noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MapClassData
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open SmoothManifolds.ModelData
open Specs.Geo06.TubularParametrizations Set Filter
open Specs.Geo06.NeatNormalBundle
open scoped Classical Topology
namespace IndexGeometry.GEO12.Support.CollarVertical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open private dimension_pos_of_boundary from MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatNormalBundle
open private collarChart collarChart_mem collarChart_source collarChart_apply collarMap collarMap_openEmbedding
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks
variable {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}

open private timeVector pullGerm Acts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CollarTransport
open private curve_smooth_comp_at from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularParametrizations

private theorem shiftCurve {x y : Y} {c : ℝ → Y} {w : TangentSpace T y}
    (hw : CurveRepresentsDerivation T y .twoSided c w)
    (C : ModelChart m b Y) (hc : C ∈ T.smoothStructure.val)
    (hx : x ∈ C.source) (hy : y ∈ C.source)
    (G : Y → Y) (hg : G y = x) (v : Euclidean m)
    (he : ∀ᶠ z in 𝓝 y, G z ∈ C.source ∧ (C z).val + v = (C (G z)).val) :
    ∃ u, CurveRepresentsDerivation T x .twoSided (G ∘ c) u ∧
      SmoothManifolds.coordinateDerivationMap T x C hc hx u =
      SmoothManifolds.coordinateDerivationMap T y C hc hy w := by
  subst x
  have eq : (fun z => (C z).val + v) =ᶠ[𝓝 y] (fun z => (C (G z)).val) :=
    he.mono fun _ h => h.2
  have hC : ContinuousAt (C ∘ G) y := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (((continuous_subtype_val.continuousAt.comp (f := fun z => C z)
      (C.continuousAt hy)).add continuousAt_const).congr eq)
  have hG : ContinuousAt G y := ((C.continuousAt_symm (C.map_source hx)).comp
    (f := C ∘ G) hC).congr (he.mono fun _ h => C.left_inv h.1)
  have hs : ManifoldSmoothAt T.smoothStructure.val T.smoothStructure.val G y :=
    (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart _ _ _
      T.smoothStructure.property.1 T.smoothStructure.property.1 G y).mpr
        ⟨hG,C,hc,C,hc,hy,hx,univ,isOpen_univ,mem_univ _,fun z => z + v,
          contDiffOn_id.add contDiffOn_const,eq⟩
  obtain ⟨u,hu,_⟩ := SmoothManifolds.smooth_curve_defines_derivation T _ _ _
    (curve_smooth_comp_at hw.1 hs)
  refine ⟨u,hu,?_⟩
  obtain ⟨d,hd⟩ := SmoothManifolds.curve_chart_hasDeriv T y _ c hw.1 C hc hy
  have ht := hw.1.2.1.tendsto
  rw [hw.1.1] at ht
  have hd' : HasDerivWithinAt (fun t => (C ((G ∘ c) t)).val) d
      (curveParameterSet .twoSided) 0 :=
    (hd.add_const v).congr_of_eventuallyEq_of_mem (eq.symm.comp_tendsto ht) (mem_univ _)
  funext i
  exact (SmoothManifolds.curve_coordinate_values T _ C hc hx _ _ u hu d hd' i).trans
    (SmoothManifolds.curve_coordinate_values T _ C hc hy _ _ w hw d hd i).symm

private theorem sameClass {U W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (i : U →ₗ[ℝ] W)
    (E : W →ₗ[ℝ] Euclidean (m+1)) (hE : Function.Injective E)
    (w z : W) (he : ∀ j : Fin m, E w j.castSucc = E z j.castSucc)
    (v : U) (hv : E (i v) = Pi.single (Fin.last m) 1) :
    i.range.mkQ w = i.range.mkQ z := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change w - z ∈ LinearMap.ker i.range.mkQ
  rw [Submodule.ker_mkQ]
  refine ⟨(E w (Fin.last m) - E z (Fin.last m)) • v,hE ?_⟩
  rw [map_smul,map_smul,hv,map_sub]
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [he]

variable (D : SmoothCollar S) (B : SmoothCollar T) (N : NormalBundle S T Subtype.val)

private theorem inside (hi : IsSmoothMap S T Subtype.val)
    (p : intrinsicBoundary S) (q : intrinsicBoundary T)
    (hm : ∀ u, (collarMap D (p,u)).val = collarMap B (q,u))
    (α : CollarTime → CollarTime) (F : Y → Y)
    (hf : ∀ z u, F (collarMap B (z,u)) = collarMap B (z,α u))
    (t : CollarTime) (x y : s) (hx : x.val = collarMap B (q,t))
    (hy : y = collarMap D (p,α t))
    (J : TangentSpace T x.val →ₗ[ℝ] TangentSpace T y.val) (hj : Acts T x.val y.val F J)
    (d : ℝ) (hn : 0 ≤ d) (hd : (α t).val + d = t.val)
    (G : Y → Y) (hg : ∀ z (u : CollarTime) (h : u.val + d ∈ Ico (0:ℝ) 1),
      G (collarMap B (z,u)) = collarMap B (z,⟨_,h⟩))
    (c : ℝ → Y) (w : TangentSpace T y.val)
    (hw : CurveRepresentsDerivation T y.val .twoSided c w) :
    ∃ u, CurveRepresentsDerivation T x.val .twoSided (G ∘ c) u ∧
      normalProjection N y (J u) = normalProjection N y w := by
  subst y
  let y := collarMap D (p,α t)
  have ey : y.val = collarMap B (q,α t) := hm _
  have gx : G y.val = x.val := by
    rw [ey,hg q (α t) (by rw [hd]; exact t.property),hx]
    exact congrArg (fun u => collarMap B (q,u)) (Subtype.ext hd)
  cases m with
  | zero => exact (lt_irrefl _ (dimension_pos_of_boundary T q)).elim
  | succ m =>
    cases b with
    | euclidean => exact False.elim ((show intrinsicBoundary T ⊆ ∅ by
        rw [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean T]) q.property)
    | halfSpace =>
      let : Nonempty (ModelSpace (m+1) .halfSpace) := ⟨⟨0,by simp [modelSet,halfSpaceSet]⟩⟩
      obtain ⟨e,he,hq⟩ := T.smoothStructure.property.1.1 q.val
      obtain ⟨_,_,hb⟩ := SmoothManifolds.exists_boundary_smoothManifold T
      obtain ⟨l,_,hl⟩ := hb e he ⟨⟨q,hq⟩⟩
      let C := collarChart B l
      have hc := collarChart_mem B he hl
      have sx : x.val ∈ C.source := hx.symm ▸ (collarChart_source B hl (q,t)).mpr hq
      have sy : y.val ∈ C.source := ey.symm ▸ (collarChart_source B hl (q,α t)).mpr hq
      have ho : IsOpen {z : CollarSource T | z.1.val ∈ e.source} :=
        e.open_source.preimage (continuous_subtype_val.comp continuous_fst)
      have shift : ∀ᶠ z in 𝓝 y.val, G z ∈ C.source ∧
          (C z).val + Pi.single (Fin.last m) d = (C (G z)).val := by
        rw [ey,← (collarMap_openEmbedding B).map_nhds_eq (q,α t)]
        apply eventually_map.mpr
        have ht : Continuous (fun z : CollarSource T => z.2.val + d) :=
          (continuous_subtype_val.comp continuous_snd).add continuous_const
        have ht' : (α t).val + d < 1 := by rw [hd]; exact t.property.2
        filter_upwards [ho.mem_nhds (show (q,α t) ∈ _ from hq),
          (ht.continuousAt (x := (q,α t))).eventually (gt_mem_nhds ht')] with z hz hu
        have hz' : z.2.val + d ∈ Ico (0:ℝ) 1 := ⟨add_nonneg z.2.property.1 hn,hu⟩
        rw [hg z.1 z.2 hz']
        refine ⟨(collarChart_source B hl _).mpr hz,?_⟩
        unfold C
        rw [collarChart_apply B hl z hz,collarChart_apply B hl (z.1,⟨_,hz'⟩) hz]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [collarCoordinates]
      obtain ⟨u,hu,eu⟩ := shiftCurve hw C hc sx sy G gx _ shift
      refine ⟨u,hu,?_⟩
      obtain ⟨v,hv⟩ := timeVector D p (α t)
      apply sameClass (N.differential y) _
        (SmoothManifolds.coordinateDerivationMap_bijective T y.val C hc sy).1 (J u) w _ v
      · funext i
        let g := fun z => (C z).val i
        let k := SmoothManifolds.coordinateGerm T y.val C hc sy i
        obtain ⟨k',hk'⟩ := pullGerm hi (x := y) rfl g k rfl
        refine (N.isDifferential y v k k' g rfl hk').trans
          (hv k' _ hk' (collarCoordinates e (q,timeZero) i) _ ?_)
        intro r
        change (C (collarMap D (p,r)).val).val i = _
        rw [hm,collarChart_apply B hl (q,r) hq]
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [collarCoordinates,timeZero]
      · intro j
        refine Eq.trans ?_ (congrFun eu j.castSucc)
        refine hj u _ _ (fun z => (C z).val j.castSucc) rfl ?_
        apply (Germ.coe_eq (g := fun z => (C z).val j.castSucc) (l := 𝓝 x.val)).mpr
        rw [hx,← (collarMap_openEmbedding B).map_nhds_eq (q,t)]
        apply eventually_map.mpr
        filter_upwards [ho.mem_nhds (show (q,t) ∈ _ from hq)] with z hz
        simp only [Function.comp_apply,C,hf z.1 z.2,collarChart_apply B hl (z.1,α z.2) hz,
          collarChart_apply B hl z hz,collarCoordinates,Fin.snoc_castSucc]

private theorem outside {x y : s} (hy : y = x)
    (J : TangentSpace T x.val →ₗ[ℝ] TangentSpace T y.val) (hj : Acts T x.val y.val id J)
    (c : ℝ → Y) (w : TangentSpace T y.val)
    (hw : CurveRepresentsDerivation T y.val .twoSided c w) :
    ∃ u, CurveRepresentsDerivation T x.val .twoSided c u ∧ J u = w := by
  subst y
  refine ⟨w,hw,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  obtain ⟨g,_,hk⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T _ _).mp k.property
  exact hj w k k g hk.symm hk.symm

theorem correctedVertical : correctedVerticalType := by
  intro n m a b Y _ s _ S T D B h hi hm _ _ α ha _ r _ hout hin F _ hf N
  let := normalTopology N
  intro P hp u uout uin H hzero hshift τ x v
  obtain ⟨w,hw,ew⟩ := τ.normalized (r x) (P x v)
  obtain ⟨_,J,hj,ej⟩ := hp x
  let c := τ.tube.map ∘ fiberRay (r x) (P x v)
  suffices ∃ z, CurveRepresentsDerivation T x.val .twoSided (H (u x) ∘ c) z ∧
      normalProjection N (r x) (J z) = normalProjection N (r x) w by
    obtain ⟨z,hz,ez⟩ := this
    exact ⟨z,hz,(P x).injective ((ej z).symm.trans (ez.trans ew))⟩
  by_cases hx : x ∈ D.neighborhood
  · rw [if_pos hx] at hj
    obtain ⟨⟨p,t⟩,he⟩ := D.toHomeomorph.surjective ⟨x,hx⟩
    have eq : (D.toHomeomorph (p,t)).val = x := congrArg Subtype.val he
    have ed := (congrArg u eq.symm).trans (uin p t)
    exact inside D B N hi.1 p (boundaryInclusion h p) (hm p) α F hf t x (r x)
      ((congrArg Subtype.val eq.symm).trans (hm p t)) ((congrArg r eq.symm).trans (hin p t))
      J hj (u x) (by rw [ed]; exact sub_nonneg.mpr (ha t))
      (by rw [ed]; ring) _ (fun q t => hshift q t _) c w hw
  · rw [if_neg hx] at hj
    obtain ⟨z,hz,ez⟩ := outside (hout x hx) J hj c w hw
    rw [uout x hx,show H 0 = id from funext hzero]
    exact ⟨z,hz,congrArg _ ez⟩

end IndexGeometry.GEO12.Support.CollarVertical
