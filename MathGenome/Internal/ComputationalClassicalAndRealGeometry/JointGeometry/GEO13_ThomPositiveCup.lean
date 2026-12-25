import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomPositiveCup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomColumnCoordinates
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory HomologicalComplex ComplexShape Set
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec Geo0702.Thom.Spec Geo0702.Cohomology.Spec
open Geo0702.CoverComplex (column)
open Geo0702.CoverComplex.Spec (AbsolutePair Tuple intersection pairOn simplexInclusion mapSimplex)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.CohomologyPairs (relativeCochains relativeCochainFunctor)
open P202Specs.SingularChains (Simplex chainMap)
open P202Specs.AlexanderWhitney (interval)
open P202Specs.RelativeCupProduct (relativeCocycleValue)
open P202.RelativeCupProduct (relativeValueLinear)

namespace JointGeometry.ThomIso

open JointGeometry.ThomIso.Specs (F₂ Normalized punctured_open)

open private coverOverBase from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

universe u v

section Columns

variable {M : Type u} [TopologicalSpace M] {d : ℕ} {ι : Type v} [LinearOrder ι]
  {E : M → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
  (B : RealBundleAtlas d ι E)

private abbrev chartBase (p : ℕ) (t : Tuple ι p) : Set M :=
  intersection (P := AbsolutePair (TopCat.of M)) (chartCover B) t

private abbrev chartTotal (p : ℕ) (t : Tuple ι p) : Set (bundlePair B).space :=
  intersection (P := bundlePair B) (coverOverBase B (chartCover B)) t

private abbrev chartPair (p : ℕ) (t : Tuple ι p) : Pair.{u} :=
  Geo0702.CoverComplex.Spec.pairOn (bundlePair B) (chartTotal B p t)

private def chartProjection (p : ℕ) (t : Tuple ι p) :
    (chartPair B p t).space ⟶ TopCat.of (chartBase B p t) :=
  TopCat.ofHom ⟨fun x => ⟨project B x.val,
    Set.mem_iInter.mpr fun k => Set.mem_iInter.mp x.property k⟩,
    ((project_continuous B).comp continuous_subtype_val).subtype_mk _⟩

private def chartInclusion (p : ℕ) (t : Tuple ι p) : chartPair B p t ⟶ bundlePair B :=
  ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩, fun _ h => h⟩

private theorem chartOpen (p : ℕ) (t : Tuple ι p) : IsOpen (chartPair B p t).subspace :=
  (punctured_open B).preimage continuous_subtype_val

private abbrev baseColumn (p : ℕ) := (baseGrid B).grid.X p
private abbrev bundleColumn (p : ℕ) := (bundleGrid B).grid.X p

private abbrev shiftEmbedding (j : ℕ) := embeddingUp'Add (1 : ℕ) j

private def bundleCupColumnCycle
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (p q : ℕ) (a : (baseColumn B p).cycles q) :
    (bundleColumn B p).cycles (q+d) :=
  cyclesMap ((bundleCupGrid B b).f p) (q+d)
    (((baseColumn B p).extendCyclesIso (shiftEmbedding d) (j := q) rfl).inv a)

private theorem bundleCupColumnCycle_value
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (p q : ℕ) (a : (baseColumn B p).cycles q) :
    (bundleColumn B p).iCycles (q+d) (bundleCupColumnCycle B b p q a) =
      ((bundleCupGrid B b).f p).f (q+d)
        (((baseColumn B p).extendXIso (shiftEmbedding d) (i := q) rfl).inv
          ((baseColumn B p).iCycles q a)) := by
  let K := baseColumn B p
  let F := (bundleCupGrid B b).f p
  let r := shiftEmbedding d
  have h : (K.extendCyclesIso r (j := q) (j' := q+d) rfl).inv ≫
      cyclesMap F (q+d) ≫ (bundleColumn B p).iCycles (q+d) =
      K.iCycles q ≫ (K.extendXIso r (i := q) rfl).inv ≫ F.f (q+d) := by
    erw [cyclesMap_i, ← Category.assoc, extendCyclesIso_inv_iCycles, Category.assoc]
  exact congrArg (fun f => f a) h

private theorem mapSimplex_interval {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Simplex X n) (i k : ℕ) (h : i+k ≤ n) :
    mapSimplex f (interval s i k h) = interval (mapSimplex f s) i k h := by
  exact congrArg (fun g => g s)
    ((TopCat.toSSet.map f).naturality (P202Specs.AlexanderWhitney.intervalInclusion i k n h).op).symm

private theorem chart_simplex_projection (p : ℕ) (t : Tuple ι p) (q : ℕ)
    (σ : Simplex (chartPair B p t).space q) :
    mapSimplex (Specs.projection B)
        (simplexInclusion (bundlePair B) (chartTotal B p t) q σ).val =
      (simplexInclusion (AbsolutePair (TopCat.of M)) (chartBase B p t) q
        (mapSimplex (chartProjection B p t) σ)).val := by
  let l : (chartPair B p t).space ⟶ (bundlePair B).space := (chartInclusion B p t).map
  let r : TopCat.of (chartBase B p t) ⟶ TopCat.of M :=
    TopCat.ofHom (ContinuousMap.subtypeVal _)
  have h : l ≫ Specs.projection B = chartProjection B p t ≫ r := by
    apply TopCat.ext
    intro x
    rfl
  change mapSimplex (Specs.projection B) (mapSimplex l σ) =
    mapSimplex r (mapSimplex (chartProjection B p t) σ)
  have hc {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (σ : Simplex X q) :
      mapSimplex g (mapSimplex f σ) = mapSimplex (f ≫ g) σ := by
    unfold mapSimplex
    rw [Functor.map_comp, NatTrans.comp_app]
    rfl
  rw [hc, hc, h]

set_option maxHeartbeats 800000 in
private theorem bundleCupColumn_at_cocycle
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (p q : ℕ) (a : (baseColumn B p).cycles q) (t : Tuple ι p) :
    let P := chartPair B p t
    let V := chartCover B
    let U := coverOverBase B V
    let b' := cyclesMap ((relativeCochainFunctor F₂ F₂).map (chartInclusion B p t).op) (d : ℤ) b
    relativeCocycleValue F₂ P (q+d) (columnCycleAt (P := bundlePair B) U p (q+d) (bundleCupColumnCycle B b p q a) t) =
      P202Specs.CupProduct.cup F₂ P.space q d
        (P202Specs.CupProduct.pullback F₂ (chartProjection B p t) q
          (relativeCocycleValue F₂ (AbsolutePair (TopCat.of (chartBase B p t))) q
            (columnCycleAt (P := AbsolutePair (TopCat.of M)) V p q a t))) (relativeCocycleValue F₂ P d b') := by
  dsimp only
  let P := chartPair B p t
  let U := coverOverBase B (chartCover B)
  let V := chartCover B
  apply Finsupp.basisSingleOne.ext
  intro σ
  simp only [Finsupp.coe_basisSingleOne]
  rw [columnCycleAt_eval, P202.CupProduct.cup_single, one_mul]
  have hi := bundleCupColumnCycle_value B b p q a
  change ((bundleColumn B p).iCycles (q+d) (bundleCupColumnCycle B b p q a) t).val _ = _
  rw [hi]
  erw [bundleCupGrid_cell B b p q ((baseColumn B p).iCycles q a) t
    (simplexInclusion (bundlePair B) (chartTotal B p t) (q+d) σ)]
  rw [P202.RelativeCupProduct.relativeCocycleValue_pullback]
  have eval {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (s : Simplex X n)
      (c : P202Specs.CupProduct.Cochain F₂ Y n) :
      P202Specs.CupProduct.pullback F₂ f n c (Finsupp.single s 1) =
        c (Finsupp.single (mapSimplex f s) 1) := by
    change c ((chainMap F₂ F₂ f).f n (Finsupp.single s 1)) = _
    rw [P202.SingularChains.chainMap_single]
    rfl
  rw [eval, eval]
  erw [columnCycleAt_eval (P := AbsolutePair (TopCat.of M)) V p q a t]
  have hleft :
      mapSimplex (Specs.projection B)
        (interval (simplexInclusion (bundlePair B) (chartTotal B p t) (q+d) σ).val 0 q (by omega)) =
      (simplexInclusion (AbsolutePair (TopCat.of M)) (chartBase B p t) q
        (mapSimplex (chartProjection B p t) (interval σ 0 q (by omega)))).val := by
    erw [← mapSimplex_interval (chartInclusion B p t).map]
    exact chart_simplex_projection B p t q _
  have hright :
      interval (simplexInclusion (bundlePair B) (chartTotal B p t) (q+d) σ).val q d (by omega) =
        mapSimplex (chartInclusion B p t).map (interval σ q d (by omega)) :=
    (mapSimplex_interval (chartInclusion B p t).map σ q d (by omega)).symm
  rw [hright]
  exact congrArg (fun x => x * _) (congrArg _ (Subtype.ext hleft))

private def chartCup
    (tClass : Relative F₂ (bundlePair B) d) (p q : ℕ) (t : Tuple ι p)
    (a : Relative F₂ (AbsolutePair (TopCat.of (chartBase B p t))) q) :
    Relative F₂ (chartPair B p t) ((q + d : ℕ) : ℤ) :=
  projectedCup (chartPair B p t) (chartOpen B p t) (chartProjection B p t) q d a
    (relativePullback F₂ (chartInclusion B p t) d tClass)

set_option maxHeartbeats 800000 in
private theorem bundleCupColumn_class
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (p q : ℕ) (a : (baseColumn B p).cycles q) (t : Tuple ι p) :
    let V := chartCover B
    let U := coverOverBase B V
    columnCohomologyEquiv (P := bundlePair B) U p (q+d)
      ((bundleColumn B p).homologyπ (q+d) (bundleCupColumnCycle B b p q a)) t =
      chartCup B ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b) p q t
        (columnCohomologyEquiv (P := AbsolutePair (TopCat.of M)) V p q
          ((baseColumn B p).homologyπ q a) t) := by
  dsimp only
  let P := chartPair B p t
  let V := chartCover B
  let U := coverOverBase B V
  let a' := columnCycleAt (P := AbsolutePair (TopCat.of M)) V p q a t
  let b' := cyclesMap ((relativeCochainFunctor F₂ F₂).map (chartInclusion B p t).op) (d : ℤ) b
  let c := columnCycleAt (P := bundlePair B) U p (q+d) (bundleCupColumnCycle B b p q a) t
  change columnCohomologyEquiv (P := bundlePair B) U p (q+d)
      ((column F₂ (P := bundlePair B) U p).homologyπ (q+d)
        (bundleCupColumnCycle B b p q a)) t =
    chartCup B ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b) p q t
      (columnCohomologyEquiv (P := AbsolutePair (TopCat.of M)) V p q
        ((column F₂ (P := AbsolutePair (TopCat.of M)) V p).homologyπ q a) t)
  rw [columnCohomologyEquiv_onCycle, columnCohomologyEquiv_onCycle]
  obtain ⟨z, hz, hzClass⟩ :=
    projectedCup_representative P (chartOpen B p t) (chartProjection B p t) q d a' b'
  have hc : c = z := by
    apply (ModuleCat.mono_iff_injective ((relativeCochains F₂ F₂ P).iCycles _)).mp inferInstance
    apply relativeValue_injective P (q+d)
    exact (bundleCupColumn_at_cocycle B b p q a t).trans hz.symm
  change (relativeCochains F₂ F₂ P).homologyπ ((q+d : ℕ) : ℤ) c = _
  rw [hc, hzClass]
  exact congrArg (projectedCup P (chartOpen B p t) (chartProjection B p t) q d
    ((relativeCochains F₂ F₂ (AbsolutePair (TopCat.of (chartBase B p t)))).homologyπ
      (q : ℤ) a'))
    (P202.RelativeCupProduct.relativePullback_class F₂ (chartInclusion B p t) d b).symm

private theorem chartTotal_eq_preimage (p : ℕ) (t : Tuple ι p) :
    chartTotal B p t = project B ⁻¹' chartBase B p t := by
  ext x
  simp only [chartTotal, chartBase, intersection, Set.mem_iInter, Set.mem_preimage]
  rfl

set_option maxHeartbeats 800000 in
private theorem chartCup_bijective
    {r : ℕ} [TopologicalSpace (Bundle.TotalSpace (Euclidean (r+1)) E)]
    (A : RealBundleAtlas (r+1) ι E)
    (tClass : Relative F₂ (bundlePair A) (r+1 : ℕ)) (ht : Normalized A tClass)
    (p q : ℕ) (t : Tuple ι p) :
    Function.Bijective (chartCup A tClass p q t) := by
  let S := chartBase A p t
  have hS : S ⊆ A.baseSet (t 0) := fun _ hx => Set.mem_iInter.mp hx 0
  let X := TopCat.of S
  let Q := fun T : Set (bundlePair A).space => pairOn (bundlePair A) T
  have hl (T : Set (bundlePair A).space) (hT : T = project A ⁻¹' S)
      (f : (Q T).space ⟶ X) (hf : ∀ x : (Q T).space, (f x).val = project A x.val) :
      Function.Bijective (fun a : Relative F₂ (AbsolutePair X) q =>
        projectedCup (Q T) ((punctured_open A).preimage continuous_subtype_val) f q (r+1) a
          (relativePullback F₂
            (⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩, fun _ h => h⟩ :
              Q T ⟶ bundlePair A) (r+1 : ℕ) tClass)) := by
    subst T
    let f₀ : (localPair A S).space ⟶ X :=
      TopCat.ofHom ⟨fun x => ⟨x.val.proj, x.property⟩,
        ((project_continuous A).comp continuous_subtype_val).subtype_mk _⟩
    have hproj : f = f₀ := by
      apply TopCat.ext
      intro x
      exact Subtype.ext (hf x)
    subst f
    exact (Function.Bijective.of_comp_iff _ (absoluteLift_bijective X q)).mp
      (localCup_bijective A (t 0) hS q tClass ht)
  exact hl (chartTotal A p t) (chartTotal_eq_preimage A p t) (chartProjection A p t) (fun _ => rfl)

set_option maxHeartbeats 800000 in
private theorem bundleCupColumn_homology
    (b : (relativeCochains F₂ F₂ (bundlePair B)).cycles (d : ℤ))
    (p q : ℕ) (x : (baseColumn B p).homology q) (t : Tuple ι p) :
    let V := chartCover B
    let U := coverOverBase B V
    let e := (baseColumn B p).extendHomologyIso (shiftEmbedding d) (j := q) (j' := q+d) rfl
    columnCohomologyEquiv (P := bundlePair B) U p (q+d)
      (homologyMap ((bundleCupGrid B b).f p) (q+d) (e.inv x)) t =
      chartCup B ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ (d : ℤ) b) p q t
        (columnCohomologyEquiv (P := AbsolutePair (TopCat.of M)) V p q x t) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective ((baseColumn B p).homologyπ q)).mp
    inferInstance x
  let K := baseColumn B p
  let r := shiftEmbedding d
  let F := (bundleCupGrid B b).f p
  let e := K.extendHomologyIso r (j := q) (j' := q+d) rfl
  have h : e.inv (K.homologyπ q a) =
      (K.extend r).homologyπ (q+d) ((K.extendCyclesIso r (j := q) (j' := q+d) rfl).inv a) :=
    congrArg (fun f => f a) (K.homologyπ_extendHomologyIso_inv r (j := q) (j' := q+d) rfl)
  have h' := congrArg (fun f =>
    f ((K.extendCyclesIso r (j := q) (j' := q+d) rfl).inv a)) (homologyπ_naturality F (q+d))
  dsimp only
  change columnCohomologyEquiv (P := bundlePair B) _ p (q+d)
    (homologyMap F (q+d) (e.inv (K.homologyπ q a))) t = _
  rw [h]
  exact (congrArg (fun y => columnCohomologyEquiv (P := bundlePair B) _ p (q+d) y t) h').trans
    (bundleCupColumn_class B b p q a t)

set_option maxHeartbeats 800000 in
private theorem bundleCupColumn_at_or_above
    {r : ℕ} [TopologicalSpace (Bundle.TotalSpace (Euclidean (r+1)) E)]
    (A : RealBundleAtlas (r+1) ι E)
    (b : (relativeCochains F₂ F₂ (bundlePair A)).cycles ((r+1 : ℕ) : ℤ))
    (ht : Normalized A
      ((relativeCochains F₂ F₂ (bundlePair A)).homologyπ ((r+1 : ℕ) : ℤ) b))
    (p q : ℕ) : IsIso (homologyMap ((bundleCupGrid A b).f p) (q+(r+1))) := by
  let n := r+1
  let V := chartCover A
  let U := coverOverBase A V
  let e := (baseColumn A p).extendHomologyIso (shiftEmbedding n) (j := q) (j' := q+n) rfl
  let m := homologyMap ((bundleCupGrid A b).f p) (q+n)
  let source := columnCohomologyEquiv (P := AbsolutePair (TopCat.of M)) V p q
  let target := columnCohomologyEquiv (P := bundlePair A) U p (q+n)
  let coord := fun t : Tuple ι p =>
    Equiv.ofBijective _ (chartCup_bijective A _ ht p q t)
  let prod := Equiv.piCongrRight coord
  have h : (fun x => target (m (e.inv x))) = prod ∘ source := by
    funext x t
    exact bundleCupColumn_homology A b p q x t
  have hb : Function.Bijective (fun x => target (m (e.inv x))) := by
    rw [h]
    exact prod.bijective.comp source.bijective
  have hm : Function.Bijective (fun x => m (e.inv x)) :=
    (Function.Bijective.of_comp_iff' target.bijective _).mp hb
  have hme : Function.Bijective m :=
    (Function.Bijective.of_comp_iff (fun x => m x) e.toLinearEquiv.symm.bijective).mp hm
  exact (ConcreteCategory.isIso_iff_bijective m).mpr hme

end Columns

set_option maxHeartbeats 800000 in
theorem positiveCupIsomorphism : Specs.positiveCupIsomorphism_type.{u,v} := by
  classical
  intro M _ d ι E _ _ _ B t ht q
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains F₂ F₂ (bundlePair B)).homologyπ ((d+1 : ℕ) : ℤ))).mp inferInstance t
  apply cupIsomorphism_of_columns B b _ q
  intro p
  apply (quasiIso_iff _).mpr
  intro k
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  by_cases hk : k < d+1
  · exact bundleCupGrid_below B b p k hk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j+(d+1) := ⟨k-(d+1), by omega⟩
    exact bundleCupColumn_at_or_above B b ht p j

end JointGeometry.ThomIso
