import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_Cellular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedRealizationWhitehead
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology TopologicalSpace
open scoped unitInterval
open JointGeometry.Spectra.Specs

universe u v


namespace JointGeometry.CWReplacement.Cellular

open JointGeometry.CWReplacement.Specs

/- The level maps induce an isomorphism on the stable colimit. -/
theorem stableEquivalence_of_piMap_bijective {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n k, Function.Bijective (piMap (f.level n) k)) :
    stableEquivalence f := by
  intro j
  have (n : ℕ) : IsIso ((stablePiNatTrans f j).app n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact hf (tailStart j + n) (excessDegree j + n)
  have : IsIso (stablePiNatTrans f j) := NatIso.isIso_of_isIso_app _
  exact Functor.map_isIso colim (stablePiNatTrans f j)

private theorem higherInduced_bijective_at {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (hf : P202Specs.Topology.IsWeakHomotopyEquivalence f)
    {a : A} {b : B} (hp : f a = b) (k : ℕ) :
    Function.Bijective (P202Specs.Topology.higherInduced k
      (⟨f, hp⟩ : P202Specs.Topology.PointedMap A B a b)) := by
  subst b
  exact hf.2 k a

theorem stableEquivalence_of_level_weakEquivalence {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (f.level n).hom) :
    stableEquivalence f := by
  apply stableEquivalence_of_piMap_bijective
  intro n k
  have h := higherInduced_bijective_at (f.level n).hom (hf n) (f.level n).point_eq (k + 1)
  have heq :
      (fun x => MulOpposite.op (piMap (f.level n) k x)) =
      (fun x => P202Specs.Topology.higherInduced (k + 1)
        ⟨(f.level n).hom, (f.level n).point_eq⟩ (MulOpposite.op x)) := by
    funext x
    refine Quotient.inductionOn x ?_
    intro p
    rfl
  have h' : Function.Bijective (fun x => MulOpposite.op (piMap (f.level n) k x)) := by
    rw [heq]
    exact h.comp MulOpposite.opEquiv.bijective
  exact ⟨fun _ _ hab => h'.1 (congrArg MulOpposite.op hab), fun b => by
    obtain ⟨a, ha⟩ := h'.2 (MulOpposite.op b)
    exact ⟨a, MulOpposite.op_injective ha⟩⟩

section ClassicalCWBridge

open P202.Cellular
open Metric
attribute [local instance] Classical.propDecidable
open private diskChart diskChart_ball diskChart_closedBall diskChart_sphere
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def openDiskChart (n : ℕ) :
    (ball (0 : Fin n → ℝ) 1) ≃ₜ OpenDisk n :=
  (Homeomorph.setCongr (diskChart_ball n).symm).trans ((diskChart n).image _).symm

private def closedDiskChart (n : ℕ) :
    (closedBall (0 : Fin n → ℝ) 1) ≃ₜ Disk n :=
  (Homeomorph.setCongr (diskChart_closedBall n).symm).trans ((diskChart n).image _).symm

private def convertCharacteristic {V : Type u} [TopologicalSpace V] [CWStructure V]
    (n : ℕ) (c : Cell V n) (x : Fin n → ℝ) : V :=
  if hx : x ∈ closedBall 0 1 then characteristic V n c (closedDiskChart n ⟨x, hx⟩)
  else characteristic V n c ⟨0, mem_closedBall_self zero_le_one⟩

private def openCellChart {V : Type u} [TopologicalSpace V] [CWStructure V]
    (n : ℕ) (c : Cell V n) : (ball (0 : Fin n → ℝ) 1) ≃ₜ openCell V n c :=
  (openDiskChart n).trans (cellHomeomorph n c)

private theorem convertCharacteristic_eq_open {V : Type u} [TopologicalSpace V] [CWStructure V]
    (n : ℕ) (c : Cell V n) (x : ball (0 : Fin n → ℝ) 1) :
    convertCharacteristic n c x = (openCellChart n c x).val := by
  rw [convertCharacteristic, dite_eq_left (ball_subset_closedBall x.property)]
  rfl

private def convertCell {V : Type u} [TopologicalSpace V] [CWStructure V]
    (n : ℕ) (c : Cell V n) : PartialEquiv (Fin n → ℝ) V where
  toFun := convertCharacteristic n c
  invFun y := if hy : y ∈ openCell V n c then ((openCellChart n c).symm ⟨y, hy⟩).val else 0
  source := ball 0 1
  target := openCell V n c
  map_source' x hx := by
    rw [convertCharacteristic_eq_open n c ⟨x, hx⟩]
    exact (openCellChart n c ⟨x, hx⟩).property
  map_target' y hy := by
    rw [dite_eq_left hy]
    exact ((openCellChart n c).symm ⟨y, hy⟩).property
  left_inv' x hx := by
    rw [convertCharacteristic_eq_open n c ⟨x, hx⟩, dite_eq_left (Subtype.property _)]
    exact congrArg Subtype.val ((openCellChart n c).symm_apply_apply ⟨x, hx⟩)
  right_inv' y hy := by
    rw [dite_eq_left hy, convertCharacteristic_eq_open n c ((openCellChart n c).symm ⟨y, hy⟩)]
    exact congrArg Subtype.val ((openCellChart n c).apply_symm_apply ⟨y, hy⟩)

private theorem convertCell_open {V : Type u} [TopologicalSpace V] [CWStructure V]
    (n : ℕ) (c : Cell V n) : convertCell n c '' ball 0 1 = openCell V n c :=
  (convertCell n c).image_source_eq_target

private theorem convertCell_closed {V : Type u} [TopologicalSpace V] [CWStructure V]
    (n : ℕ) (c : Cell V n) : convertCell n c '' closedBall 0 1 = closedCell V n c := by
  rw [image_eq_range]
  change range (fun x : (closedBall (0 : Fin n → ℝ) 1) => convertCharacteristic n c x) = _
  simp only [convertCharacteristic, dite_eq_left (Subtype.property _)]
  exact (closedDiskChart n).surjective.range_comp _

private theorem convertCell_sphere {V : Type u} [TopologicalSpace V] [CWStructure V]
    (n : ℕ) (c : Cell V n) (x : Fin n → ℝ) (hx : x ∈ sphere 0 1) :
    convertCell n c x ∈ skeletonLT V n := by
  have hs : (diskChart n).symm x ∈ sphere 0 1 := by
    rw [← diskChart_sphere n] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rwa [Homeomorph.symm_apply_apply]
  rw [show convertCell n c x = convertCharacteristic n c x from rfl, convertCharacteristic,
    dite_eq_left (sphere_subset_closedBall hx)]
  exact CWStructure.boundary_lands n c (mem_univ (⟨(diskChart n).symm x, hs⟩ : Sphere n))

/-- Transfer a CW structure on Euclidean disks to Mathlib's maximum-norm
disks, with the same open cells and skeleta. -/
@[instance_reducible] private def classicalCW (V : Type u) [TopologicalSpace V] [CWStructure V] :
    Topology.CWComplex (univ : Set V) where
  cell := Cell V
  map := convertCell
  source_eq _ _ := rfl
  continuousOn n c := continuousOn_iff_continuous_domRestrict.mpr
    (((characteristic V n c).continuous.comp (closedDiskChart n).continuous).congr
      fun x => by
        change characteristic V n c (closedDiskChart n x) = convertCharacteristic n c x.val
        rw [convertCharacteristic, dite_eq_left x.property])
  continuousOn_symm n c := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp (openCellChart n c).symm.continuous).congr
      fun x => by
        change ((openCellChart n c).symm x).val =
          (if hx : x.val ∈ openCell V n c then ((openCellChart n c).symm ⟨x.val, hx⟩).val else 0)
        rw [dite_eq_left x.property])
  pairwiseDisjoint' := by
    simp_rw [convertCell_open]
    exact CWStructure.disjoint_interiors
  mapsTo' n c := by
    classical
    obtain ⟨F, hF⟩ := CWStructure.closure_finite n c
    let J (m : ℕ) : Finset (Cell V m) :=
      (F.finite_toSet.preimage (f := fun a : Cell V m => (⟨m, a⟩ : Σ n, Cell V n))
        (fun a _ b _ eq => eq_of_heq (Sigma.mk.inj_iff.mp eq).2)).toFinset
    refine ⟨J, ?_⟩
    intro x hx
    have hclosed : convertCell n c x ∈ closedCell V n c := by
      rw [← convertCell_closed]
      exact mem_image_of_mem _ (sphere_subset_closedBall hx)
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hF hclosed)
    obtain ⟨m, hm, b, hxb⟩ := by
      simpa [skeletonLT] using convertCell_sphere n c x hx
    have heq : a = (⟨m, b⟩ : Σ n, Cell V n) := by
      by_contra hne
      exact (disjoint_left.mp (CWStructure.disjoint_interiors (mem_univ a) (mem_univ _) hne)) hxa hxb
    have hb : b ∈ J m := by simpa [J, heq] using ha
    simp_rw [convertCell_closed]
    exact mem_iUnion₂.mpr ⟨m, hm, mem_iUnion₂.mpr ⟨b, hb, by
      obtain ⟨z, hz⟩ := hxb
      exact ⟨interiorInclusion m z, hz⟩⟩⟩
  closed' A _ hA := by
    apply (CWStructure.weak_topology A).mpr
    intro n c
    have h := hA n c
    rw [convertCell_closed] at h
    convert h.preimage (characteristic V n c).continuous using 1
    simp only [closedCell, preimage_inter, preimage_range, inter_univ]
  union' := by
    simp_rw [convertCell_closed]
    apply eq_univ_of_univ_subset
    rw [← (CWStructure.cover : (⋃ (n : ℕ) (c : Cell V n), openCell V n c) = univ)]
    exact iUnion₂_mono fun n c x ⟨z, hz⟩ => ⟨interiorInclusion n z, hz⟩

private theorem classicalCW_pointCell {V : Type u} [TopologicalSpace V] [CWStructure V]
    (x : V) (c : Cell V 0) (hx : x ∈ openCell V 0 c) :
    letI := classicalCW V
    ∃ i : Topology.CWComplex.cell (univ : Set V) 0,
      x ∈ Topology.CWComplex.openCell (C := univ) 0 i := by
  let := classicalCW V
  refine ⟨c, ?_⟩
  change x ∈ convertCell 0 c '' ball 0 1
  rwa [convertCell_open]

private theorem classicalCW_skeleton {V : Type u} [TopologicalSpace V] [CWStructure V] (m : ℕ) :
    letI := classicalCW V
    (Topology.CWComplex.skeleton (univ : Set V) m : Set V) = skeletonLT V (m + 1) := by
  let := classicalCW V
  ext x
  refine Topology.CWComplex.mem_skeleton_iff.trans ?_
  simp only [skeletonLT, mem_iUnion, exists_prop]
  have h (n : ℕ) (c : Topology.CWComplex.cell (univ : Set V) n) :
      Topology.CWComplex.openCell (C := (univ : Set V)) n c = openCell V n c := convertCell_open n c
  simp only [h, ENat.natCast_le_natCast, Nat.lt_succ_iff]
  rfl

private def classicalSubcomplex {V : Type u} [TopologicalSpace V] [CWStructure V]
    (A : P202.Cellular.Subcomplex V) :
    letI := classicalCW V
    Topology.CWComplex.Subcomplex (univ : Set V) := by
  letI := classicalCW V
  refine {
    carrier := A.carrier
    «I» := A.cells
    closed' := P202.Topology.subcomplexClosed A
    union' := ?_ }
  simp only [empty_union]
  change (⋃ (n : ℕ) (c : A.cells n), convertCell n c.val '' ball 0 1) = A.carrier
  simp_rw [convertCell_open]
  rfl

end ClassicalCWBridge

section SimplicialReplacement

open scoped Simplicial
open KTheoryFoundations.TopologyModelSpec (realization vertex)
open P202Specs.Topology (IsWeakHomotopyEquivalence)

open private reducedCylinder reducedSource reducedTarget reducedProjection
  reducedSource_mono reducedSource_projection reducedTarget_projection reducedCylinder_deformation
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedRealizationWhitehead

abbrev pointedRealization {K : SSet.{u}} (x : K _⦋0⦌) : BasedSpace.{u} :=
  ⟨realization.obj K, vertex x⟩

private theorem singularCounit_isWeakHomotopyEquivalence (Y : TopCat.{u}) :
    IsWeakHomotopyEquivalence (sSetTopAdj.counit.app Y).hom :=
  (KTheoryFoundations.Topology.whiteheadCompatibility _).1
    (KTheoryFoundations.Homotopy.SingularPathPullback.singularCounit_weakEquivalence Y)

/-- A map from a pointed realization factors through the realized bottom
of a reduced simplicial mapping cylinder. The projection to the original
target is a weak homotopy equivalence. -/
theorem realizedRelativeReplacement {K : SSet.{u}} (x : K _⦋0⦌)
    {Y : BasedSpace.{u}} (g : BasedMap (pointedRealization x) Y) :
    ∃ (L : SSet.{u}) (i : K ⟶ L) (p : BasedMap (pointedRealization (i.app _ x)) Y),
      Mono i ∧ IsWeakHomotopyEquivalence p.hom ∧
        ∀ z, p (realization.map i z) = g z := by
  let f := sSetTopAdj.homEquiv K Y.space (TopCat.ofHom g.hom)
  let L := reducedCylinder f x
  let i : K ⟶ L := reducedSource f x
  let r := realization.map (reducedProjection f x)
  let j := realization.map (reducedTarget f x)
  let ε := sSetTopAdj.counit.app Y.space
  have hfac : realization.map i ≫ r ≫ ε = TopCat.ofHom g.hom := by
    rw [← Category.assoc, ← Functor.map_comp, reducedSource_projection]
    change SSet.toTop.map f ≫ sSetTopAdj.counit.app Y.space = _
    exact (sSetTopAdj.homEquiv_counit K Y.space f).symm.trans
      ((sSetTopAdj.homEquiv K Y.space).symm_apply_apply _)
  have hpoint : (r ≫ ε) (vertex (i.app _ x)) = Y.point := by
    rw [← KTheoryFoundations.Topology.vertexNaturality i x]
    exact (CategoryTheory.congr_fun hfac (vertex x)).trans g.point_eq
  refine ⟨L, i, ⟨(r ≫ ε).hom, hpoint⟩, reducedSource_mono f x, ?_,
    fun z => CategoryTheory.congr_fun hfac z⟩
  obtain ⟨H, _, _⟩ := reducedCylinder_deformation f x
  have hj : Function.LeftInverse r j := by
    intro z
    change (j ≫ r) z = z
    have eq : j ≫ r = 𝟙 _ :=
      (realization.map_comp (reducedTarget f x) (reducedProjection f x)).symm.trans
        ((congrArg realization.map (reducedTarget_projection f x)).trans (realization.map_id _))
    exact CategoryTheory.congr_fun eq z
  exact P202.Topology.weakHomotopyEquivalence_comp r.hom ε.hom
    (P202.Topology.weakHomotopyEquivalence_of_deformation r.hom j.hom hj H)
    (singularCounit_isWeakHomotopyEquivalence Y.space)

/-- A simplicial monomorphism realizes as an inclusion of a CW subcomplex. -/
theorem realizedMono_subcomplex {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    letI := KTheoryFoundations.Topology.realizationCWStructure L
    ∃ (A : P202.Cellular.Subcomplex (realization.obj L)),
      ∃ e : realization.obj K ≃ₜ A.carrier,
        ∀ z, (e z).val = realization.map i z := by
  let := KTheoryFoundations.Topology.realizationCWStructure L
  let S := SSet.Subcomplex.range i
  let A := KTheoryFoundations.Topology.realizationCWSubcomplex S
  let e := TopCat.homeoOfIso (realization.mapIso (asIso (SSet.Subcomplex.toRange i)))
  let h := (KTheoryFoundations.Topology.realizationSubcomplexClosedEmbedding S).isEmbedding
  let c : Set.range (realization.map S.ι) ≃ₜ A.carrier :=
    Homeomorph.setCongr (KTheoryFoundations.Topology.realizationCWSubcomplex_carrier S).symm
  refine ⟨A, e.trans (h.toHomeomorph.trans c), fun z => ?_⟩
  change (realization.map (SSet.Subcomplex.toRange i) ≫ realization.map S.ι) z = _
  exact CategoryTheory.congr_fun ((realization.map_comp _ _).symm.trans
    (congrArg realization.map (SSet.Subcomplex.toRange_ι i))) z

open Opposite CartesianMonoidalCategory
open scoped MonoidalCategory
open KTheoryFoundations.Topology (compactlyGeneratedRealization realizationProduct)
open KTheoryFoundations.TopologyModelSpec (compactlyGeneratedProduct kification)
open private markedLine from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedRealizationWhitehead
open private realizationMap_const intervalVertex_zero intervalVertex_one from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private compactlyGenerated_prod_of_compact from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev realizedInterval : realization.obj (Δ[1] : SSet.{u}) ≃ₜ I :=
  (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).trans Homeomorph.ulift

/-- Realization of the simplicial cylinder, with both product coordinates. -/
private theorem realizedCylinder (K : SSet.{u}) :
    ∃ e : realization.obj (K ⊗ Δ[1]) ≃ₜ realization.obj K × I,
      ∀ z, e z = (realization.map (fst K Δ[1]) z,
        realizedInterval (realization.map (snd K Δ[1]) z)) := by
  obtain ⟨p, hp⟩ := realizationProduct K Δ[1]
  let U := realization.obj K
  let V := realization.obj (Δ[1] : SSet.{u})
  let T := TopCat.of (U × V)
  let i : V ≃ₜ I := realizedInterval
  let : T2Space V := i.isEmbedding.t2Space
  let : CompactSpace V := i.symm.compactSpace
  let : CompactlyGeneratedSpace T := compactlyGenerated_prod_of_compact
  let e₀ : kification T ≃ₜ T :=
    { toEquiv := Equiv.refl _
      continuous_toFun := @continuous_from_compactlyGenerated.{u} T T T.str T.str id
        (fun _ g => g.continuous)
      continuous_invFun := (KTheoryFoundations.Topology.kificationContinuity T T id).2 continuous_id }
  exact ⟨(TopCat.homeoOfIso p).trans (e₀.trans ((Homeomorph.refl U).prodCongr i)), by
    intro z
    change ((p.hom z).1, i ((p.hom z).2)) = _
    rw [hp]⟩

private def suspensionRelations {K : SSet.{u}} (x : K _⦋0⦌) :
    (K ⨿ (K ⨿ Δ[1])) ⟶ K ⊗ Δ[1] :=
  coprod.desc SSet.ι₀ (coprod.desc SSet.ι₁ (markedLine x))

private def suspensionConstant {K : SSet.{u}} (x : K _⦋0⦌) :
    (K ⨿ (K ⨿ Δ[1])) ⟶ K ⊗ Δ[1] :=
  SSet.const (SSet.ι₀.app _ x)

private abbrev simplicialSuspension {K : SSet.{u}} (x : K _⦋0⦌) :=
  coequalizer (suspensionRelations x) (suspensionConstant x)

private abbrev simplicialSuspensionQuot {K : SSet.{u}} (x : K _⦋0⦌) :=
  coequalizer.π (suspensionRelations x) (suspensionConstant x)

private abbrev simplicialSuspensionVertex {K : SSet.{u}} (x : K _⦋0⦌) :
    (simplicialSuspension x) _⦋0⦌ :=
  (simplicialSuspensionQuot x).app _ (SSet.ι₀.app _ x)

private theorem realizationCoprod_hom_ext {A B : SSet.{u}} {Y : TopCat.{u}}
    {f g : realization.obj (A ⨿ B) ⟶ Y}
    (ha : realization.{u}.map coprod.inl ≫ f = realization.{u}.map coprod.inl ≫ g)
    (hb : realization.{u}.map coprod.inr ≫ f = realization.{u}.map coprod.inr ≫ g) : f = g := by
  apply (isColimitOfPreserves realization (coprodIsCoprod A B)).hom_ext
  rintro ⟨j⟩
  cases j
  · exact ha
  · exact hb

private theorem realizedCylinder_end0 {K : SSet.{u}}
    (e : realization.obj (K ⊗ Δ[1]) ≃ₜ realization.obj K × I)
    (he : ∀ z, e z = (realization.map (fst K Δ[1]) z,
        realizedInterval (realization.map (snd K Δ[1]) z)))
    (z : realization.obj K) : e (realization.map SSet.ι₀ z) = (z, 0) := by
  rw [he]
  apply Prod.ext
  · rw [← TopCat.comp_app, ← Functor.map_comp, SSet.ι₀_fst]
    simp
  · change realizedInterval (realization.map (snd K Δ[1]) (realization.map SSet.ι₀ z)) = 0
    rw [← TopCat.comp_app, ← Functor.map_comp, SSet.ι₀_snd, realizationMap_const, intervalVertex_zero]
    exact congrArg ULift.down (SSet.stdSimplex.toTopObjIsoI.inv_hom_id_apply _)

private theorem realizedCylinder_end1 {K : SSet.{u}}
    (e : realization.obj (K ⊗ Δ[1]) ≃ₜ realization.obj K × I)
    (he : ∀ z, e z = (realization.map (fst K Δ[1]) z,
        realizedInterval (realization.map (snd K Δ[1]) z)))
    (z : realization.obj K) : e (realization.map SSet.ι₁ z) = (z, 1) := by
  rw [he]
  apply Prod.ext
  · rw [← TopCat.comp_app, ← Functor.map_comp, SSet.ι₁_fst]
    simp
  · change realizedInterval (realization.map (snd K Δ[1]) (realization.map SSet.ι₁ z)) = 1
    rw [← TopCat.comp_app, ← Functor.map_comp, SSet.ι₁_snd, realizationMap_const, intervalVertex_one]
    exact congrArg ULift.down (SSet.stdSimplex.toTopObjIsoI.inv_hom_id_apply _)

private theorem realizedCylinder_line {K : SSet.{u}} (x : K _⦋0⦌)
    (e : realization.obj (K ⊗ Δ[1]) ≃ₜ realization.obj K × I)
    (he : ∀ z, e z = (realization.map (fst K Δ[1]) z,
        realizedInterval (realization.map (snd K Δ[1]) z)))
    (s : realization.obj (Δ[1] : SSet.{u})) :
    e (realization.map (markedLine x) s) = (vertex x, realizedInterval s) := by
  rw [he]
  apply Prod.ext
  · rw [← TopCat.comp_app, ← Functor.map_comp]
    change realization.map (lift (SSet.const x) (𝟙 _) ≫ fst K Δ[1]) s = vertex x
    rw [lift_fst, realizationMap_const]
  · change realizedInterval (realization.map (snd K Δ[1]) (realization.map (markedLine x) s)) =
      realizedInterval s
    rw [← TopCat.comp_app, ← Functor.map_comp]
    change realizedInterval (realization.map (lift (SSet.const x) (𝟙 _) ≫ snd K Δ[1]) s) = _
    rw [lift_snd]
    simp

/-- Realization identifies the pointed simplicial suspension with the
project's reduced suspension, respecting its quotient coordinates. -/
private theorem realizedSuspension {K : SSet.{u}} (x : K _⦋0⦌) :
    ∃ e : realization.obj (simplicialSuspension x) ≃ₜ suspension (pointedRealization x),
      e (vertex (simplicialSuspensionVertex x)) = (suspension (pointedRealization x)).point ∧
      ∀ v : realization.obj (K ⊗ Δ[1]), e (realization.map (simplicialSuspensionQuot x) v) =
        suspMk _ (realizedInterval (realization.map (snd K Δ[1]) v))
          (realization.map (fst K Δ[1]) v) := by
  obtain ⟨c, hc⟩ := realizedCylinder K
  let X := pointedRealization x
  let Y := pointedRealization (simplicialSuspensionVertex x)
  let q := realization.map (simplicialSuspensionQuot x)
  let d : realization.obj (K ⊗ Δ[1]) ⟶ (suspension X).space :=
    TopCat.ofHom ⟨fun z => suspMk X (c z).2 (c z).1,
      (continuous_suspMk X).comp (continuous_swap.comp c.continuous)⟩
  have hpoint : d (vertex (SSet.ι₀.app _ x)) = (suspension X).point := by
    rw [← KTheoryFoundations.Topology.vertexNaturality SSet.ι₀]
    change suspMk X (c (realization.map SSet.ι₀ (vertex x))).2
      (c (realization.map SSet.ι₀ (vertex x))).1 = _
    rw [realizedCylinder_end0 c hc]
    exact suspMk_eq_point (Or.inl rfl)
  have hdesc : realization.map (suspensionRelations x) ≫ d =
      realization.map (suspensionConstant x) ≫ d := by
    apply realizationCoprod_hom_ext
    · simp only [← Category.assoc, ← Functor.map_comp, suspensionRelations, coprod.inl_desc]
      apply TopCat.ext
      intro z
      change d (realization.map SSet.ι₀ z) = d (realization.{u}.map (coprod.inl ≫ suspensionConstant x) z)
      rw [suspensionConstant, SSet.comp_const, realizationMap_const, hpoint]
      change suspMk X (c (realization.map SSet.ι₀ z)).2 (c (realization.map SSet.ι₀ z)).1 = _
      rw [realizedCylinder_end0 c hc]
      exact suspMk_eq_point (Or.inl rfl)
    · simp only [← Category.assoc, ← Functor.map_comp, suspensionRelations, coprod.inr_desc]
      apply realizationCoprod_hom_ext
      · simp only [← Category.assoc, ← Functor.map_comp, coprod.inl_desc]
        apply TopCat.ext
        intro z
        change d (realization.map SSet.ι₁ z) =
          d (realization.{u}.map (coprod.inl ≫ coprod.inr ≫ suspensionConstant x) z)
        rw [suspensionConstant, SSet.comp_const, SSet.comp_const, realizationMap_const, hpoint]
        change suspMk X (c (realization.map SSet.ι₁ z)).2 (c (realization.map SSet.ι₁ z)).1 = _
        rw [realizedCylinder_end1 c hc]
        exact suspMk_eq_point (Or.inr (Or.inl rfl))
      · simp only [← Category.assoc, ← Functor.map_comp, coprod.inr_desc]
        apply TopCat.ext
        intro z
        change d (realization.map (markedLine x) z) =
          d (realization.{u}.map (coprod.inr ≫ coprod.inr ≫ suspensionConstant x) z)
        rw [suspensionConstant, SSet.comp_const, SSet.comp_const, realizationMap_const, hpoint]
        change suspMk X (c (realization.map (markedLine x) z)).2
          (c (realization.map (markedLine x) z)).1 = _
        rw [realizedCylinder_line x c hc]
        exact suspMk_eq_point (Or.inr (Or.inr rfl))
  let L := isColimitOfHasCoequalizerOfPreservesColimit realization
    (suspensionRelations x) (suspensionConstant x)
  let f := L.desc (Cofork.ofπ d hdesc)
  have hf : q ≫ f = d := L.fac _ WalkingParallelPair.one
  let b : C(I × X, Y) :=
    ⟨fun p => q (c.symm (p.2, p.1)), q.hom.continuous.comp (c.symm.continuous.comp continuous_swap)⟩
  have hq (z : realization.obj (K ⨿ (K ⨿ Δ[1]))) :
      q (realization.map (suspensionRelations x) z) = Y.point := by
    change (realization.map (suspensionRelations x) ≫ q) z = _
    rw [← Functor.map_comp, coequalizer.condition, Functor.map_comp, TopCat.comp_app]
    change q (realization.map (SSet.const (SSet.ι₀.app _ x)) z) = _
    rw [realizationMap_const]
    exact KTheoryFoundations.Topology.vertexNaturality (simplicialSuspensionQuot x) _
  have eq0 : (coprod.inl : K ⟶ _) ≫ suspensionRelations x = SSet.ι₀ := by
    simp [suspensionRelations]
  have eq1 : (coprod.inl : K ⟶ K ⨿ Δ[1]) ≫ coprod.inr ≫ suspensionRelations x = SSet.ι₁ := by
    simp [suspensionRelations]
  have eqb : (coprod.inr : Δ[1] ⟶ K ⨿ Δ[1]) ≫ coprod.inr ≫ suspensionRelations x =
      markedLine x := by simp [suspensionRelations]
  have h0 (z : realization.obj K) : b (0, z) = Y.point := by
    have h := hq (realization.{u}.map coprod.inl z)
    rw [← TopCat.comp_app (realization.map (coprod.inl : K ⟶ _))
      (realization.map (suspensionRelations x)), ← Functor.map_comp, eq0] at h
    change q (c.symm (z, 0)) = _
    rw [← realizedCylinder_end0 c hc z, c.symm_apply_apply]
    exact h
  have h1 (z : realization.obj K) : b (1, z) = Y.point := by
    have h := hq (realization.{u}.map coprod.inr (realization.{u}.map coprod.inl z))
    rw [← TopCat.comp_app (realization.map (coprod.inr : K ⨿ Δ[1] ⟶ _))
      (realization.map (suspensionRelations x)), ← Functor.map_comp,
      ← TopCat.comp_app (realization.map (coprod.inl : K ⟶ K ⨿ Δ[1]))
        (realization.map (coprod.inr ≫ suspensionRelations x)), ← Functor.map_comp, eq1] at h
    change q (c.symm (z, 1)) = _
    rw [← realizedCylinder_end1 c hc z, c.symm_apply_apply]
    exact h
  have hb (t : I) : b (t, X.point) = Y.point := by
    let v := (realizedInterval.{u}).symm t
    have h := hq (realization.{u}.map coprod.inr (realization.{u}.map coprod.inr v))
    simp only [← TopCat.comp_app, ← Functor.map_comp, Category.assoc, eqb] at h
    change q (c.symm (vertex x, t)) = _
    rw [← (realizedInterval.{u}).apply_symm_apply t, ← realizedCylinder_line x c hc,
      c.symm_apply_apply]
    exact h
  let g := suspDesc b (by
    rintro ⟨t, z⟩ (ht | ht | hz)
    · change t = 0 at ht
      exact ht.symm ▸ h0 z
    · change t = 1 at ht
      exact ht.symm ▸ h1 z
    · change z = X.point at hz
      exact hz.symm ▸ hb t)
  have hg (v : realization.obj (K ⊗ Δ[1])) : g (d v) = q v := by
    change q (c.symm (c v)) = _
    rw [c.symm_apply_apply]
  let gTop : (suspension X).space ⟶ realization.obj (simplicialSuspension x) := TopCat.ofHom g.hom
  have hleft : f ≫ gTop = 𝟙 _ := by
    apply Cofork.IsColimit.hom_ext L
    change q ≫ f ≫ gTop = q ≫ 𝟙 _
    rw [← Category.assoc, hf, Category.comp_id]
    exact TopCat.ext hg
  refine ⟨{ toFun := f
            invFun := g
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := f.hom.continuous
            continuous_invFun := g.hom.continuous }, ?_, ?_⟩
  · intro z
    exact CategoryTheory.congr_fun hleft z
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨t, y⟩
    change f (q (c.symm (y, t))) = _
    rw [← TopCat.comp_app, hf]
    change suspMk X (c (c.symm (y, t))).2 (c (c.symm (y, t))).1 = _
    rw [c.apply_symm_apply]
    rfl
  · change f (vertex (simplicialSuspensionVertex x)) = _
    rw [← KTheoryFoundations.Topology.vertexNaturality (simplicialSuspensionQuot x)]
    exact (CategoryTheory.congr_fun hf _).trans hpoint
  · intro z
    change f (q z) = _
    rw [← TopCat.comp_app, hf]
    change suspMk X (c z).2 (c z).1 = _
    rw [hc]

open private Barycentric realizationChart realizationChart_naturality realizationOpenCell_eq
  productInverse productInverse_chart productInverse_projection productChart productProjection
  standardProductHomeomorph exists_shuffleChart shuffleSimplexLabel standardSimplex_chart
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem realizationChart_in_skeleton {K : SSet.{u}} {n m : ℕ}
    (a : K _⦋n⦌) (t : Barycentric ⦋n⦌) (h : n < m) :
    letI := KTheoryFoundations.Topology.realizationCWStructure K
    realizationChart a t ∈ P202.Cellular.skeletonLT (realization.obj K) m := by
  let := KTheoryFoundations.Topology.realizationCWStructure K
  rw [← KTheoryFoundations.Topology.realizationSkeletonRange]
  refine ⟨realizationChart (⟨a, K.mem_skeleton a h⟩ : (K.skeleton m : SSet) _⦋n⦌) t, ?_⟩
  rw [realizationChart_naturality]
  rfl

/-- A prism over an (m)-simplex has a triangulation with simplices of
dimension (m+1). This dimension bound is retained by the suspension
quotient and every subsequent simplicial map. -/
private theorem simplicialSuspension_skeletal {K L : SSet.{u}} (x : K _⦋0⦌)
    (i : simplicialSuspension x ⟶ L)
    (e : realization.obj (simplicialSuspension x) ≃ₜ suspension (pointedRealization x))
    (he : ∀ v : realization.obj (K ⊗ Δ[1]), e (realization.map (simplicialSuspensionQuot x) v) =
        suspMk _ (realizedInterval (realization.map (snd K Δ[1]) v))
          (realization.map (fst K Δ[1]) v))
    (m : ℕ) (t : I) (z : pointedRealization x) :
    letI := KTheoryFoundations.Topology.realizationCWStructure K
    letI := KTheoryFoundations.Topology.realizationCWStructure L
    z ∈ P202.Cellular.skeletonLT (realization.obj K) (m + 1) →
    realization.map i (e.symm (suspMk _ t z)) ∈
      P202.Cellular.skeletonLT (realization.obj L) (m + 2) := by
  intro hz
  obtain ⟨n, hn, ha⟩ := mem_iUnion₂.mp hz
  obtain ⟨a, ha⟩ := mem_iUnion.mp ha
  obtain ⟨b, _, rfl⟩ := (realizationOpenCell_eq K n a z).mp ha
  let v : realization.obj (Δ[1] : SSet.{u}) := realizedInterval.symm t
  let one := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))
  let u' := SimplexCategory.toTopHomeo ⦋1⦌ v
  have hv : realizationChart one u' = v := by
    apply (SimplexCategory.toTopHomeo ⦋1⦌).injective
    rw [standardSimplex_chart, SSet.stdSimplex.objEquiv_yonedaEquiv_id]
    change Convexity.StdSimplex.map id u' = u'
    exact Convexity.StdSimplex.map_id u'
  obtain ⟨c, hc⟩ := realizedCylinder K
  let w := c.symm (realizationChart a.val b, t)
  have hw := (hc w).symm.trans (c.apply_symm_apply _)
  have hw₁ : realization.map (fst K Δ[1]) w = realizationChart a.val b :=
    congrArg Prod.fst hw
  have hw₂ : realization.map (snd K Δ[1]) w = v :=
    realizedInterval.injective ((congrArg Prod.snd hw).trans
      (realizedInterval.apply_symm_apply t).symm)
  have hprod : w = productChart a.val one b u' := by
    have h := productInverse_projection K (Δ[1] : SSet.{u}) w
    change productInverse (realization.map (fst K Δ[1]) w, realization.map (snd K Δ[1]) w) = w at h
    rw [hw₁, hw₂, ← hv, productInverse_chart] at h
    exact h.symm
  have hq : e.symm (suspMk (pointedRealization x) t (realizationChart a.val b)) =
      realization.map (simplicialSuspensionQuot x) w := by
    apply e.injective
    rw [e.apply_symm_apply, he, hw₁, hw₂, Homeomorph.apply_symm_apply]
  obtain ⟨path, s, hs⟩ := exists_shuffleChart n 1 ((standardProductHomeomorph n 1).symm (b, u'))
  rw [hq, hprod]
  change realization.map i (realization.map (simplicialSuspensionQuot x)
    (realization.map _ ((standardProductHomeomorph n 1).symm (b, u')))) ∈ _
  rw [← hs, realizationChart_naturality, realizationChart_naturality, realizationChart_naturality]
  exact realizationChart_in_skeleton _ _ (by omega)

open private realizationChart_zero from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev realizedCells (K : SSet.{u}) :
    Topology.CWComplex (univ : Set (realization.obj K)) :=
  @classicalCW (realization.obj K) _ (KTheoryFoundations.Topology.realizationCWStructure K)

private theorem realizedVertex_mem_openCell {K : SSet.{u}} (x : K _⦋0⦌) :
    letI := KTheoryFoundations.Topology.realizationCWStructure K
    ∃ c : P202.Cellular.Cell (realization.obj K) 0,
      vertex x ∈ P202.Cellular.openCell (realization.obj K) 0 c := by
  let := KTheoryFoundations.Topology.realizationCWStructure K
  let y : K.nonDegenerate 0 := ⟨x, by simp⟩
  refine ⟨y, (realizationOpenCell_eq K 0 y (vertex x)).mpr ?_⟩
  refine ⟨Convexity.StdSimplex.single 0, ?_, realizationChart_zero x _⟩
  intro j
  change Fin 1 at j
  rw [Subsingleton.elim j (0 : Fin 1)]
  simp

private theorem realizedVertex_pointCell {K : SSet.{u}} (x : K _⦋0⦌) :
    letI := realizedCells K
    ∃ i : Topology.CWComplex.cell (univ : Set (realization.obj K)) 0,
      vertex x ∈ Topology.CWComplex.openCell (C := univ) 0 i := by
  let := KTheoryFoundations.Topology.realizationCWStructure K
  obtain ⟨c, hc⟩ := realizedVertex_mem_openCell x
  exact classicalCW_pointCell (vertex x) c hc

private def realizedBasedCW {K : SSet.{u}} (x : K _⦋0⦌) : BasedCW.{u} :=
  ⟨pointedRealization x, (KTheoryFoundations.Topology.realizationCWStructure K).hausdorff,
    realizedCells K, realizedVertex_pointCell x⟩

private structure RealizedStage (Y : BasedSpace.{u}) where
  simplices : SSet.{u}
  vertex : simplices _⦋0⦌
  projection : BasedMap (pointedRealization vertex) Y
  weak : IsWeakHomotopyEquivalence projection.hom

private def singularStage (Y : BasedSpace.{u}) : RealizedStage Y where
  simplices := TopCat.toSSet.obj Y.space
  vertex := TopCat.toSSetObj₀Equiv.symm Y.point
  projection := ⟨(sSetTopAdj.counit.app Y.space).hom,
    KTheoryFoundations.Homotopy.SingularPathPullback.counit_vertex Y.space Y.point⟩
  weak := singularCounit_isWeakHomotopyEquivalence Y.space

private structure CWStageExtension {X Y : BasedSpace.{u}}
    (A : RealizedStage X) (f : BasedMap (suspension (pointedRealization A.vertex)) Y) where
  target : RealizedStage Y
  index : simplicialSuspension A.vertex ⟶ target.simplices
  mono : Mono index
  point_eq : index.app _ (simplicialSuspensionVertex A.vertex) = target.vertex
  homeo : realization.obj (simplicialSuspension A.vertex) ≃ₜ suspension (pointedRealization A.vertex)
  homeo_point : homeo (vertex (simplicialSuspensionVertex A.vertex)) =
    (suspension (pointedRealization A.vertex)).point
  homeo_mk : ∀ v : realization.obj (A.simplices ⊗ Δ[1]),
    homeo (realization.map (simplicialSuspensionQuot A.vertex) v) =
      suspMk _ (realizedInterval (realization.map (snd A.simplices Δ[1]) v))
        (realization.map (fst A.simplices Δ[1]) v)
  factor : ∀ z, target.projection (realization.map index (homeo.symm z)) = f z

private def extendCWStage {X Y : BasedSpace.{u}}
    (A : RealizedStage X) (f : BasedMap (suspension (pointedRealization A.vertex)) Y) :
    CWStageExtension A f := by
  let e := (realizedSuspension A.vertex).choose
  have he := (realizedSuspension A.vertex).choose_spec
  let g := f.comp (⟨⟨e, e.continuous⟩, he.1⟩ :
    BasedMap (pointedRealization (simplicialSuspensionVertex A.vertex))
      (suspension (pointedRealization A.vertex)))
  let h := realizedRelativeReplacement (simplicialSuspensionVertex A.vertex) g
  let L := h.choose
  let i := h.choose_spec.choose
  let p := h.choose_spec.choose_spec.choose
  have hp := h.choose_spec.choose_spec.choose_spec
  refine {
    target := ⟨L, i.app _ _, p, hp.2.1⟩
    index := i
    mono := hp.1
    point_eq := rfl
    homeo := e
    homeo_point := he.1
    homeo_mk := he.2
    factor := fun z => (hp.2.2 (e.symm z)).trans (congrArg f (e.apply_symm_apply z)) }

private def realizedStageTower (E : Spectrum.{u}) (n : ℕ) : RealizedStage (E.stage n) :=
  Nat.rec (motive := fun n => RealizedStage (E.stage n)) (singularStage (E.stage 0))
    (fun n A => (extendCWStage A ((E.structureMap n).comp (suspMap A.projection))).target) n

private def realizedStageStep (E : Spectrum.{u}) (n : ℕ) :
    CWStageExtension (realizedStageTower E n)
      ((E.structureMap n).comp (suspMap (realizedStageTower E n).projection)) :=
  extendCWStage (realizedStageTower E n) _

private def realizedCWSpectrum (E : Spectrum.{u}) : Spectrum.{u} where
  stage n := pointedRealization (realizedStageTower E n).vertex
  structureMap n :=
    let s := realizedStageStep E n
    ⟨(realization.map s.index).hom.comp ⟨s.homeo.symm, s.homeo.symm.continuous⟩, by
      change realization.map s.index (s.homeo.symm _) = _
      rw [← s.homeo_point, s.homeo.symm_apply_apply, KTheoryFoundations.Topology.vertexNaturality,
        s.point_eq]
      rfl⟩

private def realizedCWComparison (E : Spectrum.{u}) : realizedCWSpectrum E ⟶ E where
  level n := (realizedStageTower E n).projection
  commute n t z := (realizedStageStep E n).factor (suspMk _ t z)

private theorem realizedCWSpectrum_cells (E : Spectrum.{u}) :
    HasCWStructure (realizedCWSpectrum E) := by
  let X (n : ℕ) := realizedBasedCW (realizedStageTower E n).vertex
  refine ⟨X, fun n => Homeomorph.refl _, fun _ => rfl, ?_, ?_⟩
  · intro n
    let s := realizedStageStep E n
    let := s.mono
    let := KTheoryFoundations.Topology.realizationCWStructure s.target.simplices
    obtain ⟨A, h, hh⟩ := realizedMono_subcomplex s.index
    have hp : ((realizedCWSpectrum E).stage (n + 1)).point ∈ A.carrier := by
      rw [show ((realizedCWSpectrum E).stage (n + 1)).point = vertex s.target.vertex from rfl,
        ← s.point_eq, ← KTheoryFoundations.Topology.vertexNaturality]
      exact hh _ ▸ (h (vertex (simplicialSuspensionVertex (realizedStageTower E n).vertex))).property
    let B : JointGeometry.SpaceCofibers.Specs.BasedPair (X (n + 1)) :=
      ⟨@classicalSubcomplex (realization.obj s.target.simplices) _
        (KTheoryFoundations.Topology.realizationCWStructure s.target.simplices) A, hp⟩
    refine ⟨B, s.homeo.symm.trans h, fun z => ?_⟩
    exact (hh (s.homeo.symm z)).symm
  · intro n m t z hz
    let s := realizedStageStep E n
    change realization.map s.index (s.homeo.symm
      (suspMk (pointedRealization (realizedStageTower E n).vertex) t z)) ∈ _
    let K := (realizedStageTower E n).simplices
    let L := s.target.simplices
    let := KTheoryFoundations.Topology.realizationCWStructure K
    let := KTheoryFoundations.Topology.realizationCWStructure L
    have hz' : (z : realization.obj K) ∈ P202.Cellular.skeletonLT (realization.obj K) (m + 1) :=
      (classicalCW_skeleton (V := realization.obj K) m).le hz
    exact (classicalCW_skeleton (V := realization.obj L) (m + 1)).ge
      (simplicialSuspension_skeletal _ s.index s.homeo s.homeo_mk m t z hz')

/-- Replace a sequential spectrum by a CW spectrum using pointed
simplicial mapping cylinders at each level. -/
theorem cwReplacement : Specs.Expected.cwReplacement.{u} := by
  intro E
  let X : ConvenientSpectrum.{u} := ⟨realizedCWSpectrum E.obj,
    fun n => basedCW_isCGWH (realizedBasedCW (realizedStageTower E.obj n).vertex)⟩
  let f : X ⟶ E := ⟨realizedCWComparison E.obj⟩
  refine ⟨X, f, realizedCWSpectrum_cells E.obj, fun n => (realizedStageTower E.obj n).weak, ?_⟩
  exact stableEquivalence_of_level_weakEquivalence _ (fun n => (realizedStageTower E.obj n).weak)

end SimplicialReplacement

end JointGeometry.CWReplacement.Cellular
