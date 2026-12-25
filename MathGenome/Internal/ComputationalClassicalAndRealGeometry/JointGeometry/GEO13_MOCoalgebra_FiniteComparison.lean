import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_FiniteComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FieldProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Opposite
open scoped DirectSum TensorProduct

namespace JointGeometry.MOCoalgebra

open JointGeometry.MOCoalgebra.Specs Spectra.Specs MO.Specs UniversalBundle
open EMSpaces.Specs (F₂)
open SpaceCofibers.Specs (pullback)
open MOClasses.Specs (evaluate)

abbrev finiteInclusion := Specs.FiniteStages.finiteInclusion
abbrev ambientInclusion := Specs.FiniteStages.ambientInclusion
abbrev restrictLinear := Specs.FiniteStages.restrictLinear
abbrev finiteStructure := Specs.FiniteStages.finiteStructure
abbrev FiniteTensorDegree := Specs.FiniteStages.FiniteTensorDegree
abbrev finiteComparison := Specs.FiniteStages.finiteComparison

theorem finiteInclusion_spec : Specs.FiniteStages.Expected.finiteInclusion_spec :=
  fun _ _ _ => rfl

theorem ambientInclusion_spec : Specs.FiniteStages.Expected.ambientInclusion_spec :=
  fun _ _ _ => rfl

theorem finiteInclusion_ambient (n N : ℕ) :
    (finiteInclusion n (N + 1)).comp (ambientInclusion n N) = finiteInclusion n N := by
  apply BasedMap.ext
  intro p
  refine Quot.inductionOn p ?_
  rintro (z | d)
  · rfl
  · exact (congrArg (diskClass (universalOnSphere n))
      (Quot.sound (Next.step (f := includeDisk n) N d))).symm

@[simp] theorem restrictLinear_apply (W : StableModel) (n N : ℕ) (q : ℤ) (x : W.M q) :
    restrictLinear W n N q x = restriction W n N q (finiteInclusion n N) x := rfl

theorem restrictLinear_ambient (W : StableModel) (n N : ℕ) (q : ℤ) (x : W.M q) :
    pullback F₂ _ (ambientInclusion n N) (restrictLinear W n (N + 1) q x) =
      restrictLinear W n N q x := by
  simp only [restrictLinear_apply, restriction]
  let a := W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x)
  suffices pullback F₂ _ (finiteInclusion n (N + 1)) ≫ pullback F₂ _ (ambientInclusion n N) =
      pullback F₂ ((n : ℤ) + q) (finiteInclusion n N) by
    exact congrArg (fun f : Reduced (thomStage n) (n + q) ⟶ Reduced (T n N) (n + q) => f a) this
  rw [← finiteInclusion_ambient n N]
  exact ((Homology.Specs.reducedCohomologyFunctor F₂ ((n : ℤ) + q)).map_comp _ _).symm

theorem detectsTensors {W : StableModel} {r : Restrictions W} {e : ExteriorProducts}
    (h : InStableRange r e) : DetectsTensors r e := by
  intro q x y hxy
  obtain ⟨k, hk⟩ := h q
  obtain ⟨N, L, hNL⟩ := hk k k le_rfl le_rfl
  exact (hNL N L le_rfl le_rfl).injective (hxy k k N L)

open private finiteThom_t2 absoluteCW zeroFunctionBall from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

/-- Adjoin the collapsed sphere as a zero-cell to the relative Schubert structure. -/
theorem finiteBasedCW (n N : ℕ) :
    ∃ (C : BasedCW.{0}), C.toBasedSpace = T n N ∧
      ∀ d, letI := C.cells
        Finite (Topology.CWComplex.cell (Set.univ : Set C.toBasedSpace) d) := by
  obtain ⟨_, cells, _, hCells, _⟩ := Grassmann.compatibleSchubertThomCW
  let X := FiniteThom n (Fin N)
  let p : X := basepoint onSphere
  letI : Topology.RelCWComplex (Set.univ : Set X) {p} := cells n N
  let C : BasedCW.{0} :=
    { toBasedSpace := based X p
      hausdorff := finiteThom_t2 n N
      cells := @absoluteCW X _ p (cells n N)
      pointCell := ⟨Sum.inl ⟨rfl⟩, ⟨0, zeroFunctionBall 0, rfl⟩⟩ }
  refine ⟨C, rfl, ?_⟩
  intro d
  letI := C.cells
  obtain ⟨e, _⟩ := hCells n N d
  haveI := Finite.of_injective e e.injective
  change Finite (PLift (d = 0) ⊕ Topology.RelCWComplex.cell (Set.univ : Set X) d)
  infer_instance

open private openCell_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private theorem vertex (C : BasedCW.{0}) :
    letI := SpaceCofibers.cwStructure C
    P202Specs.WedgeHomology.IsVertex (p202Space C.toBasedSpace) := by
  letI := SpaceCofibers.cwStructure C
  obtain ⟨c, hc⟩ := C.pointCell
  exact ⟨c, (openCell_eq C 0 c).symm ▸ hc⟩

/-- The finite Schubert CW structures supply both vertex hypotheses and the
finite-dimensional factor for the relative form of the smash theorem. -/
private theorem finiteSmashKunneth (n m N L k : ℕ) :
    ∃ e : FieldProducts.Specs.BasedCohomologySum F₂ (p202Space (T n N)) (p202Space (T m L)) k ≃ₗ[F₂]
          Homology.Specs.HCR F₂ (P202Specs.GoodPairQuotient.quotientPair (wedgePair (T n N) (T m L))) k,
      ∀ (i : P202Specs.AlexanderWhitney.Diagonal k)
        (a : Homology.Specs.HCR F₂ (MOClasses.Specs.pointPair (T n N)) i.val.1)
        (b : Homology.Specs.HCR F₂ (MOClasses.Specs.pointPair (T m L)) i.val.2),
        FieldProducts.Specs.forget F₂ (wedgePair (T n N) (T m L)) k
          ((Homology.Specs.relativeCohomologyFunctor F₂ k).map
            (P202Specs.GoodPairQuotient.quotientPairMap (wedgePair (T n N) (T m L))).op
            (e (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b)))) =
          i.property ▸ Homology.Specs.cohomologyCross F₂ (T n N).space (T m L).space i.val.1 i.val.2
            (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T n N)) i.val.1 a)
            (FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T m L)) i.val.2 b) := by
  obtain ⟨C, hC, hfinite⟩ := finiteBasedCW n N
  obtain ⟨D, hD, _⟩ := finiteBasedCW m L
  rw [← hC, ← hD]
  letI := SpaceCofibers.cwStructure C
  letI := SpaceCofibers.cwStructure D
  refine FieldProducts.smashKunneth F₂ _ _ (vertex C) (vertex D) (Or.inl ?_) k
  intro i
  haveI : Finite (P202.Cellular.Cell C.toBasedSpace i) := hfinite i
  exact P202.Homology.EulerPoincare.singularFinite C.toBasedSpace F₂

open private finiteThom_compact from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

/-- The ordinary quotient by the axes is the prescribed compactly generated
smash on these compact Hausdorff stages. -/
private theorem quotientSmash (n m N L : ℕ) :
    ∃ e : (P202Specs.GoodPairQuotient.quotientPair (wedgePair (T n N) (T m L))).space ≃ₜ
        StagePair n m N L,
      ∀ p : T n N × T m L,
        e (P202Specs.GoodPairQuotient.quotientProjection (wedgePair (T n N) (T m L)) p) =
          smashClass p.1 p.2 := by
  let X := T n N
  let Y := T m L
  letI : CompactSpace X := finiteThom_compact n N
  letI : CompactSpace Y := finiteThom_compact m L
  letI : T2Space X := finiteThom_t2 n N
  letI : T2Space Y := finiteThom_t2 m L
  let P := wedgePair X Y
  let S (p : X × Y) := p.1 = X.point ∨ p.2 = Y.point
  let s := P202Specs.GoodPairQuotient.collapseSetoid P
  have htop : TopologicalSpace.compactlyGenerated.{0} (X × Y) =
      (inferInstance : TopologicalSpace (X × Y)) := eq_compactlyGenerated.symm
  let f : Quotient s → Quot (collapseRel S) :=
    Quotient.lift (Quot.mk (collapseRel S)) (by
      intro a b h
      change a = b ∨ (S a ∧ S b) at h
      rcases h with rfl | h
      · rfl
      · exact Quot.sound h)
  let g : Quot (collapseRel S) → Quotient s :=
    Quot.lift (Quotient.mk s) (fun _ _ h => Quotient.sound (Or.inr h))
  have hf' : @Continuous (X × Y) (smash X Y) (TopologicalSpace.compactlyGenerated.{0} (X × Y))
      (smash X Y).space.str (Quot.mk (collapseRel S)) :=
    @continuous_quot_mk (X × Y) (TopologicalSpace.compactlyGenerated.{0} (X × Y)) (collapseRel S)
  rw [htop] at hf'
  let e : (P202Specs.GoodPairQuotient.quotientPair P).space ≃ₜ smash X Y :=
    { toFun := f
      invFun := g
      left_inv := fun x => Quotient.inductionOn x fun _ => rfl
      right_inv := fun x => Quot.inductionOn x fun _ => rfl
      continuous_toFun := continuous_quot_lift _ hf'
      continuous_invFun := by
        have h : @Continuous (X × Y) (Quotient s) (TopologicalSpace.compactlyGenerated.{0} (X × Y))
            (inferInstance : TopologicalSpace (Quotient s)) (Quotient.mk s) := by
          rw [htop]
          exact continuous_quot_mk
        exact @continuous_quot_lift (X × Y) (Quotient s)
          (TopologicalSpace.compactlyGenerated.{0} (X × Y)) _ (collapseRel S) _ _ h }
  exact ⟨e, fun _ => rfl⟩

/-- Low-dimensional Schubert cells require only bounded ambient coordinates. -/
private theorem pivot_lt_of_cellDimension_le {n N d : ℕ} (a : Grassmann.Pivots n N)
    (h : Grassmann.cellDimension a ≤ d) (i : Fin n) : (a i).val < n + d := by
  have hi : (a i).val - i.val ≤ Grassmann.cellDimension a :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((a j).val - j.val)) (Finset.mem_univ i)
  omega

open Homology.Specs (Pair HCR reducedHC reducedChains)
open P202Specs.UniversalCoefficients (evaluation)

private def relativeProjection (P : Pair.{0}) :
    (reducedChains F₂).obj P.space ⟶ P202Specs.RelativeSingularChains.ordinary F₂ F₂ P :=
  P202Specs.RelativeSingularChains.projection (P202Specs.SingularChains.reducedFunctor F₂ F₂) P ≫
    (P202.GoodPairQuotient.relativeComparison F₂ P).hom

private def relativeReduction (P : Pair.{0}) (k : ℤ) :
    HCR F₂ P k ⟶ reducedHC F₂ P.space k :=
  HomologicalComplex.homologyMap
    ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
      (relativeProjection P).op) k

private theorem relativeReduction_bijective (P : Pair.{0}) [Nonempty P.sub] [Subsingleton P.sub]
    (k : ℤ) : Function.Bijective (relativeReduction P k) := by
  let f := relativeProjection P
  haveI : IsIso (HomologicalComplex.homologyMap f k) := by
    haveI := P202.GoodPairQuotient.reduced_projection_isIso F₂ P
      (P202.PrismHomotopy.contractible F₂ F₂ P.sub) k
    unfold f relativeProjection
    rw [HomologicalComplex.homologyMap_comp]
    infer_instance
  let fH := (asIso (HomologicalComplex.homologyMap f k)).toLinearEquiv
  let C := (reducedChains F₂).obj P.space
  let D := P202Specs.RelativeSingularChains.ordinary F₂ F₂ P
  let eC := LinearEquiv.ofBijective (evaluation F₂ F₂ C k)
    (P202.UniversalCoefficients.evaluation_bijective F₂ C k)
  let eD := LinearEquiv.ofBijective (evaluation F₂ F₂ D k)
    (P202.UniversalCoefficients.evaluation_bijective F₂ D k)
  let e := eD.trans (fH.dualMap.trans eC.symm)
  have he (x : HCR F₂ P k) : relativeReduction P k x = e x := by
    apply eC.injective
    ext z
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      f (LinearMap.id (R := F₂) (M := F₂)) k x z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    change eC (relativeReduction P k x) z = eD x (fH z) at h
    rw [h]
    change _ = eC (eC.symm _) z
    rw [eC.apply_symm_apply]
    rfl
  refine ⟨fun x y hxy => e.injective ((he x).symm.trans (hxy.trans (he y))), ?_⟩
  intro y
  exact ⟨e.symm y, (he _).trans (e.apply_symm_apply y)⟩

private def pointReduction (X : BasedSpace.{0}) (k : ℤ) :
    HCR F₂ (MOClasses.Specs.pointPair X) k ≃ₗ[F₂] Reduced X k := by
  let P := MOClasses.Specs.pointPair X
  let : Nonempty P.sub := ⟨⟨X.point, rfl⟩⟩
  let : Subsingleton P.sub := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  exact LinearEquiv.ofBijective (relativeReduction P k).hom (relativeReduction_bijective P k)

open P202Specs.GoodPairQuotient (quotientPair quotientProjection)

private def quotientReduction (P : Pair.{0}) (a : P.subspace) (k : ℤ) :
    HCR F₂ (quotientPair P) k ≃ₗ[F₂] reducedHC F₂ (quotientPair P).space k := by
  let : Nonempty (quotientPair P).sub := ⟨⟨quotientProjection P a, a, a.property, rfl⟩⟩
  let : Subsingleton (quotientPair P).sub := by
    constructor
    intro x y
    apply Subtype.ext
    have he := P202.GoodPairQuotient.quotient_subspace_singleton P a
    exact ((Set.ext_iff.mp he _).mp x.property).trans ((Set.ext_iff.mp he _).mp y.property).symm
  exact LinearEquiv.ofBijective (relativeReduction (quotientPair P) k).hom
    (relativeReduction_bijective (quotientPair P) k)

private def quotientExteriorEquiv (n m N L k : ℕ)
    (e : (quotientPair (wedgePair (T n N) (T m L))).space ≃ₜ StagePair n m N L) :
    HCR F₂ (quotientPair (wedgePair (T n N) (T m L))) k ≃ₗ[F₂]
      Reduced (StagePair n m N L) k := by
  let P := wedgePair (T n N) (T m L)
  let a : P.subspace := ⟨((T n N).point, (T m L).point), Or.inl rfl⟩
  exact (quotientReduction P a k).trans (((Homology.Specs.reducedCohomologyFunctor F₂ k).mapIso
    (@TopCat.isoOfHomeo (quotientPair P).space (StagePair n m N L).space e).op).toLinearEquiv.symm)

open P202Specs.AlexanderWhitney (Diagonal)

private def crossFromComparison (n m N L p q : ℕ)
    (e : (quotientPair (wedgePair (T n N) (T m L))).space ≃ₜ StagePair n m N L)
    (k : FieldProducts.Specs.BasedCohomologySum F₂ (p202Space (T n N)) (p202Space (T m L))
        (p + q) ≃ₗ[F₂] HCR F₂ (quotientPair (wedgePair (T n N) (T m L))) (p + q : ℕ)) :
    Reduced (T n N) p →ₗ[F₂] Reduced (T m L) q →ₗ[F₂]
      Reduced (StagePair n m N L) ((p + q : ℕ) : ℤ) :=
  let i : Diagonal (p + q) := ⟨(p, q), rfl⟩
  let t := (TensorProduct.mk F₂
    (HCR F₂ (MOClasses.Specs.pointPair (T n N)) p)
    (HCR F₂ (MOClasses.Specs.pointPair (T m L)) q)).compl₁₂
      (pointReduction (T n N) p).symm.toLinearMap (pointReduction (T m L) q).symm.toLinearMap
  t.compr₂ ((k.trans (quotientExteriorEquiv n m N L (p + q) e)).toLinearMap ∘ₗ
    DirectSum.lof F₂ (Diagonal (p + q))
      (fun j => HCR F₂ (MOClasses.Specs.pointPair (T n N)) j.val.1 ⊗[F₂]
        HCR F₂ (MOClasses.Specs.pointPair (T m L)) j.val.2) i)

theorem exteriorProducts :
    ∃ e : ExteriorProducts, ∀ n m N L k, Function.Bijective (finiteComparison e n m N L k) := by
  classical
  choose e he using quotientSmash
  choose k hk using finiteSmashKunneth
  let ext : ExteriorProducts :=
    { smashComparison := e
      onPairs := he
      cross := fun n m N L p q => crossFromComparison n m N L p q (e n m N L) (k n m N L (p + q))
      normalized := by
        intro n m N L p q a b
        let i : Diagonal (p + q) := ⟨(p, q), rfl⟩
        let y := k n m N L (p + q) (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b))
        refine ⟨y, ?_, hk n m N L (p + q) i a b⟩
        have ha : (pointReduction (T n N) p).symm (MOClasses.Specs.pointPairToReduced (T n N) p a) = a :=
          (pointReduction (T n N) p).symm_apply_apply a
        have hb : (pointReduction (T m L) q).symm (MOClasses.Specs.pointPairToReduced (T m L) q b) = b :=
          (pointReduction (T m L) q).symm_apply_apply b
        simp only [crossFromComparison, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
          TensorProduct.mk_apply, LinearEquiv.coe_coe, ha, hb]
        change (((Homology.Specs.reducedCohomologyFunctor F₂ ((p + q : ℕ) : ℤ)).mapIso
          (@TopCat.isoOfHomeo (quotientPair (wedgePair (T n N) (T m L))).space
            (StagePair n m N L).space (e n m N L)).op).toLinearEquiv)
            (quotientExteriorEquiv n m N L (p + q) (e n m N L) y) = _
        unfold quotientExteriorEquiv
        rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        rfl }
  refine ⟨ext, ?_⟩
  intro n m N L d
  let e₀ : FiniteTensorDegree n m N L d ≃ₗ[F₂]
      FieldProducts.Specs.BasedCohomologySum F₂ (p202Space (T n N)) (p202Space (T m L)) d :=
    DirectSum.congrLinearEquiv fun i => TensorProduct.congr
      (pointReduction (T n N) (i : ℕ × ℕ).1).symm (pointReduction (T m L) (i : ℕ × ℕ).2).symm
  let e₁ := e₀.trans ((k n m N L d).trans (quotientExteriorEquiv n m N L d (e n m N L)))
  have h : finiteComparison ext n m N L d = e₁.toLinearMap := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨p, q⟩, rfl⟩
    apply TensorProduct.ext'
    intro a b
    simp only [finiteComparison, Specs.FiniteStages.finiteComparison, DirectSum.toModule_lof, LinearMap.comp_apply,
      TensorProduct.lift.tmul, LinearEquiv.coe_coe, e₁, LinearEquiv.trans_apply, e₀,
      DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
    rfl
  rw [h]
  exact e₁.bijective

theorem finiteStructure_spec (n N : ℕ) : IsFiniteStructure n N (finiteStructure n N) := by
  intro t p
  change stabilizeThom n N ((MO.finiteSuspensionModel n N).choose
    (suspMk (T n N) t (diskClass onSphere p))) = _
  rw [(MO.finiteSuspensionModel n N).choose_spec.2]

theorem finiteStructure_natural (W : StableModel) (n N : ℕ) :
    (finiteInclusion (n + 1) (1 + N)).comp (finiteStructure n N) =
      (W.maps n).comp (suspMap (finiteInclusion n N)) := by
  apply BasedMap.ext
  intro x
  refine Quot.inductionOn x ?_
  rintro ⟨t, p⟩
  refine Quot.inductionOn p ?_
  rintro (a | d)
  · cases a
    let F := (finiteInclusion (n + 1) (1 + N)).comp (finiteStructure n N)
    let G := (W.maps n).comp (suspMap (finiteInclusion n N))
    change F (suspMk (T n N) t (T n N).point) = G (suspMk (T n N) t (T n N).point)
    rw [suspMk_eq_point (Or.inr (Or.inr rfl))]
    exact F.point_eq.trans G.point_eq.symm
  · change finiteToUniversalThom (n + 1) (1 + N)
      (finiteStructure n N (suspMk (T n N) t (diskClass onSphere d))) =
        W.maps n (suspMk (thomStage n) t (finiteToUniversalThom n N (diskClass onSphere d)))
    rw [finiteStructure_spec n N, W.geometricStructure]


open private pointedCellMap pointedCellMap_left_image from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private skeletonLT_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
open private closedEmbeddingIncludeThom from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open Topology (RelCWComplex CWComplex)
open P202.Cellular (CWStructure skeletonLT)
open P202Specs.CellularChains (skeletalSpace)
open P202Specs.CellularComparison (skeletonToSpace)

private abbrev basedThomCW (n N : ℕ)
    (C : RelCWComplex (Set.univ : Set (T n N)) {(T n N).point}) : BasedCW.{0} where
  toBasedSpace := T n N
  hausdorff := finiteThom_t2 n N
  cells := @absoluteCW (T n N) _ (T n N).point C
  pointCell := ⟨Sum.inl ⟨rfl⟩, ⟨0, zeroFunctionBall 0, rfl⟩⟩

private theorem mem_thomSkeleton {n N : ℕ}
    (C : RelCWComplex (Set.univ : Set (T n N)) {(T n N).point})
    (label : ∀ d, ∃ e : @RelCWComplex.cell _ _ _ _ C d ≃
      {a : Grassmann.Pivots n N // Grassmann.cellDimension a + n = d},
      ∀ c, @RelCWComplex.openCell _ _ _ _ C d c = Grassmann.thomCell (e c).val)
    (k : ℕ) (hk : 0 < k) (x : FiniteThom n (Fin N)) :
    letI : CWStructure (FiniteThom n (Fin N)) := SpaceCofibers.cwStructure (basedThomCW n N C)
    x ∈ skeletonLT (FiniteThom n (Fin N)) k ↔
      x = (T n N).point ∨
        ∃ a : Grassmann.Pivots n N, Grassmann.cellDimension a + n < k ∧
          x ∈ Grassmann.thomCell a := by
  let B := basedThomCW n N C
  letI := SpaceCofibers.cwStructure B
  letI := C
  letI := B.cells
  change x ∈ skeletonLT B.toBasedSpace k ↔ _
  rw [skeletonLT_eq B]
  refine CWComplex.mem_skeletonLT_iff.trans ?_
  constructor
  · rintro ⟨d, hd, c, hc⟩
    change PLift (d = 0) ⊕ @RelCWComplex.cell _ _ _ _ C d at c
    rcases c with hp | c
    · left
      change x ∈ pointedCellMap (T n N).point d (.inl hp) '' Metric.ball 0 1 at hc
      rwa [pointedCellMap_left_image (T n N).point d hp.down
        ⟨0, Metric.mem_ball_self zero_lt_one⟩] at hc
    · obtain ⟨e, h⟩ := label d
      change x ∈ @RelCWComplex.openCell _ _ _ _ C d c at hc
      rw [h] at hc
      refine Or.inr ⟨(e c).val, ?_, hc⟩
      rw [(e c).property]
      exact ENat.natCast_lt_natCast.mp hd
  · rintro (rfl | ⟨a, ha, hx⟩)
    · exact ⟨0, by exact_mod_cast hk, Sum.inl ⟨rfl⟩, ⟨0, zeroFunctionBall 0, rfl⟩⟩
    · let d := Grassmann.cellDimension a + n
      obtain ⟨e, h⟩ := label d
      let c := e.symm ⟨a, rfl⟩
      refine ⟨d, by exact_mod_cast ha, Sum.inr c, ?_⟩
      change x ∈ @RelCWComplex.openCell _ _ _ _ C d c
      rw [h, e.apply_symm_apply]
      exact hx

private theorem castPivots_dimension {n N : ℕ} (a : Grassmann.Pivots n N) :
    Grassmann.cellDimension (a.trans (Fin.castLEOrderEmb (Nat.le_succ N))) =
      Grassmann.cellDimension a := rfl

private theorem exists_pivot_restriction {n N : ℕ} (a : Grassmann.Pivots n (N + 1))
    (h : ∀ i, (a i).val < N) :
    ∃ b : Grassmann.Pivots n N, b.trans (Fin.castLEOrderEmb (Nat.le_succ N)) = a := by
  refine ⟨OrderEmbedding.ofStrictMono (fun i => ⟨(a i).val, h i⟩) ?_, ?_⟩
  · intro i j hij
    exact a.strictMono hij
  · ext i
    rfl

private theorem thomSkeleton_image (n N k : ℕ) (hk : 0 < k) (hN : k ≤ N + 1)
    (C : ∀ L, RelCWComplex (Set.univ : Set (T n L)) {(T n L).point})
    (label : ∀ L d, ∃ e : @RelCWComplex.cell _ _ _ _ (C L) d ≃
      {a : Grassmann.Pivots n L // Grassmann.cellDimension a + n = d},
      ∀ c, @RelCWComplex.openCell _ _ _ _ (C L) d c = Grassmann.thomCell (e c).val)
    (ambient : ∀ (a : Grassmann.Pivots n N),
      includeThom n N '' Grassmann.thomCell a =
        Grassmann.thomCell (a.trans (Fin.castLEOrderEmb (Nat.le_succ N)))) :
    letI : CWStructure (FiniteThom n (Fin N)) := SpaceCofibers.cwStructure (basedThomCW n N (C N))
    letI : CWStructure (FiniteThom n (Fin (N + 1))) := SpaceCofibers.cwStructure (basedThomCW n (N + 1) (C (N + 1)))
    includeThom n N '' skeletonLT (FiniteThom n (Fin N)) k = skeletonLT (FiniteThom n (Fin (N + 1))) k := by
  letI : CWStructure (FiniteThom n (Fin N)) := SpaceCofibers.cwStructure (basedThomCW n N (C N))
  letI : CWStructure (FiniteThom n (Fin (N + 1))) := SpaceCofibers.cwStructure (basedThomCW n (N + 1) (C (N + 1)))
  ext x
  refine Iff.trans ?_ (mem_thomSkeleton (C (N + 1)) (label (N + 1)) k hk x).symm
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases (mem_thomSkeleton (C N) (label N) k hk y).mp hy with rfl | ⟨a, ha, hy⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨a.trans (Fin.castLEOrderEmb (Nat.le_succ N)), ?_, ?_⟩
      · simpa only [castPivots_dimension] using ha
      · rw [← ambient a]
        exact ⟨y, hy, rfl⟩
  · rintro (rfl | ⟨a, ha, hx⟩)
    · exact ⟨(T n N).point,
        (mem_thomSkeleton (C N) (label N) k hk _).mpr (Or.inl rfl), rfl⟩
    · have hcoord (i : Fin n) : (a i).val < N :=
        (pivot_lt_of_cellDimension_le a le_rfl i).trans_le (by omega)
      obtain ⟨b, hb⟩ := exists_pivot_restriction a hcoord
      subst a
      rw [← ambient b] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨y, (mem_thomSkeleton (C N) (label N) k hk _).mpr (Or.inr ⟨b, ?_, hy⟩), rfl⟩
      simpa only [castPivots_dimension] using ha

private def ambientMap (n N : ℕ) : (T n N).space ⟶ (T n (N + 1)).space :=
  TopCat.ofHom (ambientInclusion n N).hom

private abbrev ordinaryHomology (d : ℤ) := Homology.Specs.homologyFunctor F₂ d

open Topology in
/-- Adjacent finite ambient stages agree on the skeleta that compute homology
in the indicated degree. -/
private theorem ambientHomology_isIso (n N d : ℕ) (hN : d + 1 ≤ N) :
    IsIso ((ordinaryHomology d).map (ambientMap n N)) := by
  obtain ⟨_, C, _, hCells, hIncl⟩ := Grassmann.compatibleSchubertThomCW
  letI : CWStructure (FiniteThom n (Fin N)) := SpaceCofibers.cwStructure (basedThomCW n N (C n N))
  letI : CWStructure (FiniteThom n (Fin (N + 1))) := SpaceCofibers.cwStructure (basedThomCW n (N + 1) (C n (N + 1)))
  let k := d + 2
  have hs := thomSkeleton_image n N k (by dsimp [k]; omega) (by dsimp [k]; omega)
    (C n) (hCells n) (fun a => (hIncl n N a).2)
  let f : skeletalSpace (FiniteThom n (Fin N)) k ⟶ skeletalSpace (FiniteThom n (Fin (N + 1))) k :=
    TopCat.ofHom ⟨fun x => ⟨includeThom n N x.val, hs ▸ ⟨x.val, x.property, rfl⟩⟩,
      ((closedEmbeddingIncludeThom n N).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfe : IsEmbedding f := IsEmbedding.of_comp
    (g := (Subtype.val : skeletalSpace (FiniteThom n (Fin (N + 1))) k → T n (N + 1)))
    f.hom.continuous continuous_subtype_val ((closedEmbeddingIncludeThom n N).isEmbedding.comp IsEmbedding.subtypeVal)
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, he⟩ := show y.val ∈ includeThom n N '' skeletonLT (FiniteThom n (Fin N)) k from hs.symm ▸ y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  haveI : IsIso f := (TopCat.isoOfHomeo (hfe.toHomeomorphOfSurjective hfs)).isIso_hom
  let i := skeletonToSpace (FiniteThom n (Fin N)) k
  let j := skeletonToSpace (FiniteThom n (Fin (N + 1))) k
  haveI : IsIso ((ordinaryHomology d).map i) :=
    P202.Homology.CellularComparison.skeletalStabilization _ F₂ F₂ d k le_rfl
  haveI : IsIso ((ordinaryHomology d).map j) :=
    P202.Homology.CellularComparison.skeletalStabilization _ F₂ F₂ d k le_rfl
  let F := ordinaryHomology d
  let a : TopCat.of (FiniteThom n (Fin N)) ⟶ TopCat.of (FiniteThom n (Fin (N + 1))) := ambientMap n N
  have hi : IsIso (F.map i) :=
    P202.Homology.CellularComparison.skeletalStabilization _ F₂ F₂ d k le_rfl
  have hj : IsIso (F.map j) :=
    P202.Homology.CellularComparison.skeletalStabilization _ F₂ F₂ d k le_rfl
  have hh : F.map i ≫ F.map a = F.map f ≫ F.map j :=
    (F.map_comp i a).symm.trans (F.map_comp f j)
  have hfj : IsIso (F.map f ≫ F.map j) :=
    ((F.mapIso (asIso f)) ≪≫ (@asIso _ _ _ _ (F.map j) hj)).isIso_hom
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ (F.map i) (F.map a) (F.map f ≫ F.map j) hi hfj hh

open private finiteToUniversal_closedEmbedding advanceThom_universal from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private advance isClosedEmbedding_advance from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open HomologicalComplex
open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.RelativeSingularChains (inclusion)

private def universalMap (n N : ℕ) : (T n N).space ⟶ (thomStage n).space :=
  TopCat.ofHom (finiteInclusion n N).hom

private def ambientAdvance (n : ℕ) {N L : ℕ} (h : N ≤ L) :
    (T n N).space ⟶ (T n L).space :=
  TopCat.ofHom ⟨advance (includeThom n) h,
    (isClosedEmbedding_advance (includeThom n) (closedEmbeddingIncludeThom n) h).continuous⟩

private theorem ambientAdvance_comp_universal (n : ℕ) {N L : ℕ} (h : N ≤ L) :
    ambientAdvance n h ≫ universalMap n L = universalMap n N := by
  ext x
  exact advanceThom_universal h x

private theorem ambientAdvanceHomology_isIso (n d : ℕ) {N L : ℕ} (h : N ≤ L)
    (hN : d + 1 ≤ N) : IsIso ((ordinaryHomology d).map (ambientAdvance n h)) := by
  induction L, h using Nat.le_induction with
  | base =>
    have hh : ambientAdvance n (le_refl N) = 𝟙 _ := by
      ext x
      exact @Nat.leRecOn_self (fun j => T n j) _ _ x
    rw [hh]
    exact Functor.map_isIso _ _
  | succ L h ih =>
    have hh : ambientAdvance n (Nat.le_succ_of_le h) =
        ambientAdvance n h ≫ ambientMap n L := by
      ext x
      exact @Nat.leRecOn_succ (fun j => T n j) _ _ h _ (fun {j} => includeThom n j) x
    rw [hh, Functor.map_comp]
    letI := ih
    letI := ambientHomology_isIso n L d (hN.trans h)
    infer_instance

private abbrev ordinaryChains := ordinaryFunctor F₂ F₂

private abbrev stageRangePair (n N : ℕ) : Pair.{0} :=
  ⟨(thomStage n).space, Set.range (universalMap n N)⟩

private def stageRangeIso (n N : ℕ) : (T n N).space ≅ (stageRangePair n N).sub :=
  TopCat.isoOfHomeo (finiteToUniversal_closedEmbedding n N).isEmbedding.toHomeomorph

private theorem stageRangeIso_comp (n N : ℕ) :
    (stageRangeIso n N).hom ≫ (stageRangePair n N).inclusion = universalMap n N := rfl

private theorem universalChain_injective (n N : ℕ) (k : ℤ) :
    Function.Injective ((ordinaryChains.map (universalMap n N)).f k) := by
  rw [← stageRangeIso_comp, ordinaryChains.map_comp, HomologicalComplex.comp_f]
  exact ((ModuleCat.mono_iff_injective ((inclusion ordinaryChains (stageRangePair n N)).f k)).mp
    inferInstance).comp ((asIso ((ordinaryChains.map (stageRangeIso n N).hom).f k)).toLinearEquiv.injective)

private theorem chain_in_finiteThom (n : ℕ) (k : ℤ)
    (b : (ordinaryChains.obj (thomStage n).space).X k) :
    ∃ (N : ℕ) (c : (ordinaryChains.obj (T n N).space).X k),
      (ordinaryChains.map (universalMap n N)).f k c = b := by
  obtain ⟨K, hK⟩ := P202.PoincareDuality.ordinary_chain_compact F₂ (thomStage n) k b
  let U : Set (thomStage n) := K.carrier
  letI : CompactSpace U := isCompact_iff_compactSpace.mp K.2
  obtain ⟨N, g, hg⟩ := @Grassmann.finiteStageThom n U inferInstance ‹CompactSpace U›
    ⟨Subtype.val, continuous_subtype_val⟩
  have hsub : K.1 ⊆ Set.range (universalMap n N) := fun x hx => ⟨g ⟨x, hx⟩, hg ⟨x, hx⟩⟩
  obtain ⟨c, hc⟩ := hK _ hsub
  refine ⟨N, (ordinaryChains.map (stageRangeIso n N).inv).f k c, ?_⟩
  rw [← stageRangeIso_comp, ordinaryChains.map_comp, HomologicalComplex.comp_f]
  exact (congrArg ((inclusion ordinaryChains (stageRangePair n N)).f k)
    ((HomologicalComplex.Hom.isoApp (ordinaryChains.mapIso (stageRangeIso n N)) k).inv_hom_id_apply c)).trans hc

private theorem cycles_in_finiteThom (n : ℕ) (k : ℤ)
    (z : (ordinaryChains.obj (thomStage n).space).cycles k) :
    ∃ (N : ℕ) (w : (ordinaryChains.obj (T n N).space).cycles k),
      cyclesMap (ordinaryChains.map (universalMap n N)) k w = z := by
  let B := ordinaryChains.obj (thomStage n).space
  obtain ⟨N, c, hc⟩ := chain_in_finiteThom n k (B.iCycles k z)
  let C := ordinaryChains.obj (T n N).space
  let f := ordinaryChains.map (universalMap n N)
  have hzero : C.d k (k - 1) c = 0 := by
    apply universalChain_injective n N (k - 1)
    change f.f (k - 1) (C.d k (k - 1) c) = f.f (k - 1) 0
    rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hc, map_zero,
      ← ModuleCat.comp_apply, B.iCycles_d]
    rfl
  have hnext : (ComplexShape.down ℤ).next k = k - 1 :=
    (ComplexShape.down ℤ).next_eq' (by simp [ComplexShape.down_Rel])
  let w := C.cyclesMk c (k - 1) hnext hzero
  refine ⟨N, w, ?_⟩
  apply (ModuleCat.mono_iff_injective (B.iCycles k)).mp inferInstance
  have he := congrArg (fun a => a w) (cyclesMap_i f k)
  change B.iCycles k (cyclesMap f k w) = f.f k (C.iCycles k w) at he
  exact he.trans ((congrArg (f.f k) (C.i_cyclesMk c (k - 1) hnext hzero)).trans hc)

private theorem universalMap_comp_homology (n : ℕ) (d : ℤ) {N L : ℕ} (h : N ≤ L)
    (a : (ordinaryHomology d).obj (T n N).space) :
    (ordinaryHomology d).map (universalMap n L) ((ordinaryHomology d).map (ambientAdvance n h) a) =
      (ordinaryHomology d).map (universalMap n N) a := by
  have he := (ordinaryHomology d).map_comp (ambientAdvance n h) (universalMap n L)
  rw [ambientAdvance_comp_universal] at he
  exact (congrArg (fun f => f a) he).symm

/-- Compact factorization for cycles and bounding chains passes the finite range
isomorphisms to the rankwise universal Thom space. -/
private theorem universalThomHomology_isIso (n N d : ℕ) (hN : d + 1 ≤ N) :
    IsIso ((ordinaryHomology d).map (universalMap n N)) := by
  let F := ordinaryHomology d
  let A := ordinaryChains.obj (T n N).space
  let B := ordinaryChains.obj (thomStage n).space
  have hinj : Function.Injective (F.map (universalMap n N)) := by
    apply (injective_iff_map_eq_zero (F.map (universalMap n N)).hom).mpr
    intro x hx
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ d)).mp inferInstance x
    have hz : B.homologyπ d (cyclesMap (ordinaryChains.map (universalMap n N)) d z) = 0 :=
      (congrArg (fun f => f z) (homologyπ_naturality (ordinaryChains.map (universalMap n N)) d)).symm.trans hx
    obtain ⟨c, hc⟩ := (P202.PoincareDuality.homologyπ_eq_zero_iff_boundary F₂ B d _).mp hz
    obtain ⟨j, cj, hcj⟩ := chain_in_finiteThom n ((d : ℤ) + 1) c
    let L := max N j
    let hNL : N ≤ L := le_max_left _ _
    let hjL : j ≤ L := le_max_right _ _
    let C := ordinaryChains.obj (T n L).space
    let f := ordinaryChains.map (universalMap n L)
    let g := ordinaryChains.map (ambientAdvance n hNL)
    let g' := ordinaryChains.map (ambientAdvance n hjL)
    have hg : g ≫ f = ordinaryChains.map (universalMap n N) := by
      dsimp [g, f]
      rw [← Functor.map_comp, ambientAdvance_comp_universal]
    have hg' : g' ≫ f = ordinaryChains.map (universalMap n j) := by
      dsimp [g', f]
      rw [← Functor.map_comp, ambientAdvance_comp_universal]
    let w := cyclesMap g d z
    have hbound : C.d ((d : ℤ) + 1) d (g'.f ((d : ℤ) + 1) cj) = C.iCycles d w := by
      apply universalChain_injective n L d
      change f.f d _ = f.f d _
      have hcb : f.f ((d : ℤ) + 1) (g'.f ((d : ℤ) + 1) cj) = c :=
        (congrArg (fun a => a.f ((d : ℤ) + 1) cj) hg').trans hcj
      rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hcb, hc]
      change B.iCycles d (cyclesMap (ordinaryChains.map (universalMap n N)) d z) = _
      have hw := congrArg (fun a => a z) (cyclesMap_i g (d : ℤ))
      exact (congrArg (fun a => a z) (cyclesMap_i (ordinaryChains.map (universalMap n N)) (d : ℤ))).trans
        ((congrArg (fun a => a.f (d : ℤ) (A.iCycles d z)) hg).symm.trans
          (congrArg (f.f d) hw).symm)
    have hw := (P202.PoincareDuality.homologyπ_eq_zero_iff_boundary F₂ C d w).mpr ⟨_, hbound⟩
    haveI := ambientAdvanceHomology_isIso n d hNL hN
    apply (asIso (F.map (ambientAdvance n hNL))).toLinearEquiv.injective
    change homologyMap g d (A.homologyπ d z) = homologyMap g d 0
    rw [map_zero]
    exact (congrArg (fun a => a z) (homologyπ_naturality g (d : ℤ))).trans hw
  have hsurj : Function.Surjective (F.map (universalMap n N)) := by
    intro x
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (B.homologyπ d)).mp inferInstance x
    obtain ⟨j, w, hw⟩ := cycles_in_finiteThom n d z
    let L := max N j
    let hNL : N ≤ L := le_max_left _ _
    let hjL : j ≤ L := le_max_right _ _
    haveI := ambientAdvanceHomology_isIso n d hNL hN
    let y := (ordinaryChains.obj (T n j).space).homologyπ d w
    obtain ⟨a, ha⟩ := (asIso (F.map (ambientAdvance n hNL))).toLinearEquiv.surjective
      (F.map (ambientAdvance n hjL) y)
    refine ⟨a, (universalMap_comp_homology n d hNL a).symm.trans ?_⟩
    change F.map (ambientAdvance n hNL) a = _ at ha
    rw [ha]
    refine (universalMap_comp_homology n d hjL y).trans ?_
    exact (congrArg (fun f => f w) (homologyπ_naturality (ordinaryChains.map (universalMap n j)) (d : ℤ))).trans
      (congrArg (B.homologyπ d) hw)
  haveI : Mono (F.map (universalMap n N)) := (ModuleCat.mono_iff_injective _).mpr hinj
  haveI : Epi (F.map (universalMap n N)) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

open P202.Homology.CellularDegrees.PositiveComparison
  (reducedToOrdinary reducedToOrdinary_homology_isIso reducedToOrdinary_homology_natural)

private theorem reducedHomology_isIso_of_positive {X Y : BasedSpace.{0}}
    (f : X.space ⟶ Y.space) (d : ℕ) (hd : 0 < d)
    [IsIso ((ordinaryHomology d).map f)] :
    IsIso ((Homology.Specs.reducedHomologyFunctor F₂ d).map f) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let ℓ : ℤ := ((d + 1 : ℕ) : ℤ)
  let u := homologyMap (reducedToOrdinary F₂ F₂ X.space) ℓ
  let v := homologyMap (reducedToOrdinary F₂ F₂ Y.space) ℓ
  let g := (P202Specs.SingularChains.homologyFunctor F₂ F₂ ℓ).map f
  let r := (P202Specs.SingularChains.reducedHomologyFunctor F₂ F₂ ℓ).map f
  have hu : IsIso u := reducedToOrdinary_homology_isIso F₂ F₂ X.space d
  have hv : IsIso v := reducedToOrdinary_homology_isIso F₂ F₂ Y.space d
  have hg : IsIso g := ‹IsIso ((ordinaryHomology (d + 1 : ℕ)).map f)›
  have h : r ≫ v = u ≫ g := reducedToOrdinary_homology_natural F₂ F₂ f ℓ
  have h' : IsIso (u ≫ g) :=
    ((@asIso _ _ _ _ u hu) ≪≫ (@asIso _ _ _ _ g hg)).isIso_hom
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ v r (u ≫ g) hv h' h

private theorem reducedPullback_bijective {X Y : BasedSpace.{0}} (f : BasedMap X Y) (d : ℤ)
    [IsIso ((Homology.Specs.reducedHomologyFunctor F₂ d).map (TopCat.ofHom f.hom))] :
    Function.Bijective (pullback F₂ d f) := by
  let F := Homology.Specs.reducedHomologyFunctor F₂ d
  let c := TopCat.ofHom f.hom
  let eH := (asIso (F.map c)).toLinearEquiv
  let e (Z : BasedSpace.{0}) := LinearEquiv.ofBijective (evaluation F₂ F₂ (reducedChains F₂ |>.obj Z.space) d)
    (P202.UniversalCoefficients.evaluation_bijective F₂ _ d)
  let φ := (e Y).trans (eH.dualMap.trans (e X).symm)
  have h (x : Reduced Y d) : pullback F₂ d f x = φ x := by
    apply (e X).injective
    ext z
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      ((reducedChains F₂).map c) LinearMap.id d x z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    change e X (pullback F₂ d f x) z = e Y x (eH z) at h
    rw [h]
    change _ = e X ((e X).symm _) z
    exact (congrArg (fun g => g z) ((e X).apply_symm_apply (eH.dualMap (e Y x)))).symm
  exact ⟨fun x y hxy => φ.injective ((h x).symm.trans (hxy.trans (h y))),
    fun y => ⟨φ.symm y, (h _).trans (φ.apply_symm_apply y)⟩⟩

/-- The rankwise universal-to-finite cohomology comparison in positive degrees. -/
theorem finiteThomPullback_bijective (n N d : ℕ) (hd : 0 < d) (hN : d + 1 ≤ N) :
    Function.Bijective (pullback F₂ (d : ℤ) (finiteInclusion n N)) := by
  haveI := universalThomHomology_isIso n N d hN
  haveI : IsIso ((Homology.Specs.reducedHomologyFunctor F₂ d).map
      (TopCat.ofHom (finiteInclusion n N).hom)) :=
    reducedHomology_isIso_of_positive (X := T n N) (Y := thomStage n) (universalMap n N) d hd
  exact reducedPullback_bijective _ _

open P202Specs.SingularChains (reducedHomology)
open P202.SingularDegreeZero (reducedDegreeZero reducedPositiveIso sumKernel_subsingleton)
open P202Specs.SingularDegreeZero (componentSum)

/-- The reduced cohomology of a finite rank-n Thom space vanishes below the rank.
In degree zero, the quotient has only one path component. -/
theorem finiteThom_belowRank (n N d : ℕ) (hd : d < n) : Subsingleton (Reduced (T n N) d) := by
  have hz : Subsingleton (reducedHomology F₂ F₂ (T n N).space d) := by
    cases d with
    | zero =>
      letI : Subsingleton (HomotopyGroup.Pi 0 (T n N) (T n N).point) := MO.stageConnectivity n N 0 hd
      haveI : Subsingleton (ZerothHomotopy (T n N)) :=
        (HomotopyGroup.pi0EquivZerothHomotopy (x := (T n N).point)).symm.injective.subsingleton
      obtain ⟨e⟩ := reducedDegreeZero F₂ F₂ (T n N).space
      letI : Subsingleton (LinearMap.ker (componentSum F₂ F₂ (T n N).space)) :=
        sumKernel_subsingleton F₂ F₂ (ZerothHomotopy (T n N))
      exact e.injective.subsingleton
    | succ d =>
      obtain ⟨_, C, _, hCells, _⟩ := Grassmann.compatibleSchubertThomCW
      let B := basedThomCW n N (C n N)
      letI := SpaceCofibers.cwStructure B
      haveI : IsEmpty (P202.Cellular.Cell B.toBasedSpace (d + 1)) := by
        constructor
        intro a
        change PLift (d + 1 = 0) ⊕ @RelCWComplex.cell _ _ _ _ (C n N) (d + 1) at a
        rcases a with ha | a
        · exact Nat.succ_ne_zero _ ha.down
        · obtain ⟨e, _⟩ := hCells n N (d + 1)
          have := (e a).property
          omega
      have h := P202.Homology.EulerPoincare.singularZero B.toBasedSpace F₂ (d + 1)
      letI : Subsingleton (P202Specs.SingularChains.homology F₂ F₂ (T n N).space (d + 1 : ℕ)) :=
        ModuleCat.subsingleton_of_isZero h
      exact (reducedPositiveIso F₂ F₂ (T n N).space (d + 1) (Nat.succ_pos _)).toLinearEquiv.injective.subsingleton
  let e := LinearEquiv.ofBijective (evaluation F₂ F₂ ((reducedChains F₂).obj (T n N).space) d)
    (P202.UniversalCoefficients.evaluation_bijective F₂ _ _)
  letI : Subsingleton (((reducedChains F₂).obj (T n N).space).homology (d : ℤ)) := hz
  haveI : Subsingleton (Module.Dual F₂ (((reducedChains F₂).obj (T n N).space).homology (d : ℤ))) := by
    constructor
    intro f g
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  exact e.injective.subsingleton

private theorem directSum_reindex_bijective
    {I J : Type*} [DecidableEq I] [DecidableEq J] (A : I → Type*) (B : J → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module F₂ (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module F₂ (B j)]
    (f : I ↪ J) (e : ∀ i, A i ≃ₗ[F₂] B (f i))
    (hz : ∀ j, (∀ i, f i ≠ j) → Subsingleton (B j)) :
    Function.Bijective (DirectSum.toModule F₂ I (⨁ j, B j)
      (fun i => DirectSum.lof F₂ J B (f i) ∘ₗ (e i).toLinearMap)) := by
  classical
  let F : (⨁ i, A i) →ₗ[F₂] ⨁ j, B j :=
    DirectSum.toModule F₂ I _ (fun i => DirectSum.lof F₂ J B (f i) ∘ₗ (e i).toLinearMap)
  let b (j : J) : B j →ₗ[F₂] ⨁ i, A i :=
    if h : ∃ i, f i = j then
      h.choose_spec ▸ (DirectSum.lof F₂ I A h.choose ∘ₗ (e h.choose).symm.toLinearMap)
    else 0
  let G : (⨁ j, B j) →ₗ[F₂] ⨁ i, A i := DirectSum.toModule F₂ J _ b
  have hb (i : I) : b (f i) = DirectSum.lof F₂ I A i ∘ₗ (e i).symm.toLinearMap := by
    have hi : ∃ l, f l = f i := ⟨i, rfl⟩
    have hcast (j : I) (h : f j = f i) :
        (h ▸ (DirectSum.lof F₂ I A j ∘ₗ (e j).symm.toLinearMap) : B (f i) →ₗ[F₂] ⨁ i, A i) =
          DirectSum.lof F₂ I A i ∘ₗ (e i).symm.toLinearMap := by
      obtain rfl := f.injective h
      rfl
    simp only [b, dite_eq_left hi]
    exact hcast hi.choose hi.choose_spec
  have hGF : G.comp F = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change G (F (DirectSum.lof F₂ I A i x)) = DirectSum.lof F₂ I A i x
    simp only [F, G, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe, hb,
      LinearEquiv.symm_apply_apply]
  have hFG : F.comp G = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    change F (G (DirectSum.lof F₂ J B j x)) = DirectSum.lof F₂ J B j x
    by_cases h : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := h
      simp only [F, G, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe, hb,
        LinearEquiv.apply_symm_apply]
    · haveI := hz j (fun i hi => h ⟨i, hi⟩)
      rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  refine ⟨?_, fun y => ⟨G y, LinearMap.congr_fun hFG y⟩⟩
  intro x y h
  change F x = F y at h
  exact (LinearMap.congr_fun hGF x).symm.trans ((congrArg G h).trans (LinearMap.congr_fun hGF y))

private def shiftDiagonal (q n m : ℕ) : Diagonal q ↪ Diagonal (n + m + q) where
  toFun i := ⟨(n + i.val.1, m + i.val.2), by have := i.property; omega⟩
  inj' := by
    intro i j h
    have h₁ := congrArg (fun k : Diagonal (n + m + q) => k.val.1) h
    have h₂ := congrArg (fun k : Diagonal (n + m + q) => k.val.2) h
    apply Subtype.ext
    apply Prod.ext <;> simp only at * <;> omega

private theorem shiftDiagonal_range {q n m : ℕ} {j : Diagonal (n + m + q)}
    (h₁ : n ≤ j.val.1) (h₂ : m ≤ j.val.2) :
    ∃ i, shiftDiagonal q n m i = j := by
  have h := j.property
  refine ⟨⟨(j.val.1 - n, j.val.2 - m), by omega⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext <;> change _ + (_ - _) = _ <;> omega

private theorem degreeCast_bijective (X : BasedSpace.{0}) {p q : ℤ} (h : p = q) :
    Function.Bijective (degreeCast X h) := by
  subst q
  exact Function.bijective_id

private theorem tensorSubsingletonLeft {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module F₂ A] [Module F₂ B] [Subsingleton A] : Subsingleton (A ⊗[F₂] B) := by
  suffices h : (LinearMap.id : A ⊗[F₂] B →ₗ[F₂] A ⊗[F₂] B) = 0 from
    ⟨fun x y => (LinearMap.congr_fun h x).trans (LinearMap.congr_fun h y).symm⟩
  apply TensorProduct.ext'
  intro a b
  rw [Subsingleton.elim a 0, TensorProduct.zero_tmul, map_zero, map_zero]

private theorem tensorSubsingletonRight {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module F₂ A] [Module F₂ B] [Subsingleton B] : Subsingleton (A ⊗[F₂] B) := by
  haveI := tensorSubsingletonLeft (A := B) (B := A)
  exact (TensorProduct.comm F₂ A B).injective.subsingleton

/-- Once restrictions in the contributing degrees are bijective, the shifted
comparison is the finite Künneth isomorphism with zero summands removed. -/
private theorem comparison_bijective {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (q n m N L : ℕ)
    (he : Function.Bijective (finiteComparison e n m N L (n + m + q)))
    (hn : ∀ i : ℕ, i ≤ q → Function.Bijective (r.r n N i))
    (hm : ∀ i : ℕ, i ≤ q → Function.Bijective (r.r m L i)) :
    Function.Bijective (comparison r e q n m N L) := by
  classical
  let A := fun i : Diagonal q => Grade W i.val.1 ⊗[F₂] Grade W i.val.2
  let B := fun j : Diagonal (n + m + q) =>
    Reduced (T n N) j.val.1 ⊗[F₂] Reduced (T m L) j.val.2
  let f := shiftDiagonal q n m
  let g (k K : ℕ) (i : ℕ) (h : Function.Bijective (r.r k K i)) :
      Grade W i ≃ₗ[F₂] Reduced (T k K) (k + i : ℕ) :=
    LinearEquiv.ofBijective (degreeCast (T k K) (Nat.cast_add k i).symm ∘ₗ r.r k K i)
      ((degreeCast_bijective (T k K) (Nat.cast_add k i).symm).comp h)
  let E (i : Diagonal q) : A i ≃ₗ[F₂] B (f i) := TensorProduct.congr
    (g n N i.val.1 (hn i.val.1 (by have := i.property; omega)))
    (g m L i.val.2 (hm i.val.2 (by have := i.property; omega)))
  let C : TensorDegree W q →ₗ[F₂] FiniteTensorDegree n m N L (n + m + q) :=
    DirectSum.toModule F₂ _ _ fun i => DirectSum.lof F₂ _ B (f i) ∘ₗ (E i).toLinearMap
  have hC : Function.Bijective C := by
    refine directSum_reindex_bijective A B f E ?_
    intro j hj
    by_cases h₁ : n ≤ j.val.1
    · have h₂ : j.val.2 < m := by
        by_contra! hm
        obtain ⟨i, hi⟩ := shiftDiagonal_range h₁ hm
        exact hj i hi
      letI := finiteThom_belowRank m L j.val.2 h₂
      exact tensorSubsingletonRight
    · letI := finiteThom_belowRank n N j.val.1 (by omega)
      exact tensorSubsingletonLeft
  have hc : comparison r e q n m N L = (finiteComparison e n m N L (n + m + q)).comp C := by
    apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, comparison, finiteComparison, Specs.FiniteStages.finiteComparison, C, DirectSum.toModule_lof,
      TensorProduct.lift.tmul, TensorProduct.map_tmul]
    erw [DirectSum.toModule_lof]
    change _ = (degreeCast (StagePair n m N L) _)
      (TensorProduct.lift (e.cross n m N L (n + i.val.1) (m + i.val.2)) (E i (x ⊗ₜ[F₂] y)))
    rw [show E i (x ⊗ₜ[F₂] y) =
      g n N i.val.1 (hn _ (by have := i.property; omega)) x ⊗ₜ[F₂]
        g m L i.val.2 (hm _ (by have := i.property; omega)) y from
      TensorProduct.congr_tmul _ _ _ _]
    rw [TensorProduct.lift.tmul]
    rfl
  rw [hc]
  exact he.comp hC

/-- At positive ranks the evaluation maps can be followed by the finite
cohomology comparison in all degrees that enter a given tensor degree. -/
theorem stableComparison_bijective_of_evaluations {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (he : ∀ n m N L k, Function.Bijective (finiteComparison e n m N L k))
    (hW : ∀ (q : ℤ) (n : ℕ), q ≤ n →
      Function.Bijective (fun x => W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x)))
    (q n m N L : ℕ) (hn : q + 1 ≤ n) (hm : q + 1 ≤ m)
    (hN : n + q + 1 ≤ N) (hL : m + q + 1 ≤ L) :
    Function.Bijective (comparison r e q n m N L) := by
  have hrestrict (k K : ℕ) (hk : q + 1 ≤ k) (hK : k + q + 1 ≤ K)
      (i : ℕ) (hi : i ≤ q) : Function.Bijective (r.r k K i) := by
    have hf : r.finite k K = finiteInclusion k K :=
      BasedMap.ext (r.finite_eq k K)
    have hr : r.r k K i = restrictLinear W k K i := by
      ext x
      rw [r.evaluation, restrictLinear_apply, hf]
    rw [hr]
    have hp := finiteThomPullback_bijective k K (k + i) (by omega) (by omega)
    rw [Nat.cast_add] at hp
    exact hp.comp (hW i k (by omega))
  exact comparison_bijective r e q n m N L (he n m N L _) (hrestrict n N hn hN) (hrestrict m L hm hL)

/-- Enlarge the ranks first, and then enlarge the ambient dimensions. -/
theorem stableRange_of_evaluations {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (he : ∀ n m N L k, Function.Bijective (finiteComparison e n m N L k))
    (hW : ∀ (q : ℤ) (n : ℕ), q ≤ n →
      Function.Bijective (fun x => W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x))) :
    InStableRange r e := by
  intro q
  refine ⟨q + 1, fun n m hn hm => ⟨n + q + 1, m + q + 1, ?_⟩⟩
  intro N L hN hL
  exact stableComparison_bijective_of_evaluations r e he hW q n m N L hn hm hN hL

end JointGeometry.MOCoalgebra
