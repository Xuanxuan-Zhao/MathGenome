import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum_StableInvariance
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum_Suspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs
open JointGeometry.CellularSpectrum.Specs (inducedHomology)
open JointGeometry.StableChains.Specs (Chains chainsDiagramMap)
open JointGeometry.Homology.Specs (reducedChains)

universe u v

namespace JointGeometry.CellularSpectrum.StableInvariance

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private lemma isIso_colimMap_of_eventually_isIso {C : Type*} [Category C]
    [HasColimitsOfShape ℕ C] {F G : ℕ ⥤ C} (α : F ⟶ G) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (α.app n)) : IsIso (colimMap α) := by
  let T : ℕ ⥤ ℕ := (show Monotone (fun n : ℕ => n + N) from fun _ _ h => Nat.add_le_add_right h N).functor
  let L : ℕ ⥤ ℕ := (show Monotone (fun n : ℕ => n - N) from fun _ _ h => Nat.sub_le_sub_right h N).functor
  let adj : L ⊣ T := Adjunction.mkOfHomEquiv {
    homEquiv a b := {
      toFun f := homOfLE (show a ≤ b + N by have := leOfHom f; change a - N ≤ b at this; omega)
      invFun f := homOfLE (show a - N ≤ b by have := leOfHom f; change a ≤ b + N at this; omega)
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
    homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
    homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  let : T.Final := Functor.final_of_adjunction adj
  have : ∀ n, IsIso ((Functor.whiskerLeft T α).app n) := fun n =>
    h (n + N) (Nat.le_add_left N n)
  have : IsIso (Functor.whiskerLeft T α) := NatIso.isIso_of_isIso_app _
  have he : colimit.pre F T ≫ colimMap α =
      colimMap (Functor.whiskerLeft T α) ≫ colimit.pre G T := by
    apply colimit.hom_ext
    intro n
    simp
  have : IsIso (colimit.pre F T ≫ colimMap α) := he.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (colimit.pre F T) _

open JointGeometry.StableChains.Specs (regrade regradeMap)
open private signIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains

private def regradeWindowIso (R : Type v) [CommRing R] (n : ℕ)
    (K : Chains.{u,v} R) (a q b : ℤ) :
    (regrade R n K).sc' a q b ≅ K.sc' (a+n) (q+n) (b+n) :=
ShortComplex.isoMk (signIso R n (K.X (a+n))) (Iso.refl _) (signIso R n (K.X (b+n)))
      (by
        change (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (K.X (a+n))) ≫ K.d (a+n) (q+n) =
          (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • K.d (a+n) (q+n)) ≫ 𝟙 (K.X (q+n))
        rw [Preadditive.zsmul_comp, Category.id_comp, Category.comp_id])
      (by
        change 𝟙 _ ≫ K.d (q+n) (b+n) =
          (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • K.d (q+n) (b+n)) ≫
            (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (K.X (b+n)))
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id,
          ← mul_smul, ← Units.val_mul, Int.units_mul_self, Category.id_comp]
        simp)

/-- A regrading shifts the degree of a local quasi-isomorphism. The sign
isomorphisms on the outer terms compensate the signs on both differentials. -/
private lemma regrade_quasiIsoAt (R : Type v) [CommRing R] (n : ℕ)
    {A B : Chains.{u,v} R} (f : A ⟶ B) (q : ℤ) (h : QuasiIsoAt f (q + n)) :
    QuasiIsoAt (regradeMap R n f) q := by
  let a := q + 1
  let b := q - 1
  have ha : (ComplexShape.down ℤ).prev q = a :=
    (ComplexShape.down ℤ).prev_eq' rfl
  have hb : (ComplexShape.down ℤ).next q = b :=
    (ComplexShape.down ℤ).next_eq' (by change q - 1 + 1 = q; omega)
  have ha' : (ComplexShape.down ℤ).prev (q+n) = a+n :=
    (ComplexShape.down ℤ).prev_eq' (by change q + n + 1 = a + n; dsimp [a]; omega)
  have hb' : (ComplexShape.down ℤ).next (q+n) = b+n :=
    (ComplexShape.down ℤ).next_eq' (by change b + n + 1 = q + n; dsimp [b]; omega)
  let s (K : Chains.{u,v} R) := regradeWindowIso R n K a q b
  apply (quasiIsoAt_iff' _ _ _ _ ha hb).mpr
  have h' := (quasiIsoAt_iff' _ _ _ _ ha' hb').mp h
  let F := shortComplexFunctor' (ModuleCat.{max u v} R) (ComplexShape.down ℤ) a q b
  let G := shortComplexFunctor' (ModuleCat.{max u v} R) (ComplexShape.down ℤ) (a+n) (q+n) (b+n)
  refine (ShortComplex.quasiIso_iff_of_arrow_mk_iso
    (F.map (regradeMap R n f)) (G.map f) ?_).mpr h'
  exact Arrow.isoMk (s A) (s B) (by
    apply ShortComplex.hom_ext
    · symm
      change f.f (a+n) ≫ (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (B.X (a+n))) =
        (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (A.X (a+n))) ≫ f.f (a+n)
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
    · exact (Category.comp_id (f.f (q+n))).trans (Category.id_comp _).symm
    · symm
      change f.f (b+n) ≫ (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (B.X (b+n))) =
        (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (A.X (b+n))) ≫ f.f (b+n)
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp])

/-- The homology window of a regraded complex, with the identity in its middle term. -/
private def regradeSCIso (R : Type v) [CommRing R] (n : ℕ) (K : Chains.{u,v} R) (q : ℤ) :
    (regrade R n K).sc q ≅ K.sc (q+n) := by
  have h₁ : (ComplexShape.down ℤ).prev q = q+1 := (ComplexShape.down ℤ).prev_eq' rfl
  have h₂ : (ComplexShape.down ℤ).next q = q-1 :=
    (ComplexShape.down ℤ).next_eq' (by change q-1+1=q; omega)
  have h₃ : (ComplexShape.down ℤ).prev (q+n) = q+1+n :=
    (ComplexShape.down ℤ).prev_eq' (by change q+n+1=q+1+n; omega)
  have h₄ : (ComplexShape.down ℤ).next (q+n) = q-1+n :=
    (ComplexShape.down ℤ).next_eq' (by change q-1+n+1=q+n; omega)
  exact (regrade R n K).isoSc' _ _ _ h₁ h₂ ≪≫ regradeWindowIso R n K _ _ _ ≪≫
    (K.isoSc' _ _ _ h₃ h₄).symm

private abbrev regradeHIso (R : Type v) [CommRing R] (n : ℕ) (K : Chains.{u,v} R) (q : ℤ) :=
  ShortComplex.homologyMapIso (regradeSCIso R n K q)

private lemma regradeSCIso_middle (R : Type v) [CommRing R] (n : ℕ)
    (K : Chains.{u,v} R) (q : ℤ) :
    (regradeSCIso R n K q).hom.τ₂ = 𝟙 (K.X (q+n)) := by
  change (𝟙 (K.X (q+n)) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

private lemma regradeHIso_natural (R : Type v) [CommRing R] (n : ℕ)
    {K L : Chains.{u,v} R} (f : K ⟶ L) (q : ℤ) :
    homologyMap (regradeMap R n f) q ≫ (regradeHIso R n L q).hom =
      (regradeHIso R n K q).hom ≫ homologyMap f (q+n) := by
  apply (cancel_epi ((regrade R n K).homologyπ q)).mp
  let F := shortComplexFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℤ) q
  let G := shortComplexFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℤ) (q+n)
  change (F.obj (regrade R n K)).homologyπ ≫
      ShortComplex.homologyMap (F.map (regradeMap R n f)) ≫
      ShortComplex.homologyMap (regradeSCIso R n L q).hom =
    (F.obj (regrade R n K)).homologyπ ≫ ShortComplex.homologyMap (regradeSCIso R n K q).hom ≫
      ShortComplex.homologyMap (G.map f)
  simp only [ShortComplex.homologyπ_naturality_assoc, ShortComplex.homologyπ_naturality]
  simp only [← Category.assoc]
  apply congrArg (fun m => m ≫ (L.sc (q+n)).homologyπ)
  apply (cancel_mono ((G.obj L).iCycles)).mp
  have hF := ShortComplex.cyclesMap_i (F.map (regradeMap R n f))
  have hG := ShortComplex.cyclesMap_i (G.map f)
  have hK := ShortComplex.cyclesMap_i (regradeSCIso R n K q).hom
  have hL := ShortComplex.cyclesMap_i (regradeSCIso R n L q).hom
  change ((ShortComplex.cyclesMap (F.map (regradeMap R n f))) ≫
      ShortComplex.cyclesMap (regradeSCIso R n L q).hom) ≫ (G.obj L).iCycles =
    (ShortComplex.cyclesMap (regradeSCIso R n K q).hom ≫
      ShortComplex.cyclesMap (G.map f)) ≫ (G.obj L).iCycles
  rw [Category.assoc, Category.assoc, hG, ← Category.assoc _ (G.obj K).iCycles,
    hK, hL, ← Category.assoc _ (F.obj (regrade R n L)).iCycles, hF,
    regradeSCIso_middle, regradeSCIso_middle]
  change ((F.obj (regrade R n K)).iCycles ≫ f.f (q+n)) ≫ 𝟙 _ =
    ((F.obj (regrade R n K)).iCycles ≫ 𝟙 _) ≫ f.f (q+n)
  simp

section WeakEquivalence

open P202.Homology.CellularDegrees.PositiveComparison
open Opposite
open scoped Simplicial
open KTheoryFoundations.TopologyModelSpec (IsWeakEquivalence)
open P202Specs.SingularChains (degreeEmbedding finsuppFunctor)
open private mappingPathsSource mappingPathsTarget mappingPaths_factor mappingPathsRetract_source
  mappingPathsDeformation singularMappingPathsTarget_rlp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
open private simplicialHomotopyInverse_of_lifts
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private lemma ordinaryHomology_isIso_of_weakEquivalence (R : Type v) [CommRing R]
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsWeakEquivalence f.hom) (j : ℤ) :
    IsIso ((JointGeometry.Homology.Specs.homologyFunctor R j).map f) := by
  have hs : IsIso ((JointGeometry.Homology.Specs.homologyFunctor R j).map (mappingPathsSource f)) :=
    (P202.PrismHomotopy.homologyIso R R _ _ (mappingPathsRetract_source f)
      (mappingPathsDeformation f).symm j).1
  have ht : IsIso ((JointGeometry.Homology.Specs.homologyFunctor R j).map (mappingPathsTarget f)) := by
    let g := TopCat.toSSet.map (mappingPathsTarget f)
    obtain ⟨s, hs, ⟨H⟩⟩ := simplicialHomotopyInverse_of_lifts g (singularMappingPathsTarget_rlp f hf)
    let C := (SimplicialObject.whiskering _ _).obj (finsuppFunctor R R) ⋙
      AlgebraicTopology.alternatingFaceMapComplex _ ⋙ (degreeEmbedding 0).extendFunctor _
    let F := C ⋙ HomologicalComplex.homologyFunctor _ _ j
    have hh : F.map (𝟙 _) = F.map (g ≫ s) :=
      ((H.toSimplicialObjectHomotopy.whiskerRight (finsuppFunctor R R)).toChainHomotopy.extend
        (degreeEmbedding 0)).homologyMap_eq j
    change IsIso (F.map g)
    exact ⟨⟨F.map s,
      (F.map_comp g s).symm.trans (hh.symm.trans (F.map_id _)),
      (F.map_comp s g).symm.trans ((congrArg F.map hs).trans (F.map_id _))⟩⟩
  rw [← mappingPaths_factor f, Functor.map_comp]
  infer_instance

/-- The ordinary homology map of a levelwise weak equivalence is an
isomorphism. It suffices to compare positive homological dimensions on a
cofinal tail of the spectrum levels. -/
theorem inducedHomology_isIso_of_levelWeakEquivalence (R : Type v) [CommRing R]
    {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (f.level n).hom) (j : ℤ) :
    IsIso (inducedHomology R f j) := by
  unfold inducedHomology
  apply isIso_colimMap_of_eventually_isIso _ (1-j).toNat
  intro n hn
  let g := TopCat.ofHom (f.level n).hom
  have hw : IsWeakEquivalence g.hom :=
    (KTheoryFoundations.Topology.whiteheadCompatibility _).mpr (hf n)
  have ho := ordinaryHomology_isIso_of_weakEquivalence R g hw (j+n)
  let l := (j + n - 1).toNat
  have hl : ((l+1 : ℕ) : ℤ) = j+n := by dsimp [l]; omega
  have h₁ : IsIso (homologyMap (reducedToOrdinary R R (E.stage n).space) (j+n)) := by
    rw [← hl]
    exact reducedToOrdinary_homology_isIso R R _ l
  have h₂ : IsIso (homologyMap (reducedToOrdinary R R (F.stage n).space) (j+n)) := by
    rw [← hl]
    exact reducedToOrdinary_homology_isIso R R _ l
  have eq := reducedToOrdinary_homology_natural R R g (j+n)
  have : IsIso ((JointGeometry.Homology.Specs.reducedHomologyFunctor R (j+n)).map g ≫
      homologyMap (reducedToOrdinary R R (F.stage n).space) (j+n)) := eq.symm ▸ inferInstance
  have hr := IsIso.of_isIso_comp_right ((JointGeometry.Homology.Specs.reducedHomologyFunctor R (j+n)).map g)
    (homologyMap (reducedToOrdinary R R (F.stage n).space) (j+n))
  have hg : QuasiIsoAt ((reducedChains R).map g) (j+n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mpr hr
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (regrade_quasiIsoAt R n _ j hg)

/-- The stable-invariance conclusion for the Ω models. The comparison of
the homology of a spectrum and its spectrification is a separate step. -/
theorem inducedHomology_isIso_of_omegaStableEquivalence (R : Type v) [CommRing R]
    {E F : Spectrum.{u}} (f : E ⟶ F)
    (hE : JointGeometry.CWReplacement.Specs.IsOmegaSpectrum E)
    (hF : JointGeometry.CWReplacement.Specs.IsOmegaSpectrum F)
    (hf : stableEquivalence f) (j : ℤ) : IsIso (inducedHomology R f j) :=
  inducedHomology_isIso_of_levelWeakEquivalence R f
    (JointGeometry.StableModels.omegaLevel_weakEquivalence f hE hF hf) j

end WeakEquivalence

section LoopShift

open scoped unitInterval
open JointGeometry.StableChains.Specs (chainsDiagram stageChains stageTransition structureCylinder)
open JointGeometry.CWReplacement.Specs (loops asPath loopShift loopShiftUnit)
open JointGeometry.CellularSpectrum.Suspension.Specs (basedArrow cylinder)
open P202.PrismHomotopy
open private stagePrism_natural from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableChains

/-- If the arrows between the rows interleave their two successor maps,
the map on sequential colimits has an explicit inverse. -/
private lemma isIso_colimMap_of_interleave {C : Type*} [Category C]
    [HasColimitsOfShape ℕ C] {A B : ℕ ⥤ C} (α : A ⟶ B)
    (β : ∀ n : ℕ, B.obj n ⟶ A.obj (n + 1))
    (hA : ∀ n : ℕ, α.app n ≫ β n = A.map (homOfLE (n.le_add_right 1)))
    (hB : ∀ n : ℕ, β n ≫ α.app (n + 1) = B.map (homOfLE (n.le_add_right 1))) :
    IsIso (colimMap α) := by
  let c : Cocone B :=
    ⟨colimit A, NatTrans.ofSequence (fun n => β n ≫ colimit.ι A (n + 1)) fun n => by
      dsimp
      rw [Category.comp_id, ← hB n, Category.assoc, ← Category.assoc (α.app (n + 1)),
        hA, colimit.w]⟩
  refine ⟨⟨colimit.desc B c, ?_, ?_⟩⟩
  · apply colimit.hom_ext
    intro n
    rw [ι_colimMap_assoc, colimit.ι_desc, Category.comp_id]
    change α.app n ≫ β n ≫ colimit.ι A (n + 1) = _
    rw [← Category.assoc, hA, colimit.w]
  · apply colimit.hom_ext
    intro n
    rw [colimit.ι_desc_assoc, Category.comp_id]
    change (β n ≫ colimit.ι A (n + 1)) ≫ colimMap α = _
    rw [Category.assoc, ι_colimMap, ← Category.assoc, hB, colimit.w]

private def singleEdge {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y) :
    Spectrum.{u} where
  stage | 0 => X | _ + 1 => Y
  structureMap | 0 => f | _ + 1 => BasedMap.const _ _

private def singleEdgeMap {X Y X' Y' : BasedSpace.{u}}
    {f : BasedMap (suspension X) Y} {g : BasedMap (suspension X') Y'}
    (a : BasedMap X X') (b : BasedMap Y Y')
    (h : ∀ (s : I) (x : X), b (f (suspMk X s x)) = g (suspMk X' s (a x))) :
    singleEdge f ⟶ singleEdge g where
  level | 0 => a | _ + 1 => b
  commute | 0 => h | _ + 1 => fun _ _ => b.point_eq

variable (R : Type v) [CommRing R]

private lemma prism_natural {X Y X' Y' : BasedSpace.{u}}
    {f : BasedMap (suspension X) Y} {g : BasedMap (suspension X') Y'}
    (a : BasedMap X X') (b : BasedMap Y Y')
    (h : ∀ (s : I) (x : X), b (f (suspMk X s x)) = g (suspMk X' s (a x)))
    (i j : ℤ) :
    ((reducedChains R).map (basedArrow a)).f i ≫
        (reducedPrism R R (cylinder g)).hom i j =
      (reducedPrism R R (cylinder f)).hom i j ≫
        ((reducedChains R).map (basedArrow b)).f j :=
  stagePrism_natural R (singleEdgeMap a b h) 0 i j

private def evaluationMap (X : BasedSpace.{u}) : BasedMap (suspension (loops X)) X :=
  suspDesc ⟨fun p => asPath p.2 p.1, (show Continuous (fun p : Path X.point X.point × I => p.1 p.2) from
    continuous_eval).comp continuous_swap⟩ <| by
    rintro ⟨t, x⟩ (ht | ht | hx)
    · change t = 0 at ht
      exact ht.symm ▸ (asPath x).source
    · change t = 1 at ht
      exact ht.symm ▸ (asPath x).target
    · change x = (loops X).point at hx
      subst x
      rfl

@[simp] private lemma evaluationMap_mk (X : BasedSpace.{u}) (t : I) (p : loops X) :
    evaluationMap X (suspMk (loops X) t p) = asPath p t := by
  unfold evaluationMap
  rw [suspDesc_mk]
  rfl

/-- The positive evaluation cylinder on loop chains, placed between the
two adjacent regraded chain complexes. -/
private def evaluationTransition (E : Spectrum.{u}) (n : ℕ) :
    regrade R n (stageChains R (loopShift E) n) ⟶
      regrade R (n + 1) (stageChains R E (n + 1)) where
  f i := (reducedPrism R R (cylinder (evaluationMap (E.stage (n + 1))))).hom
    (i + n) (i + (n + 1 : ℕ))
  comm' i j hij := by
    let P := reducedPrism R R (cylinder (evaluationMap (E.stage (n + 1))))
    have h := P.comm (i + n)
    change j + 1 = i at hij
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (i+n) (j+n) from
          show j + n + 1 = i + n by omega),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+(n+1 : ℕ)) (i+n) from
          show i + n + 1 = i + (n+1 : ℕ) by omega)] at h
    have hz : P.hom (i+n) (i+(n+1 : ℕ)) ≫
        (stageChains R E (n+1)).d (i+(n+1 : ℕ)) (i+n) =
        -((stageChains R (loopShift E) n).d (i+n) (j+n) ≫ P.hom (j+n) (i+n)) := by
      apply eq_neg_of_add_eq_zero_right
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    change P.hom (i+n) (i+(n+1 : ℕ)) ≫
      (((Int.negOnePow ((n+1 : ℕ) : ℤ) : ℤˣ) : ℤ) • (stageChains R E (n+1)).d _ _) =
      (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • (stageChains R (loopShift E) n).d _ _) ≫ P.hom _ _
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      show j + ((n+1 : ℕ) : ℤ) = i + (n : ℤ) by omega, hz,
      Int.natCast_succ, Int.negOnePow_succ]
    simp

private lemma loopShiftUnit_comp_evaluation (E : Spectrum.{u}) (n : ℕ) :
    (chainsDiagramMap R (loopShiftUnit E)).app n ≫ evaluationTransition R E n =
      stageTransition R E n := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact (prism_natural R ((loopShiftUnit E).level n) (BasedMap.id _) (fun t x => by
      change E.structureMap n (suspMk _ t x) =
        evaluationMap _ (suspMk _ t ((loopShiftUnit E).level n x))
      rw [evaluationMap_mk]
      rfl)
    (i + n) (i + (n + 1 : ℕ))).trans (by simp [basedArrow, BasedMap.id]; rfl)

private lemma evaluation_comp_loopShiftUnit (E : Spectrum.{u}) (n : ℕ) :
    evaluationTransition R E n ≫ (chainsDiagramMap R (loopShiftUnit E)).app (n + 1) =
      stageTransition R (loopShift E) n := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact (prism_natural R (BasedMap.id _) ((loopShiftUnit E).level (n + 1)) (fun t x => by
      change (loopShiftUnit E).level (n + 1) (evaluationMap _ (suspMk _ t x)) =
        (loopShift E).structureMap n (suspMk _ t x)
      rw [evaluationMap_mk]
      rfl)
    (i + n) (i + (n + 1 : ℕ))).symm.trans (by simp [basedArrow, BasedMap.id]; rfl)

/-- Loop shifting preserves the specified stable homology on the unit. -/
theorem inducedHomology_isIso_of_loopShiftUnit (E : Spectrum.{u}) (q : ℤ) :
    IsIso (inducedHomology R (loopShiftUnit E) q) := by
  unfold inducedHomology
  let H := homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℤ) q
  apply isIso_colimMap_of_interleave _ (fun n => H.map (evaluationTransition R E n))
  · intro n
    change H.map ((chainsDiagramMap R (loopShiftUnit E)).app n) ≫ _ =
      H.map ((chainsDiagram R E).map _)
    rw [← H.map_comp, loopShiftUnit_comp_evaluation]
    exact congrArg H.map (Functor.ofSequence_map_homOfLE_succ (stageTransition R E) n).symm
  · intro n
    change H.map (evaluationTransition R E n) ≫
      H.map ((chainsDiagramMap R (loopShiftUnit E)).app (n + 1)) =
      H.map ((chainsDiagram R (loopShift E)).map _)
    rw [← H.map_comp, evaluation_comp_loopShiftUnit]
    exact congrArg H.map
      (Functor.ofSequence_map_homOfLE_succ (stageTransition R (loopShift E)) n).symm

end LoopShift

section SpectrificationReduction

open JointGeometry.StableChains.Specs (homology)
open JointGeometry.CWReplacement.Specs (HasCWStructure)
open JointGeometry.CWReplacement (telescopeUnit telescopeSpectrum
  telescopeSpectrumMap telescopeUnit_naturality telescopeUnit_stableEquivalence)
open Topology

private def convenientOfCW (E : Spectrum.{u}) (hE : HasCWStructure E) :
    ConvenientSpectrum.{u} :=
  ⟨E, by
    obtain ⟨X, e, _, _, _⟩ := hE
    intro n
    let := (basedCW_isCGWH (X n)).1
    let := (X n).hausdorff
    let : T2Space (E.stage n) := (e n).symm.isEmbedding.t2Space
    exact ⟨uCompactlyGeneratedSpace_of_coinduced (e n).continuous
      (e n).isQuotientMap.eq_coinduced, weakHausdorff_of_t2⟩⟩

set_option maxHeartbeats 800000 in
private lemma inducedHomology_comp (R : Type v) [CommRing R]
    {E F G : Spectrum.{u}} (f : E ⟶ F) (g : F ⟶ G) (q : ℤ) :
    inducedHomology R (f ≫ g) q = inducedHomology R f q ≫ inducedHomology R g q := by
  have h : chainsDiagramMap R (f ≫ g) = chainsDiagramMap R f ≫ chainsDiagramMap R g := by
    apply NatTrans.ext
    funext n
    apply HomologicalComplex.Hom.ext
    funext i
    change (((reducedChains R).map
      (TopCat.ofHom ((f ≫ g).level n).hom)).f (i + n)) = _
    have hfg : TopCat.ofHom ((f ≫ g).level n).hom =
        TopCat.ofHom (f.level n).hom ≫ TopCat.ofHom (g.level n).hom := rfl
    rw [hfg, Functor.map_comp]
    rfl
  unfold inducedHomology
  rw [h, Functor.whiskerRight_comp]
  exact (colim : (ℕ ⥤ ModuleCat.{max u v} R) ⥤ _).map_comp _ _

private lemma telescopeSpectrumMap_stable {E F : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (hf : stableEquivalence f.hom) : stableEquivalence (telescopeSpectrumMap f.hom) := by
  intro j
  let P := stablePiFunctor j
  have : IsIso (P.map f.hom) := hf j
  have : IsIso (P.map (telescopeUnit E)) := telescopeUnit_stableEquivalence E j
  have : IsIso (P.map (telescopeUnit F)) := telescopeUnit_stableEquivalence F j
  have h : P.map (telescopeUnit E) ≫ P.map (telescopeSpectrumMap f.hom) =
      P.map f.hom ≫ P.map (telescopeUnit F) := by
    rw [← P.map_comp, ← P.map_comp, telescopeUnit_naturality]
  have : IsIso (P.map (telescopeUnit E) ≫ P.map (telescopeSpectrumMap f.hom)) :=
    h.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (P.map (telescopeUnit E))
    (P.map (telescopeSpectrumMap f.hom))

/-- Comparing the homology of the telescope unit suffices for the original
invariance statement, via naturality and the levelwise Ω-spectrum comparison. -/
theorem stableInvariance_of_telescopeComparison
    (hunit : ∀ (R : Type v) [CommRing R] (E : ConvenientSpectrum.{u}) (q : ℤ),
      IsIso (inducedHomology R (telescopeUnit E) q)) : Specs.stableInvariance.{u,v} := by
  intro R _ E F f hE hF _ _ hf q
  let e := convenientOfCW E hE
  let g := convenientOfCW F hF
  let f' : e ⟶ g := ⟨f⟩
  let Qf := telescopeSpectrumMap f
  have hQ : stableEquivalence Qf := telescopeSpectrumMap_stable f' hf
  have : IsIso (inducedHomology R Qf q) :=
    inducedHomology_isIso_of_omegaStableEquivalence R Qf
      (JointGeometry.CWReplacement.OmegaAdjoints.telescopeSpectrum_isOmega e)
      (JointGeometry.CWReplacement.OmegaAdjoints.telescopeSpectrum_isOmega g) hQ q
  have : IsIso (inducedHomology R (telescopeUnit e) q) := hunit R e q
  have : IsIso (inducedHomology R (telescopeUnit g) q) := hunit R g q
  have h : inducedHomology R (telescopeUnit e) q ≫ inducedHomology R Qf q =
      inducedHomology R f q ≫ inducedHomology R (telescopeUnit g) q := by
    rw [← inducedHomology_comp, ← inducedHomology_comp]
    exact congrArg (fun m => inducedHomology R m q) (telescopeUnit_naturality f')
  have : IsIso (inducedHomology R f q ≫ inducedHomology R (telescopeUnit g) q) :=
    h ▸ inferInstance
  exact IsIso.of_isIso_comp_right (inducedHomology R f q)
    (inducedHomology R (telescopeUnit g) q)

end SpectrificationReduction

section TelescopeTails

open Set Topology
open scoped unitInterval
open JointGeometry.CWReplacement.Specs (rawTelescope)
open JointGeometry.CWReplacement.LoopTelescopeModel
open JointGeometry.CWReplacement (rawTelescope_compact_bounded rawTelescopeFirstStage_closedEmbedding)

private structure BasedTower where
  stage : ℕ → BasedSpace.{u}
  step : ∀ k, BasedMap (stage k) (stage (k + 1))

private def BasedTower.tail (T : BasedTower.{u}) : BasedTower.{u} :=
  ⟨tailStages T.stage, tailStep T.step⟩

private def BasedTower.tails (T : BasedTower.{u}) : ℕ → BasedTower.{u}
  | 0 => T
  | n + 1 => (T.tails n).tail

private abbrev BasedTower.raw (T : BasedTower.{u}) : BasedSpace.{u} :=
  rawTelescope T.stage T.step

private def BasedTower.vertices (T : BasedTower.{u}) : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun n => ((T.tails n).stage 0).space)
    (fun n => Suspension.Specs.basedArrow ((T.tails n).step 0))

private def BasedTower.rawTails (T : BasedTower.{u}) : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun n => (T.tails n).raw.space)
    (fun n => Suspension.Specs.basedArrow (rawTelescopeTailRetraction (T.tails n).step))

private def BasedTower.includeFirst (T : BasedTower.{u}) : T.vertices ⟶ T.rawTails :=
  NatTrans.ofSequence (fun n => TopCat.ofHom (rawTelescopeStage (T.tails n).step 0))
    (fun n => by
      simp only [BasedTower.vertices, BasedTower.rawTails, Functor.ofSequence_map_homOfLE_succ]
      rfl)

private def BasedTower.IsT1 (T : BasedTower.{u}) : Prop := ∀ k, T1Space (T.stage k)

private lemma BasedTower.tail_isT1 {T : BasedTower.{u}} (h : T.IsT1) : T.tail.IsT1 :=
  fun k => h (k + 1)

private lemma BasedTower.tails_isT1 {T : BasedTower.{u}} (h : T.IsT1) (n : ℕ) :
    (T.tails n).IsT1 := by
  induction n with
  | zero => exact h
  | succ n ih => exact BasedTower.tail_isT1 ih

private lemma BasedTower.includeFirst_embedding (T : BasedTower.{u}) (h : T.IsT1) (n : ℕ) :
    IsEmbedding (T.includeFirst.app n).hom := by
  let : ∀ k, T1Space ((T.tails n).stage k) := T.tails_isT1 h n
  exact (rawTelescopeFirstStage_closedEmbedding (a := (T.tails n).step)).isEmbedding

/-- A bounded union of strips is carried into the first vertex space after
enough successive tail retractions. -/
private lemma BasedTower.retract_bounded (T : BasedTower.{u}) (N n : ℕ)
    {K : Set (T.tails n).raw}
    (hK : K ⊆ ⋃ k ≤ N, range (rawTelescopeStrip (T.tails n).step k)) :
    ∃ (m : ℕ) (f : n ⟶ m),
      ∀ p ∈ K, T.rawTails.map f p ∈ range (T.includeFirst.app m).hom := by
  have step_map (n : ℕ) :
      T.rawTails.map (homOfLE (n.le_add_right 1)) =
        Suspension.Specs.basedArrow (rawTelescopeTailRetraction (T.tails n).step) :=
    Functor.ofSequence_map_homOfLE_succ _ n
  induction N generalizing n with
  | zero =>
    refine ⟨n + 1, homOfLE (n.le_add_right 1), fun p hp => ?_⟩
    obtain ⟨k, hk, ⟨s, x⟩, rfl⟩ := mem_iUnion₂.mp (hK hp)
    obtain rfl := Nat.eq_zero_of_le_zero hk
    rw [step_map]
    exact ⟨(T.tails n).step 0 x, rfl⟩
  | succ N ih =>
    let f := homOfLE (n.le_add_right 1)
    let K' : Set (T.tails (n + 1)).raw := T.rawTails.map f '' K
    have hK' : K' ⊆ ⋃ k ≤ N, range (rawTelescopeStrip (T.tails (n + 1)).step k) := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨k, hk, ⟨s, x⟩, rfl⟩ := mem_iUnion₂.mp (hK hp)
      change T.rawTails.map (homOfLE (n.le_add_right 1)) _ ∈ _
      rw [step_map]
      cases k with
      | zero =>
        exact mem_iUnion₂.mpr ⟨0, Nat.zero_le _, (0, (T.tails n).step 0 x), rfl⟩
      | succ k =>
        exact mem_iUnion₂.mpr ⟨k, Nat.le_of_succ_le_succ hk, (s, x), rfl⟩
    obtain ⟨m, g, hg⟩ := ih (n + 1) hK'
    exact ⟨m, f ≫ g, fun p hp => by simpa [Functor.map_comp] using hg _ (mem_image_of_mem _ hp)⟩

private lemma BasedTower.retract_compact (T : BasedTower.{u}) (hT : T.IsT1)
    (n : ℕ) {K : Set (T.tails n).raw} (hK : IsCompact K) :
    ∃ (m : ℕ) (f : n ⟶ m),
      ∀ p ∈ K, T.rawTails.map f p ∈ range (T.includeFirst.app m).hom := by
  let : ∀ k, T1Space ((T.tails n).stage k) := T.tails_isT1 hT n
  obtain ⟨N, hN⟩ := rawTelescope_compact_bounded (a := (T.tails n).step) hK
  exact T.retract_bounded N n hN

end TelescopeTails

section HomologyRepresentatives

open CategoryTheory.ConcreteCategory

variable {R : Type v} [CommRing R]

private lemma homologyπ_eq_zero_iff (K : Chains.{u,v} R) (q : ℤ) (x : K.cycles q) :
    K.homologyπ q x = 0 ↔ ∃ w : K.X (q+1), K.d (q+1) q w = K.iCycles q x := by
  have hp := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (K.homology_π_ι q)) x
  change K.homologyι q (K.homologyπ q x) = K.pOpcycles q (K.iCycles q x) at hp
  have hi := (ModuleCat.mono_iff_injective (K.homologyι q)).mp inferInstance
  rw [← hi.eq_iff, map_zero, hp]
  change (K.sc q).pOpcycles ((K.sc q).iCycles x) = 0 ↔ _
  rw [ShortComplex.moduleCat_pOpcycles_eq_zero_iff]
  have hprev : (ComplexShape.down ℤ).prev q = q+1 := by simp
  change (∃ w, K.d _ q w = K.iCycles q x) ↔ _
  rw [hprev]

private lemma homology_cocone_lifts {A B : ℕ ⥤ Chains.{u,v} R} (α : A ⟶ B) (q : ℤ)
    (hinj : ∀ n, Function.Injective ((α.app n).f (q-1)))
    (hlift : ∀ n (z : (B.obj n).X q), ∃ (m : ℕ) (f : n ⟶ m) (w : (A.obj m).X q),
      (α.app m).f q w = (B.map f).f q z)
    (n : ℕ) (x : (B.obj n).homology q) :
    ∃ (m : ℕ) (f : n ⟶ m) (y : (A.obj m).homology q),
      homologyMap (α.app m) q y = homologyMap (B.map f) q x := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective ((B.obj n).homologyπ q)).mp
    inferInstance x
  obtain ⟨m, f, w, hw⟩ := hlift n ((B.obj n).iCycles q x)
  let z := cyclesMap (B.map f) q x
  have hz : (B.obj m).iCycles q z = (B.map f).f q ((B.obj n).iCycles q x) :=
    congr_hom (cyclesMap_i (φ := B.map f) (i := q)) x
  have hw' : (A.obj m).d q (q-1) w = 0 := by
    apply hinj m
    rw [map_zero]
    have hc := congr_hom ((α.app m).comm q (q-1)) w
    change (B.obj m).d q (q-1) ((α.app m).f q w) =
      (α.app m).f (q-1) ((A.obj m).d q (q-1) w) at hc
    rw [← hc, hw, ← hz]
    exact congr_hom ((B.obj m).iCycles_d q (q-1)) z
  let w' := (A.obj m).cyclesMk w (q-1) (by simp) hw'
  have he : cyclesMap (α.app m) q w' = z := by
    apply (ModuleCat.mono_iff_injective ((B.obj m).iCycles q)).mp inferInstance
    rw [hz]
    exact (congr_hom (cyclesMap_i (φ := α.app m) (i := q)) w').trans (by
      change (α.app m).f q ((A.obj m).iCycles q w') = _
      have hi : (A.obj m).iCycles q w' = w :=
        i_cyclesMk (A.obj m) w (q-1) (by simp) hw'
      exact (congrArg ((α.app m).f q) hi).trans hw)
  refine ⟨m, f, (A.obj m).homologyπ q w', ?_⟩
  exact (congr_hom (homologyπ_naturality (φ := α.app m) (i := q)) w').trans
    ((congrArg ((B.obj m).homologyπ q) he).trans
      (congr_hom (homologyπ_naturality (φ := B.map f) (i := q)) x).symm)

private lemma homology_cocone_kills {A B : ℕ ⥤ Chains.{u,v} R} (α : A ⟶ B) (q : ℤ)
    (hinj : ∀ n, Function.Injective ((α.app n).f q))
    (hlift : ∀ n (z : (B.obj n).X (q+1)), ∃ (m : ℕ) (f : n ⟶ m) (w : (A.obj m).X (q+1)),
      (α.app m).f (q+1) w = (B.map f).f (q+1) z)
    (n : ℕ) (x : (A.obj n).homology q) (hx : homologyMap (α.app n) q x = 0) :
    ∃ (m : ℕ) (f : n ⟶ m), homologyMap (A.map f) q x = 0 := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective ((A.obj n).homologyπ q)).mp inferInstance x
  have h₀ : (B.obj n).homologyπ q (cyclesMap (α.app n) q x) = 0 :=
    (congr_hom (homologyπ_naturality (φ := α.app n) (i := q)) x).symm.trans hx
  obtain ⟨z, hz⟩ := (homologyπ_eq_zero_iff (B.obj n) q _).mp h₀
  obtain ⟨m, f, w, hw⟩ := hlift n z
  refine ⟨m, f, (congr_hom (homologyπ_naturality (φ := A.map f) (i := q)) x).trans ?_⟩
  apply (homologyπ_eq_zero_iff (A.obj m) q _).mpr
  refine ⟨w, hinj m ?_⟩
  have hc := congr_hom ((α.app m).comm (q+1) q) w
  have hb := congr_hom ((B.map f).comm (q+1) q) z
  have hn := congr_hom (congrArg (fun a => a.f q) (α.naturality f)) ((A.obj n).iCycles q x)
  have hxA := congr_hom (cyclesMap_i (φ := A.map f) (i := q)) x
  have hxB := congr_hom (cyclesMap_i (φ := α.app n) (i := q)) x
  change (B.obj m).d _ _ ((α.app m).f _ w) = (α.app m).f _ ((A.obj m).d _ _ w) at hc
  change (B.obj m).d _ _ ((B.map f).f _ z) = (B.map f).f _ ((B.obj n).d _ _ z) at hb
  change (α.app m).f q ((A.map f).f q _) = (B.map f).f q ((α.app n).f q _) at hn
  change (A.obj m).iCycles q (cyclesMap (A.map f) q x) = (A.map f).f q _ at hxA
  change (B.obj n).iCycles q (cyclesMap (α.app n) q x) = (α.app n).f q _ at hxB
  change (α.app m).f q ((A.obj m).d _ _ w) =
    (α.app m).f q ((A.obj m).iCycles q (cyclesMap (A.map f) q x))
  rw [← hc, hw, hb, hz, hxB, hxA]
  exact hn.symm

end HomologyRepresentatives

section RawChainComparison

open Set Topology Opposite
open scoped Simplicial
open P202Specs.SingularChains (Simplex simplexEquiv reducedNonnegativeIso chainMap)
open JointGeometry.CellularSpectrum.Suspension.Specs (basedArrow)
open JointGeometry.CWReplacement.LoopTelescopeModel
open JointGeometry.CWReplacement (rawTelescope_compact_bounded)

variable (R : Type v) [CommRing R]

private def regradeFunctor (n : ℕ) : Chains.{u,v} R ⥤ Chains.{u,v} R where
  obj := regrade R n
  map := regradeMap R n
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma BasedTower.stageChain_injective (T : BasedTower.{u}) (hT : T.IsT1)
    (n : ℕ) (r : ℤ) :
    Function.Injective (((reducedChains R).map (T.includeFirst.app n)).f r) := by
  have h : Mono ((reducedChains R).map (T.includeFirst.app n)) :=
    JointGeometry.StableChains.Specs.reducedChains_map_mono R _
      (T.includeFirst_embedding hT n)
  let := h
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

private lemma BasedTower.lift_simplices (T : BasedTower.{u}) (hT : T.IsT1) (n j : ℕ)
    (s : Finset (Simplex (T.rawTails.obj n) j)) :
    ∃ (m : ℕ) (f : n ⟶ m),
      ∀ x ∈ s, ∃ y : Simplex (T.vertices.obj m) j,
        (TopCat.toSSet.map (T.includeFirst.app m)).app (op ⦋j⦌) y =
          (TopCat.toSSet.map (T.rawTails.map f)).app (op ⦋j⦌) x := by
  let K : Set (T.tails n).raw := ⋃ x ∈ s, range (simplexEquiv (T.rawTails.obj n) j x)
  have hK : IsCompact K := by
    apply s.finite_toSet.isCompact_biUnion
    exact fun x _ => isCompact_range (simplexEquiv _ _ x).continuous
  obtain ⟨m, f, hf⟩ := T.retract_compact hT n hK
  refine ⟨m, f, fun x hx => ?_⟩
  let g := (T.rawTails.map f).hom.comp (simplexEquiv (T.rawTails.obj n) j x)
  have hg (t : _) : g t ∈ range (T.includeFirst.app m).hom :=
    hf _ (mem_iUnion₂.mpr ⟨x, hx, mem_range_self t⟩)
  let b := (T.includeFirst.app m).hom
  let y : C(_, T.vertices.obj m) :=
    ⟨fun t => (hg t).choose, (T.includeFirst_embedding hT m).continuous_iff.mpr
      (g.continuous.congr fun t => (hg t).choose_spec.symm)⟩
  refine ⟨(simplexEquiv _ _).symm y, (simplexEquiv (T.rawTails.obj m) j).injective ?_⟩
  rw [P202.SingularChains.simplexEquiv_postcomp, P202.SingularChains.simplexEquiv_postcomp,
    Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun t => (hg t).choose_spec

set_option maxHeartbeats 1000000 in
private lemma BasedTower.lift_reducedChain (T : BasedTower.{u}) (hT : T.IsT1) (n j : ℕ)
    (z : ((reducedChains R).obj (T.rawTails.obj n)).X (j : ℤ)) :
    ∃ (m : ℕ) (f : n ⟶ m) (w : ((reducedChains R).obj (T.vertices.obj m)).X (j : ℤ)),
      ((reducedChains R).map (T.includeFirst.app m)).f (j : ℤ) w =
        ((reducedChains R).map (T.rawTails.map f)).f (j : ℤ) z := by
  let c : Simplex (T.rawTails.obj n) j →₀ R := (reducedNonnegativeIso R R (T.rawTails.obj n) j).hom z
  obtain ⟨m, f, hf⟩ := T.lift_simplices hT n j c.support
  classical
  let a := (TopCat.toSSet.map (T.includeFirst.app m)).app (op ⦋j⦌)
  let b := (TopCat.toSSet.map (T.rawTails.map f)).app (op ⦋j⦌)
  let w := ∑ x ∈ c.support.attach, Finsupp.single (hf x.val x.property).choose (c x.val)
  refine ⟨m, f, (reducedNonnegativeIso R R (T.vertices.obj m) j).inv w, ?_⟩
  apply (reducedNonnegativeIso R R (T.rawTails.obj m) j).toLinearEquiv.injective
  change ( _ ≫ (reducedNonnegativeIso R R (T.rawTails.obj m) j).hom) _ =
    ( _ ≫ (reducedNonnegativeIso R R (T.rawTails.obj m) j).hom) z
  rw [P202.GoodPairQuotient.reduced_map_degree, P202.GoodPairQuotient.reduced_map_degree]
  change (chainMap R R (T.includeFirst.app m)).f j
      ((reducedNonnegativeIso R R (T.vertices.obj m) j).hom
        ((reducedNonnegativeIso R R (T.vertices.obj m) j).inv w)) =
    (chainMap R R (T.rawTails.map f)).f j c
  have hwi : (reducedNonnegativeIso R R (T.vertices.obj m) j).hom
      ((reducedNonnegativeIso R R (T.vertices.obj m) j).inv w) = w :=
    ConcreteCategory.congr_hom (reducedNonnegativeIso R R (T.vertices.obj m) j).inv_hom_id w
  rw [hwi]
  change Finsupp.lmapDomain R R a w = Finsupp.lmapDomain R R b c
  dsimp only [w]
  rw [map_sum]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  calc
    _ = ∑ x ∈ c.support.attach, Finsupp.single (b x.val) (c x.val) :=
      Finset.sum_congr rfl fun x _ => by rw [show a (hf x.val x.property).choose = b x.val
        from (hf x.val x.property).choose_spec]
    _ = Finsupp.mapDomain b c :=
      Finset.sum_attach c.support (fun x => Finsupp.single (b x) (c x))

private lemma BasedTower.tail_homology_isIso (T : BasedTower.{u}) (n j : ℕ) (d : ℤ)
    (f : n ⟶ j) :
    IsIso (homologyMap ((reducedChains R).map (T.rawTails.map f)) d) := by
  have step (k : ℕ) : IsIso (homologyMap
      ((reducedChains R).map (T.rawTails.map (homOfLE (k.le_add_right 1)))) d) := by
    let a := (T.tails k).step
    change IsIso (homologyMap ((reducedChains R).map
      ((Functor.ofSequence (fun n => basedArrow
        (rawTelescopeTailRetraction (T.tails n).step))).map (homOfLE (k.le_add_right 1)))) d)
    rw [Functor.ofSequence_map_homOfLE_succ]
    have h₁ : TopCat.Homotopy (basedArrow (rawTelescopeTailRetraction a) ≫
        basedArrow (rawTelescopeTailInclusion a)) (𝟙 _) :=
      (rawTelescopeTailDeformation a).toHomotopy.symm
    have h₂ : basedArrow (rawTelescopeTailInclusion a) ≫
        basedArrow (rawTelescopeTailRetraction a) = 𝟙 _ :=
      congrArg basedArrow (rawTelescopeTailRetraction_inclusion (a := a))
    exact (P202.PrismHomotopy.homologyIso R R _ _ h₁ (h₂.symm ▸ TopCat.Homotopy.refl _) d).2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  induction k with
  | zero =>
    have he : f = 𝟙 n := Subsingleton.elim _ _
    subst f
    exact (show IsIso (( (T.rawTails ⋙ reducedChains R) ⋙
      homologyFunctor _ _ d).map (𝟙 n)) from Functor.map_isIso _ _)
  | succ k ih =>
    let g := homOfLE (show n ≤ n+k by omega)
    have h : f = g ≫ homOfLE ((n+k).le_add_right 1) := Subsingleton.elim _ _
    rw [h, Functor.map_comp, Functor.map_comp, homologyMap_comp]
    have := ih g
    have := step (n+k)
    infer_instance

end RawChainComparison

section TelescopeVertices

open Set Topology
open scoped unitInterval
open JointGeometry.CWReplacement.Specs (telescopeMk loopTower towerStages towerStep
  loopShiftUnit IsOmegaSpectrum)
open JointGeometry.CWReplacement.LoopTelescopeModel
open JointGeometry.CellularSpectrum.Suspension.Specs (basedArrow)
open JointGeometry.StableChains.Specs (chainsDiagram homology)
open JointGeometry.CWReplacement (towerStages_t1)

private def BasedTower.reindex (T : BasedTower.{u})
    (s : {f : ℕ → ℕ // ∀ k, f (k+1) = f k + 1}) : BasedTower.{u} where
  stage k := T.stage (s.val k)
  step k := (s.property k).symm ▸ T.step (s.val k)

private def BasedTower.suffix (T : BasedTower.{u}) (n : ℕ) : BasedTower.{u} :=
  T.reindex ⟨fun k => n + k, fun _ => rfl⟩

private lemma BasedTower.tail_suffix (T : BasedTower.{u}) (n : ℕ) :
    (T.suffix n).tail = T.suffix (n + 1) := by
  change T.reindex ⟨fun k => n + (k + 1), fun _ => rfl⟩ = _
  apply congrArg T.reindex
  apply Subtype.ext
  funext k
  change n + (k+1) = n+1+k
  omega

private lemma BasedTower.tails_eq_suffix (T : BasedTower.{u}) (n : ℕ) :
    T.tails n = T.suffix n := by
  induction n with
  | zero =>
    change T.reindex ⟨id, fun _ => rfl⟩ = _
    apply congrArg T.reindex
    apply Subtype.ext
    funext k
    simp
  | succ n ih =>
    change (T.tails n).tail = _
    rw [ih, BasedTower.tail_suffix]

private lemma BasedTower.vertexSpace_eq (T : BasedTower.{u}) (n : ℕ) :
    T.vertices.obj n = (T.stage n).space :=
  congrArg (fun W : BasedTower.{u} => (W.stage 0).space) (T.tails_eq_suffix n)

private def BasedTower.toRaw (T : BasedTower.{u}) : ∀ n, T.rawTails.obj n ⟶ T.raw.space
  | 0 => 𝟙 _
  | n + 1 => basedArrow (rawTelescopeTailInclusion (T.tails n).step) ≫ T.toRaw n

private lemma basedSpaceCast_heq {X Y : BasedSpace.{u}} (h : X = Y) (x : X) :
    HEq ((h ▸ x : Y)) x := by
  subst Y
  rfl

private lemma BasedTower.toRaw_strip (T : BasedTower.{u}) (n k : ℕ) (t : I)
    (x : (T.tails n).stage k) :
    T.toRaw n (rawTelescopeStrip (T.tails n).step k (t, x)) =
      rawTelescopeStrip T.step (n+k)
        (t, (congrArg (fun W : BasedTower.{u} => W.stage k) (T.tails_eq_suffix n)) ▸ x) := by
  have strip_congr {i j : ℕ} (h : i = j) {x : T.stage i} {y : T.stage j}
      (hxy : HEq x y) :
      rawTelescopeStrip T.step i (t, x) = rawTelescopeStrip T.step j (t, y) := by
    subst j
    rw [eq_of_heq hxy]
  induction n generalizing k with
  | zero =>
    change rawTelescopeStrip T.step k (t, x) = _
    exact strip_congr (Nat.zero_add k).symm (basedSpaceCast_heq _ _).symm
  | succ n ih =>
    change T.toRaw n (rawTelescopeStrip (T.tails n).step (k+1) (t, x)) = _
    rw [ih]
    exact strip_congr (by omega) ((basedSpaceCast_heq _ _).trans (basedSpaceCast_heq _ _).symm)

private lemma BasedTower.toRaw_first (T : BasedTower.{u}) (n : ℕ) :
    T.includeFirst.app n ≫ T.toRaw n =
      eqToHom (T.vertexSpace_eq n) ≫ TopCat.ofHom (rawTelescopeStage T.step n) := by
  ext x
  change T.toRaw n (rawTelescopeStrip (T.tails n).step 0 (0, x)) =
    rawTelescopeStrip T.step n (0, _)
  rw [T.toRaw_strip]
  have hcast {X Y : TopCat.{u}} (h : X = Y) (x : X) : HEq ((eqToHom h) x) x := by
    subst Y
    rfl
  congr 2
  exact eq_of_heq ((basedSpaceCast_heq _ _).trans (hcast (T.vertexSpace_eq n) x).symm)

private lemma BasedTower.rawTails_toRaw (T : BasedTower.{u}) (n : ℕ) (f : 0 ⟶ n) :
    T.toRaw n ≫ T.rawTails.map f = 𝟙 _ := by
  induction n with
  | zero =>
    change 𝟙 (T.rawTails.obj 0) ≫ T.rawTails.map f = _
    rw [show f = 𝟙 0 from Subsingleton.elim _ _, T.rawTails.map_id, Category.comp_id]
  | succ n ih =>
    let g : 0 ⟶ n := homOfLE (Nat.zero_le n)
    have hf : f = g ≫ homOfLE (n.le_add_right 1) := Subsingleton.elim _ _
    have hstep : T.rawTails.map (homOfLE (n.le_add_right 1)) =
        basedArrow (rawTelescopeTailRetraction (T.tails n).step) :=
      Functor.ofSequence_map_homOfLE_succ _ n
    rw [hf, Functor.map_comp, hstep]
    change (basedArrow (rawTelescopeTailInclusion (T.tails n).step) ≫ T.toRaw n) ≫ _ = _
    rw [Category.assoc, ← Category.assoc (T.toRaw n), ih g, Category.id_comp]
    exact congrArg basedArrow (rawTelescopeTailRetraction_inclusion (a := (T.tails n).step))

private def towerVertexDiagram (E : Spectrum.{u}) : ℕ ⥤ Spectrum.{u} :=
  Functor.ofSequence (fun k => loopShiftUnit (loopTower E k))

private def levelTower (E : Spectrum.{u}) (n : ℕ) : BasedTower.{u} :=
  ⟨towerStages E n, towerStep E n⟩

end TelescopeVertices

section VerticalComparison

open Set Topology
open JointGeometry.CellularSpectrum.Suspension.Specs (basedArrow)
open JointGeometry.CWReplacement.LoopTelescopeModel
open CategoryTheory.ConcreteCategory

variable (R : Type v) [CommRing R]

private def BasedTower.originalVertices (T : BasedTower.{u}) : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (fun k => basedArrow (T.step k))

private def BasedTower.vertexComparison (T : BasedTower.{u}) :
    T.vertices ⟶ T.originalVertices :=
  NatTrans.ofSequence (fun n => eqToHom (T.vertexSpace_eq n)) (fun n => by
    simp only [BasedTower.vertices, BasedTower.originalVertices, Functor.ofSequence_map_homOfLE_succ]
    have aux (W : BasedTower.{u}) (hW : W = T.suffix n) :
        basedArrow (W.step 0) ≫
          eqToHom (congrArg (fun U : BasedTower.{u} => (U.stage 1).space) hW) =
        eqToHom (congrArg (fun U : BasedTower.{u} => (U.stage 0).space) hW) ≫
          basedArrow (T.step n) := by
      subst W
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    exact aux _ (T.tails_eq_suffix n))

private def stagedChains (n : ℕ) : TopCat.{u} ⥤ Chains.{u,v} R :=
  reducedChains R ⋙ regradeFunctor R n

private lemma BasedTower.lift_stagedChain (T : BasedTower.{u}) (hT : T.IsT1)
    (n i : ℕ) (q : ℤ) (hq : 0 ≤ q + n)
    (z : ((stagedChains R n).obj (T.rawTails.obj i)).X q) :
    ∃ (m : ℕ) (f : i ⟶ m) (w : ((stagedChains R n).obj (T.vertices.obj m)).X q),
      ((stagedChains R n).map (T.includeFirst.app m)).f q w =
        ((stagedChains R n).map (T.rawTails.map f)).f q z := by
  revert z
  change ∀ z : ((reducedChains R).obj (T.rawTails.obj i)).X (q+n),
    ∃ (m : ℕ) (f : i ⟶ m) (w : ((reducedChains R).obj (T.vertices.obj m)).X (q+n)),
      ((reducedChains R).map (T.includeFirst.app m)).f (q+n) w =
        ((reducedChains R).map (T.rawTails.map f)).f (q+n) z
  rw [← Int.toNat_of_nonneg hq]
  exact T.lift_reducedChain R hT i _

private lemma BasedTower.vertex_surject (T : BasedTower.{u}) (hT : T.IsT1)
    (n : ℕ) (q : ℤ) (hq : 0 < q + n)
    (x : ((stagedChains R n).obj T.raw.space).homology q) :
    ∃ (m : ℕ) (y : ((stagedChains R n).obj (T.stage m).space).homology q),
      homologyMap ((stagedChains R n).map (TopCat.ofHom (rawTelescopeStage T.step m))) q y = x := by
  let K := stagedChains R n
  let α := Functor.whiskerRight T.includeFirst K
  obtain ⟨m, g, y, hy⟩ := homology_cocone_lifts α q
    (fun j => T.stageChain_injective R hT j (q-1+n))
    (fun j z => T.lift_stagedChain R hT n j q (le_of_lt hq) z) 0 x
  have hi := T.tail_homology_isIso R 0 m (q+n) g
  have hqiso := (quasiIsoAt_iff_isIso_homologyMap _ _).mpr hi
  have hGr : IsIso (homologyMap (K.map (T.rawTails.map g)) q) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (regrade_quasiIsoAt R n _ q hqiso)
  let H := K ⋙ homologyFunctor _ _ q
  let : IsIso (H.map (T.rawTails.map g)) := hGr
  have hinj := (ModuleCat.mono_iff_injective (H.map (T.rawTails.map g))).mp inferInstance
  have he : H.map (T.toRaw m) (H.map (T.includeFirst.app m) y) = x := by
    apply hinj
    change (H.map (T.toRaw m) ≫ H.map (T.rawTails.map g)) (H.map (T.includeFirst.app m) y) = _
    rw [← H.map_comp, T.rawTails_toRaw m g, H.map_id]
    exact hy
  refine ⟨m, H.map ((T.vertexComparison).app m) y, ?_⟩
  change (H.map ((T.vertexComparison).app m) ≫ H.map _) y = _
  rw [← H.map_comp]
  change H.map (eqToHom (T.vertexSpace_eq m) ≫ _) y = _
  rw [← T.toRaw_first, H.map_comp]
  exact he

private lemma BasedTower.vertex_eventually_kills (T : BasedTower.{u}) (hT : T.IsT1)
    (n : ℕ) (q : ℤ) (hq : 0 < q + n)
    (x : ((stagedChains R n).obj (T.stage 0).space).homology q)
    (hx : homologyMap ((stagedChains R n).map (TopCat.ofHom (rawTelescopeStage T.step 0))) q x = 0) :
    ∃ (m : ℕ) (g : 0 ⟶ m),
      homologyMap ((stagedChains R n).map (T.originalVertices.map g)) q x = 0 := by
  let K := stagedChains R n
  let H := K ⋙ homologyFunctor _ _ q
  let α := Functor.whiskerRight T.includeFirst K
  obtain ⟨m, g, hg⟩ := homology_cocone_kills α q
    (fun j => T.stageChain_injective R hT j (q+n))
    (fun j z => T.lift_stagedChain R hT n j (q+1) (by omega) z) 0 x hx
  refine ⟨m, g, ?_⟩
  have h := congr_hom (congrArg H.map (T.vertexComparison.naturality g)) x
  simp only [H.map_comp] at h
  change H.map (T.vertexComparison.app m) (H.map (T.vertices.map g) x) =
      H.map (T.originalVertices.map g) (H.map (T.vertexComparison.app 0) x) at h
  have h₀ : T.vertexComparison.app 0 = 𝟙 (T.vertices.obj 0) := by
    change eqToHom (T.vertexSpace_eq 0) = 𝟙 _
    exact eqToHom_refl (T.stage 0).space (T.vertexSpace_eq 0)
  rw [h₀, H.map_id] at h
  change H.map (T.vertexComparison.app m) (H.map (T.vertices.map g) x) =
    H.map (T.originalVertices.map g) x at h
  change H.map (T.originalVertices.map g) x = 0
  rw [← h]
  change H.map (T.vertices.map g) x = 0 at hg
  rw [hg, map_zero]

end VerticalComparison

section Assembly

open private rawTelescopeSpectrum forgetTelescopeKification towerInclusion
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope

open JointGeometry.CellularSpectrum.Suspension.Specs (basedArrow)
open JointGeometry.CWReplacement.Specs (loopTower loopShiftUnit)
open JointGeometry.CWReplacement.LoopTelescopeModel
open JointGeometry.CWReplacement (towerStages_t1)
open JointGeometry.StableChains.Specs (chainsDiagram homology)
open CategoryTheory.ConcreteCategory
open scoped unitInterval

open private forgetKification_weakEquivalence
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_OmegaAdjoints

variable (R : Type v) [CommRing R]

private def homologyDiagram (E : Spectrum.{u}) (q : ℤ) : ℕ ⥤ ModuleCat.{max u v} R :=
  chainsDiagram R E ⋙ homologyFunctor _ _ q

private lemma inducedHomology_on_stage {E F : Spectrum.{u}} (f : E ⟶ F) (q : ℤ)
    (n : ℕ) (x : (homologyDiagram R E q).obj n) :
    inducedHomology R f q (colimit.ι (homologyDiagram R E q) n x) =
      colimit.ι (homologyDiagram R F q) n
        (homologyMap ((stagedChains R n).map (basedArrow (f.level n))) q x) :=
  congr_hom (ι_colimMap (Functor.whiskerRight (chainsDiagramMap R f)
    (homologyFunctor _ _ q)) n) x

private lemma towerVertexDiagram_homology_isIso (E : Spectrum.{u}) (q : ℤ)
    (k : ℕ) (f : 0 ⟶ k) : IsIso (inducedHomology R ((towerVertexDiagram E).map f) q) := by
  induction k with
  | zero =>
    change IsIso (inducedHomology R ((towerVertexDiagram E).map (𝟙 0)) q)
    rw [(towerVertexDiagram E).map_id]
    unfold inducedHomology
    have h : chainsDiagramMap R (𝟙 E) = 𝟙 _ := by
      apply NatTrans.ext
      funext n
      apply HomologicalComplex.Hom.ext
      funext i
      change (((reducedChains R).map (𝟙 (E.stage n).space)).f _) = 𝟙 _
      rw [(reducedChains R).map_id]
      rfl
    change IsIso (colimMap (Functor.whiskerRight (chainsDiagramMap R (𝟙 E)) _))
    let F := homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℤ) q
    have h' : Functor.whiskerRight (chainsDiagramMap R (𝟙 E)) F = 𝟙 _ :=
      (congrArg (Functor.whiskerRight · F) h).trans (Functor.whiskerRight_id' F)
    have h'' : colimMap (Functor.whiskerRight (chainsDiagramMap R (𝟙 E)) F) =
        𝟙 (colimit (chainsDiagram R E ⋙ F)) :=
      (congrArg colimMap h').trans
        ((colim : (ℕ ⥤ ModuleCat.{max u v} R) ⥤ _).map_id _)
    exact h''.symm ▸ inferInstanceAs (IsIso (𝟙 (colimit (chainsDiagram R E ⋙ F))))
  | succ k ih =>
    let g : 0 ⟶ k := homOfLE (Nat.zero_le k)
    have he : f = g ≫ homOfLE (k.le_add_right 1) := Subsingleton.elim _ _
    have hs : (towerVertexDiagram E).map (homOfLE (k.le_add_right 1)) =
        loopShiftUnit (loopTower E k) := Functor.ofSequence_map_homOfLE_succ _ k
    rw [he, Functor.map_comp, hs, inducedHomology_comp]
    have := ih g
    have := inducedHomology_isIso_of_loopShiftUnit R (loopTower E k) q
    infer_instance

private lemma towerVertexDiagram_level_succ (E : Spectrum.{u}) (n k : ℕ) :
    (levelTower E n).originalVertices.map (homOfLE (k.le_add_right 1)) =
      basedArrow (((towerVertexDiagram E).map (homOfLE (k.le_add_right 1))).level n) := by
  have h := Functor.ofSequence_map_homOfLE_succ (fun j => basedArrow ((levelTower E n).step j)) k
  have h' := Functor.ofSequence_map_homOfLE_succ (fun j => loopShiftUnit (loopTower E j)) k
  exact h.trans (congrArg (fun f : loopTower E k ⟶ loopTower E (k+1) => basedArrow (f.level n))
    h').symm

private lemma towerVertexDiagram_level (E : Spectrum.{u}) (n k : ℕ) (f : 0 ⟶ k) :
    (levelTower E n).originalVertices.map f = basedArrow (((towerVertexDiagram E).map f).level n) := by
  induction k with
  | zero =>
    have h₁ : (levelTower E n).originalVertices.map f = 𝟙 _ :=
      (congrArg (levelTower E n).originalVertices.map (show f = 𝟙 0 from Subsingleton.elim _ _)).trans
        ((levelTower E n).originalVertices.map_id _)
    have h₂ : (towerVertexDiagram E).map f = 𝟙 _ :=
      (congrArg (towerVertexDiagram E).map (show f = 𝟙 0 from Subsingleton.elim _ _)).trans
        ((towerVertexDiagram E).map_id _)
    exact h₁.trans (congrArg (fun g : loopTower E 0 ⟶ loopTower E 0 => basedArrow (g.level n)) h₂).symm
  | succ k ih =>
    let g : 0 ⟶ k := homOfLE (Nat.zero_le k)
    have he : f = g ≫ homOfLE (k.le_add_right 1) := Subsingleton.elim _ _
    rw [he, Functor.map_comp, Functor.map_comp, ih g, towerVertexDiagram_level_succ]
    rfl

set_option synthInstance.maxHeartbeats 100000 in
private lemma regrade_homology_homotopic (n : ℕ) (q : ℤ) {X Y : TopCat.{u}}
    {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    homologyMap ((stagedChains R n).map f) q =
      homologyMap ((stagedChains R n).map g) q := by
  let e := regradeHIso R n ((reducedChains R).obj Y) q
  apply (cancel_mono e.hom).mp
  change homologyMap (regradeMap R n ((reducedChains R).map f)) q ≫ _ =
    homologyMap (regradeMap R n ((reducedChains R).map g)) q ≫ _
  rw [regradeHIso_natural, regradeHIso_natural]
  exact congrArg ((regradeHIso R n ((reducedChains R).obj X) q).hom ≫ ·)
    (P202.PrismHomotopy.homology R R H (q+n)).2

private lemma towerInclusion_homology_step (E : Spectrum.{u}) (k : ℕ) (q : ℤ) :
    inducedHomology R (loopShiftUnit (loopTower E k)) q ≫
      inducedHomology R (towerInclusion E (k+1)) q = inducedHomology R (towerInclusion E k) q := by
  rw [← inducedHomology_comp]
  unfold inducedHomology
  congr 1
  apply NatTrans.ext
  funext n
  let H : TopCat.Homotopy (basedArrow ((towerInclusion E k).level n))
      (basedArrow (((loopShiftUnit (loopTower E k)) ≫ towerInclusion E (k+1)).level n)) :=
    { toFun p := rawTelescopeStrip (JointGeometry.CWReplacement.Specs.towerStep E n) k p
      continuous_toFun := (rawTelescopeStrip
        (JointGeometry.CWReplacement.Specs.towerStep E n) k).continuous
      map_zero_left _ := rfl
      map_one_left x := rawTelescopeStrip_seam
        (a := JointGeometry.CWReplacement.Specs.towerStep E n) k x }
  exact (regrade_homology_homotopic R n q H).symm

private lemma towerInclusion_homology (E : Spectrum.{u}) (k : ℕ) (f : 0 ⟶ k) (q : ℤ) :
    inducedHomology R ((towerVertexDiagram E).map f) q ≫
      inducedHomology R (towerInclusion E k) q = inducedHomology R (towerInclusion E 0) q := by
  induction k with
  | zero =>
    have he : (towerVertexDiagram E).map f ≫ towerInclusion E 0 = towerInclusion E 0 := by
      have hm := (congrArg (towerVertexDiagram E).map
        (show f = 𝟙 0 from Subsingleton.elim _ _)).trans ((towerVertexDiagram E).map_id 0)
      exact (congrArg (· ≫ towerInclusion E 0) hm).trans (Category.id_comp _)
    rw [← inducedHomology_comp, he]
  | succ k ih =>
    let g : 0 ⟶ k := homOfLE (Nat.zero_le k)
    have he : f = g ≫ homOfLE (k.le_add_right 1) := Subsingleton.elim _ _
    have hs : (towerVertexDiagram E).map (homOfLE (k.le_add_right 1)) =
        loopShiftUnit (loopTower E k) := Functor.ofSequence_map_homOfLE_succ _ k
    rw [he, Functor.map_comp, hs, inducedHomology_comp, Category.assoc,
      towerInclusion_homology_step, ih g]

attribute [local instance] uliftCategory in
private instance moduleForget_preservesSequence :
    PreservesColimitsOfShape ℕ (forget (ModuleCat.{max u v} R)) := by
  let J := ULiftHom.{max u v} (ULift.{max u v} ℕ)
  let : Category J := ULiftHom.category
  let e : ℕ ≌ J := ULiftHomULiftCategory.equiv ℕ
  let : IsFiltered J := IsFiltered.of_equivalence e
  let F := forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}
  let : PreservesColimitsOfShape J F := by
    constructor
    intro D
    exact preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.FilteredColimits.colimitCoconeIsColimit D)
      (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit (D ⋙ F))
  let : PreservesColimitsOfShape J (forget (ModuleCat.{max u v} R)) :=
    inferInstanceAs (PreservesColimitsOfShape J (F ⋙ forget _))
  exact preservesColimitsOfShape_of_equiv e.symm _

private lemma rep_beyond (D : ℕ ⥤ ModuleCat.{max u v} R) (x : ToType (colimit D)) (N : ℕ) :
    ∃ n ≥ N, ∃ y : D.obj n, colimit.ι D n y = x := by
  obtain ⟨k, y, rfl⟩ := Concrete.colimit_exists_rep D x
  let f : k ⟶ max k N := homOfLE (le_max_left _ _)
  exact ⟨max k N, le_max_right _ _, D.map f y, congr_hom (colimit.w D f) y⟩

private lemma towerInclusion_zero_isIso (E : ConvenientSpectrum.{u}) (q : ℤ) :
    IsIso (inducedHomology R (towerInclusion E.obj 0) q) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_) :
      Function.Injective (inducedHomology R (towerInclusion E.obj 0) q).hom)
    intro x hx
    let A := homologyDiagram R E.obj q
    let B := homologyDiagram R (rawTelescopeSpectrum E.obj) q
    obtain ⟨n, hn, y, rfl⟩ := rep_beyond R A x (1-q).toNat
    have hy : colimit.ι B n (homologyMap ((stagedChains R n).map
        (basedArrow ((towerInclusion E.obj 0).level n))) q y) = colimit.ι B n 0 :=
      (inducedHomology_on_stage R (towerInclusion E.obj 0) q n y).symm.trans
        (hx.trans ((colimit.ι B n).hom.map_zero).symm)
    obtain ⟨m, g, hg⟩ := ((colimit.isColimit B).eq_iff' _ _).mp hy
    let ym := A.map g y
    have hα := congr_hom
      ((Functor.whiskerRight (chainsDiagramMap R (towerInclusion E.obj 0))
        (homologyFunctor _ _ q)).naturality g) y
    have hm : homologyMap ((stagedChains R m).map
        (basedArrow ((towerInclusion E.obj 0).level m))) q ym = 0 :=
      hα.trans (hg.trans ((B.map g).hom.map_zero))
    obtain ⟨k, f, hk⟩ := (levelTower E.obj m).vertex_eventually_kills R
      (towerStages_t1 E m) m q (by have := leOfHom g; omega) ym hm
    rw [towerVertexDiagram_level] at hk
    have hi := towerVertexDiagram_homology_isIso R E.obj q k f
    have hinj := (ModuleCat.mono_iff_injective
      (inducedHomology R ((towerVertexDiagram E.obj).map f) q)).mp inferInstance
    apply hinj
    rw [map_zero, ← congr_hom (colimit.w A g) y]
    exact (inducedHomology_on_stage R ((towerVertexDiagram E.obj).map f) q m ym).trans
      ((congrArg (colimit.ι (homologyDiagram R (loopTower E.obj k) q) m) hk).trans
        (colimit.ι (homologyDiagram R (loopTower E.obj k) q) m).hom.map_zero)
  · intro x
    let B := homologyDiagram R (rawTelescopeSpectrum E.obj) q
    obtain ⟨n, hn, y, rfl⟩ := rep_beyond R B x (1-q).toNat
    obtain ⟨k, z, hz⟩ := (levelTower E.obj n).vertex_surject R (towerStages_t1 E n)
      n q (by omega) y
    let f : 0 ⟶ k := homOfLE (Nat.zero_le k)
    have hi := towerVertexDiagram_homology_isIso R E.obj q k f
    have hsurj := (ModuleCat.epi_iff_surjective
      (inducedHomology R ((towerVertexDiagram E.obj).map f) q)).mp inferInstance
    obtain ⟨w, hw⟩ := hsurj (colimit.ι (homologyDiagram R (loopTower E.obj k) q) n z)
    refine ⟨w, ?_⟩
    have he := congr_hom (towerInclusion_homology R E.obj k f q) w
    exact he.symm.trans (by
      change inducedHomology R (towerInclusion E.obj k) q
        (inducedHomology R ((towerVertexDiagram E.obj).map f) q w) = _
      rw [hw, inducedHomology_on_stage]
      exact congrArg (colimit.ι B n) hz)

private lemma telescopeComparison (E : ConvenientSpectrum.{u}) (q : ℤ) :
    IsIso (inducedHomology R (telescopeUnit E) q) := by
  have h : telescopeUnit E ≫ forgetTelescopeKification E.obj = towerInclusion E.obj 0 := by
    apply SpectrumMap.ext
    intro n x
    rfl
  have hp : IsIso (inducedHomology R (forgetTelescopeKification E.obj) q) :=
    inducedHomology_isIso_of_levelWeakEquivalence R _ (fun n =>
      forgetKification_weakEquivalence (omegaRawStage E.obj n)) q
  have hc : IsIso (inducedHomology R (telescopeUnit E) q ≫
      inducedHomology R (forgetTelescopeKification E.obj) q) := by
    rw [← inducedHomology_comp, h]
    exact towerInclusion_zero_isIso R E q
  exact IsIso.of_isIso_comp_right (inducedHomology R (telescopeUnit E) q)
    (inducedHomology R (forgetTelescopeKification E.obj) q)

/-- Stable homology invariance for the specified map, using the positive
prism in the loop tower and the finite-support telescope comparison. -/
theorem stableInvariance : Specs.stableInvariance.{u,v} :=
  stableInvariance_of_telescopeComparison telescopeComparison

end Assembly

end JointGeometry.CellularSpectrum.StableInvariance
