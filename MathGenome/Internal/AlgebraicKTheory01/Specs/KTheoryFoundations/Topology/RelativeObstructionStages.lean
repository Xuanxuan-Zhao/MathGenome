import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.CoverHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set
open P202.Cellular P202Specs.CellularChains P202Specs.Topology
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.ChainLES
open scoped MonoidAlgebra
open KTheoryFoundations.CoverHomologySpec

universe u v w

namespace KTheoryFoundations.RelativeObstructionStageSpec

section Stages

variable {Z : TopCat.{u}} {E : TopCat.{v}} [CWStructure Z]

/-- The stage with the cells of dimension strictly below `k` adjoined to `A`. -/
def stageSet (A : Subcomplex Z) (k : ℕ) : Set Z :=
  A.carrier ∪ skeletonLT Z k

lemma stageSet_mono (A : Subcomplex Z) : Monotone (stageSet A) :=
  fun _ _ h => union_subset_union_right _ (skeletonLT_subset Z h)

/-- The inverse image of the relative stage of dimension at most `n`. -/
def relativeObstructionStage (p : C(E, Z)) (A : Subcomplex Z) (n : ℕ) : Set E :=
  p ⁻¹' stageSet A (n + 1)

def relativeObstructionStageType := type_of% (@relativeObstructionStage)

/-- The center in the reference disk. -/
def diskCenter (j : ℕ) : Disk j :=
  interiorInclusion j ⟨0, by simp [OpenDisk]⟩

/-- Cell labels upstairs are the lifted centers of the selected base cells. -/
def selectedLiftedCenters (p : C(E, Z)) (A : Subcomplex Z) (n j : ℕ) :=
  {e : E // ∃ c : Cell Z j, (c ∈ A.cells j ∨ j ≤ n) ∧
    p e = characteristic Z j c (diskCenter j)}

/-- The stage carries the restricted CW structure of lifted disks. -/
def relativeObstructionStageCells : Prop :=
  ∀ {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Z)), Covering p →
    ∀ [CWStructure Z] (A : Subcomplex Z) (n : ℕ),
      ∃ W : CWStructure (relativeObstructionStage p A n),
        letI := W
        ∃ e : ∀ j : ℕ, Cell (relativeObstructionStage p A n) j ≃
            selectedLiftedCenters p A n j,
          ∀ j c, ∃ d : Cell Z j, (d ∈ A.cells j ∨ j ≤ n) ∧
            (∀ x, p (characteristic (relativeObstructionStage p A n) j c x).val =
              characteristic Z j d x) ∧
            (characteristic (relativeObstructionStage p A n) j c
              (diskCenter j)).val = (e j c).val

/-- A disk deformation ending in the lower subspace and fixed on its entire boundary. -/
def CompressesDisksThrough {X : Type v} [TopologicalSpace X] (S : Set X) (n : ℕ) : Prop :=
  ∀ (j : ℕ), j ≤ n → ∀ f : C(Disk j, X),
    (∀ z : Sphere j, f (boundaryInclusion j z) ∈ S) →
    ∃ g : C(Disk j, X), range g ⊆ S ∧
      Nonempty (f.HomotopyRel g (range (boundaryInclusion j)))

/-- The stage and its actual inclusion into the original space. -/
def downstairsInclusion (A : Subcomplex Z) (n : ℕ) : C(stageSet A (n + 1), Z) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The connected simply connected stages upstairs, their relative disk
vanishing, and the actual fundamental-group identification downstairs. -/
def relativeObstructionStageConnectivity : Prop :=
  ∀ {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Z)),
    Covering p → SimplyConnectedSpace E → ∀ [CWStructure Z] (A : Subcomplex Z)
    (n : ℕ), 2 ≤ n →
      SimplyConnectedSpace (relativeObstructionStage p A n) ∧
      CompressesDisksThrough
        ({x : relativeObstructionStage p A (n + 1) |
          x.val ∈ relativeObstructionStage p A n}) n ∧
      PathConnectedSpace (stageSet A (n + 1)) ∧
      ∀ z : stageSet A (n + 1), Function.Bijective (FundamentalGroup.map
        (downstairsInclusion A n) z)

/-- For the layer of index `m`, take the inverse images of the two successive
relative stages, with the subspace topology on both terms. -/
def stageLayerPair (p : C(E, Z)) (A : Subcomplex Z) (m : ℕ) : Pair.{v} :=
  stagePair p (stageSet A (m + 1)) (stageSet A m)

def stageLayerDeck (p : C(E, Z)) (A : Subcomplex Z) (m : ℕ) (d : deck p) :
    End (stageLayerPair p A m) :=
  stageDeck p (stageSet A (m + 1)) (stageSet A m) d

/-- The upper absolute skeleton maps into the upper relative stage.
Its intersection with `A` maps into the lower relative stage. -/
def skeletonToStageLayer (p : C(E, Z)) (A : Subcomplex Z) (m : ℕ) :
    stagePair p (skeletonLT Z (m + 1)) A.carrier ⟶ stageLayerPair p A m :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val, Or.inr x.property⟩,
    continuous_subtype_val.subtype_mk _⟩, fun _ hx => Or.inl hx⟩

/-- A characteristic disk, as a map of pairs, into this successive stage. -/
def diskToStageLayer (p : C(E, Z)) (A : Subcomplex Z) (m : ℕ) (c : Cell Z m)
    (L : C(Disk m, E)) (hL : p.comp L = characteristic Z m c) :
    referenceDiskPair.{v} m ⟶ stageLayerPair p A m :=
  ⟨characteristicToStage p A m c L hL ≫ (skeletonToStageLayer p A m).map, by
    intro x hx
    right
    let z : Sphere m := ⟨x.down.val, by
      simpa only [Metric.mem_sphere, dist_zero_right] using (show ‖x.down.val‖ = 1 from hx)⟩
    have hz := CWStructure.boundary_lands (X := Z) m c (x := z) (mem_univ z)
    change p (L x.down) ∈ skeletonLT Z m
    rw [show p (L x.down) = characteristic Z m c x.down from
      congrArg (fun f : C(Disk m, Z) => f x.down) hL]
    exact hz⟩

/-- The subspace in the next layer maps to the space in this layer by the
identity on their common underlying points. -/
def lowerStageToPrevious (p : C(E, Z)) (A : Subcomplex Z) (m : ℕ) :
    (stageLayerPair p A (m + 1)).sub ⟶ (stageLayerPair p A m).space :=
  let f : C({x : (p ⁻¹' stageSet A (m + 2) : Set E) // p x.val ∈ stageSet A (m + 1)},
      (p ⁻¹' stageSet A (m + 1) : Set E)) :=
    ⟨fun x => ⟨x.1.1, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  TopCat.ofHom f

end Stages

abbrev restrictIntegral (Q : Type w) [Group Q] :
    ModuleCat.{v} ℤ[Q] ⥤ ModuleCat.{v} ℤ :=
  ModuleCat.restrictScalars (R := ℤ) (S := ℤ[Q]) (Int.castRingHom ℤ[Q])

abbrev forgetChains (Q : Type w) [Group Q] :=
  (restrictIntegral Q : ModuleCat.{v} ℤ[Q] ⥤ ModuleCat.{v} ℤ).mapHomologicalComplex (ComplexShape.down ℤ)

/-- The comparison is induced by inclusion of the upper absolute skeleton.
It identifies the ordinary relative homology with the groups of the actual
cover cellular complex, intertwining the deck maps, disk classes and
successive connecting homomorphisms. -/
def relativeStageLayerComparison : Prop :=
  ∀ {Z : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Z)) {Q : Type w} [Group Q]
    (a : Q →* deck p), IsRegular p a →
    ∀ [CWStructure Z] (A : Subcomplex Z),
      ∃ F : ∀ m : ℕ, (forgetChains Q).obj (layer p a A m) ⟶
            ordinary ℤ ℤ (stageLayerPair p A m),
        (∀ m i (x : (ordinary ℤ ℤ (stagePair p (skeletonLT Z (m + 1)) A.carrier)).X i),
          (F m).f i ((cellularSequence p a A m).g.f i x) =
            (integralRelativeFunctor.map (skeletonToStageLayer p A m)).f i x) ∧
      ∃ e : ∀ (m : ℕ) (_ : 2 ≤ m),
          (restrictIntegral Q).obj ((cellularChains p a A).X m) ≅
            relativeHomology ℤ ℤ (stageLayerPair p A m) (m : ℤ),
        (∀ m (hm : 2 ≤ m),
          let c := ((layer p a A m).sc (m : ℤ)).mapHomologyIso (restrictIntegral Q)
          c.hom ≫ (e m hm).hom = homologyMap (F m) (m : ℤ)) ∧
        (∀ m (hm : 2 ≤ m) (q : Q) (x : (cellularChains p a A).X m),
          (e m hm).hom (MonoidAlgebra.of ℤ Q q • x) =
            (relativeHomologyFunctor ℤ ℤ (m : ℤ)).map
              (stageLayerDeck p A m (a q)).asHom ((e m hm).hom x)) ∧
        (∀ m (hm : 2 ≤ m) (c : Cell Z m) (L : C(Disk m, E))
          (hL : p.comp L = characteristic Z m c)
          (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} m) (m : ℤ))
          (x : (cellularChains p a A).X m),
          IsCharacteristicClass p a A m c L hL ω x →
            (e m hm).hom x =
              (relativeHomologyFunctor ℤ ℤ (m : ℤ)).map (diskToStageLayer p A m c L hL) ω) ∧
        ∃ hs : ∀ m : ℕ, DegreewiseShortExact
            (sequence (ordinaryFunctor ℤ ℤ) (stageLayerPair p A (m + 1))),
          ∀ m (hm : 2 ≤ m),
            (restrictIntegral Q).map (cellularBoundary p a A m) ≫ (e m hm).hom =
              (e (m + 1) (Nat.le_succ_of_le hm)).hom ≫
                connecting (hs m) ((m + 1 : ℕ) : ℤ) (m : ℤ) (by simp) ≫
                homologyMap ((ordinaryFunctor ℤ ℤ).map (lowerStageToPrevious p A m) ≫
                  projection (ordinaryFunctor ℤ ℤ) (stageLayerPair p A m)) (m : ℤ)

end KTheoryFoundations.RelativeObstructionStageSpec
