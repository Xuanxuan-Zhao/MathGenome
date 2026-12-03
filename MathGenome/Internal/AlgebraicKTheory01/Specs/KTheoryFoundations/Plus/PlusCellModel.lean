import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.GroupClassifyingSpace
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SphereHurewicz

/-! The relative CW model in C06, with the chosen lifts of its characteristic disks. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open P202.Cellular P202.Attachments P202Specs.Topology P202Specs.RelativeSingularChains
open scoped unitInterval MonoidAlgebra

universe u

namespace KTheoryFoundations.PlusCellModelSpec

open GroupClassifyingSpec TopologyModelSpec CoverSpec CoverHomologySpec
open Specs.StableLinear Specs.ElementaryGroups

abbrev G (R : Type u) [Ring R] := StableGL R
abbrev P (R : Type u) [Ring R] := ElementarySubgroup R
abbrev Q (R : Type u) [Ring R] [(P R).Normal] := G R ⧸ P R

/-- We may take one loop for each element of the elementary subgroup. -/
structure TwoCellPresentation (R : Type u) [Ring R] [(P R).Normal]
    (κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))) where
  loops : P R → Path (bgPoint (G R)) (bgPoint (G R))
  loopClass_eq : ∀ j, loopClass (loops j) = sourcePiOne κ j.val
  attaching : P R → C(Sphere 2, BG (G R))
  attaching_eq : ∀ j (t : I),
    attaching j (EdgePresentationSpec.twoDiskBoundaryPoint t) = loops j t
  piOne : Q R ≃* Pi1 (Attached (fun _ : P R => 2) attaching)
    (inclusion (fun _ : P R => 2) attaching (bgPoint (G R)))
  quotient_eq : ∀ g : G R, piOne (QuotientGroup.mk' (P R) g) =
    (PointedMap.mk (inclusion (fun _ : P R => 2) attaching) rfl).induced (sourcePiOne κ g)

namespace TwoCellPresentation

variable {R : Type u} [Ring R] [(P R).Normal]
    {κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))}
    (t : TwoCellPresentation R κ)

abbrev W : TopCat.{u} := TopCat.of (Attached (fun _ : P R => 2) t.attaching)
abbrev incl : C(BG (G R), t.W) := inclusion (fun _ : P R => 2) t.attaching
abbrev point : t.W := t.incl (bgPoint (G R))
abbrev basedIncl : BasedMap (bgPoint (G R)) t.point := ⟨t.incl, rfl⟩

end TwoCellPresentation

/-- Existence of the two-cell attachment and the quotient formula for its based inclusion. -/
def twoCellQuotient : Prop :=
  ∀ (R : Type u) [Ring R], ∃ h : (P R).Normal,
    letI := h
    ∃ (κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))),
      EdgeFormula κ ∧ Nonempty (TwoCellPresentation R κ)

/-- The pulled-back cover over the original BG has the pointed BP model, with
the quotient deck labels given by monodromy. -/
def twoCellCover : Prop :=
  ∀ (R : Type u) [Ring R] [(P R).Normal]
    (κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))),
    EdgeFormula κ → ∀ (t : TwoCellPresentation R κ)
      (E : TopCat.{u}) [SimplyConnectedSpace E] (e : E) (p : BasedMap e t.point),
      Covering p.map →
      ∃ (h : QuotientModel (P R) ≃ₜ CoverPullback t.incl p.map)
        (_ : h (translationPoint (QuotientGroup.mk' (P R))) =
          pullbackPoint t.basedIncl p),
        (∀ z, pullbackProjection t.incl p.map (h z) =
          translationMap (QuotientGroup.mk' (P R)) z) ∧
        Nonempty (BasedHomotopyEquiv (bgPoint (P R)) (pullbackPoint t.basedIncl p)) ∧
        ∀ (U : Pi1 t.W t.point ≃* deck p.map),
          (∀ g, deckFiber p.map t.point (U g) ⟨e, p.point⟩ =
            fiberAction p.map t.point ⟨e, p.point⟩ g) →
          ∀ (q : Q R) (z : QuotientModel (P R)),
            h ((classifyingSpace.map (rightTranslation (QuotientGroup.mk' (P R)) q).toCatHom) z) =
              (pullbackDeck t.incl p.map (U (t.piOne q))).val (h z)

/-- The integral first homology of the classifying space of E(R) vanishes. -/
def elementaryClassifyingH1 : Prop :=
  ∀ (R : Type u) [Ring R], Subsingleton ((integralHomology 1).obj (BG (P R)))

/-- Cell labels, charts and the old subcomplex of an actual attachment in one dimension. -/
structure AttachmentCW {X : TopCat.{u}} [CWStructure X] {J : Type u}
    (n : ℕ) (a : J → C(Sphere n, X)) where
  cw : CWStructure (Attached (fun _ : J => n) a)
  old : @Subcomplex (Attached (fun _ : J => n) a) _ cw
  old_carrier : old.carrier = range (inclusion (fun _ : J => n) a)
  oldEmbedding : IsClosedEmbedding (inclusion (fun _ : J => n) a)
  labels : ∀ m, cw.Cell m ≃ (Cell X m ⊕ {j : J // n = m})
  old_label : ∀ m c, c ∈ old.cells m ↔ ∃ d, labels m c = .inl d
  old_chart : ∀ m c d, labels m c = .inl d →
    cw.characteristic m c = (inclusion (fun _ : J => n) a).comp (characteristic X m d)
  new_chart : ∀ c j, labels n c = .inr ⟨j, rfl⟩ →
    cw.characteristic n c = cell (fun _ : J => diskBoundary n) a j

/-- A connected simply connected cover with the deck group labelled by the
fundamental group at the chosen vertex. -/
structure BasedUniversalCover (Y : TopCat.{u}) (y : Y) where
  space : TopCat.{u}
  point : space
  projection : BasedMap point y
  simplyConnected : SimplyConnectedSpace space
  deckEquiv : Pi1 Y y ≃* deck projection.map
  regular : IsRegular projection.map deckEquiv.toMonoidHom
  monodromy : ∀ g,
    deckFiber projection.map y (deckEquiv g) ⟨point, projection.point⟩ =
      fiberAction projection.map y ⟨point, projection.point⟩ g

/-- The oriented basis prescribed by chosen characteristic disk lifts. -/
structure LiftedBasis {Y E : TopCat.{u}} (p : C(E,Y)) {D : Type u} [Group D]
    (a : D →* deck p) [CWStructure Y] (A : Subcomplex Y) (n : ℕ) (J : Type u) where
  cellLabel : J ≃ {c : Cell Y n // c ∉ A.cells n}
  lift : J → C(Disk n, E)
  projects : ∀ j, p.comp (lift j) = characteristic Y n (cellLabel j).val
  orientation : ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ
    (P202Specs.CellularChains.referenceDiskPair.{u} n) (n : ℤ)
  basis : Module.Basis J ℤ[D] ((cellularChains p a A).X n)
  characteristicClass : ∀ j, IsCharacteristicClass p a A n (cellLabel j).val
    (lift j) (projects j) (orientation 1) (basis j)

/-- Pass from absolute H₂ to the relative H₂ of the pair through its quotient chains. -/
abbrev toRelativeH₂ (X : TopCat.{u}) (A : Set X) :
    (integralHomology 2).obj X ⟶ (relativeIntegralHomology 2).obj (⟨X, A⟩ : SpacePair) :=
  HomologicalComplex.homologyMap (projection (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ)
    (⟨X, A⟩ : SpacePair)) 2

/-- The lifted disk with its boundary in the inverse image of the original space. -/
def diskPairMap {E : TopCat.{u}} {A : Set E} {n : ℕ} (L : C(Disk n, E))
    (h : ∀ z : Sphere n, L (boundaryInclusion n z) ∈ A) :
    P202Specs.CellularChains.referenceDiskPair.{u} n ⟶ (⟨E, A⟩ : SpacePair) where
  map := TopCat.ofHom (L.comp ⟨ULift.down, continuous_uliftDown⟩)
  mapsTo z hz := by
    change ‖z.down.val‖ = 1 at hz
    exact h ⟨z.down.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩

/-- The full relative cell model. Both collections of bases are tied to the
actual cell charts. The attaching spheres are chosen upstairs before projection. -/
def plusCellModel : Prop :=
  ∀ (R : Type u) [Ring R], ∃ h : (P R).Normal,
  letI := h
  ∃ (κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))),
  EdgeFormula κ ∧
  ∃ (bgCW : CWStructure (BG (G R))) (t : TwoCellPresentation R κ),
  letI := bgCW
  ∃ (cw₂ : AttachmentCW 2 t.attaching) (U : BasedUniversalCover t.W t.point),
  letI := cw₂.cw
  let A₂ := cw₂.old
  let p := U.projection.map
  let a := (t.piOne.trans U.deckEquiv).toMonoidHom
  let preimage : Set U.space := p ⁻¹' A₂.carrier
  letI := U.simplyConnected
  PathConnectedSpace t.W ∧
  Nonempty (BasedHomotopyEquiv (bgPoint (P R))
    (⟨U.point, show p U.point ∈ A₂.carrier from
      cw₂.old_carrier.symm ▸ ⟨_, U.projection.point.symm⟩⟩ : preimage)) ∧
  Subsingleton ((integralHomology 1).obj (TopCat.of preimage)) ∧
  (∀ n, n ≠ 2 → IsZero ((cellularChains p a A₂).X n)) ∧
  Function.Surjective (toRelativeH₂ U.space preimage) ∧
  ∃ (b₂ : LiftedBasis p a A₂ 2 (P R))
    (h₂ : ∀ j z, b₂.lift j (boundaryInclusion 2 z) ∈ preimage)
    (ω : ℤ ≃ₗ[ℤ] (integralHomology 2).obj SphereHurewiczSpec.twoSphere.{u})
    (s : P R → BasedMap SphereHurewiczSpec.sphereBasepoint.{u} U.point),
  (∀ j, cw₂.labels 2 (b₂.cellLabel j).val = .inr ⟨j, rfl⟩) ∧
  (∀ j, toRelativeH₂ U.space preimage
      ((integralHomology 2).map (TopCat.ofHom (s j).map) (ω 1)) =
    (relativeIntegralHomology 2).map (diskPairMap (b₂.lift j) (h₂ j)) (b₂.orientation 1)) ∧
  let attaching₃ (j : P R) : C(Sphere 3, t.W) :=
    p.comp ((s j).map.comp ⟨ULift.up, continuous_uliftUp⟩)
  ∃ cw₃ : AttachmentCW 3 attaching₃,
  let plus : TopCat.{u} := TopCat.of (Attached (fun _ : P R => 3) attaching₃)
  let i₃ : C(t.W, plus) := inclusion (fun _ : P R => 3) attaching₃
  letI := cw₃.cw
  ∃ A : Subcomplex plus, A.carrier = range (i₃.comp t.incl) ∧
  PathConnectedSpace plus ∧
  ∃ (π₃ : Q R ≃* Pi1 plus (i₃ t.point)) (V : BasedUniversalCover plus (i₃ t.point)),
  (∀ q, π₃ q = (PointedMap.mk i₃ rfl).induced (t.piOne q)) ∧
  ∃ F : U.space ≃ₜ CoverPullback i₃ V.projection.map,
  F U.point = pullbackPoint (PointedMap.mk i₃ rfl) V.projection ∧
  (∀ z, pullbackProjection i₃ V.projection.map (F z) = p z) ∧
  let k := pullbackLift i₃ V.projection.map |>.comp ⟨F, F.continuous⟩
  let p' := V.projection.map
  let a' := (π₃.trans V.deckEquiv).toMonoidHom
  (∀ n, n ≠ 2 → n ≠ 3 → IsZero ((cellularChains p' a' A).X n)) ∧
  ∃ (b₂' : LiftedBasis p' a' A 2 (P R)) (b₃ : LiftedBasis p' a' A 3 (P R)),
  (∀ j, b₂'.lift j = k.comp (b₂.lift j)) ∧
  b₂'.orientation = b₂.orientation ∧
  (∀ j, cw₃.labels 3 (b₃.cellLabel j).val = .inr ⟨j, rfl⟩) ∧
  (∀ j z, b₃.lift j (boundaryInclusion 3 z) = k ((s j).map (ULift.up z))) ∧
  ∀ j, cellularBoundary p' a' A 2 (b₃.basis j) = b₂'.basis j

end KTheoryFoundations.PlusCellModelSpec
