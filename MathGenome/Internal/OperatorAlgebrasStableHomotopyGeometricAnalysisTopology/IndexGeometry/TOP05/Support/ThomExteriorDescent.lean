import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomSmashGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomDayInterchange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomSpanRectification

/-!
We descend an isomorphism of localized span diagrams to the telescope points.
The input resolutions, free generators and presentedTail are exported by
ThomDayInterchange. Both comparisons use the same ordered smash diagram.
-/

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open CategoryTheory.Limits JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Block ThomLevels
variable {B : BU} (F : BottSystem B) (M : Realization B) (D : DayModel) {P Q : Base B}

namespace Filtration
open Set Topology JointTopology.Bundles

/- Take finite unions of the compact Grassmannian images in one fixed
enumeration. Every compact subset of the classifying space lies in some
term, by the finite factorization property applied to its inclusion. -/
include F in
theorem existsExhaustion : Nonempty (Exhaustion B) := by
  obtain ⟨j,_,fac⟩ := F.finite
  let U (n : ℕ) := range (j (Nat.unpair n).1 (Nat.unpair n).2)
  have c (r N : ℕ) : CompactSpace (Plane ℂ r ↑N) := by
    let _ : CompactSpace (Frame ℂ r N) := frameCompact
    exact Charts.span_surjective.compactSpace (show Continuous (@spanMap ℂ _ r ↑N)
      from continuous_coinduced_rng)
  have k (n : ℕ) : IsCompact (U n) := by
    let _ := c (Nat.unpair n).1 (Nat.unpair n).2
    exact isCompact_range (j _ _).continuous
  refine ⟨⟨fun i => accumulate U i.down,fun _ _ h => monotone_accumulate h,
    fun i => isCompact_accumulate k i.down,?_⟩⟩
  intro K hk
  let _ := isCompact_iff_compactSpace.mp hk
  obtain ⟨r,N,g,e⟩ := fac (⟨Subtype.val,continuous_subtype_val⟩ : C(K,B.Space))
  refine ⟨⟨Nat.pair r N⟩,Subset.trans ?_ subset_accumulate⟩
  change K ⊆ U (Nat.pair r N)
  unfold U
  rw [Nat.unpair_pair]
  exact fun x hx => ⟨g ⟨x,hx⟩,DFunLike.congr_fun e ⟨x,hx⟩⟩

variable (E : Exhaustion B)

theorem closed (P : Base B) (i : Index) : IsClosedEmbedding (inc E P i).g := by
  let _ : T2Space B.Space := B.tower.cw.hausdorff
  exact (IsClosed.preimage P.f.continuous (E.compact i).isClosed).isClosedEmbedding_subtypeVal

include F in
theorem boundedPart (P : Base B) (i : Index) : ∃ r, Presented (part E P i) r := by
  let _ := isCompact_iff_compactSpace.mp (E.compact i)
  obtain ⟨j,h,fac⟩ := F.finite
  obtain ⟨r,N,g,e⟩ := fac (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(E.sets i),B.Space))
  let a : C((part E P i).X,↥(E.sets i)) :=
    ⟨fun x => ⟨P.f x.val,x.property⟩,(P.f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨r,N,g.comp a,fun x => (DFunLike.congr_fun e (a x)).symm.trans (h _ _ _)⟩

theorem captures (P : Base B) (K : Set P.X) (hk : IsCompact K) :
    ∃ i, K ⊆ range (inc E P i).g := by
  obtain ⟨i,h⟩ := E.captures _ (hk.image P.f.continuous)
  exact ⟨i,fun x hx => ⟨⟨x,h (mem_image_of_mem _ hx)⟩,rfl⟩⟩

/-- Closed stages indexed by natural numbers, cofinal on compact subsets. -/
structure Tower (P : Base B) where
  stage : Index → Base B
  incl : ∀ i, Over (stage i) P
  step : ∀ {i j}, i ≤ j → Over (stage i) (stage j)
  triangle : ∀ {i j} (h : i ≤ j) x, (incl j).g ((step h).g x) = (incl i).g x
  embedding : ∀ i, IsClosedEmbedding (incl i).g
  cofinal : ∀ K : Set P.X, IsCompact K → ∃ i, K ⊆ range (incl i).g

noncomputable def tower (P : Base B) : Tower P :=
  ⟨part E P,inc E P,grow E P,fun _ _ => rfl,closed E P,captures E P⟩

namespace Tower
variable (X : Tower P) (Y : Tower Q)

noncomputable def product : Tower (box F P Q) where
  stage i := box F (X.stage i) (Y.stage i)
  incl i := boxMap F (X.incl i) (Y.incl i)
  step h := boxMap F (X.step h) (Y.step h)
  triangle h x := Prod.ext (X.triangle h x.1) (Y.triangle h x.2)
  embedding i := (X.embedding i).prodMap (Y.embedding i)
  cofinal K hk := by
    obtain ⟨i,hi⟩ := X.cofinal _ (hk.image continuous_fst)
    obtain ⟨j,hj⟩ := Y.cofinal _ (hk.image continuous_snd)
    refine ⟨max i j,?_⟩
    rintro ⟨x,y⟩ h
    obtain ⟨a,ha⟩ := hi ⟨(x,y),h,rfl⟩
    obtain ⟨b,hb⟩ := hj ⟨(x,y),h,rfl⟩
    exact ⟨((X.step (le_max_left i j)).g a,(Y.step (le_max_right i j)).g b),
      Prod.ext ((X.triangle _ a).trans ha) ((Y.triangle _ b).trans hb)⟩

noncomputable def diagram : Index ⥤ OrthogonalSpec.Seq.{0} where
  obj i := (M.obj (X.stage i)).E
  map f := M.map (X.step (leOfHom f))
  map_id i := by
    rw [show X.step (leOfHom (𝟙 i)) = Over.id (X.stage i) from overExt (fun x =>
      (X.embedding i).injective (X.triangle _ x)),M.identity]
  map_comp {i j k} f g := by
    rw [← M.compose]
    apply congrArg (fun u : Over (X.stage i) (X.stage k) => M.map u)
    apply overExt
    intro x
    apply (X.embedding k).injective
    exact (X.triangle _ x).trans ((X.triangle (leOfHom g) _).trans (X.triangle _ x)).symm

noncomputable def cone : Cocone (X.diagram M) where
  pt := (M.obj P).E
  ι := {
    app := fun i => M.map (X.incl i)
    naturality := by
      intro i j f
      change M.map (X.step (leOfHom f)) ≫ M.map (X.incl j) = M.map (X.incl i) ≫ 𝟙 _
      rw [Category.comp_id,← M.compose,show (X.step (leOfHom f)).thenMap (X.incl j) =
        X.incl i from overExt (X.triangle _)] }

/-- Compact cofinality supplies the final topology on the even Thom
levels. Suspending gives the odd levels. No final topology condition is
imposed on the Hausdorff base. -/
theorem telescope [Preadditive H] :
    TelescopeSpec.Tel (X.diagram M ⋙ L) (L.mapCocone (X.cone M)) := by
  apply Telescope.unions
  intro n
  apply cellsOfFamily
  change ThomFunctor.Family (fun i => (M.map (X.incl i)).hom.level n)
  obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
  choose m hm using fun i => M.formula (X.incl i) r
  have acts : ∀ i, Acts (X.incl i) (m i) := fun i => (hm i).2.2
  have fam : ThomFunctor.Family m :=
    ⟨fun i => closedLevel (X.embedding i) (acts i) (closedQuotient P M.A r),
      finalLevels X.cofinal X.embedding acts⟩
  rcases hr with rfl|rfl
  · exact changeFamily (fun i => ((M.obj (X.stage i)).stages r).1) ((M.obj P).stages r).1
      (fun i => (hm i).1) fam
  · exact changeFamily (fun i => ((M.obj (X.stage i)).stages r).2.1) ((M.obj P).stages r).2.1
      (fun i => (hm i).2.1) (Telescope.suspendFamily (levelCG P M.A r) fam)

end Tower

/-- A specified comparison of telescope points is invertible if its restrictions
form an isomorphism of diagrams. No uniqueness of a lift through a telescope is used. -/
theorem invertComparison [Preadditive H] {U V : Index ⥤ H}
    {c : Cocone U} {d : Cocone V} (hc : TelescopeSpec.Tel U c) (hd : TelescopeSpec.Tel V d)
    (a : U ≅ V) (f : c.pt ⟶ d.pt) (h : ∀ i, c.ι.app i ≫ f = a.hom.app i ≫ d.ι.app i) :
    IsIso f := by
  let t := (Cocone.precompose a.hom).obj d
  have ht : TelescopeSpec.Tel U t := Telescope.transfer hd a (Iso.refl _) (fun i => by simp [t])
  apply Telescope.detect
  intro j
  obtain ⟨u⟩ := Telescope.piColimit hc j
  obtain ⟨v⟩ := Telescope.piColimit ht j
  have e : (Triangles.P j).map f = (u.coconePointUniqueUpToIso v).hom := by
    apply u.hom_ext
    intro i
    rw [u.comp_coconePointUniqueUpToIso_hom v]
    change (Triangles.P j).map (c.ι.app i) ≫ (Triangles.P j).map f =
      (Triangles.P j).map (a.hom.app i ≫ d.ι.app i)
    rw [← Functor.map_comp,h]
  rw [e]
  infer_instance

noncomputable def constant (P : Base B) : Tower P where
  stage _ := P
  incl _ := Over.id P
  step _ := Over.id P
  triangle _ _ := rfl
  embedding _ := IsClosedEmbedding.id
  cofinal _ _ := ⟨⟨0⟩,fun x _ => ⟨x,rfl⟩⟩

theorem Tower.detect [Preadditive H] {X : Tower P} {Y : Tower Q}
    (T : H ⥤ H)
    (ht : TelescopeSpec.Tel ((X.diagram M ⋙ L) ⋙ T)
      (T.mapCocone (L.mapCocone (X.cone M))))
    (f : T.obj (M.T P) ⟶ M.T Q)
    (g : ∀ i, T.obj (M.T (X.stage i)) ⟶ M.T (Y.stage i))
    (hg : ∀ i, IsIso (g i))
    (nat : ∀ {i j} (h : i ≤ j), T.map (M.arrow (X.step h)) ≫ g j =
      g i ≫ M.arrow (Y.step h))
    (fac : ∀ i, T.map (M.arrow (X.incl i)) ≫ f = g i ≫ M.arrow (Y.incl i)) :
    IsIso f := by
  let a : ((X.diagram M ⋙ L) ⋙ T) ≅ Y.diagram M ⋙ L :=
    NatIso.ofComponents (fun i => asIso (g i)) (fun h => nat (leOfHom h))
  exact invertComparison ht (Y.telescope M) a f fac

noncomputable abbrev Left (Z : SH) : H ⥤ H :=
  letI := D.derivedTensor
  D.e.functor ⋙ tensorLeft Z ⋙ D.e.inverse

noncomputable abbrev Right (Z : SH) : H ⥤ H :=
  letI := D.derivedTensor
  D.e.functor ⋙ tensorRight Z ⋙ D.e.inverse

variable [Preadditive H]
theorem Tower.smashLeft (closed : letI := D.tensor; MonoidalClosed Sp.{0})
    (X : Tower P) (Z : SH) :
    TelescopeSpec.Tel _ ((Left D Z).mapCocone (L.mapCocone (X.cone M))) := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  let _ : MonoidalClosed Sp.{0} := closed
  exact Telescope.smash D.d D.maps D.hw D.hc D.e.symm ⟨D.loc⟩ Z _ _ (X.telescope M)

theorem Tower.smashRight (closed : letI := D.tensor; MonoidalClosed Sp.{0})
    (X : Tower P) (Z : SH) :
    TelescopeSpec.Tel _ ((Right D Z).mapCocone (L.mapCocone (X.cone M))) := by
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let e : Right D Z ≅ Left D Z := Functor.isoWhiskerLeft D.e.functor
    (Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight Z).symm D.e.inverse)
  exact Telescope.preserve _ _ e _ (X.smashLeft M D closed Z)

/-- Separate naturality suffices to test invertibility on bounded pairs. -/
theorem invertOnAll (closed : letI := D.tensor; MonoidalClosed Sp.{0})
    (f : ∀ P Q : Base B, (Left D (Tobj M D P)).obj (M.T Q) ⟶ M.T (box F P Q))
    (l : ∀ {P P' : Base B} (u : Over P P') (Q : Base B),
      (Right D (Tobj M D Q)).map (M.arrow u) ≫ f P' Q =
        f P Q ≫ M.arrow (boxMap F u (.id Q)))
    (r : ∀ (P : Base B) {Q Q' : Base B} (v : Over Q Q'),
      (Left D (Tobj M D P)).map (M.arrow v) ≫ f P Q' =
        f P Q ≫ M.arrow (boxMap F (.id P) v))
    (finite : ∀ P Q : Base B, (∃ i, Presented P i) → (∃ j, Presented Q j) → IsIso (f P Q))
    (P Q : Base B) : IsIso (f P Q) := by
  obtain ⟨A⟩ := existsExhaustion F
  have aux (S : Base B) (hs : ∃ i, Presented S i) : IsIso (f S Q) := by
    let X := tower A Q
    let Y := Tower.product F (constant S) X
    exact Tower.detect M (X := X) (Y := Y) _ (X.smashLeft M D closed (Tobj M D S))
      (f S Q) (fun i => f S (X.stage i))
      (fun i => finite _ _ hs (boundedPart F A Q i))
      (fun h => r S (X.step h)) (fun i => r S (X.incl i))
  let X := tower A P
  let Y := Tower.product F X (constant Q)
  exact Tower.detect M (X := X) (Y := Y) _ (X.smashRight M D closed (Tobj M D Q))
    (f P Q) (fun i => f (X.stage i) Q)
    (fun i => aux _ (boundedPart F A P i))
    (fun h => l (X.step h) Q) (fun i => l (X.incl i) Q)

/-- A comparison prior to proving invertibility. -/
noncomputable abbrev Comparison :=
  letI := D.tensor
  ∀ P Q : Base B, orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) ⟶
    orthQ.obj (resolved M D (box F P Q)).C

noncomputable def Commutes (p : Comparison F M D) : Prop :=
  letI := D.tensor
  ∀ {P Q R S : Base B} (u : Over P Q) (v : Over R S),
    orthQ.map (derived.map (M.map u) ⊗ₘ derived.map (M.map v)) ≫ p Q S =
      p P R ≫ orthQ.map (derived.map (M.map (boxMap F u v)))

noncomputable def compareAt (p : Comparison F M D) (P Q : Base B) :
    (Left D (Tobj M D P)).obj (M.T Q) ⟶ M.T (box F P Q) :=
  letI := D.tensor
  letI := D.derivedTensor
  D.e.inverse.map ((tensorComparison M D P Q).hom ≫ p P Q ≫ (resolved M D (box F P Q)).iso.hom) ≫
    D.e.unitIso.inv.app _

omit [Preadditive H] in
theorem compareAt_natural (p : Comparison F M D) (h : Commutes F M D p)
    {S T : Base B} (u : Over P S) (v : Over Q T) :
    letI := D.derivedTensor
    D.e.inverse.map (D.e.functor.map (M.arrow u) ⊗ₘ D.e.functor.map (M.arrow v)) ≫
      compareAt F M D p S T = compareAt F M D p P Q ≫ M.arrow (boxMap F u v) := by
  let _ := D.tensor
  let _ := D.derivedTensor
  unfold compareAt
  rw [← Category.assoc,← Functor.map_comp,← Category.assoc,tensorNatural,
    Category.assoc,← Category.assoc _ (p S T),h,Category.assoc,resolvedNatural]
  simp only [Category.assoc,Functor.map_comp]
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  exact D.e.unitIso.inv.naturality (M.arrow (boxMap F u v))

omit [Preadditive H] in
theorem compareAt_iso (p : Comparison F M D) (P Q : Base B) :
    IsIso (compareAt F M D p P Q) ↔ IsIso (p P Q) := by
  let _ := D.tensor
  let _ := D.derivedTensor
  let a := tensorComparison M D P Q
  let b := (resolved M D (box F P Q)).iso
  constructor
  · intro k
    have t : IsIso (D.e.inverse.map (a.hom ≫ p P Q ≫ b.hom)) := by
      change IsIso (D.e.inverse.map (a.hom ≫ p P Q ≫ b.hom) ≫ D.e.unitIso.inv.app (M.T (box F P Q))) at k
      exact IsIso.of_isIso_comp_right (D.e.inverse.map (a.hom ≫ p P Q ≫ b.hom))
        (D.e.unitIso.inv.app (M.T (box F P Q)))
    have : IsIso (a.hom ≫ p P Q ≫ b.hom) := isIso_of_reflects_iso _ D.e.inverse
    rw [show p P Q = a.inv ≫ (a.hom ≫ p P Q ≫ b.hom) ≫ b.inv by simp]
    infer_instance
  · intro k
    unfold compareAt
    infer_instance

theorem invertModels (closed : letI := D.tensor; MonoidalClosed Sp.{0})
    (p : Comparison F M D) (h : Commutes F M D p)
    (finite : ∀ P Q : Base B, (∃ i, Presented P i) → (∃ j, Presented Q j) → IsIso (p P Q))
    (P Q : Base B) : IsIso (p P Q) := by
  let _ := D.derivedTensor
  have identity (S : Base B) : M.arrow (.id S) = 𝟙 _ := by
    unfold Realization.arrow
    rw [M.identity,CategoryTheory.Functor.map_id]
    rfl
  apply (compareAt_iso F M D p P Q).mp
  refine invertOnAll F M D closed (compareAt F M D p) ?_ ?_
    (fun S T a b => (compareAt_iso F M D p S T).mpr (finite S T a b)) P Q
  · intro S T u R
    have a := compareAt_natural F M D p h u (.id R)
    rw [identity,CategoryTheory.Functor.map_id,tensorHom_id] at a
    exact a
  · intro S R T v
    have a := compareAt_natural F M D p h (.id S) v
    rw [identity,CategoryTheory.Functor.map_id,id_tensorHom] at a
    exact a

end Filtration

open Filtration

/-- Reduction to constructing a natural comparison and computing bounded values.
The comparison itself need only be a morphism on unbounded objects. -/
theorem descentOfComparison (w : M.Invariance)
    (closed : letI := D.tensor; MonoidalClosed Sp.{0})
    (R : ThomRingSpec.Ring M.A) (co : ThomRingSpec.comparison R) (sw : ThomRingSpec.swapHomotopy R)
    (p : Filtration.Comparison F M D) (h : Commutes F M D p)
    (finite : ∀ P Q : Base B, (∃ i, Presented P i) → (∃ j, Presented Q j) → IsIso (p P Q))
    (formula : letI := D.tensor
      ∀ P Q : Base B, (CompactSpace P.X ∨ ∃ r, Presented P r) →
        (CompactSpace Q.X ∨ ∃ s, Presented Q s) → StableInputs M P → StableInputs M Q →
        ∃ (r s : ℕ) (z : C(P.X × Q.X,B.Space)) (k : Placed R P Q r s z)
          (d : ContinuousMap.Homotopy z (box F P Q).f),
          Presented P r ∧ Presented Q s ∧ Presented (target P Q z) (r+s) ∧
          orthQ.map (Generator.input M P r ⊗ₘ Generator.input M Q s) ≫ p P Q ≫
            (resolved M D (box F P Q)).iso.hom = Generator.transportedProduct D w k d) :
    ∃ (C : ∀ P, Resolution M D P) (u : UnitType M D) (ext : ExtType F M D),
      UnitFormula M D u ∧ Natural F M D ext ∧ ThomRingSpec.comparison R ∧
      ThomRingSpec.swapHomotopy R ∧
      ∀ P Q : Base B, (CompactSpace P.X ∨ ∃ r, Presented P r) →
        (CompactSpace Q.X ∨ ∃ s, Presented Q s) →
        StableInputs M P → StableInputs M Q → Geometric F M D C ext R P Q := by
  let _ := D.tensor
  obtain ⟨a,_⟩ := Triangles.additive.{0}
  have hi := invertModels F M D closed p h finite
  let e : ModelPairing F M D := fun P Q => @asIso _ _ _ _ (p P Q) (hi P Q)
  refine ⟨resolved M D,sphereUnit M D,descendPair F M D e,sphereUnit_formula M D,
    descendNatural F M D e h,co,sw,?_⟩
  intro P Q hp hq s t
  have m : Generator.Matches w e R P Q := formula P Q hp hq s t
  exact m.geometric s t
end IndexGeometry.TOP05.ThomFunctor.Exterior
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Filtration
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Block ThomLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Reedy
open LevelSpec
open Generator
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

abbrev Diagram := Index ⥤ Sp.{0}
abbrev ev := evaluation Index Sp.{0}
abbrev W := orthWeak.{0}.functorCategory Index

private def fact := factorData.functorCategory Diagram

private structure Stage (n : ℕ) where
  obj : Diagram ⥤ Sp.{0}
  p : obj ⟶ ev.obj ⟨n⟩
  good : ∀ X, weak orth (p.app X)

private def start : (Functor.const Diagram).obj (⊥_ Sp.{0}) ⟶ ev.obj ⟨0⟩ where
  app _ := initial.to _
  naturality _ _ _ := initialIsInitial.hom_ext _ _

private def advance {n : ℕ} (a : Stage n) :=
  fact.factorizationData (a.p ≫ ev.map (TelescopeSpec.step ⟨n⟩))

private def stages : ∀ n, Stage n
  | 0 => ⟨(fact.factorizationData start).Z,(fact.factorizationData start).p,
      fun X => ((fact.factorizationData start).hp X).2⟩
  | n+1 => ⟨(advance (stages n)).Z,(advance (stages n)).p,
      fun X => ((advance (stages n)).hp X).2⟩

private def next (n : ℕ) : (stages n).obj ⟶ (stages (n+1)).obj :=
  (advance (stages n)).i

private def steps : Index ⥤ Diagram ⥤ Sp.{0} :=
  (show Monotone (ULift.down : Index → ℕ) from fun _ _ h => h).functor ⋙
    CategoryTheory.Functor.ofSequence next

private theorem step_eq (i : Index) : steps.map (TelescopeSpec.step i) = next i.down :=
  CategoryTheory.Functor.ofSequence_map_homOfLE_succ next i.down

/-- Factor the steps successively and functorially in the entire
diagram. The resulting colimit computes the telescope. -/
def replace : Diagram ⥤ Diagram := steps.flip

def project (X : Diagram) : replace.obj X ⟶ X where
  app i := (stages i.down).p.app X
  naturality := by
    obtain ⟨a,_⟩ := Triangles.additive.{0}
    apply Telescope.natural
    intro i
    change (steps.map (TelescopeSpec.step i)).app X ≫ _ = _
    rw [step_eq]
    exact NatTrans.congr_app (advance (stages i.down)).fac X

theorem project_natural {X Y : Diagram} (f : X ⟶ Y) :
    replace.map f ≫ project Y = project X ≫ f := by
  apply NatTrans.ext
  funext i
  exact (stages i.down).p.naturality f

theorem project_weak (X : Diagram) : W (project X) := fun i =>
  JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
    (restriction.map ((project X).app i)).hom ((stages i.down).good X)

theorem step_cof (X : Diagram) (i : Index) :
    cof orth ((replace.obj X).map (TelescopeSpec.step i)) := by
  change cof orth ((steps.map (TelescopeSpec.step i)).app X)
  rw [step_eq]
  exact (advance (stages i.down)).hi X

def total : Diagram ⥤ Sp.{0} := replace ⋙ colim

def includeAt (X : Diagram) (i : Index) : (replace.obj X).obj i ⟶ total.obj X :=
  colimit.ι (replace.obj X) i

theorem include_natural {X Y : Diagram} (f : X ⟶ Y) (i : Index) :
    includeAt X i ≫ total.map f = (replace.map f).app i ≫ includeAt Y i :=
  ι_colimMap (replace.map f) i

def augment {X : Diagram} (c : Cocone X) : total.obj X ⟶ c.pt :=
  colimit.desc _ ((Cocone.precompose (project X)).obj c)

theorem include_augment {X : Diagram} (c : Cocone X) (i : Index) :
    includeAt X i ≫ augment c = (project X).app i ≫ c.ι.app i :=
  colimit.ι_desc _ _

theorem augment_natural {X Y : Diagram} (c : Cocone X) (d : Cocone Y)
    (f : X ⟶ Y) (g : c.pt ⟶ d.pt) (h : ∀ i, c.ι.app i ≫ g = f.app i ≫ d.ι.app i) :
    augment c ≫ g = total.map f ≫ augment d := by
  apply (colimit.isColimit (replace.obj X)).hom_ext
  intro i
  change includeAt X i ≫ _ = includeAt X i ≫ _
  rw [← Category.assoc,include_augment,Category.assoc,h,← Category.assoc,
    ← Category.assoc (includeAt X i),include_natural,Category.assoc ((replace.map f).app i),include_augment,
    ← Category.assoc ((replace.map f).app i)]
  exact congrArg (· ≫ d.ι.app i) (NatTrans.congr_app (project_natural f).symm i)

variable (D : DayModel)
abbrev loc := orthQ ⋙ D.e.inverse

theorem colimitTel [Preadditive H] (X : Diagram) :
    TelescopeSpec.Tel _ ((loc D).mapCocone (colimit.cocone (replace.obj X))) :=
  Telescope.orthTel D.e.symm D.loc (step_cof X) (colimit.isColimit _)

theorem loc_iso {A B : Sp.{0}} (f : A ⟶ B) (h : orthWeak f) : IsIso ((loc D).map f) := by
  have : IsIso (orthQ.map f) := orthWeak.Q_inverts f h
  exact D.e.inverse.map_isIso _

theorem total_inverts : W.IsInvertedBy (total ⋙ orthQ) := by
  intro X Y f hf
  obtain ⟨D⟩ := dayModel
  obtain ⟨a,_⟩ := Triangles.additive.{0}
  have k (i : Index) : IsIso ((loc D).map ((replace.map f).app i)) := by
    have l : IsIso ((loc D).map ((project Y).app i)) := loc_iso D _ (project_weak Y i)
    have p : IsIso ((loc D).map ((project X).app i)) := loc_iso D _ (project_weak X i)
    have q : IsIso ((loc D).map (f.app i)) := loc_iso D _ (hf i)
    have e : (replace.map f).app i ≫ (project Y).app i = (project X).app i ≫ f.app i :=
      NatTrans.congr_app (project_natural f) i
    have : IsIso ((loc D).map ((replace.map f).app i) ≫ (loc D).map ((project Y).app i)) := by
      rw [← Functor.map_comp,e,Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((loc D).map ((project Y).app i))
  let t := Functor.whiskerRight (replace.map f) (loc D)
  have ht : IsIso t := (NatTrans.isIso_iff_isIso_app _).mpr k
  have hi : IsIso ((loc D).map (total.map f)) := by
    apply invertComparison (colimitTel D X) (colimitTel D Y) (asIso t)
    intro i
    change (loc D).map (includeAt X i) ≫ _ =
      (loc D).map ((replace.map f).app i) ≫ (loc D).map (includeAt Y i)
    rw [← Functor.map_comp,include_natural,Functor.map_comp]
  change IsIso (D.e.inverse.map (orthQ.map (total.map f))) at hi
  exact isIso_of_reflects_iso (orthQ.map (total.map f)) D.e.inverse

theorem augment_iso [Preadditive H] {X : Diagram} (c : Cocone X)
    (hc : TelescopeSpec.Tel _ ((loc D).mapCocone c)) : IsIso (orthQ.map (augment c)) := by
  let p := Functor.whiskerRight (project X) (loc D)
  have : IsIso p := (NatTrans.isIso_iff_isIso_app _).mpr
    (fun i => loc_iso D _ (project_weak X i))
  have hi : IsIso ((loc D).map (augment c)) := by
    apply invertComparison (colimitTel D X) hc (asIso p)
    intro i
    change (loc D).map (includeAt X i) ≫ _ =
      (loc D).map ((project X).app i) ≫ (loc D).map (c.ι.app i)
    rw [← Functor.map_comp,include_augment,Functor.map_comp]
  change IsIso (D.e.inverse.map (orthQ.map (augment c))) at hi
  exact isIso_of_reflects_iso _ D.e.inverse

theorem projection_iso (X : Diagram) (i : Index) : IsIso (orthQ.map ((project X).app i)) :=
  orthWeak.Q_inverts _ (project_weak X i)

attribute [local instance] projection_iso

def leg (X : Diagram) (i : Index) : orthQ.obj (X.obj i) ⟶ orthQ.obj (total.obj X) :=
  inv (orthQ.map ((project X).app i)) ≫ orthQ.map (includeAt X i)

theorem leg_augment {X : Diagram} (c : Cocone X) (i : Index) :
    leg X i ≫ orthQ.map (augment c) = orthQ.map (c.ι.app i) := by
  rw [leg,Category.assoc,← Functor.map_comp,include_augment,Functor.map_comp,
    IsIso.inv_hom_id_assoc]

theorem leg_natural {X Y : Diagram} (f : X ⟶ Y) (i : Index) :
    orthQ.map (f.app i) ≫ leg Y i = leg X i ≫ orthQ.map (total.map f) := by
  have h : (project X).app i ≫ f.app i = (replace.map f).app i ≫ (project Y).app i :=
    NatTrans.congr_app (project_natural f).symm i
  unfold leg
  apply (cancel_epi (orthQ.map ((project X).app i))).mp
  rw [← Category.assoc,← Functor.map_comp,h,Functor.map_comp,Category.assoc,
    IsIso.hom_inv_id_assoc,Category.assoc,IsIso.hom_inv_id_assoc,
    ← Functor.map_comp,← Functor.map_comp,include_natural]

open Localization.Construction

def realize : W.Localization ⥤ SH := lift (total ⋙ orthQ) total_inverts

def evaluate (i : Index) : W.Localization ⥤ SH :=
  lift (ev.obj i ⋙ orthQ) (W := W) (fun _ _ _ h => orthWeak.Q_inverts _ (h i))

theorem realize_map {X Y : Diagram} (f : X ⟶ Y) :
    realize.map (W.Q.map f) = orthQ.map (total.map f) := by
  have e := CategoryTheory.Functor.congr_hom (fac (total ⋙ orthQ) total_inverts) f
  exact e.trans (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)

theorem evaluate_map {X Y : Diagram} (f : X ⟶ Y) (i : Index) :
    (evaluate i).map (W.Q.map f) = orthQ.map (f.app i) := by
  have e := CategoryTheory.Functor.congr_hom (fac (ev.obj i ⋙ orthQ) (W := W)
    (fun _ _ g h => orthWeak.Q_inverts _ (h i))) f
  exact e.trans (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)

def legs (i : Index) : W.Q ⋙ evaluate i ⟶ W.Q ⋙ realize where
  app X := leg X i
  naturality := by
    intro X Y f
    change (evaluate i).map (W.Q.map f) ≫ leg Y i = leg X i ≫ realize.map (W.Q.map f)
    rw [realize_map,evaluate_map,leg_natural]

theorem leg_localized {X Y : Diagram} (f : W.Q.obj X ⟶ W.Q.obj Y) (i : Index) :
    (evaluate i).map f ≫ leg Y i = leg X i ≫ realize.map f := by
  have h := (natTransExtension (legs i)).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

structure Augmented where
  diagram : Diagram
  cone : Cocone diagram
  iso : IsIso (orthQ.map (augment cone))

namespace Augmented
attribute [local instance] iso

variable {A B C E : Augmented}

/-- Realize the localized diagram map between the two augmentation
isomorphisms. Naturality follows in the diagram localization before
restricting to any stage. -/
def descend (f : W.Q.obj A.diagram ⟶ W.Q.obj B.diagram) :
    orthQ.obj A.cone.pt ⟶ orthQ.obj B.cone.pt :=
  inv (orthQ.map (augment A.cone)) ≫ realize.map f ≫ orthQ.map (augment B.cone)

theorem descend_restrict (f : W.Q.obj A.diagram ⟶ W.Q.obj B.diagram) (i : Index) :
    orthQ.map (A.cone.ι.app i) ≫ descend (A := A) (B := B) f =
      (evaluate i).map f ≫ orthQ.map (B.cone.ι.app i) := by
  rw [descend,← leg_augment A.cone,← leg_augment B.cone,Category.assoc,
    IsIso.hom_inv_id_assoc,← Category.assoc,← leg_localized,Category.assoc]

theorem descend_natural
    (f : W.Q.obj A.diagram ⟶ W.Q.obj B.diagram)
    (g : W.Q.obj C.diagram ⟶ W.Q.obj E.diagram)
    (u : A.diagram ⟶ C.diagram) (v : B.diagram ⟶ E.diagram)
    (a : A.cone.pt ⟶ C.cone.pt) (b : B.cone.pt ⟶ E.cone.pt)
    (ha : ∀ i, A.cone.ι.app i ≫ a = u.app i ≫ C.cone.ι.app i)
    (hb : ∀ i, B.cone.ι.app i ≫ b = v.app i ≫ E.cone.ι.app i)
    (h : W.Q.map u ≫ g = f ≫ W.Q.map v) :
    orthQ.map a ≫ descend (A := C) (B := E) g =
      descend (A := A) (B := B) f ≫ orthQ.map b := by
  have e := congrArg realize.map h
  rw [Functor.map_comp,Functor.map_comp,realize_map,realize_map] at e
  unfold descend
  apply (cancel_epi (orthQ.map (augment A.cone))).mp
  rw [← Category.assoc,← Functor.map_comp,augment_natural A.cone C.cone u a ha,
    Functor.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc,e,
    Category.assoc,Category.assoc _ _ (orthQ.map b),IsIso.hom_inv_id_assoc,
    Category.assoc,← Functor.map_comp,← Functor.map_comp,augment_natural B.cone E.cone v b hb]

theorem descend_iso (f : W.Q.obj A.diagram ⟶ W.Q.obj B.diagram) [IsIso f] :
    IsIso (descend (A := A) (B := B) f) := by
  unfold descend
  infer_instance

end Augmented

section Diagonal
variable {V U : Type*} [Category* V] [MonoidalCategory V] [Category* U]
    {X Y : Index ⥤ V} (c : Cocone X) (d : Cocone Y) (G : V ⥤ U)

def grid : Cocone (X.prod Y ⋙ tensor V) :=
  (tensor V).mapCocone (show Cocone (X.prod Y) from ⟨(c.pt,d.pt),c.ι.prod d.ι⟩)

def diagonal : Cocone (X.prod' Y ⋙ tensor V) :=
  (tensor V).mapCocone (show Cocone (X.prod' Y) from ⟨(c.pt,d.pt),c.ι.prod' d.ι⟩)

theorem diagonal_colimit
    (row : ∀ i, IsColimit (((tensorLeft (X.obj i)) ⋙ G).mapCocone d))
    (col : IsColimit (((tensorRight d.pt) ⋙ G).mapCocone c)) :
    Nonempty (IsColimit (G.mapCocone (diagonal c d))) := by
  have : (Functor.diag Index).Final := by infer_instance
  apply Nonempty.intro
  refine (Functor.Final.isColimitWhiskerEquiv (Functor.diag Index)
    (G.mapCocone (grid c d))).symm ?_
  let rowCone (s : Cocone ((X.prod Y ⋙ tensor V) ⋙ G)) (i : Index) :
      Cocone (Y ⋙ tensorLeft (X.obj i) ⋙ G) :=
    { pt := s.pt
      ι := {
        app := fun j => s.ι.app (i,j)
        naturality := by
          intro j k f
          have h := s.w (show (i,j) ⟶ (i,k) from (𝟙 i,f))
          change G.map (X.map (𝟙 i) ⊗ₘ Y.map f) ≫ s.ι.app (i,k) = s.ι.app (i,j) at h
          rw [CategoryTheory.Functor.map_id,id_tensorHom] at h
          exact h.trans (Category.comp_id _).symm } }
  have fac (s : Cocone ((X.prod Y ⋙ tensor V) ⋙ G)) (i j : Index) :
      G.map (X.obj i ◁ d.ι.app j) ≫ (row i).desc (rowCone s i) = s.ι.app (i,j) :=
    (row i).fac _ j
  let outer (s : Cocone ((X.prod Y ⋙ tensor V) ⋙ G)) :
      Cocone (X ⋙ tensorRight d.pt ⋙ G) :=
    { pt := s.pt
      ι := {
        app := fun i => (row i).desc (rowCone s i)
        naturality := by
          intro i k f
          apply (row i).hom_ext
          intro j
          have h := s.w (show (i,j) ⟶ (k,j) from (f,𝟙 j))
          change G.map (X.map f ⊗ₘ Y.map (𝟙 j)) ≫ s.ι.app (k,j) = s.ι.app (i,j) at h
          rw [CategoryTheory.Functor.map_id,tensorHom_id] at h
          change G.map (X.obj i ◁ d.ι.app j) ≫ G.map (X.map f ▷ d.pt) ≫
            (row k).desc (rowCone s k) = G.map (X.obj i ◁ d.ι.app j) ≫
            (row i).desc (rowCone s i) ≫ 𝟙 _
          erw [Category.comp_id,fac,← Category.assoc,← G.map_comp,
            whisker_exchange,G.map_comp,Category.assoc,fac,h] } }
  refine { desc := fun s => col.desc (outer s), fac := ?_, uniq := ?_ }
  · intro s p
    rcases p with ⟨i,j⟩
    have k : G.map (c.ι.app i ▷ d.pt) ≫ col.desc (outer s) = (row i).desc (rowCone s i) :=
      col.fac _ i
    change G.map (c.ι.app i ⊗ₘ d.ι.app j) ≫ col.desc (outer s) = s.ι.app (i,j)
    erw [tensorHom_def',G.map_comp,Category.assoc,k,fac]
  · intro s m h
    refine col.uniq (outer s) m ?_
    intro i
    apply (row i).hom_ext
    intro j
    change G.map (X.obj i ◁ d.ι.app j) ≫ G.map (c.ι.app i ▷ d.pt) ≫ m =
      G.map (X.obj i ◁ d.ι.app j) ≫ (row i).desc (rowCone s i)
    erw [fac,← Category.assoc,← G.map_comp,← tensorHom_def']
    exact h (i,j)

end Diagonal

variable {B : BU} (F : BottSystem B) (M : Realization B) {P Q : Base B}

def model (X : Tower P) : Augmented where
  diagram := X.diagram M ⋙ derived
  cone := derived.mapCocone (X.cone M)
  iso := by
    obtain ⟨a,_⟩ := Triangles.additive.{0}
    obtain ⟨D⟩ := dayModel
    let e : derived ⋙ loc D ≅ L :=
      Functor.isoWhiskerLeft derived D.loc ≪≫ roundTrip
    apply augment_iso D
    exact Telescope.preserve _ _ e (X.cone M) (X.telescope M)

section
variable (X : Tower P) (Y : Tower Q) [Preadditive H]

theorem derived_diagonal (closed : letI := D.tensor; MonoidalClosed Sp.{0}) :
    letI := D.derivedTensor
    TelescopeSpec.Tel _ (D.e.inverse.mapCocone
      (diagonal ((L ⋙ D.e.functor).mapCocone (X.cone M))
        ((L ⋙ D.e.functor).mapCocone (Y.cone M)))) := by
  let _ := D.derivedTensor
  apply Telescope.ofPi
  intro j
  apply diagonal_colimit ((L ⋙ D.e.functor).mapCocone (X.cone M))
    ((L ⋙ D.e.functor).mapCocone (Y.cone M)) (D.e.inverse ⋙ Triangles.P j)
  · intro i
    exact (Telescope.piColimit (Y.smashLeft M D closed (Tobj M D (X.stage i))) j).some
  · exact (Telescope.piColimit (X.smashRight M D closed (Tobj M D Q)) j).some

theorem tensorTel (closed : letI := D.tensor; MonoidalClosed Sp.{0}) :
    letI := D.tensor
    TelescopeSpec.Tel _ ((loc D).mapCocone (diagonal (model M X).cone (model M Y).cone)) := by
  let _ := D.tensor
  let _ := D.derivedTensor
  let c := D.e.inverse.mapCocone
    (diagonal ((L ⋙ D.e.functor).mapCocone (X.cone M))
      ((L ⋙ D.e.functor).mapCocone (Y.cone M)))
  let d := (loc D).mapCocone (diagonal (model M X).cone (model M Y).cone)
  let e : ((X.diagram M ⋙ L ⋙ D.e.functor).prod' (Y.diagram M ⋙ L ⋙ D.e.functor) ⋙
      tensor SH) ⋙ D.e.inverse ≅
      ((model M X).diagram.prod' (model M Y).diagram ⋙ tensor Sp.{0}) ⋙ loc D :=
    NatIso.ofComponents (fun i =>
      D.e.inverse.mapIso (tensorComparison M D (X.stage i) (Y.stage i))) (by
        intro i j f
        exact (D.e.inverse.map_comp _ _).symm.trans
          ((congrArg D.e.inverse.map (tensorNatural M D (X.step (leOfHom f))
            (Y.step (leOfHom f)))).trans (D.e.inverse.map_comp _ _)))
  let t : c.pt ≅ d.pt := D.e.inverse.mapIso (tensorComparison M D P Q)
  apply Telescope.transfer (derived_diagonal D M X Y closed) e.symm t
  intro i
  apply (Iso.inv_comp_eq (e.app i)).mpr
  exact (D.e.inverse.map_comp _ _).symm.trans
    ((congrArg D.e.inverse.map (tensorNatural M D (X.incl i) (Y.incl i))).trans
      (D.e.inverse.map_comp _ _))

end

def source (closed : letI := D.tensor; MonoidalClosed Sp.{0}) (X : Tower P) (Y : Tower Q) :
    Augmented := by
  let _ := D.tensor
  refine ⟨_,diagonal (model M X).cone (model M Y).cone,?_⟩
  obtain ⟨a,_⟩ := Triangles.additive.{0}
  exact augment_iso D _ (tensorTel D M X Y closed)

def targetTower (X : Tower P) (Y : Tower Q) : Augmented :=
  model M (X.product F Y)

variable (E : Exhaustion B) (closed : letI := D.tensor; MonoidalClosed Sp.{0})
    {P' Q' : Base B}

abbrev src (P Q : Base B) := source D M closed (tower E P) (tower E Q)
abbrev dst (P Q : Base B) := targetTower F M (tower E P) (tower E Q)

theorem mapSquare {A S C T : Base B} (a : Over A S) (b : Over S T) (c : Over A C) (d : Over C T)
    (e : ∀ x, b.g (a.g x) = d.g (c.g x)) :
    derived.map (M.map a) ≫ derived.map (M.map b) =
      derived.map (M.map c) ≫ derived.map (M.map d) := by
  rw [← Functor.map_comp,← Functor.map_comp,← M.compose,← M.compose,
    show a.thenMap b = c.thenMap d from overExt e]

def sourceMap (u : Over P P') (v : Over Q Q') :
    (src D M E closed P Q).diagram ⟶ (src D M E closed P' Q').diagram := by
  let _ := D.tensor
  refine { app := fun i => derived.map (M.map (push E u i)) ⊗ₘ derived.map (M.map (push E v i))
           naturality := ?_ }
  intro i j f
  change (derived.map (M.map (grow E P (leOfHom f))) ⊗ₘ
    derived.map (M.map (grow E Q (leOfHom f)))) ≫ _ =
    _ ≫ (derived.map (M.map (grow E P' (leOfHom f))) ⊗ₘ
    derived.map (M.map (grow E Q' (leOfHom f))))
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    mapSquare M (grow E P (leOfHom f)) (push E u j) (push E u i) (grow E P' (leOfHom f)) (fun _ => rfl),
    mapSquare M (grow E Q (leOfHom f)) (push E v j) (push E v i) (grow E Q' (leOfHom f)) (fun _ => rfl)]

def targetMap (u : Over P P') (v : Over Q Q') :
    (dst F M E P Q).diagram ⟶ (dst F M E P' Q').diagram where
  app i := derived.map (M.map (boxMap F (push E u i) (push E v i)))
  naturality i j f := mapSquare M
    (boxMap F (grow E P (leOfHom f)) (grow E Q (leOfHom f)))
    (boxMap F (push E u j) (push E v j))
    (boxMap F (push E u i) (push E v i))
    (boxMap F (grow E P' (leOfHom f)) (grow E Q' (leOfHom f))) (fun _ => rfl)

abbrev Pairing := ∀ P Q : Base B,
  W.Q.obj (src D M E closed P Q).diagram ⟶ W.Q.obj (dst F M E P Q).diagram

def NaturalPairing (p : Pairing D F M E closed) : Prop :=
  ∀ {P Q P' Q' : Base B} (u : Over P P') (v : Over Q Q'),
    W.Q.map (sourceMap D M E closed u v) ≫ p P' Q' =
      p P Q ≫ W.Q.map (targetMap F M E u v)

def globalMap (p : Pairing D F M E closed) : Filtration.Comparison F M D :=
  fun P Q => Augmented.descend (A := src D M E closed P Q) (B := dst F M E P Q) (p P Q)

theorem global_natural (p : Pairing D F M E closed) (h : NaturalPairing D F M E closed p) :
    Commutes F M D (globalMap D F M E closed p) := by
  let _ := D.tensor
  intro P P' Q Q' u v
  refine Augmented.descend_natural (A := src D M E closed P Q) (B := dst F M E P Q)
    (C := src D M E closed P' Q') (E := dst F M E P' Q') (p P Q) (p P' Q')
    (sourceMap D M E closed u v) (targetMap F M E u v)
    (derived.map (M.map u) ⊗ₘ derived.map (M.map v))
    (derived.map (M.map (boxMap F u v))) ?_ ?_ (h u v)
  · intro i
    change (derived.map (M.map (inc E P i)) ⊗ₘ derived.map (M.map (inc E Q i))) ≫ _ =
      (derived.map (M.map (push E u i)) ⊗ₘ derived.map (M.map (push E v i))) ≫
      (derived.map (M.map (inc E P' i)) ⊗ₘ derived.map (M.map (inc E Q' i)))
    rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      mapSquare M (inc E P i) u (push E u i) (inc E P' i) (fun _ => rfl),
      mapSquare M (inc E Q i) v (push E v i) (inc E Q' i) (fun _ => rfl)]
  · intro i
    exact mapSquare M (boxMap F (inc E P i) (inc E Q i)) (boxMap F u v)
      (boxMap F (push E u i) (push E v i)) (boxMap F (inc E P' i) (inc E Q' i)) (fun _ => rfl)

theorem global_restrict (p : Pairing D F M E closed) (P Q : Base B) (i : Index) :
    letI := D.tensor
    orthQ.map (derived.map (M.map (inc E P i)) ⊗ₘ derived.map (M.map (inc E Q i))) ≫
      globalMap D F M E closed p P Q =
    (evaluate i).map (p P Q) ≫ orthQ.map (derived.map (M.map (boxMap F (inc E P i) (inc E Q i)))) :=
  Augmented.descend_restrict (A := src D M E closed P Q) (B := dst F M E P Q) (p P Q) i

def AtStage (w : M.Invariance) (R : ThomRingSpec.Ring M.A) (P Q : Base B)
    (f : letI := D.tensor
         orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) ⟶
           orthQ.obj (resolved M D (box F P Q)).C) : Prop :=
  letI := D.tensor
  ∃ (r s : ℕ) (z : C(P.X × Q.X,B.Space)) (k : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f),
    Presented P r ∧ Presented Q s ∧ Presented (target P Q z) (r+s) ∧
    orthQ.map (Generator.input M P r ⊗ₘ Generator.input M Q s) ≫ f ≫
      (resolved M D (box F P Q)).iso.hom = transportedProduct D w k d

theorem retraction (j : Over P P') (u : Over P' P) (h : ∀ x, u.g (j.g x) = x) :
    derived.map (M.map j) ≫ derived.map (M.map u) = 𝟙 _ := by
  rw [← Functor.map_comp,← M.compose,show j.thenMap u = Over.id P from overExt h,
    M.identity,CategoryTheory.Functor.map_id]

theorem readBack (w : M.Invariance) (R : ThomRingSpec.Ring M.A)
    (j : Over P P') (k : Over Q Q') (u : Over P' P) (v : Over Q' Q)
    (a : ∀ x, u.g (j.g x) = x) (b : ∀ y, v.g (k.g y) = y) :
    letI := D.tensor
    ∀ (f : orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) ⟶
        orthQ.obj (resolved M D (box F P Q)).C)
      (g : orthQ.obj ((resolved M D P').C ⊗ (resolved M D Q').C) ⟶
        orthQ.obj (resolved M D (box F P' Q')).C),
      orthQ.map (derived.map (M.map u) ⊗ₘ derived.map (M.map v)) ≫ f =
        g ≫ orthQ.map (derived.map (M.map (boxMap F u v))) →
      AtStage D F M w R P' Q' g → AtStage D F M w R P Q f := by
  let _ := D.tensor
  rintro f g h ⟨r,s,z,p,d,hp,hq,hz,e⟩
  refine ⟨r,s,_,Placed.pull j k p,restrictSum d j k,hp.pull j,hq.pull k,
    hz.pull (mapTarget j k z),?_⟩
  have l : f = orthQ.map (derived.map (M.map j) ⊗ₘ derived.map (M.map k)) ≫
      g ≫ orthQ.map (derived.map (M.map (boxMap F u v))) := by
    rw [← h,← Category.assoc,← Functor.map_comp,tensorHom_comp_tensorHom,
      retraction M j u a,retraction M k v b,id_tensorHom_id,CategoryTheory.Functor.map_id,
      Category.id_comp]
  have q : M.arrow (boxMap F j k) ≫ M.arrow (boxMap F u v) = 𝟙 _ := by
    rw [← arrowThen,show (boxMap F j k).thenMap (boxMap F u v) = Over.id (box F P Q)
      from overExt (fun x => Prod.ext (a x.1) (b x.2))]
    unfold Realization.arrow
    rw [M.identity,CategoryTheory.Functor.map_id]
    rfl
  rw [l,Category.assoc,Category.assoc,resolvedNatural,
    ← Category.assoc,inputs_natural,Category.assoc,← Category.assoc _ _ (D.e.functor.map _),
    ← Category.assoc _ _ (D.e.functor.map _),e,← Category.assoc,transported_natural,
    Category.assoc,← Functor.map_comp,q,CategoryTheory.Functor.map_id,Category.comp_id]

def Covered (P : Base B) (i : Index) := ∀ x, P.f x ∈ E.sets i

theorem eventuallyCovered (P : Base B) (h : CompactSpace P.X ∨ ∃ r, Presented P r) :
    ∃ i, ∀ j, i ≤ j → Covered E P j := by
  obtain ⟨S,c,⟨u⟩⟩ := compactSource P h
  obtain ⟨i,hi⟩ := E.captures _ (isCompact_range S.f.continuous)
  exact ⟨i,fun j hij x => E.mono hij (hi ⟨u.g x,u.over x⟩)⟩

def sectionAtStage {i : Index} (h : Covered E P i) : Over P (part E P i) :=
  ⟨⟨fun x => ⟨x,h x⟩,continuous_id.subtype_mk _⟩,fun _ => rfl⟩

/-- For bounded presentations, both bases admit sections at a common
stage. Pull back the same placement and its path along those sections. -/
theorem global_formula (w : M.Invariance) (R : ThomRingSpec.Ring M.A)
    (p : Pairing D F M E closed) (P Q : Base B)
    (hp : CompactSpace P.X ∨ ∃ r, Presented P r)
    (hq : CompactSpace Q.X ∨ ∃ s, Presented Q s)
    (e : ∀ i, AtStage D F M w R (part E P i) (part E Q i) ((evaluate i).map (p P Q))) :
    AtStage D F M w R P Q (globalMap D F M E closed p P Q) := by
  let _ := D.tensor
  obtain ⟨i,a⟩ := eventuallyCovered E P hp
  obtain ⟨j,b⟩ := eventuallyCovered E Q hq
  let n := max i j
  exact readBack D F M w R (sectionAtStage E (a n (le_max_left _ _)))
    (sectionAtStage E (b n (le_max_right _ _))) (inc E P n) (inc E Q n)
    (fun _ => rfl) (fun _ => rfl) _ _ (global_restrict D F M E closed p P Q n) (e n)

theorem covered_iso {i : Index} (h : Covered E P i) : IsIso (derived.map (M.map (inc E P i))) :=
  ⟨derived.map (M.map (sectionAtStage E h)),
    retraction M _ _ (fun _ => Subtype.ext rfl), retraction M _ _ (fun _ => rfl)⟩

theorem global_invertible (p : Pairing D F M E closed) (P Q : Base B)
    (hp : ∃ r, Presented P r) (hq : ∃ s, Presented Q s)
    (e : ∀ i, IsIso ((evaluate i).map (p P Q))) :
    IsIso (globalMap D F M E closed p P Q) := by
  let _ := D.tensor
  obtain ⟨i,a⟩ := eventuallyCovered E P (.inr hp)
  obtain ⟨j,b⟩ := eventuallyCovered E Q (.inr hq)
  let n := max i j
  have c := a n (le_max_left _ _)
  have d := b n (le_max_right _ _)
  have l := covered_iso M E c
  have r := covered_iso M E d
  let t := boxMap F (inc E P n) (inc E Q n)
  let k := boxMap F (sectionAtStage E c) (sectionAtStage E d)
  have m : IsIso (derived.map (M.map t)) :=
    ⟨derived.map (M.map k),retraction M t k (fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)),
      retraction M k t (fun _ => rfl)⟩
  have eq := global_restrict D F M E closed p P Q n
  have he := e n
  have hm : IsIso (orthQ.map (derived.map (M.map t))) := orthQ.map_isIso _
  have hc : IsIso (orthQ.map (derived.map (M.map (inc E P n)) ⊗ₘ
      derived.map (M.map (inc E Q n))) ≫ globalMap D F M E closed p P Q) := by
    rw [eq]
    change IsIso ((evaluate n).map (p P Q) ≫ orthQ.map (derived.map (M.map t)))
    infer_instance
  exact IsIso.of_isIso_comp_left (orthQ.map (derived.map (M.map (inc E P n)) ⊗ₘ
    derived.map (M.map (inc E Q n)))) _

theorem assemble (w : M.Invariance) (R : ThomRingSpec.Ring M.A)
    (co : ThomRingSpec.comparison R) (sw : ThomRingSpec.swapHomotopy R)
    (p : Pairing D F M E closed) (h : NaturalPairing D F M E closed p)
    (e : ∀ P Q i, IsIso ((evaluate i).map (p P Q)))
    (k : ∀ P Q i, AtStage D F M w R (part E P i) (part E Q i) ((evaluate i).map (p P Q))) :
    ∃ (C : ∀ P, Resolution M D P) (u : UnitType M D) (ext : ExtType F M D),
      UnitFormula M D u ∧ Natural F M D ext ∧ ThomRingSpec.comparison R ∧
      ThomRingSpec.swapHomotopy R ∧
      ∀ P Q : Base B, (CompactSpace P.X ∨ ∃ r, Presented P r) →
        (CompactSpace Q.X ∨ ∃ s, Presented Q s) →
        StableInputs M P → StableInputs M Q → Geometric F M D C ext R P Q := by
  apply descentOfComparison F M D w closed R co sw (globalMap D F M E closed p)
    (global_natural D F M E closed p h)
  · exact fun P Q a b => global_invertible D F M E closed p P Q a b (e P Q)
  · exact fun P Q a b _ _ => global_formula D F M E closed w R p P Q a b (k P Q)

theorem classify_natural (u : Over P P') (i : Index) :
    (push E u i).thenMap (classify E P' i) = classify E P i :=
  overExt (fun x => Subtype.ext (u.over x.val))

namespace ChartsAt
variable {F M E} {R : ThomRingSpec.Ring M.A} (c : ChartsAt F M E R) (w : M.Invariance)

def product (P Q : Base B) (i : Index) :
    letI := D.tensor
    orthQ.obj (freeAt M (part E P i) (c.rank i) ⊗ freeAt M (part E Q i) (c.rank i)) ⟶
      Tobj M D (box F (part E P i) (part E Q i)) :=
  transportedProduct D w (Placed.pull (classify E P i) (classify E Q i) (c.placed i))
    (restrictSum (c.path i) (classify E P i) (classify E Q i))

theorem product_natural (u : Over P P') (v : Over Q Q') (i : Index) :
    letI := D.tensor
    orthQ.map (reindex M (push E u i) (c.rank i) ⊗ₘ reindex M (push E v i) (c.rank i)) ≫
      c.product D w P' Q' i =
    c.product D w P Q i ≫ D.e.functor.map (M.arrow (boxMap F (push E u i) (push E v i))) := by
  let _ := D.tensor
  let a := (push E u i).thenMap (classify E P' i)
  let b := (push E v i).thenMap (classify E Q' i)
  have e : c.product D w P Q i =
      transportedProduct D w (Placed.pull a b (c.placed i)) (restrictSum (c.path i) a b) := by
    unfold a b
    rw [classify_natural,classify_natural]
    rfl
  rw [e]
  exact transported_natural D w
    (Placed.pull (classify E P' i) (classify E Q' i) (c.placed i))
    (restrictSum (c.path i) (classify E P' i) (classify E Q' i)) (push E u i) (push E v i)

end ChartsAt

/-- At a fixed stage the free-generator calculation is expressed entirely in
terms of the universal chart and its pullbacks. -/
def Evaluates (w : M.Invariance) (R : ThomRingSpec.Ring M.A) (c : ChartsAt F M E R)
    (p : Pairing D F M E closed) : Prop :=
  letI := D.tensor
  ∀ P Q i,
    orthQ.map (Generator.input M (part E P i) (c.rank i) ⊗ₘ
      Generator.input M (part E Q i) (c.rank i)) ≫ (evaluate i).map (p P Q) ≫
        (resolved M D (box F (part E P i) (part E Q i))).iso.hom =
      c.product D w P Q i

theorem evaluated (w : M.Invariance) (R : ThomRingSpec.Ring M.A) (c : ChartsAt F M E R)
    (p : Pairing D F M E closed) (h : Evaluates D F M E closed w R c p)
    (P Q : Base B) (i : Index) :
    AtStage D F M w R (part E P i) (part E Q i) ((evaluate i).map (p P Q)) := by
  let u := classify E P i
  let v := classify E Q i
  exact ⟨_,_,_,Placed.pull u v (c.placed i),restrictSum (c.path i) u v,
    (c.pres i).pull u,(c.pres i).pull v,(c.sum i).pull (mapTarget u v _),h P Q i⟩

end Reedy
end IndexGeometry.TOP05.ThomFunctor.Exterior.Filtration

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Spans
open CategoryTheory OrthogonalComparison OrthogonalSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Rectification
variable (R : Rectification)
variable {A B A' B' : (WD O).Localization}

/-- Transport an isomorphism of strict spans back to the localized
category of sequences. -/
def onDiagrams (e : (strict oid).obj A ≅ (strict oid).obj B) : A ≅ B :=
  (R.compare.app A).symm ≪≫ R.rect.mapIso e ≪≫ R.compare.app B

theorem natural (e : (strict oid).obj A ≅ (strict oid).obj B)
    (e' : (strict oid).obj A' ≅ (strict oid).obj B') (u : A ⟶ A') (v : B ⟶ B')
    (h : (strict oid).map u ≫ e'.hom = e.hom ≫ (strict oid).map v) :
    u ≫ (R.onDiagrams e').hom = (R.onDiagrams e).hom ≫ v := by
  have a : u ≫ R.compare.inv.app A' =
      R.compare.inv.app A ≫ R.rect.map ((strict oid).map u) := R.compare.inv.naturality u
  have b : R.rect.map ((strict oid).map v) ≫ R.compare.hom.app B' =
      R.compare.hom.app B ≫ v := R.compare.hom.naturality v
  change u ≫ R.compare.inv.app A' ≫ R.rect.map e'.hom ≫ R.compare.hom.app B' =
    (R.compare.inv.app A ≫ R.rect.map e.hom ≫ R.compare.hom.app B) ≫ v
  rw [← Category.assoc,a,Category.assoc,← Category.assoc _ (R.rect.map e'.hom),
    ← R.rect.map_comp,h,R.rect.map_comp,Category.assoc,b,Category.assoc,Category.assoc]

/-- The comparison with evaluation cancels against the one with strict
sequences, on both ends of the isomorphism. -/
theorem evaluate (e : (strict oid).obj A ≅ (strict oid).obj B) (n : ℕ) :
    (evalD O n).map (R.onDiagrams e).hom = (ev O n).map e.hom := by
  have a (Z : (WD O).Localization) :
      (R.atNode n).hom.app ((strict oid).obj Z) ≫ (evalD O n).map (R.compare.hom.app Z) = 𝟙 _ :=
    R.agrees Z n
  have b : (evalD O n).map (R.compare.inv.app A) =
      (R.atNode n).hom.app ((strict oid).obj A) := by
    apply (cancel_mono ((evalD O n).map (R.compare.hom.app A))).mp
    rw [← Functor.map_comp,R.compare.inv_hom_id_app,CategoryTheory.Functor.map_id,a]
    rfl
  have h : (ev O n).map e.hom ≫ (R.atNode n).hom.app ((strict oid).obj B) =
      (R.atNode n).hom.app ((strict oid).obj A) ≫ (evalD O n).map (R.rect.map e.hom) :=
    (R.atNode n).hom.naturality e.hom
  change (evalD O n).map
      (R.compare.inv.app A ≫ R.rect.map e.hom ≫ R.compare.hom.app B) = _
  rw [Functor.map_comp,Functor.map_comp,b,← Category.assoc,← h,Category.assoc,a,Category.comp_id]
end Rectification

theorem strict_map {A B : Diagram} (f : A ⟶ B) :
    (strict oid).map ((WD O).Q.map f) = (pointwise O).Q.map ((ofDiagram oid).map f) := by
  unfold strict
  rw [lift_map]
  rfl

end IndexGeometry.TOP05.ThomFunctor.Exterior.Spans

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Block ThomLevels Generator
open scoped Enriched
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The same derived functor acts on ordinary stable maps and on
localized diagrams of spans. -/
abbrev prolongStable := Spans.induced derived canonical.weak
abbrev prolongSpans := Spans.act derived canonical.weak

theorem prolongStable_map {X Y : Seq.{0}} (f : X ⟶ Y) :
    prolongStable.map (L.map f) = orthQ.map (derived.map f) := by
  change (Spans.induced derived canonical.weak).map (OrderedSmash.W.Q.map f) = _
  unfold Spans.induced
  rw [Spans.lift_map]
  rfl

theorem prolongSpans_map {X Y : OrderedSmash.Chain} (f : X ⟶ Y) :
    prolongSpans.map (OrderedSmash.loc.map f) =
      loc.map ((Spans.action derived canonical.weak).map f) := by
  unfold prolongSpans Spans.act OrderedSmash.loc
  rw [Spans.lift_map]
  rfl

theorem prolongSpans_node {X Y : Spans.LC OrderedSmash.W} (f : X ⟶ Y) (n : ℕ) :
    (Spans.ev Spans.O n).map (prolongSpans.map f) =
      prolongStable.map ((Spans.ev OrderedSmash.W n).map f) := by
  have h := (Spans.actEv derived canonical.weak n).hom.naturality f
  change (Spans.ev Spans.O n).map (prolongSpans.map f) ≫ 𝟙 _ =
    𝟙 _ ≫ prolongStable.map ((Spans.ev OrderedSmash.W n).map f) at h
  rwa [Category.comp_id,Category.id_comp] at h

/-- A free generator can be evaluated before or after applying a sequential map.
Only the projected values of its lifts have to agree. -/
theorem stage_post {X Y : Seq.{0}} {K : Spaces.Objects.{0}} {n : ℕ}
    (c : liftsTrivial K) (a : BasedMap K.val (X.obj.stage n))
    (b : BasedMap K.val (Y.obj.stage n)) (f : X ⟶ Y)
    (h : ∀ x, f.hom.level n (a x) = b x) :
    orthQ.map (stage (Y := X) c a) ≫ orthQ.map (derived.map f) =
      orthQ.map (stage (Y := Y) c b) := by
  have i : freeMapAt (K := K) (N := K) n (.id _) = 𝟙 _ := (Enriched.freeFunctor n).map_id K
  have k := stage_natural c c a b (.id _) f h
  rwa [i,CategoryTheory.Functor.map_id,Category.id_comp] at k

variable {B : BU} {F : BottSystem B} {M : Realization B} (D : DayModel)
  {P Q : Base B} {r : ℕ} {Y : Seq.{0}} {R : ThomRingSpec.Ring M.A}
  {z : C(P.X × Q.X,B.Space)}

theorem paired_post (b : OrderedSmash.FreePair M P Q r Y) (p : Placed R P Q r r z)
    (f : Y ⟶ (M.obj (target P Q z)).E)
    (h : (f.hom.level (2*(r+r))).comp b.gen =
      (OrderedSmash.castSpace ((M.obj (target P Q z)).stages (r+r)).1.symm).comp
        (smashPair p.compatible)) :
    letI := D.tensor
    orthQ.map (paired M D b) ≫ orthQ.map (derived.map f) =
      orthQ.map (productMap (M := M) D p.compatible) := by
  let _ := D.tensor
  unfold paired productMap output
  rw [Functor.map_comp,Functor.map_comp,Category.assoc]
  apply congrArg (_ ≫ ·)
  apply stage_post
  intro x
  exact congrArg (fun u : BasedMap (Block.source P Q M.A r r)
    ((M.obj (target P Q z)).E.obj.stage (2*(r+r))) =>
      u (smashMap (Generator.project (rankSpace M P r)) (Generator.project (rankSpace M Q r)) x)) h

theorem prolong_arrow (u : Over P Q) :
    prolongStable.map (M.arrow u) ≫ (resolved M D Q).iso.hom =
      (resolved M D P).iso.hom ≫ D.e.functor.map (M.arrow u) := by
  rw [show prolongStable.map (M.arrow u) = orthQ.map (derived.map (M.map u))
    from prolongStable_map (M.map u)]
  exact resolvedNatural M D u

/-- Compare transports using the two faces of the given path. This works
for arbitrary localized sequential maps, without choosing representatives. -/
theorem prolong_faces (w : M.Invariance) (d : ContinuousMap.Homotopy z (box F P Q).f)
    (e : L.obj Y ⟶ M.T (box F P Q)) (f : Y ⟶ (M.obj (target P Q z)).E)
    (h : e ≫ M.arrow (lastFace d) = L.map f ≫ M.arrow (firstFace d)) :
    prolongStable.map e ≫ (resolved M D (box F P Q)).iso.hom =
      orthQ.map (derived.map f) ≫ (resolved M D (target P Q z)).iso.hom ≫
        D.e.functor.map (sumIso M w d).hom := by
  have : IsIso (M.arrow (lastFace d)) := w _ (sectionWeak _ 1)
  apply (cancel_mono (D.e.functor.map (M.arrow (lastFace d)))).mp
  simp only [Category.assoc]
  rw [← prolong_arrow,← Category.assoc,← prolongStable.map_comp,h,prolongStable.map_comp,Category.assoc,
    prolong_arrow,prolongStable_map,← D.e.functor.map_comp,sumIso_face]

/-- Identify the composite on the free inputs, including the ordered
coordinate placement and the transport to the chosen Bott sum. -/
theorem geometric_formula (w : M.Invariance) (b : OrderedSmash.FreePair M P Q r Y)
    (p : Placed R P Q r r z) (d : ContinuousMap.Homotopy z (box F P Q).f)
    (e : L.obj Y ⟶ M.T (box F P Q)) (h : OrderedSmash.Formula F M b R d e) :
    letI := D.tensor
    orthQ.map (paired M D b) ≫ prolongStable.map e ≫ (resolved M D (box F P Q)).iso.hom =
      transportedProduct D w p d := by
  let _ := D.tensor
  obtain ⟨a,f,ha,hf,he⟩ := h
  have eq : a = smashPair p.compatible := by
    apply BasedMap.ext
    intro t
    rcases source_cases t with ht | ⟨x,y,v,u,hv,hu,_,_,ht⟩
    · rw [ht]
      exact a.point_eq.trans (smashPair p.compatible).point_eq.symm
    · rw [ht]
      exact (ha x y v u hv hu).choose_spec
  subst a
  rw [prolong_faces D w d e f he,← Category.assoc,paired_post D b p f hf]
  rfl

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Filtration.Reedy
open CategoryTheory MonoidalCategory
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Block
open Interchange (prolongSpans prolongStable)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Descent

variable {B : BU} (D : DayModel) (F : BottSystem B) (M : Realization B) (E : Exhaustion B)
  {P Q S T : Base B}

/-- The source of the Day comparison is precisely the strict span diagram
of the diagonal tensor. -/
theorem strictSource (closed : letI := D.tensor; MonoidalClosed Sp.{0})
    (u : Over P S) (v : Over Q T) :
    (Spans.strict Spans.oid).map (W.Q.map (sourceMap D M E closed u v)) =
      Interchange.loc.map (Interchange.srcMap M Interchange.canonical D E u v) := by
  rw [Spans.strict_map]
  rfl

/-- Prolonging the strict box tower sends the backward identity to
the image of an identity. Make the comparison by identity components. -/
def boxTransition (P Q : Base B) :
    (Spans.action derived Interchange.canonical.weak).obj (OrderedSmash.boxes F M E P Q) ⟶
      (Spans.ofDiagram Spans.oid).obj (dst F M E P Q).diagram where
  node _ := 𝟙 _
  edge _ := 𝟙 _
  back n := by
    change derived.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id]
  forth n := (Category.comp_id _).trans (Category.id_comp _).symm

def boxIso (P Q : Base B) :
    prolongSpans.obj (OrderedSmash.loc.obj (OrderedSmash.boxes F M E P Q)) ≅
      (Spans.strict Spans.oid).obj (W.Q.obj (dst F M E P Q).diagram) :=
  Interchange.invert (boxTransition F M E P Q) ⟨fun _ => Spans.oid _,fun _ => Spans.oid _⟩

theorem boxIso_node (P Q : Base B) (n : ℕ) :
    (Spans.ev Spans.O n).map (boxIso F M E P Q).hom = 𝟙 _ := by
  refine (Interchange.node_map (boxTransition F M E P Q) n).trans ?_
  exact orthQ.map_id _

theorem boxIso_natural (u : Over P S) (v : Over Q T) :
    prolongSpans.map (OrderedSmash.loc.map (OrderedSmash.boxesMap F M E u v)) ≫
      (boxIso F M E S T).hom =
    (boxIso F M E P Q).hom ≫ (Spans.strict Spans.oid).map (W.Q.map (targetMap F M E u v)) := by
  let a := (Spans.action derived Interchange.canonical.weak).map (OrderedSmash.boxesMap F M E u v)
  let b := (Spans.ofDiagram Spans.oid).map (targetMap F M E u v)
  have h : a ≫ boxTransition F M E S T = boxTransition F M E P Q ≫ b := by
    apply Spans.Hom.ext <;> funext n <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [Interchange.prolongSpans_map,Spans.strict_map]
  change Interchange.loc.map a ≫ Interchange.loc.map (boxTransition F M E S T) =
    Interchange.loc.map (boxTransition F M E P Q) ≫ Interchange.loc.map b
  rw [← Functor.map_comp,← Functor.map_comp,h]

variable {D F M E} {R : ThomRingSpec.Ring M.A} {c : ChartsAt F M E R}
  {X : OrderedSmash M E c.rank} (d : Interchange.Concrete M D E X)
  (g : OrderedSmash.Geometry F M E c X) (closed : letI := D.tensor; MonoidalClosed Sp.{0})

/-- Compose the two comparisons in the localization of span diagrams.
Both comparisons use the same ranks, placements and ordered smash. -/
def spans (P Q : Base B) :
    (Spans.strict Spans.oid).obj (W.Q.obj (src D M E closed P Q).diagram) ≅
      (Spans.strict Spans.oid).obj (W.Q.obj (dst F M E P Q).diagram) :=
  d.iso P Q ≪≫ prolongSpans.mapIso (g.iso P Q) ≪≫ boxIso F M E P Q

theorem spans_natural (u : Over P S) (v : Over Q T) :
    (Spans.strict Spans.oid).map (W.Q.map (sourceMap D M E closed u v)) ≫
        (spans d g closed S T).hom =
      (spans d g closed P Q).hom ≫
        (Spans.strict Spans.oid).map (W.Q.map (targetMap F M E u v)) := by
  have h := congrArg prolongSpans.map (g.natural u v)
  rw [Functor.map_comp,Functor.map_comp,Interchange.prolongSpans_map] at h
  dsimp only [spans,Iso.trans_hom,Functor.mapIso_hom]
  rw [strictSource,← Category.assoc,d.natural,Category.assoc,← Category.assoc _ _ (boxIso _ _ _ _ _).hom,
    h,Category.assoc,boxIso_natural,Category.assoc,Category.assoc]

theorem spans_node (P Q : Base B) (n : ℕ) :
    (Spans.ev Spans.O n).map (spans d g closed P Q).hom =
      (Spans.ev Spans.O n).map (d.iso P Q).hom ≫
        prolongStable.map ((Spans.ev OrderedSmash.W n).map (g.iso P Q).hom) := by
  dsimp only [spans,Iso.trans_hom,Functor.mapIso_hom]
  rw [Functor.map_comp,Functor.map_comp,Interchange.prolongSpans_node,boxIso_node,Category.comp_id]

variable (ρ : Spans.Rectification)

def pairing : Pairing D F M E closed :=
  fun P Q => (ρ.onDiagrams (spans d g closed P Q)).hom

theorem natural : NaturalPairing D F M E closed (pairing d g closed ρ) :=
  fun u v => ρ.natural _ _ _ _ (spans_natural d g closed u v)

theorem invertible (P Q : Base B) (i : Index) :
    IsIso ((evaluate i).map (pairing d g closed ρ P Q)) := by
  unfold pairing
  infer_instance

theorem node (P Q : Base B) (n : ℕ) :
    (evaluate ⟨n⟩).map (pairing d g closed ρ P Q) =
      (Spans.ev Spans.O n).map (d.iso P Q).hom ≫
        prolongStable.map ((Spans.ev OrderedSmash.W n).map (g.iso P Q).hom) :=
  (ρ.evaluate (spans d g closed P Q) n).trans (spans_node d g closed P Q n)

theorem formula (w : M.Invariance) :
    Evaluates D F M E closed w R c (pairing d g closed ρ) := by
  let _ := D.tensor
  rintro P Q ⟨n⟩
  rw [node,Category.assoc,← Category.assoc,d.formula]
  exact Interchange.geometric_formula D w (X.node P Q n)
    (Placed.pull (classify E P ⟨n⟩) (classify E Q ⟨n⟩) (c.placed ⟨n⟩))
    (restrictSum (c.path ⟨n⟩) (classify E P ⟨n⟩) (classify E Q ⟨n⟩)) _ (g.formula P Q n)

end Descent
end IndexGeometry.TOP05.ThomFunctor.Exterior.Filtration.Reedy

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open Filtration Filtration.Reedy

/-- The global natural derived exterior product and its ordered geometric
formula on bounded bases with stable inputs. -/
theorem exteriorDescent : exteriorDescentSpec := by
  intro B F M w
  obtain ⟨D,⟨closed⟩⟩ := closedDayModel
  obtain ⟨E⟩ := existsExhaustion F
  obtain ⟨R,c,X,co,sw,⟨g⟩⟩ := smashGeometry F M w E
  obtain ⟨d⟩ := Interchange.concreteComparison M D E X
  obtain ⟨ρ⟩ := Spans.rectification
  let p := Descent.pairing d g closed ρ
  have h := Descent.formula d g closed ρ w
  obtain ⟨C,u,ext,k⟩ := Filtration.Reedy.assemble D F M E closed w R co sw p
    (Descent.natural d g closed ρ) (Descent.invertible d g closed ρ)
    (evaluated D F M E closed w R c p h)
  exact ⟨D,C,u,ext,R,k⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior
