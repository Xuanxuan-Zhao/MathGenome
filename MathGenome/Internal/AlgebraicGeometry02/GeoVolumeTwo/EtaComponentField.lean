import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaComponentField
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GeometricIntegrality
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularLocalLowDimension
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Stalk

open AlgebraicGeometry CategoryTheory Limits
open TopologicalSpace
universe u
namespace GeoVolumeTwo.EtaComponentField

private lemma stableClosed {X : Scheme.{u}} [NoetherianSpace X] {s : Set X}
    (h : StableUnderSpecialization s) (g : StableUnderGeneralization s) : IsClosed s := by
  let C := {Z ∈ irreducibleComponents X | Z ⊆ s}
  have fin : C.Finite := NoetherianSpace.finite_irreducibleComponents.subset (fun _ a => a.1)
  have eq : s = ⋃ Z ∈ C, Z := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun Z hZ => hZ.2)
    have hi := irreducibleComponent_mem_irreducibleComponents x
    have hp := hi.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hi)
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨hi, fun y hy => h (hp.specializes hy)
      (g (hp.specializes mem_irreducibleComponent) hx)⟩, mem_irreducibleComponent⟩
  rw [eq]
  exact fin.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

private lemma stableOpen {X : Scheme.{u}} [NoetherianSpace X] {s : Set X}
    (h : IsClosed s) (g : StableUnderGeneralization s) : IsOpen s :=
  isClosed_compl_iff.mp (stableClosed (stableUnderSpecialization_compl_iff.mpr g)
    (stableUnderGeneralization_compl_iff.mpr h.stableUnderSpecialization))

private lemma componentOpen {X : Scheme.{u}} [NoetherianSpace X] (x : X) :
    IsOpen (connectedComponent x) := by
  apply stableOpen isClosed_connectedComponent
  intro a b e ha
  rw [connectedComponent_eq ha]
  exact isPreconnected_singleton.closure.subset_connectedComponent
    (specializes_iff_mem_closure.mp e) (subset_closure (Set.mem_singleton b))

private lemma integralOfStalks (X : Scheme.{u}) [NoetherianSpace X] [ConnectedSpace X]
    (hd : ∀ x : X, IsDomain (X.presheaf.stalk x)) : IsIntegral X := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, @isReduced_of_isReduced_stalk X fun x => by have := hd x; infer_instance⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hi := irreducibleComponent_mem_irreducibleComponents x
  have hc := isClosed_irreducibleComponent (x := x)
  have ho : IsOpen (irreducibleComponent x) := by
    apply stableOpen hc
    intro a b e ha
    have := hd a
    have hr : IsIrreducible (Set.range (X.fromSpecStalk a)) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk a).continuous.continuousOn
    rw [Scheme.range_fromSpecStalk] at hr
    have hp := hi.1.isGenericPoint_genericPoint hc
    refine hi.2 hr.closure ?_ (subset_closure e)
    rw [← hp.def]
    exact closure_mono (Set.singleton_subset_iff.mpr (hp.specializes ha))
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set X)
  rw [← IsClopen.eq_univ ⟨hc,ho⟩ ⟨x,mem_irreducibleComponent⟩]
  exact hi.1

private lemma uniqueFiber {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) [Subsingleton T] (x : S) :
    Set.Subsingleton ((pullback.fst f g) ⁻¹' {s x}) := by
  let l := pullback.lift (g ≫ s) (𝟙 T) (by simp [hs] : (g ≫ s) ≫ f = 𝟙 T ≫ g)
  have h : IsPullback l g (pullback.fst f g) s := by
    apply IsPullback.of_right _ (by simp [l]) (IsPullback.of_hasPullback f g).flip
    simp only [l, pullback.lift_snd, hs]
    exact IsPullback.of_id_fst
  intro a ha b hb
  obtain ⟨u,hu,_⟩ := Scheme.exists_preimage_of_isPullback h a x ha
  obtain ⟨v,hv,_⟩ := Scheme.exists_preimage_of_isPullback h b x hb
  exact hu.symm.trans ((congrArg l.base (Subsingleton.elim u v)).trans hv)

private lemma connectedProjection {X Y : Scheme.{u}} [NoetherianSpace X]
    [NoetherianSpace Y] [ConnectedSpace X] (p : Y ⟶ X) [Flat p] [UniversallyClosed p]
    (x : X) (hs : Set.Subsingleton (p ⁻¹' {x})) (y : Y) (hy : p y = x) :
    ConnectedSpace Y := by
  have all (z : Y) : y ∈ connectedComponent z := by
    have hc : IsClopen (p '' connectedComponent z) :=
      ⟨p.isClosedMap _ isClosed_connectedComponent,
       stableOpen (p.isClosedMap _ isClosed_connectedComponent)
         ((Flat.generalizingMap p).stableUnderGeneralization_image
           (componentOpen z).stableUnderGeneralization)⟩
    obtain ⟨w, hw, he⟩ := Set.eq_univ_iff_forall.mp
      (hc.eq_univ ⟨_,z,mem_connectedComponent,rfl⟩) x
    exact (hs (show w ∈ p ⁻¹' {x} from he) (show y ∈ p ⁻¹' {x} from hy)) ▸ hw
  apply connectedSpace_iff_univ.mpr
  have eq : connectedComponent y = Set.univ := Set.eq_univ_iff_forall.mpr fun z => by
    rw [← connectedComponent_eq (all z)]
    exact mem_connectedComponent
  rw [← eq]
  exact isConnected_connectedComponent

private lemma geometric {k : Type u} [Field k] {X : Scheme.{u}} [CompactSpace X]
    [ConnectedSpace X] (f : X ⟶ Spec (.of k)) [Smooth f]
    (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) : GeometricallyIntegral f := by
  have : AlgebraicGeometry.IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  apply (SchemeFoundations.GeometricIntegrality.geometricallyIntegral_iff_isIntegral_algebraicClosure k X f).mpr
  let K := AlgebraicClosure k
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : IsIntegralHom g := IsIntegralHom.SpecMap_iff.mpr
    (show (algebraMap k K).IsIntegral from fun a => Algebra.IsIntegral.isIntegral a)
  have : AlgebraicGeometry.IsNoetherian (pullback f g) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g) }
  let x := IsLocalRing.closedPoint k
  obtain ⟨y,hy,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g)
    (s x) (IsLocalRing.closedPoint K) (Subsingleton.elim _ _)
  have : ConnectedSpace ↥(pullback f g) :=
    connectedProjection (pullback.fst f g) _ (uniqueFiber f g s hs x) y hy
  apply integralOfStalks (pullback f g)
  intro z
  have : LocallyOfFiniteType (Over.mk (pullback.snd f g)).hom := by
    change LocallyOfFiniteType (pullback.snd f g)
    infer_instance
  have : IsRegularLocalRing ((pullback f g).presheaf.stalk z) :=
    (GeoVolumeTwo.Local.regular (k := K) (Over.mk (pullback.snd f g))).mp
      (show Smooth (pullback.snd f g) by infer_instance) z
  exact AdvCommAlg.Normality.regularLocal_isDomain _

theorem component : Specs.GeoVolumeTwo.EtaComponentField.component.{u} := by
  intro k _ X _ _ s hs
  have : AlgebraicGeometry.IsNoetherian X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian X.hom }
  let x := s (IsLocalRing.closedPoint k)
  let U : X.left.Opens := ⟨connectedComponent x, componentOpen x⟩
  have hc : IsClosed (U : Set X.left) := isClosed_connectedComponent
  have : ConnectedSpace U.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := x))
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hc.isCompact
  have hr : Set.range s ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint k)]
    exact mem_connectedComponent
  have hi := geometric (U.ι ≫ X.hom) (IsOpenImmersion.lift U.ι s hr)
    (by rw [← Category.assoc, IsOpenImmersion.lift_fac, hs])
  refine ⟨U, rfl, hc, ⟨?_⟩, hi, ?_⟩
  · intro L _ g Z a b hp
    have : IsIntegral Z := hi.geometrically_isIntegral g a b hp
    infer_instance
  intro K _ _ g y hy
  let p := pullback.fst X.hom g
  have hconn : _root_.IsConnected (p ⁻¹' (U : Set X.left)) := by
    let e := pullbackRightPullbackFstIso X.hom g U.ι
    have : IsIntegral (pullback (U.ι ≫ X.hom) g) :=
      hi.geometrically_isIntegral g _ _ (.of_hasPullback _ _)
    have : IsIntegral (pullback U.ι p) := IsIntegral.of_isIso e.inv
    have h := isConnected_range (pullback.snd U.ι p).continuous
    rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι] at h
    exact h
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponent.subset_isClopen
      ((show IsClopen (U : Set X.left) from ⟨hc,U.isOpen⟩).preimage p.continuous)
      ⟨y,mem_connectedComponent,show p y ∈ U from hy.symm ▸ mem_connectedComponent⟩
  · apply hconn.subset_connectedComponent
    change p y ∈ U
    change p y = x at hy
    rw [hy]
    exact mem_connectedComponent

end GeoVolumeTwo.EtaComponentField
