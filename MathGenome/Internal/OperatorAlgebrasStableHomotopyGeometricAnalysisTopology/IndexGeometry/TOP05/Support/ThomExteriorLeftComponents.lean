import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftComponents
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorUnitDiagrams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Compactness
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableWedges JointGeometry.StableWedges.Specs
open scoped unitInterval DirectSum
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec
namespace ComponentSum
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open private rawWedgePiComparison_surjective rawWedgePiComparison wedgeReflectionIso
  rawConvenientWedge rawWedgeDesc from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

variable {J : Type}

theorem stageT1 (E : ConvenientSpectrum.{0}) (n : ℕ) : T1Space (E.obj.stage n) := by
  have := (E.property n).1
  constructor
  intro x
  apply UCompactlyGeneratedSpace.isClosed
  intro K a
  exact (E.property n).2 K a (.const _ x)

theorem wedgeSurj (E : J → ConvenientSpectrum.{0}) (j : ℤ) :
    Function.Surjective (wedgePiComparison E j) := by
  classical
  let r := (wedgeReflectionIso E).hom.hom
  have hr : IsIso r := (convenientStages.ι.mapIso (wedgeReflectionIso E)).isIso_hom
  have hi : IsIso (stablePiMap r j) := (stablePiFunctor j).map_isIso r
  intro y
  obtain ⟨b,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hi).2 y
  obtain ⟨a,rfl⟩ := rawWedgePiComparison_surjective (fun i => (E i).obj)
    (fun i => stageT1 (E i)) j b
  refine ⟨a,?_⟩
  suffices (wedgePiComparison E j) = (stablePiMap r j).hom.comp
      (rawWedgePiComparison (fun i => (E i).obj) j) from DFunLike.congr_fun this a
  apply DirectSum.addHom_ext
  intro i x
  simp only [wedgePiComparison,rawWedgePiComparison,AddMonoidHom.comp_apply,
    DirectSum.toAddMonoid_of]
  erw [DirectSum.toAddMonoid_of]
  exact ConcreteCategory.congr_hom ((stablePiFunctor j).map_comp
    (wedgeSummand (fun i => (E i).obj) i) r) x

/-- A CW replacement gives a coproduct after localization. Compare its wedge
with the strict one by the stable group functors, then cancel the comparison. -/
theorem wedgeDetect (E : J → ConvenientSpectrum.{0}) (Z : H)
    (f g : L.obj (convenientWedge E) ⟶ Z)
    (h : ∀ i, L.map (convenientWedgeSummand E i) ≫ f =
      L.map (convenientWedgeSummand E i) ≫ g) : f = g := by
  classical
  obtain ⟨C,q,hq,w,a,ha,⟨hc⟩⟩ := Compactness.derivedWedge E
  let t := Cofan.IsColimit.desc (strictWedgeCoproduct C)
    (fun i => q i ≫ convenientWedgeSummand E i)
  have ht (i) : convenientWedgeSummand C i ≫ t = q i ≫ convenientWedgeSummand E i :=
    Cofan.IsColimit.fac (strictWedgeCoproduct C) _ i
  have st : convenientStableEquivalence t := by
    intro j
    let d := DirectSum.map fun i => (stablePiMap (q i).hom j).hom
    have bij (i) := (ConcreteCategory.isIso_iff_bijective _).mp ((hq i).2 j)
    have bd : Function.Bijective d :=
      ⟨(DirectSum.map_injective _).mpr (fun i => (bij i).1),
       (DirectSum.map_surjective _).mpr (fun i => (bij i).2)⟩
    have eq : (stablePiMap t.hom j).hom.comp (wedgePiComparison C j) =
        (wedgePiComparison E j).comp d := by
      apply DirectSum.addHom_ext
      intro i x
      simp only [wedgePiComparison,d,AddMonoidHom.comp_apply,DirectSum.map_of,
        DirectSum.toAddMonoid_of]
      have z := congrArg (fun k => (stablePiFunctor j).map k)
        (congrArg (fun k : C i ⟶ convenientWedge E => k.hom) (ht i))
      change (stablePiFunctor j).map (_ ≫ _) = (stablePiFunctor j).map (_ ≫ _) at z
      rw [Functor.map_comp,Functor.map_comp] at z
      erw [DirectSum.toAddMonoid_of]
      exact ConcreteCategory.congr_hom z x
    have b : Function.Bijective ((stablePiMap t.hom j).hom.comp (wedgePiComparison C j)) := by
      rw [eq]
      exact (show Function.Bijective (wedgePiComparison E j) from ⟨wedgePiComparison_injective E j,wedgeSurj E j⟩).comp bd
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y e
      obtain ⟨u,rfl⟩ := (w j).2 x
      obtain ⟨v,rfl⟩ := (w j).2 y
      exact congrArg _ (b.1 e)
    · intro y
      obtain ⟨x,hx⟩ := b.2 y
      exact ⟨_,hx⟩
  have : IsIso (L.map t) := convenientStableEquivalence.Q_inverts _ st
  apply (cancel_epi (L.map t)).mp
  apply Cofan.IsColimit.hom_ext hc
  intro i
  have : IsIso (L.map (q i)) := convenientStableEquivalence.Q_inverts _ (hq i).2
  apply (cancel_epi (L.map (q i))).mp
  change L.map (q i) ≫ a i ≫ _ = L.map (q i) ≫ a i ≫ _
  simp only [← Category.assoc,ha,← Functor.map_comp,ht]
  rw [Functor.map_comp,Category.assoc,Category.assoc,h]

/-- The based coproduct property, including the empty family. -/
structure Glues {X : J → BasedSpace.{0}} {Y : BasedSpace.{0}}
    (m : ∀ i, BasedMap (X i) Y) : Prop where
  cover : ∀ y : Y, y = Y.point ∨ ∃ i x, m i x = y
  lift : ∀ (Z : BasedSpace.{0}) (f : ∀ i, BasedMap (X i) Z),
    ∃ a : BasedMap Y Z, ∀ i x, a (m i x) = f i x

variable {X : J → BasedSpace.{0}} {Y : BasedSpace.{0}} {m : ∀ i, BasedMap (X i) Y}

theorem transport {X' : J → BasedSpace.{0}} {Y' : BasedSpace.{0}}
    {m' : ∀ i, BasedMap (X' i) Y'}
    (a : ∀ i, X i = X' i) (b : Y = Y') (c : ∀ i, HEq (m i) (m' i)) (h : Glues m') :
    Glues m := by
  have e := funext a
  subst X' Y'
  rw [show m = m' from funext fun i => eq_of_heq (c i)]
  exact h

theorem Glues.suspend (h : Glues m) : Glues (fun i => suspMap (m i)) := by
  constructor
  · intro y
    refine Quot.inductionOn y ?_
    rintro ⟨t,x⟩
    rcases h.cover x with rfl|⟨i,x,rfl⟩
    · exact .inl (suspMk_eq_point (.inr (.inr rfl)))
    · exact .inr ⟨i,suspMk _ t x,rfl⟩
  intro Z f
  let T := based C(I,Z) (ContinuousMap.const _ Z.point)
  let c (i) : BasedMap (X i) T :=
    ⟨(ContinuousMap.curry (⟨fun p : X i × I => f i (suspMk _ p.2 p.1),
      (f i).hom.continuous.comp ((continuous_suspMk _).comp continuous_swap)⟩ :
        C(X i × I,Z))),by
      apply ContinuousMap.ext
      intro t
      change f i (suspMk _ t (X i).point) = Z.point
      rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]⟩
  obtain ⟨a,ha⟩ := h.lift T c
  let b : C(I × Y,Z) := ⟨fun p => (show C(I,Z) from a p.2) p.1,
    (show Continuous (fun y => (show C(I,Z) from a y)) from a.hom.continuous).comp
      continuous_snd |>.eval continuous_fst⟩
  have hb (t : I) : b (t,Y.point) = Z.point :=
    congrArg (fun k : C(I,Z) => k t) a.point_eq
  have hc (i x t) : b (t,m i x) = f i (suspMk _ t x) :=
    congrArg (fun k : C(I,Z) => k t) (ha i x)
  refine ⟨suspDesc b ?_,?_⟩
  · rintro ⟨t,y⟩ e
    rcases h.cover y with rfl|⟨i,x,rfl⟩
    · exact hb t
    rw [hc]
    rcases e with e|e|e
    · rw [suspMk_eq_point (.inl e),BasedMap.point_eq]
    · rw [suspMk_eq_point (.inr (.inl e)),BasedMap.point_eq]
    · rw [← hc,show m i x = Y.point from e,hb]
  · intro i x
    exact Quot.inductionOn x (fun p => hc i p.2 p.1)

theorem gluingIso {E : J → ConvenientSpectrum.{0}} {F : ConvenientSpectrum.{0}}
    (u : ∀ i, E i ⟶ F) (h : ∀ n, Glues (fun i => (u i).hom.level n)) :
    IsIso (show rawConvenientWedge E ⟶ F from ⟨rawWedgeDesc fun i => (u i).hom⟩) := by
  apply isoOfLevels
  intro n
  let A := fun i => (E i).obj.stage n
  let d := (rawWedgeDesc fun i => (u i).hom).level n
  obtain ⟨v,hv⟩ := (h n).lift (wedgeSpace A) (wedgeInclusion A)
  refine ⟨⟨⟨d,v,?_,?_⟩,d.hom.continuous,v.hom.continuous⟩,fun _ => rfl⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro (_|⟨i,x⟩)
    · exact v.point_eq
    · exact hv i x
  · intro z
    rcases (h n).cover z with rfl|⟨i,x,rfl⟩
    · exact (congrArg d v.point_eq).trans d.point_eq
    · exact congrArg d (hv i x)

open Topology TopologicalSpace
open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
/-- Restrict a compact probe to a clopen summand. The restricted source
is still compact Hausdorff and hence probes the kification of the summand. -/
theorem probe {D V Z : Type} [TopologicalSpace D] [TopologicalSpace V] [TopologicalSpace Z]
    (e : D → V) (he : IsEmbedding e) (hc : IsClopen (Set.range e))
    (a : KSpace V → Z) (ha : Continuous (fun x : KSpace D => a (inK (e (outK x)))))
    (S : CompHaus.{0}) (g : C(S,KSpace V)) (x : S)
    (hx : outK (g x) ∈ Set.range e) : ContinuousAt (a ∘ g) x := by
  let U := (outK ∘ g) ⁻¹' Set.range e
  have cu : IsClopen U := hc.preimage (forget.comp g.continuous)
  have : CompactSpace U := isCompact_iff_compactSpace.mp cu.isClosed.isCompact
  have lift (z : U) : ∃ d, e d = outK (g z.val) := z.property
  choose l hl using lift
  have cl : Continuous l := he.continuous_iff.mpr (by
    rw [show e ∘ l = fun z => outK (g z.val) from funext hl]
    exact forget.comp (g.continuous.comp continuous_subtype_val))
  suffices h : ContinuousOn (a ∘ g) U from h.continuousAt (cu.isOpen.mem_nhds hx)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have ck : Continuous (inK ∘ l) := @continuous_to_kification D _ (CompHaus.of U) ⟨l,cl⟩
  apply (ha.comp ck).congr
  intro z
  exact congrArg a (congrArg inK (hl z))

open UnitDescent.Components
variable {B : BU} (P : Base B)
def part (i : ZerothHomotopy P.X) : Base B :=
  ⟨fiber P i,⟨fun x => P.f x.val,P.f.continuous.comp continuous_subtype_val⟩⟩
def inc (i : ZerothHomotopy P.X) : ThomFunctorSpec.Over (part P i) (cover P) :=
  ⟨⟨Sigma.mk (β := fiber P) i,continuous_sigmaMk⟩,fun _ => rfl⟩

theorem connected (i : ZerothHomotopy P.X) : PathConnectedSpace (part P i).X := by
  induction i using ZerothHomotopy.rec with
  | mk x =>
    change PathConnectedSpace (ZerothHomotopy.mk ⁻¹' {ZerothHomotopy.mk x} : Set P.X)
    rw [ZerothHomotopy.preimage_singleton_eq_pathComponent]
    exact isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent

open ThomLevels
variable (A : Utower) (r : ℕ)
abbrev Supported (Q : Base B) (A : Utower) (r : ℕ) :=
  {z : Q.X × A.level r // Supports Q A r z.1 z.2}

def insertRaw (i : ZerothHomotopy P.X) (z : Supported (part P i) A r) :
    Raw (cover P) A r := .inl ⟨(⟨i,z.val.1⟩,z.val.2),z.property⟩

theorem insertEmb (i : ZerothHomotopy P.X) :
    IsEmbedding (insertRaw P A r i) ∧ IsClopen (Set.range (insertRaw P A r i)) := by
  let e : Supported (part P i) A r → Supported (cover P) A r :=
    fun z => ⟨(⟨i,z.val.1⟩,z.val.2),z.property⟩
  have he : IsEmbedding e := by
    apply (IsEmbedding.subtypeVal.of_comp_iff).mp
    exact (IsEmbedding.sigmaMk.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  have h : Set.range e = (fun z : Supported (cover P) A r => z.val.1) ⁻¹'
      Set.range (Sigma.mk (β := fiber P) i) := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,rfl⟩
    · rcases z with ⟨⟨x,y⟩,hz⟩
      rintro ⟨a,ha⟩
      change Sigma.mk i a = x at ha
      subst x
      exact ⟨⟨(a,y),hz⟩,rfl⟩
  have hc : IsClopen (Set.range e) := by
    rw [h]
    exact (show IsClopen (Set.range (Sigma.mk (β := fiber P) i)) from
      ⟨isClosed_range_sigmaMk,isOpen_range_sigmaMk⟩).preimage continuous_subtype_val.fst
  refine ⟨IsEmbedding.inl.comp he,?_⟩
  change IsClopen (Set.range (Sum.inl ∘ e) : Set (Raw (cover P) A r))
  rw [Set.range_comp]
  exact ⟨IsClosedEmbedding.inl.isClosedMap _ hc.isClosed,
    IsOpenEmbedding.inl.isOpenMap _ hc.isOpen⟩

/-- Glue on the raw supported pairs, sending the extra point and all
infinity sections to the same point before taking the quotient. -/
theorem evenGlues {m : ∀ i, BasedMap (level (part P i) A r) (level (cover P) A r)}
    (act : ∀ i x y h, ∃ h', m i (mk _ _ _ x y h) =
      mk (cover P) A r ((inc P i).g x) y h') : Glues m := by
  constructor
  · intro z
    rcases levelCases z with e|⟨⟨i,x⟩,y,h,rfl⟩
    · exact .inl e
    · exact .inr ⟨i,mk _ _ _ x y h,(act i x y h).choose_spec⟩
  intro Z f
  let a : Raw (cover P) A r → Z := fun z => match z with
    | .inl b => f b.val.1.1 (mk _ _ _ b.val.1.2 b.val.2 b.property)
    | .inr _ => Z.point
  have pt (z) (hz : infinity (cover P) A r z) : a z = Z.point := by
    rcases z with ⟨⟨⟨i,x⟩,y⟩,h⟩|u
    · exact (congrArg (f i) (q_pt (P := part P i) (A := A) (r := r)
        (z := .inl ⟨(x,y),h⟩) hz)).trans (f i).point_eq
    · rfl
  have ca : Continuous (fun z : KSpace (Raw (cover P) A r) => a (outK z)) := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro S g
    apply continuous_iff_continuousAt.mpr
    intro x
    generalize hx : outK (g x) = z
    rcases z with ⟨⟨⟨i,b⟩,y⟩,h⟩|u
    · refine probe (insertRaw P A r i) (insertEmb P A r i).1 (insertEmb P A r i).2
        (fun z => a (outK z)) ?_ S g x ⟨⟨(b,y),h⟩,hx.symm⟩
      have cq : Continuous (q (part P i) A r) := continuous_quot_mk
      exact (f i).hom.continuous.comp (cq.comp (intoK (continuous_inl.comp forget)))
    · exact probe Sum.inr IsEmbedding.inr
        ⟨IsClosedEmbedding.inr.isClosed_range,IsOpenEmbedding.inr.isOpen_range⟩
        (fun z => a (outK z)) continuous_const S g x ⟨u,hx.symm⟩
  have rel (x y) (e : collapseRel (infinity (cover P) A r) x y) : a x = a y :=
    (pt x e.1).trans (pt y e.2).symm
  letI : TopologicalSpace (Raw (cover P) A r) := compactlyGenerated.{0} _
  refine ⟨⟨⟨Quot.lift a rel,continuous_quot_lift rel ca⟩,rfl⟩,?_⟩
  intro i z
  rcases levelCases z with e|⟨x,y,h,rfl⟩
  · rw [e,BasedMap.point_eq,BasedMap.point_eq,BasedMap.point_eq]
  · obtain ⟨_,e⟩ := act i x y h
    rw [e]
    rfl

variable (M : Realization B)
theorem allGlues (n : ℕ) : Glues (fun i => (M.map (inc P i)).hom.level n) := by
  obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
  choose m hm using fun i => M.formula (inc P i) r
  have e : Glues m := evenGlues P M.A r (fun i => (hm i).2.2)
  rcases hr with rfl|rfl
  · exact transport (fun i => ((M.obj (part P i)).stages r).1)
      ((M.obj (cover P)).stages r).1 (fun i => (hm i).1) e
  · exact transport (fun i => ((M.obj (part P i)).stages r).2.1)
      ((M.obj (cover P)).stages r).2.1 (fun i => (hm i).2.1) e.suspend

theorem detect (Z : H) (f g : M.T (cover P) ⟶ Z)
    (h : ∀ i, M.arrow (inc P i) ≫ f = M.arrow (inc P i) ≫ g) : f = g := by
  let E := fun i => (M.obj (part P i)).E
  let d : rawConvenientWedge E ⟶ (M.obj (cover P)).E :=
    ⟨rawWedgeDesc fun i => (M.map (inc P i)).hom⟩
  have hd : IsIso d := gluingIso (fun i => M.map (inc P i)) (allGlues P M)
  let t := (wedgeReflectionIso E).inv ≫ d
  have ht (i) : convenientWedgeSummand E i ≫ t = M.map (inc P i) := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n x
    rfl
  have : IsIso t := by unfold t; infer_instance
  apply (cancel_epi (L.map t)).mp
  apply wedgeDetect E
  intro i
  rw [← Category.assoc,← Category.assoc,← Functor.map_comp,ht i]
  exact h i

end ComponentSum
open UnitDescent.Components
theorem leftComponentDetection {B : BU} (M : Realization B) (w : M.Invariance)
    (P : Base B) (Z : ThomFunctorSpec.H) (f g : M.T P ⟶ Z)
    (h : ∀ (Q : Base B) [PathConnectedSpace Q.X] (u : ThomFunctorSpec.Over Q P),
      M.arrow u ≫ f = M.arrow u ≫ g) : f = g := by
  have : IsIso (M.arrow (projection P)) := w _ (weak P)
  apply (cancel_epi (M.arrow (projection P))).mp
  apply ComponentSum.detect P M
  intro i
  have : PathConnectedSpace (ComponentSum.part P i).X := ComponentSum.connected P i
  have e := h _ ((ComponentSum.inc P i).thenMap (projection P))
  unfold Realization.arrow at *
  rw [M.compose,Functor.map_comp] at e
  erw [Category.assoc,Category.assoc] at e
  exact e

end IndexGeometry.TOP05.ThomFunctor.Exterior
