import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MUUnitReading
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerSpheres
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Quillen
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MonoidalCategory Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.MUUnitReading
open TheoriesSpec TowerSpec MUAdamsSpec OrthogonalSpec IndexGeometry.TOP05.Sequential
open ConvolutionSpec OrthogonalComparison TowerSpheres Triangles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev B := sphereSeq.{0}

private lemma pointTest (X : SequentialSpectrum.{0}) :
    Function.Bijective (fun f : B ⟶ X => f.hom.level 0 (ULift.up true)) := by
  obtain ⟨t,ht⟩ := seqPoint B rfl
  change ULift.{0} Bool at t
  rcases t with ⟨_|_⟩
  · obtain ⟨f,hf⟩ := (ht B).2 (ULift.up true)
    have h : (ULift.up false : ULift.{0} Bool) = ULift.up true :=
      (f.hom.level 0).point_eq.symm.trans hf
    contradiction
  · exact ht X

private lemma cofB : QuillenSpec.cofibrant B := by
  have := LevelModel.seqColimits.{0}
  apply cofZero rfl
  intro X Y p hp y
  obtain ⟨q,_,eq⟩ := StableModel.diskTest LevelModel.seqConcrete hp 0 0
    (ContinuousMap.const _ (X.obj.stage 0).point) (ContinuousMap.const _ y) (by
      apply ContinuousMap.ext
      intro z
      obtain ⟨i,_⟩ := z.property
      exact Fin.elim0 i)
  exact ⟨q (fun _ => 0), DFunLike.congr_fun eq (fun _ => 0)⟩

private lemma generatorMap (P : Presentation.{0}) :
    ∃ f : B ⟶ restrict (strictZero P), stableEquivalences f ∧
      f.hom.level 0 (ULift.up true) = P.s 0 ⟨OrthogonalSpec.unit 0⟩ := by
  obtain ⟨L,a,_,_,_,_,he,hs⟩ := Quillen.comparison.{0}
  obtain ⟨f,hf⟩ := (pointTest (restrict (strictZero P))).2 (P.s 0 ⟨OrthogonalSpec.unit 0⟩)
  let g := (a.homEquiv B (strictZero P)).symm f
  have hg : a.homEquiv B _ g = f := Equiv.apply_symm_apply _ _
  have bij (X : Sp.{0}) : Function.Bijective (fun k : strictZero P ⟶ X => g ≫ k) := by
    apply ((a.homEquiv B X).bijective.of_comp_iff' _).mp
    apply ((pointTest (restrict X)).of_comp_iff' _).mp
    refine Eq.mpr (congrArg (@Function.Bijective (strictZero P ⟶ X) ((restrict X).obj.stage 0)) ?_) (orthPoint P X)
    funext k
    dsimp only [Function.comp_apply]
    rw [a.homEquiv_naturality_right,hg]
    exact congrArg ((show Map _ _ from k).level 0) hf
  obtain ⟨k,hk⟩ := (bij _).2 (𝟙 _)
  change g ≫ k = 𝟙 _ at hk
  have : IsIso g := ⟨k,hk,(bij _).1 (by
    change g ≫ k ≫ g = g ≫ 𝟙 _
    rw [← Category.assoc,hk,Category.id_comp,Category.comp_id])⟩
  refine ⟨f,?_,hf⟩
  rw [← hg]
  apply ((hs B cofB).2 _ g).mp
  apply (he g).mpr
  intro j
  exact (stableGroupFunctor j).map_isIso (restriction.map g)

open StableModel.Cubes in
private lemma image {Y : SequentialSpectrum.{0}} (f : B ⟶ Y)
    (a : CubicalLoop 0 (Y.obj.stage 0))
    (h : ∀ x, a x = f.hom.level 0 (ULift.up true)) :
    stablePiMap f.hom 0 sphereUnit =
      value (Y := Y) (j := 0) (i := 0) (advance Y.obj 1 (advance Y.obj 0 a)) := by
  have ha : a = mapLoop (f.hom.level 0) (sphereIdentityLoop 0) := GenLoop.ext _ _ h
  rw [ha,advanceMap,advanceMap]
  exact ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans f.hom 0) 0)
    (Quotient.mk' (sphereIdentityLoop 2))

private lemma unitBij (T : StableHomotopyCategory.{0}) :
    Function.Bijective (fun f : localizeSpectrum.obj B ⟶ T =>
      (Triangles.P 0).map f unitClass) := by
  obtain ⟨Q,η,h⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{0}
  obtain ⟨E,rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective T
  obtain ⟨_,_,_,_,ho,hw⟩ := h E
  have : IsIso (localizeSpectrum.map (η.app E)) := convenientStableEquivalence.Q_inverts _ hw
  exact atIso (Triangles.P 0) _ _ (asIso (localizeSpectrum.map (η.app E))).symm (evalOmega _ ho)

local instance : localizeSpectrum.{0}.IsLocalization Sequential.stableEquivalences :=
  inferInstanceAs (Sequential.stableEquivalences.{0}.Q.IsLocalization Sequential.stableEquivalences)

private lemma universalSphere (P : Presentation.{0})
    (i : seq P ⋙ homotopy 0 ≅ stableGroupFunctor 0) :
    Universal ((seq P).obj B) 0 (i.inv.app B sphereUnit) := by
  let H := P.comparison.functor ⋙ homotopy 0
  let t : Triangles.P 0 ≅ H := Localization.liftNatIso localizeSpectrum Sequential.stableEquivalences
    (localizeSpectrum ⋙ Triangles.P 0) (localizeSpectrum ⋙ H) _ _
    (πfac 0 ≪≫ i.symm ≪≫ Functor.associator _ _ _)
  have et : t.hom.app (localizeSpectrum.obj B) unitClass = i.inv.app B sphereUnit := by
    unfold t
    rw [Localization.liftNatIso_hom,Localization.liftNatTrans_app]
    change (𝟙 _ ≫ ((πfac 0).hom.app B ≫ i.inv.app B ≫ 𝟙 _) ≫ 𝟙 _) (unitClass) = _
    erw [Category.id_comp,Category.comp_id,Category.comp_id]
    exact ConcreteCategory.congr_hom (Iso.inv_hom_id_assoc ((πfac 0).app B) (i.inv.app B)) sphereUnit
  rw [← et]
  intro X
  let Y := P.comparison.inverse.obj X
  apply atIso (homotopy 0) _ _ (P.comparison.counitIso.app X)
  let k := P.comparison.fullyFaithfulFunctor.homEquiv (X := localizeSpectrum.obj B) (Y := Y)
  apply (k.bijective.of_comp_iff _).mp
  have eq : (fun f : (seq P).obj B ⟶ P.comparison.functor.obj Y =>
        (homotopy 0).map f (t.hom.app (localizeSpectrum.obj B) unitClass)) ∘ k =
      (t.hom.app Y) ∘ (fun f : localizeSpectrum.obj B ⟶ Y =>
        (Triangles.P 0).map f unitClass) := by
    funext f
    exact ConcreteCategory.congr_hom (t.hom.naturality f).symm unitClass
  exact eq.symm ▸ (((ConcreteCategory.isIso_iff_bijective _).mp (t.app Y).isIso_hom).comp (unitBij Y))

private lemma sourceUniversal (P : Presentation.{0})
    (i : seq P ⋙ homotopy 0 ≅ stableGroupFunctor 0) :
    ∃ x : AdamsSpec.group ((seq P).obj (restrict (strictZero P))) 0,
      Universal _ 0 x ∧ ∀ a : CubicalLoop 0 ((restrict (strictZero P)).obj.stage 0),
      (∀ v, a v = P.s 0 ⟨OrthogonalSpec.unit 0⟩) →
      i.inv.app (restrict (strictZero P))
        (value (Y := restrict (strictZero P)) (j := 0) (i := 0)
          (StableModel.Cubes.advance _ 1 (StableModel.Cubes.advance _ 0 a))) = x := by
  obtain ⟨f,hf,hp⟩ := generatorMap P
  have : IsIso (localizeSpectrum.map f) :=
    Localization.inverts localizeSpectrum Sequential.stableEquivalences _ hf
  let w := P.comparison.functor.mapIso (asIso (localizeSpectrum.map f))
  refine ⟨_,transport (universalSphere P i) w,?_⟩
  intro a ha
  rw [← image f a (fun v => (ha v).trans hp.symm)]
  exact ConcreteCategory.congr_hom (i.inv.naturality f) sphereUnit

private lemma scalar {C : Type*} [Category* C] [MonoidalCategory C] {A : C}
    (v : 𝟙_ C ≅ A) (b : A ≅ A) :
    ∃ t : 𝟭 C ≅ 𝟭 C, t.hom.app A = b.hom := by
  let d := v ≪≫ b ≪≫ v.symm
  let t := (leftUnitorNatIso C).symm ≪≫ (curriedTensor C).mapIso d ≪≫ leftUnitorNatIso C
  have ht : t.hom.app (𝟙_ C) = d.hom := by
    change (λ_ (𝟙_ C)).inv ≫ d.hom ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = _
    rw [unitors_equal,rightUnitor_naturality,← unitors_equal,Iso.inv_hom_id_assoc]
  refine ⟨t,?_⟩
  apply (cancel_epi v.hom).mp
  have h : v.hom ≫ t.hom.app A = t.hom.app (𝟙_ C) ≫ v.hom := t.hom.naturality v.hom
  rw [h,ht]
  simp [d]

private lemma adjust (P : Presentation.{0}) (i : seq P ⋙ homotopy 0 ≅ stableGroupFunctor 0)
    {Y : SequentialSpectrum.{0}} {A : Ho.{0}} (w : (seq P).obj Y ≅ A)
    (v : AdamsSpec.sphere P ≅ A) (x : AdamsSpec.group ((seq P).obj Y) 0)
    (hx : Universal _ 0 x) (y : AdamsSpec.group A 0) (hy : Universal _ 0 y) :
    ∃ k : seq P ⋙ homotopy 0 ≅ stableGroupFunctor 0,
      ∀ z : stablePi Y.obj 0, i.inv.app Y z = x →
        (homotopy 0).map w.hom (k.inv.app Y z) = y := by
  letI := P.derived
  obtain ⟨b,hb⟩ := identify (transport hx w) hy
  obtain ⟨t,ht⟩ := scalar v b
  let r : seq P ⋙ homotopy 0 ≅ seq P ⋙ homotopy 0 :=
    NatIso.ofComponents (fun Z => (homotopy 0).mapIso (t.app ((seq P).obj Z))) (by
      intro Z W f
      exact ((homotopy 0).map_comp _ _).symm.trans
        ((congrArg (homotopy 0).map (t.hom.naturality ((seq P).map f))).trans
          ((homotopy 0).map_comp _ _)))
  refine ⟨r.symm ≪≫ i,?_⟩
  intro z hz
  change (homotopy 0).map w.hom ((i.inv.app Y ≫ (homotopy 0).map
    (t.hom.app ((seq P).obj Y))) z) = _
  have h : t.hom.app ((seq P).obj Y) ≫ w.hom = w.hom ≫ b.hom :=
    (t.hom.naturality w.hom).symm.trans (congrArg (w.hom ≫ ·) ht)
  rw [ConcreteCategory.comp_apply,hz]
  have e := congrArg (homotopy 0).map h
  rw [Functor.map_comp,Functor.map_comp] at e
  exact (ConcreteCategory.congr_hom e x).trans hb

theorem normalization : MUUnitReadingSpec.normalization := by
  intro P e S
  let i := S.cal.e
  obtain ⟨x,hx,hval⟩ := sourceUniversal P (i 0)
  let v := unitDescent P
  let w := (e.app (strictZero P)).symm
  obtain ⟨k,hk⟩ := adjust P (i 0) (Y := restrict (strictZero P)) w v x hx _
    (transport (S.universal 0) (S.zero ≪≫ v))
  refine ⟨Function.update i 0 k,?_⟩
  intro a ha
  rw [Function.update_self]
  exact hk _ (hval a ha)

end IndexGeometry.TOP05.MUUnitReading
