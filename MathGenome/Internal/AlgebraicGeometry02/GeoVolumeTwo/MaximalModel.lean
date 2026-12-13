import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MaximalModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TraceBound
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RationalLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelVanishing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open SchemeFoundations.DerivedSchemeSections (sections baseScalars inverseImageScalars)
open SchemeFoundations.LineBundles (unit)
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.GeoVolumeTwo.MaximalModel
open scoped AlgebraicGeometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace GeoVolumeTwo.MaximalModel
variable {A : CommRingCat.{u}} {X Y Z : Scheme.{u}}

private abbrev H (p : X ⟶ Spec A) := (baseCohomology p ⊤ 1).obj (unit X)

/-- The identity gives an attained value even when the uniform bound is zero. -/
private lemma attain [IsDomain A] (hn : isNormal (Spec A)) (N : ℕ)
    (bound : ∀ {Y : Scheme.{u}} (q : Y ⟶ Spec A), IsNormalModification q →
      Module.length A (H q) ≤ N) :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec A), IsNormalModification q ∧ Maximum q := by
  classical
  let P (n : ℕ) := ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec A),
    IsNormalModification q ∧ Module.length A (H q) = n
  have hp {Y : Scheme.{u}} (q : Y ⟶ Spec A) (hq : IsNormalModification q) :
      ∃ n : ℕ, n ≤ N ∧ P n ∧ Module.length A (H q) = n := by
    have h := bound q hq
    obtain ⟨n,he⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt h (by simp)).ne
    rw [← he] at h
    exact ⟨n,by exact_mod_cast h,⟨Y,q,hq,he.symm⟩,he.symm⟩
  obtain ⟨_,hle,hp₀,_⟩ := hp (𝟙 (Spec A)) ⟨⟨inferInstance,inferInstance,inferInstance,.refl _⟩,hn⟩
  obtain ⟨Y,q,hq,he⟩ := Nat.findGreatest_spec hle hp₀
  refine ⟨Y,q,hq,?_⟩
  intro Z r hr
  obtain ⟨n,hn,hp',he'⟩ := hp r hr
  change Module.length A (H r) ≤ Module.length A (H q)
  rw [he,he']
  exact_mod_cast Nat.le_findGreatest hn hp'

private lemma surj {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f]
    (h : Module.length R N ≤ Module.length R M) (ht : Module.length R N ≠ ⊤) :
    Function.Surjective f := by
  obtain ⟨_,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp ht)
  rw [← LinearMap.range_eq_top]
  by_contra he
  have e := LinearEquiv.ofInjective f.hom ((ModuleCat.mono_iff_injective f).mp ‹_›)
  exact (Submodule.length_lt he).not_ge (h.trans e.length_eq.le)

/-- Identify the direct A-action with restriction through the intermediate scheme. -/
private def scalars (g : Y ⟶ X) (p : X ⟶ Spec A) :
    baseScalars (g ≫ p) ⊤ ≅ inverseImageScalars g ⊤ ⋙ baseScalars p ⊤ :=
  ModuleCat.restrictScalarsComp' ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top).hom
    (g.app ⊤).hom ((Scheme.ΓSpecIso A).inv ≫ (g ≫ p).appLE ⊤ ⊤ le_top).hom (by
      rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.app_eq_appLE,
        Scheme.Hom.appLE_comp_appLE]
      rfl)

private lemma compare (g : Y ⟶ X) (p : X ⟶ Spec A)
    (f : (cohomology (X := X) ⊤ 1).obj (unit X) ⟶
      (inverseImageScalars g ⊤).obj ((cohomology (g ⁻¹ᵁ ⊤) 1).obj (unit Y))) [Mono f] :
    Module.length A (H p) ≤ Module.length A (H (g ≫ p)) ∧
    (Module.length A (H (g ≫ p)) ≤ Module.length A (H p) →
      Module.length A (H (g ≫ p)) ≠ ⊤ → Epi f) := by
  let e := (scalars g p).app ((cohomology (g ⁻¹ᵁ ⊤) 1).obj (unit Y))
  let a : H p ⟶ H (g ≫ p) := (baseScalars p ⊤).map f ≫ e.inv
  have : Mono a := by unfold a; infer_instance
  refine ⟨Module.length_le_of_injective a.hom ((ModuleCat.mono_iff_injective a).mp this),?_⟩
  intro h ht
  have ha := surj a h ht
  apply (ModuleCat.epi_iff_surjective f).mpr
  have : Epi a := (ModuleCat.epi_iff_surjective a).mpr ha
  have hE : Epi ((baseScalars p ⊤).map f) := by
    have : Epi (a ≫ e.hom) := inferInstance
    simpa only [a, Category.assoc, Iso.inv_hom_id, Category.comp_id] using this
  exact (ModuleCat.epi_iff_surjective ((baseScalars p ⊤).map f)).mp hE

private lemma middle [IsIntegral X] (hd : schemeDimension X = 2) :
    ∃ x : X, x ≠ genericPoint X ∧ ¬ IsClosed ({x} : Set X) := by
  by_contra! h
  have h' : Order.krullDim X ≤ 1 := by
    apply Order.krullDim_le_one_iff.mpr
    intro x
    by_cases e : x = genericPoint X
    · subst x
      exact .inr fun y _ => genericPoint_specializes y
    exact .inl (Order.height_eq_zero.mp (Scheme.height_of_isClosed (h x e)))
  have eq : Order.krullDim X = 2 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm.trans hd
  rw [eq] at h'
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) h'

/-- Any chain in this fibre can be extended by the generic point of the source. -/
lemma smallFiber [IsIntegral X] (p : X ⟶ Y) (hd : schemeDimension X ≤ 2)
    (y : Y) (hne : p (genericPoint X) ≠ y) : schemeDimension (p.fiber y) ≤ 1 := by
  let i := p.fiberι y
  have hs : StrictMono i := by
    intro a b h
    exact ⟨(Scheme.le_iff_specializes.mp h.1).map i.continuous,
      fun e => h.2 (i.isEmbedding.specializes_iff.mp e)⟩
  have dim : Order.krullDim X ≤ 2 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm.le.trans hd
  change Order.krullDim (IrreducibleCloseds (p.fiber y)) ≤ 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := p.fiber y)),
    Order.krullDim_eq_iSup_height]
  refine iSup_le fun t => WithBot.coe_le_coe.mpr ?_
  apply (Order.height_le_height_apply_of_strictMono i hs t).trans
  have lt : i t < genericPoint X := by
    refine ⟨genericPoint_specializes _, fun hs => ?_⟩
    have he : i t = genericPoint X := Inseparable.eq (Specializes.antisymm hs (genericPoint_specializes _))
    apply hne
    rw [← he]
    have h : i t ∈ Set.range (p.fiberι y) := ⟨_,rfl⟩
    rw [p.range_fiberι] at h
    exact h
  have h2 : Order.height (genericPoint X) ≤ 2 :=
    WithBot.coe_le_coe.mp ((Order.height_le_krullDim _).trans dim)
  have h := (Order.height_add_one_le lt).trans h2
  exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h

open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open private projective_id from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification

lemma projBlow [IsNoetherianRing A] [IsNoetherian X]
    (p : X ⟶ Spec A) (hp : ClassicallyProjective p) (x : X) :
    ClassicallyProjective ((pointBlowup X x).hom ≫ p) := by
  obtain ⟨N,i,hi,_⟩ := id hp
  obtain ⟨n,F,s,hF,hdown,hs,hscale⟩ :=
    SchemeFoundations.ProjectiveIdealGenerators.exists_localGenerators A N i (pointIdeal X x)
  obtain ⟨j,hj,hproj⟩ := SchemeFoundations.ReesProjectiveEmbedding.projective_of_localGenerators
    X (pointIdeal X x) n F hF (fun h => hdown h) s hs (fun h => hscale h)
  exact SchemeFoundations.ProjectiveMorphismCalculus.classicallyProjective_comp
    (pointBlowup X x).hom p ⟨n,j,hj,hproj⟩ hp

open private genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private map_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private chainNormal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps
open ContractedInjection

lemma dimModel [IsIntegral X] [IsIntegral Y] (p : Y ⟶ X) (hp : IsModification p)
    (hd : schemeDimension X = 2) (hu : schemeDimension Y ≤ 2) : schemeDimension Y = 2 := by
  have := hp.2.2.1
  have := (genericIso p hp.2.2.2).1
  obtain ⟨x,hx,hc⟩ := middle hd
  obtain ⟨y,rfl⟩ := p.surjective x
  refine ContractedInjection.dimension hu y (fun e => hx (by rw [e,map_genericPoint p])) ?_
  intro h
  apply hc
  simpa only [Set.image_singleton] using p.isClosedMap _ h

/-- Projectivity over the original affine base persists along the tower. -/
lemma tower [IsNoetherianRing A] [IsIntegral X] [IsNoetherian X]
    (hx : schemeDimension X = 2) (models : HasFiniteSurfaceModels X)
    (p : X ⟶ Spec A) (hp : ClassicallyProjective p)
    {S : Set X} {b : Bool} {g : Y ⟶ X} {n C}
    (c : PointChain X S b Y g n C) (hb : b = true) :
    IsModification g ∧ ClassicallyProjective (g ≫ p) := by
  induction c with
  | nil => exact ⟨⟨inferInstance,inferInstance,inferInstance,.refl _⟩,by simpa using hp⟩
  | ordinary => contradiction
  | @normalized Y g n C prev y hc _ hi ih =>
    obtain ⟨hg,hpr⟩ := ih rfl
    have := hg.2.1
    have := hg.2.2.1
    have := noeth g
    have hd := dimModel g hg hx (models _ g hg).1
    have hm := comp (blow y hc (RationalLocal.nonGeneric hd y hc)) hg
    have := (models _ _ hm).2
    refine ⟨comp (ContractedInjection.norm _).1 hm,?_⟩
    simp only [Category.assoc]
    exact Ample.finite.2.2 _ _ (projBlow _ hpr y)
  | @transport b Y g n C prev Z e ih =>
    obtain ⟨hg,hpr⟩ := ih hb
    have := hg.2.1
    have := IsIntegral.of_isIso e.inv
    refine ⟨comp (viaOpen e.hom (𝟙 Z)) hg,?_⟩
    rw [Category.assoc]
    exact Ample.finite.2.2 _ _ hpr

open AdvancedHomologicalAlgebra.GrothendieckEdges
attribute [local instance] HasDerivedCategory.standard

private lemma lastZero {C : Type*} [Category* C] [Abelian C] {P Q D E F : C}
    {a : P ⟶ Q} {b : Q ⟶ D} {c : D ⟶ E} {d : E ⟶ F}
    (h : ClassicalFiveTerms a b c d) [Epi a] (he : IsZero E) : IsZero D := by
  refine h.exact_g_d.isZero_of_both_zeros ?_ (he.eq_of_tgt _ _)
  change b = 0
  rw [← cancel_epi a, h.fg, comp_zero]

/-- The first Leray arrow is injective. At equal finite length it is also epic,
so vanishing of H² forces the sections of the higher direct image to vanish. -/
private lemma lerayLength [IsNoetherian X] (p : X ⟶ Spec A) (hn : isNormal X)
    (g : Y ⟶ X) (hg : IsModification g) :
    Module.length A (H p) ≤ Module.length A (H (g ≫ p)) ∧
    (Module.length A (H (g ≫ p)) ≤ Module.length A (H p) →
      Module.length A (H (g ≫ p)) ≠ ⊤ →
      Subsingleton ((cohomology (X := X) ⊤ 2).obj (unit X)) →
      IsZero ((sections (⊤ : X.Opens)).obj ((higherDirectImage g 1).obj (unit Y)))) := by
  have := RationalLocal.structureIso g (ExceptionalSet.pushforward g hg hn)
  obtain ⟨L,E,_⟩ := SchemeFoundations.AcyclicPushforwardCohomology.leray g ⊤
  obtain ⟨d,hd⟩ := Leray.pullback g ⊤ L E
  have hm := hd.mono
  obtain ⟨le,epi⟩ := @compare A X Y g p _ hm
  refine ⟨le,fun h ht h₂ => ?_⟩
  have := epi h ht
  exact lastZero hd (ModuleCat.isZero_iff_subsingleton.mpr h₂)

private lemma ascend [IsNoetherian X] (p : X ⟶ Spec A) (hn : isNormal X) (hp : Maximum p)
    (g : Y ⟶ X) (hg : IsModification g) : Maximum (g ≫ p) :=
  fun q hq => (hp q hq).trans (lerayLength p hn g hg).1

private lemma rational [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAlgClosed (ResidueField A)] (hd : schemeDimension (Spec A) = 2)
    (pres : SurfacePresentation (Spec A))
    (finite : ∀ {Y : Scheme.{u}} (q : Y ⟶ Spec A), IsNormalModification q →
      Module.length A (H q) ≠ ⊤)
    (p : X ⟶ Spec A) (hp : IsNormalModification p) (pr : ClassicallyProjective p)
    (mx : Maximum p) : RationalModel X := by
  have := hp.1.2.1
  have := hp.1.2.2.1
  have := noeth p
  have := (genericIso p hp.1.2.2.2).1
  have ps := (SurfaceModels.modification p hp.1 pres).1
  have dx := dimModel p hp.1 hd ps.1
  have fib := smallFiber p ps.1 (closedPoint A) (by
    rw [map_genericPoint p]
    exact RationalLocal.nonGeneric hd _ (isClosed_singleton_closedPoint A))
  have h₂ := ModelVanishing.higher p pr fib (unit X)
    (SchemeFoundations.CoherentModules.coherent_structure_sheaf X) 2 le_rfl
  have van : RationalLocal.Vanishing X := by
    intro Y g hg
    have hq : IsNormalModification (g ≫ p) := ⟨comp hg.1 hp.1,hg.2⟩
    exact RationalLocal.supportedZero g hg.1 hp.2 dx
      ((lerayLength p hp.2 g hg.1).2 (mx _ hq) (finite _ hq) h₂)
  exact ⟨van,RationalLocal.localCriterion X hp.2 ps van⟩

theorem existence : Specs.GeoVolumeTwo.MaximalModel.existence.{u} := by
  intro k _ _ R A _ _ _ _ _ _ _ _ hinj hd K L _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨_,_,N,hN⟩ := TraceBound.uniformBound k A hinj hd K L
  have bound {Y : Scheme.{u}} (q : Y ⟶ Spec A) (hq : IsNormalModification q) :
      Module.length A (H q) ≤ N := (hN q hq).2
  have finite {Y : Scheme.{u}} (q : Y ⟶ Spec A) (hq : IsNormalModification q) :
      Module.length A (H q) ≠ ⊤ := (lt_of_le_of_lt (bound q hq) (by simp)).ne
  have hn : isNormal (Spec A) := by
    intro x
    have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal)
      x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv
      (Spec.stalkIso A x).commRingCatIsoToRingEquiv.symm⟩
  have d : schemeDimension (Spec A) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hd
  obtain ⟨pres,models⟩ := SurfaceModels.affine (surfaceSeriesBase k) (.series k) A hd.le
  obtain ⟨Y,f,hf,mf⟩ := attain hn N bound
  obtain ⟨Z,p,n,seq,hp,g,w,hg⟩ := RationalLocal.localSequence A hd models f hf
  have := hf.1.2.2.1
  have := noeth f
  have mp : Maximum p := w ▸ ascend f hf.2 mf g hg
  have hz := (chainNormal hn seq.choose_spec rfl).2
  have pr : ClassicallyProjective p := by
    simpa only [Category.comp_id] using
      (tower d models (𝟙 _) (projective_id A) seq.choose_spec rfl).2
  refine ⟨Y,f,hf,mf,Z,p,n,seq,⟨g,w⟩,⟨hp,hz⟩,pr,mp,
    rational d pres finite p ⟨hp,hz⟩ pr mp,?_⟩
  intro _ S W q m sq
  have := hp.2.2.1
  have := noeth p
  obtain ⟨ps,ms⟩ := SurfaceModels.modification p hp pres
  have dz := dimModel p hp d ps.1
  obtain ⟨hq,pq⟩ := tower dz ms p pr sq.choose_spec rfl
  have hw := (chainNormal hz sq.choose_spec rfl).2
  exact rational d pres finite (q ≫ p) ⟨comp hq hp,hw⟩ pq (ascend p hz mp q hq)

end GeoVolumeTwo.MaximalModel
