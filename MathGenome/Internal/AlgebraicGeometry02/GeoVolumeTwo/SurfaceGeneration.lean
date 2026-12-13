import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfaceGeneration
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveThickening
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open SchemeFoundations
open SchemeFoundations.LineBundleSpecs (GloballyGenerated IsLineBundle Section tensorSection
  tensorPower unit restrictSection nonvanishing)
open SchemeFoundations.DivisorSpecs (FractionalSection fractionalValue toAssociatedModule)
open Specs.SchemeFoundations.CartierDivisorRestrictionSequences
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullSection_nonvanishing pullbackPowerIso powerIsLineBundle from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
open private cohomological tensorRight from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private proper_of_projective from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves

universe u
noncomputable section
namespace GeoVolumeTwo.SurfaceGeneration
open AmpleLemmas CurveThickening
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k] {X E : Scheme.{u}}

lemma stabilize (V : ℕ → ModuleCat.{u} k) [∀ j, Module.Finite k (V j)]
    (N : ℕ) (h : ∀ j ≥ N, ∃ f : V j ⟶ V (j+1), Epi f) :
    ∃ A ≥ N, ∀ j ≥ A, ∀ f : V j ⟶ V (j+1), Epi f → IsIso f := by
  classical
  let d (j : ℕ) := Module.finrank k (V j)
  have hex : ∃ r, ∃ j ≥ N, d j = r := ⟨_, N, le_rfl, rfl⟩
  obtain ⟨A, ha, he⟩ := Nat.find_spec hex
  have upper (j : ℕ) (hj : A ≤ j) : d j ≤ Nat.find hex := by
    induction j, hj using Nat.le_induction with
    | base => exact he.le
    | succ j hj ih =>
      obtain ⟨f,hf⟩ := h j (ha.trans hj)
      exact (LinearMap.finrank_le_finrank_of_surjective (f := f.hom)
        ((ModuleCat.epi_iff_surjective f).mp hf)).trans ih
  refine ⟨A, ha, fun j hj f hf => ?_⟩
  have hl : d j ≤ d (j+1) := (upper j hj).trans
    (Nat.find_min' hex ⟨j+1, Nat.le_succ_of_le (ha.trans hj), rfl⟩)
  haveI : Mono f := (ModuleCat.mono_iff_injective f).mpr
    (OrzechProperty.bijective_of_surjective_of_finrank_le f.hom
      ((ModuleCat.epi_iff_surjective f).mp hf) hl).1
  exact isIso_of_mono_of_epi f

lemma transition (p : X ⟶ Spec (.of k)) (S : ShortComplex X.Modules)
    (hs : S.ShortExact) (hz : IsZero ((baseCohomology p ⊤ 1).obj S.X₃)) :
    Epi ((baseCohomology p ⊤ 1).map S.f) :=
  ((cohomological p).exact₂ hs 1).exact.epi_f (hz.eq_of_tgt _ _)

lemma liftSections (p : X ⟶ Spec (.of k)) (S : ShortComplex X.Modules)
    (hs : S.ShortExact) (hm : Mono ((baseCohomology p ⊤ 1).map S.f)) :
    Function.Surjective (S.g.app ⊤) := by
  have h := ((cohomological p).exact₁ hs 0)
  have he : Epi ((baseCohomology p ⊤ 0).map S.g) :=
    ((cohomological p).exact₃ hs 0).exact.epi_f ((cancel_mono
      ((baseCohomology p ⊤ 1).map S.f)).mp (h.zero.trans zero_comp.symm))
  have e := (DerivedSchemeSections.degreeZero.1 (⊤ : X.Opens)).choose
  have he' : Epi ((cohomology ⊤ 0).map S.g) :=
    (ModuleCat.epi_iff_surjective _).mpr ((ModuleCat.epi_iff_surjective ((baseCohomology p ⊤ 0).map S.g)).mp he)
  have hh : Epi ((DerivedSchemeSections.sections ⊤).map S.g) :=
    epi_of_epi_fac (e.hom.naturality S.g).symm
  exact (ModuleCat.epi_iff_surjective _).mp hh

open private pullSection_map from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

lemma pullSurj (i : E ⟶ X) {A B : X.Modules} (e : A ≅ B)
    (h : Function.Surjective (pullSection i (M := A) (V := ⊤))) :
    Function.Surjective (pullSection i (M := B) (V := ⊤)) := by
  intro t
  let b := (modulePullback i).mapIso e
  obtain ⟨s,hs⟩ := h (b.inv.app _ t)
  refine ⟨e.hom.app ⊤ s, ?_⟩
  rw [← pullSection_map, hs]
  exact ConcreteCategory.congr_hom
    ((DerivedSchemeSections.sections ⊤).mapIso b).inv_hom_id t

lemma generated_iff (L : LineBundle X) : GloballyGenerated L.val ↔
    ∀ x : X, ∃ s : Section L.val ⊤, x ∈ nonvanishing s := by
  rw [GloballyGenerated, LineBundles.generationCover X L]
  exact ⟨fun h x => Opens.mem_iSup.mp (h.symm ▸ show x ∈ (⊤ : X.Opens) from trivial),
    fun h => top_unique fun x _ => Opens.mem_iSup.mpr (h x)⟩

lemma generateSurface (i : E ⟶ X) (L : LineBundle X) (t : Section L.val ⊤)
    (ht : (nonvanishing t : Set X) = (Set.range i)ᶜ) (n : ℕ) (hn : 0 < n)
    (hg : GloballyGenerated (tensorPower ((modulePullback i).obj L.val) n))
    (hs : Function.Surjective (pullSection i (M := tensorPower L.val n) (V := ⊤))) :
    GloballyGenerated (tensorPower L.val n) := by
  apply (generated_iff (linePower L n)).mpr
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y,rfl⟩ := hx
    let K := linePower (LineBundles.pullbackLineBundle i L) n
    obtain ⟨s,hy⟩ := (generated_iff K).mp hg y
    let e := (pullbackPowerIso i L n).symm
    obtain ⟨a,ha⟩ := hs (e.hom.app ⊤ s)
    refine ⟨a, ?_⟩
    change y ∈ i ⁻¹ᵁ nonvanishing a
    rw [← pullSection_nonvanishing i (linePower L n).property, ha]
    exact (congrArg (fun U : E.Opens => y ∈ U) (nonvanishing_iso K.property
      (LineBundles.pullbackIsLineBundle i _ (linePower L n).property) e s)).mpr hy
  · refine ⟨sectionPower t n, ?_⟩
    rw [CartierDivisorRestrictionSequences.sectionPower_nonvanishing L.property t n hn]
    exact show x ∈ (nonvanishing t : Set X) from ht.symm ▸ hx

lemma onRestriction [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k))
    (i : E ⟶ X) [IsClosedImmersion i] (L : LineBundle X)
    (hv : EventuallyVanishing (LineBundles.pullbackLineBundle i L)) :
    ∃ N : ℕ, ∀ n ≥ N, IsZero ((baseCohomology p ⊤ 1).obj
      ((Scheme.Modules.pushforward i).obj ((modulePullback i).obj
        (tensor (unit X) (tensorPower L.val n))))) := by
  let M := LineBundles.pullbackLineBundle i L
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨N,hN⟩ := hv (unit E)
    (FiniteTwistPresentations.lineBundle_coherent _ (LineBundles.unitIsLineBundle E))
  refine ⟨N, fun n hn => CartierDivisorRestrictionSequences.pushedRestriction_H1 p i _ ?_⟩
  apply (baseZero (i ≫ p) _).mpr
  let e := (modulePullback i).mapIso (LineBundles.tensorUnitLeft (tensorPower L.val n)) ≪≫
    pullbackPowerIso i L n ≪≫ (LineBundles.tensorUnitLeft (tensorPower M.val n)).symm
  exact (hN n hn).of_iso ((cohomology ⊤ 1).mapIso e)

open private tensorUnitLeft_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private nonvanishing_of_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
open private adjunctionUnit closedUnit_epi from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSupportFiltration
open private finitePresentation_of_coherent shortExact_of_epi from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage

lemma onePoint [Subsingleton E] (L : LineBundle E) (x : E) :
    ∃ s : Section L.val ⊤, x ∈ nonvanishing s := by
  obtain ⟨U,hx,he⟩ := L.property x
  have h : U = ⊤ := top_unique fun y _ => (Subsingleton.elim x y) ▸ hx
  subst U
  obtain ⟨e⟩ := he
  let v := (LineBundles.sectionEquiv L.val ⊤).symm e.inv
  have hv : IsIso (LineBundleSpecs.sectionMap v) := by
    change IsIso ((LineBundles.sectionEquiv L.val ⊤) ((LineBundles.sectionEquiv L.val ⊤).symm e.inv))
    rw [Equiv.apply_symm_apply]
    infer_instance
  exact ⟨v, (nonvanishing_of_frame v hv).symm ▸ trivial⟩

lemma tensorOneSurj (L : X.Modules) :
    Function.Surjective (fun s : Section L ⊤ =>
      tensorSection (unit X) L ⊤ (1 : Γ(X, ⊤)) s) := by
  let e := (DerivedSchemeSections.sections ⊤).mapIso (LineBundles.tensorUnitLeft L)
  intro t
  refine ⟨e.hom t, (ModuleCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
  exact (tensorUnitLeft_section L ⊤ (1 : Γ(X, ⊤)) (e.hom t)).trans (one_smul _ _)

lemma pointLift (i : E ⟶ X) [Subsingleton E] (x : E) (L : LineBundle X)
    (h : Function.Surjective ((LineBundles.tensorMap (adjunctionUnit i (unit X))
      (𝟙 L.val)).app ⊤)) : ∃ s : Section L.val ⊤, i x ∈ nonvanishing s := by
  let B := LineBundles.pullbackLineBundle i ⟨unit X, LineBundles.unitIsLineBundle X⟩
  let K := LineBundles.pullbackLineBundle i L
  let G : LineBundle E := ⟨tensor B.val K.val,
    LineBundles.tensorIsLineBundle E _ _ B.property K.property⟩
  obtain ⟨t,ht⟩ := onePoint G x
  obtain ⟨a,ha⟩ := LinearAlgebraicGroups.LinePushforwardProjection.projectionFormula
    i B.val L.val L.property
  obtain ⟨w,hw⟩ := h (a.inv.app ⊤ t)
  obtain ⟨s,rfl⟩ := tensorOneSurj L.val w
  have he := congrArg (a.hom.app ⊤) hw
  rw [LineBundles.tensorMap_section, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at he
  have eq : tensorSection B.val K.val ⊤ (pullSection i (M := unit X) (V := ⊤)
      (1 : Γ(X, ⊤))) (pullSection i s) = t :=
    (ha ⊤ _ s).symm.trans (he.trans
      (ConcreteCategory.congr_hom ((DerivedSchemeSections.sections ⊤).mapIso a).inv_hom_id t))
  change x ∈ nonvanishing (M := tensor B.val K.val) t at ht
  rw [← eq] at ht
  have hh := (congrArg (fun U : E.Opens => x ∈ U) (LineBundles.nonvanishing_tensor
    B.property K.property (pullSection i (M := unit X) (V := ⊤) (1 : Γ(X, ⊤))) (pullSection i s))).mp ht
  refine ⟨s, ?_⟩
  change x ∈ i ⁻¹ᵁ nonvanishing s
  rw [← pullSection_nonvanishing i L.property]
  exact hh.2

lemma eventuallyAt [IsLocallyNoetherian X] (L : LineBundle X) (hv : EventuallyVanishing L)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ s : Section (tensorPower L.val m) ⊤, x ∈ nonvanishing s := by
  let i := X.fromSpecResidueField x
  letI : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  let q := adjunctionUnit i (unit X)
  have hu := FiniteTwistPresentations.lineBundle_coherent _ (LineBundles.unitIsLineBundle X)
  letI := finitePresentation_of_coherent CoherentModules.coherent_iff_finite_affine_sections hu
  letI : Epi q := closedUnit_epi i _
  have hq := pushCoherent i _ (FiniteTwistPresentations.lineBundle_coherent _
    (LineBundles.pullbackIsLineBundle i _ (LineBundles.unitIsLineBundle X)))
  obtain ⟨N,hN⟩ := hv _ (CoherentModules.coherent_kernel_cokernel q hu hq).1
  refine ⟨N, fun m hm => ?_⟩
  let K := linePower L m
  letI := tensorEquiv K
  let T := tensorRight K.val
  have ht := (shortExact_of_epi q).map_of_exact T
  obtain ⟨_,c⟩ := DerivedSchemeSections.cohomologyLongExact.1 (⊤ : X.Opens)
  have he : Epi ((cohomology ⊤ 0).map (T.map q)) :=
    (c.exact₃ ht 0).exact.epi_f ((hN m hm).eq_of_tgt _ _)
  obtain ⟨e,_⟩ := DerivedSchemeSections.degreeZero.1 (⊤ : X.Opens)
  have hh : Epi ((DerivedSchemeSections.sections ⊤).map (T.map q)) :=
    epi_of_epi_fac (e.hom.naturality (T.map q)).symm
  let y : Spec (X.residueField x) := Classical.arbitrary _
  have hh' := pointLift i y K ((ModuleCat.epi_iff_surjective
    ((DerivedSchemeSections.sections ⊤).map (T.map q))).mp hh)
  rw [show i y = x from X.fromSpecResidueField_apply x y] at hh'
  exact hh'

def FreeAt (L : LineBundle X) (x : X) (n : ℕ) : Prop :=
  ∃ s : Section (tensorPower L.val n) ⊤, x ∈ nonvanishing s

lemma freeAdd (L : LineBundle X) (x : X) (a b : ℕ)
    (ha : FreeAt L x a) (hb : FreeAt L x b) : FreeAt L x (a+b) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  let e := LineBundles.tensorPowerAddIso L.val a b
  let v := tensorSection _ _ ⊤ s t
  refine ⟨e.hom.app ⊤ v, ?_⟩
  have h := (nonvanishing_iso (LineBundles.tensorIsLineBundle X _ _
    (powerIsLineBundle L a) (powerIsLineBundle L b)) (powerIsLineBundle L (a+b)) e v).trans
    (LineBundles.nonvanishing_tensor (powerIsLineBundle L a) (powerIsLineBundle L b) s t)
  exact (congrArg (fun U : X.Opens => x ∈ U) h).mpr ⟨hs,ht⟩

lemma uniformNear [IsLocallyNoetherian X] (L : LineBundle X) (hv : EventuallyVanishing L)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (U : X.Opens) (N : ℕ), x ∈ U ∧ ∀ y ∈ U, ∀ n ≥ N, FreeAt L y n := by
  obtain ⟨a,ha⟩ := eventuallyAt L hv x hx
  let N := a+1
  choose s hs using fun r : Fin N => ha (N+r.val) (by unfold N; omega)
  let U : X.Opens := ⟨⋂ r : Fin N, (nonvanishing (s r) : Set X),
    isOpen_iInter_of_finite fun r => (nonvanishing (s r)).isOpen⟩
  refine ⟨U,N,Set.mem_iInter.mpr hs,fun y hy => ?_⟩
  have base (r : Fin N) : FreeAt L y (N+r.val) :=
    ⟨s r, Set.mem_iInter.mp hy r⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n < N+N
    · simpa only [Nat.add_sub_of_le hn] using base ⟨n-N,by omega⟩
    · have h0 : FreeAt L y N := base ⟨0,Nat.succ_pos a⟩
      rw [← Nat.add_sub_of_le hn]
      exact freeAdd L y N (n-N) h0 (ih (n-N) (by unfold N at *; omega) (by omega))

lemma uniform [IsLocallyNoetherian X] [CompactSpace X] (L : LineBundle X)
    (hv : EventuallyVanishing L) :
    ∃ N : ℕ, ∀ n ≥ N, GloballyGenerated (tensorPower L.val n) := by
  classical
  let I := {x : X // IsClosed ({x} : Set X)}
  choose U N hx h using fun x : I => uniformNear L hv x.val x.property
  have hc : IsOpenCover U := by
    apply top_unique
    intro y _
    by_contra hy
    obtain ⟨x,hx',hc⟩ := (⨆ i, U i).isOpen.isClosed_compl.exists_closed_singleton ⟨y,hy⟩
    exact hx' (Opens.mem_iSup.mpr ⟨⟨x,hc⟩,hx ⟨x,hc⟩⟩)
  obtain ⟨c,hc⟩ := hc.exists_finite_of_compactSpace
  refine ⟨c.sup N, fun n hn => (generated_iff (linePower L n)).mpr fun y => ?_⟩
  obtain ⟨i,hi⟩ := hc.exists_mem y
  exact h i y hi n ((Finset.le_sup (f := N) i.property).trans hn)

open Specs.SchemeFoundations.IntegralSchemeNormalization (fromNormalization normalization)
open private normalization_dimension from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

lemma lowDim (d : WithBot ℕ∞) (h : d < 1) : d ≤ 0 := by
  cases d with
  | bot => exact bot_le
  | coe a =>
    have ha : a = 0 := by
      by_contra hn
      exact h.not_ge (WithBot.coe_le_coe.mpr (Order.one_le_iff_ne_zero.mpr hn))
    subst a
    exact le_rfl

lemma positiveVanishing [IsAlgClosed k] (p : E ⟶ Spec (.of k)) [IsProper p]
    (hd : topologicalKrullDim E ≤ 1) (M : LineBundle E)
    (hm : PositiveOnNormalizedComponents p M) : EventuallyVanishing M := by
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  letI := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian E := ⟨⟩
  apply components p M
  intro C _ i _ hi
  let q := i ≫ p
  have hc := i.isEmbedding.isInducing.topologicalKrullDim_le.trans hd
  rcases hc.eq_or_lt with h|h
  · apply integralDescent q ⟨inferInstance,inferInstance,inferInstance,h⟩
    obtain ⟨hL,hpos⟩ := hm C i hi
    apply transport (L := ⟨_,hL⟩) ((Scheme.Modules.pullbackComp (fromNormalization C) i).app M.val)
    let ν := fromNormalization C
    let Y := normalization C
    obtain ⟨hn,hi',hf,hs,_⟩ := FiniteNormalizationTheorem.finiteNormalization k C q
    letI : IsFinite ν := hf
    letI : IsIntegral Y := hi'
    have hy : topologicalKrullDim Y = 1 := (normalization_dimension q hs).trans h
    let Z : SchemeFoundations.Specs.IntegralCurves.NormalProperCurve k :=
      { scheme := Y, structureMap := ν ≫ q,
        isCurve := ⟨hi',inferInstance,inferInstance,hy⟩, normal := hn }
    letI : Smooth (ν ≫ q) := CurveModel.smooth _ Z.isCurve hn
    obtain ⟨n,j,hj⟩ := CurveModel.projective k Z
    rw [Category.assoc] at hpos
    exact smoothVanishing (ν ≫ q) ⟨n,j.left,hj,Over.w j⟩ hy _ hpos
  · letI := LocallyOfFiniteType.isLocallyNoetherian i
    letI := QuasiCompact.compactSpace_of_compactSpace i
    letI : IsLocallyArtinian C := IsLocallyArtinian.of_topologicalKrullDim_le_zero (lowDim _ h)
    letI : IsArtinianScheme C := ⟨⟩
    letI : LocallyQuasiFinite q :=
      locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun _ => Set.toFinite _
    letI : IsFinite q := isFinite_of_isProper_of_locallyQuasiFinite _
    letI : IsAffine C := isAffine_of_isAffineHom q
    exact affineVanishes _

lemma divisorDim [IsIntegral X] [IsLocallyNoetherian X] (hd : schemeDimension X = 2)
    (i : E ⟶ X) [IsClosedImmersion i] (hi : IsEffectiveCartier i.ker) :
    topologicalKrullDim E ≤ 1 := by
  have h := CartierRestrictionOfCycles.effectiveCartier_support_dimension
    ⟨i.ker,hi⟩ 2 (by simpa [schemeDimension] using hd)
  have he : (i.ker.support : Set X) = Set.range i := by
    rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  rw [i.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq, ← he]
  simpa [ChowCycleSpecs.dimBound] using h

set_option maxHeartbeats 3500000 in
theorem generation : Specs.GeoVolumeTwo.SurfaceGeneration.generation.{u} := by
  intro k _ _ X E _ p _ hp hd i _ _ hi D hD
  dsimp only
  intro hM hpos
  letI := proper_of_projective p hp
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  letI := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  let L : LineBundle X := ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩
  let M := LineBundles.pullbackLineBundle i L
  have hv := positiveVanishing (i ≫ p) (divisorDim hd i hi) M hpos
  obtain ⟨B,hB⟩ := uniform M hv
  obtain ⟨N,hN⟩ := onRestriction p i L hv
  obtain ⟨s,hs,ht⟩ := CartierDivisorRestrictionSequences.effectiveDivisorSection i hi D hD
  let T := twist (unit X) D
  let H := baseCohomology p ⊤ 1
  let V (j : ℕ) := H.obj (T j)
  letI : ∀ j, Module.Finite k (V j) := fun j =>
    (ProperCoh.affineFiniteness p (T j) (FiniteTwistPresentations.lineBundle_coherent _
      (CartierDivisorRestrictionSequences.twist_line _ D (LineBundles.unitIsLineBundle X) j)) 1).1
  have seq := CartierDivisorRestrictionSequences.restrictionSequence i hi D hD s hs
    (unit X) (LineBundles.unitIsLineBundle X)
  have epi (j : ℕ) (hj : N ≤ j) : ∃ f : V j ⟶ V (j+1), Epi f := by
    obtain ⟨f,w,_,he,_⟩ := seq j
    exact ⟨H.map f, transition p _ he (hN (j+1) (Nat.le_succ_of_le hj))⟩
  obtain ⟨A,hA,hstab⟩ := stabilize (k := k) V N epi
  refine ⟨s,hs,max A B,fun j hj => ?_⟩
  obtain ⟨hja,hjb⟩ := max_le_iff.mp hj
  have hg := hB (j+1) (Nat.le_succ_of_le hjb)
  obtain ⟨f,w,hf,he,_⟩ := seq j
  haveI hiso : IsIso (H.map f) := hstab j hja (H.map f)
    (transition p _ he (hN (j+1) (Nat.le_succ_of_le (hA.trans hja))))
  have hl := liftSections p _ he (show Mono (H.map f) from inferInstance)
  have hr := pullSurj i (LineBundles.tensorUnitLeft (tensorPower L.val (j+1))) hl
  exact ⟨hg,⟨f,hf,hiso⟩,hr,generateSurface i L ((toAssociatedModule D).app (op ⊤) s) ht (j+1) (Nat.succ_pos j) hg hr⟩

end GeoVolumeTwo.SurfaceGeneration
