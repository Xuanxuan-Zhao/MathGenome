import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveThickening
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveRR
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Serre
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations
open SchemeFoundations.LineBundleSpecs (tensorPower IsLineBundle)
open Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
open private normalization_dimension from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private proper_of_projective from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves

universe u
noncomputable section
namespace GeoVolumeTwo.CurveThickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

variable {k : Type u} [Field k] {X E : Scheme.{u}}

def EventuallyVanishing (M : LineBundle X) : Prop :=
  ∀ F : X.Modules, IsCoherent F →
    ∃ N : ℕ, ∀ m ≥ N, IsZero ((cohomology (X := X) ⊤ 1).obj
      (tensor F (intPower M.val (Int.ofNat m))))

open AmpleLemmas

lemma degreePower (p : X ⟶ Spec (.of k)) [IsProper p] (hc : IsIntegralCurve p)
    (M : LineBundle X) (n : ℕ) :
    lineBundleDegree p (linePower M (n+1)) =
      lineBundleDegree p (linePower M 0) + (↑n+1) * lineBundleDegree p M := by
  induction n with
  | zero =>
    have e := CurveDegree.additive p hc (linePower M 0) M (linePower M 1).property
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact e
  | succ n ih =>
    have e : lineBundleDegree p (linePower M (n+1+1)) =
        lineBundleDegree p (linePower M (n+1)) + lineBundleDegree p M :=
      CurveDegree.additive p hc (linePower M (n+1)) M (linePower M (n+1+1)).property
    rw [e, ih, Nat.cast_succ, add_mul, one_mul]
    ring

lemma smoothVanishing [IsAlgClosed k] [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hd : topologicalKrullDim X = 1) (M : LineBundle X)
    (hM : 0 < lineBundleDegree p M) : EventuallyVanishing M := by
  letI := proper_of_projective p hp
  letI := QuasiCompact.compactSpace_of_compactSpace p
  have hc : IsIntegralCurve p := ⟨inferInstance, inferInstance, inferInstance, hd⟩
  let n := (2 * (genus p : ℤ) - lineBundleDegree p (linePower M 0)).toNat
  have hdeg : 2 * (genus p : ℤ) + 1 ≤ lineBundleDegree p (linePower M (n+1)) := by
    rw [degreePower p hc]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ lineBundleDegree p M by omega)
      (show (0 : ℤ) ≤ (n : ℤ) + 1 by omega)
    rw [mul_one] at h
    unfold n at *
    omega
  have hv := CurveRR.veryAmple k X p hp hd (linePower M (n+1)) hdeg
  have ha := Ample.converse p (linePower M (n+1)) hv
  have ham := (Ample.powers M (linePower M (n+1)) _ (Nat.succ_pos n) ⟨Iso.refl _⟩).mp ha
  intro F hF
  obtain ⟨N, hN⟩ := Serre.eventual p hp M ham F hF
  exact ⟨N, fun m hm => (hN m hm).2 1 Nat.one_pos⟩

lemma normalizedComponent [IsAlgClosed k] (p : E ⟶ Spec (.of k))
    (hp : IsProjectiveCurve p) (M : LineBundle E) (hM : PositiveOnNormalizedComponents p M)
    [IsIntegral X] (i : X ⟶ E) [IsClosedImmersion i]
    (hi : Set.range i ∈ irreducibleComponents E) :
    ∃ h : IsLineBundle ((modulePullback (fromNormalization X ≫ i)).obj M.val),
      EventuallyVanishing ⟨_, h⟩ := by
  letI := proper_of_projective p hp.2
  let ν := fromNormalization X
  let q := i ≫ p
  let N := normalization X
  obtain ⟨hn, hint, hf, hs, _⟩ := FiniteNormalizationTheorem.finiteNormalization k X q
  letI : IsIntegral N := hint
  letI : IsFinite ν := hf
  letI : IsDominant ν := ⟨hs.denseRange⟩
  have hd : topologicalKrullDim X = 1 :=
    i.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans (hp.1.2.2 _ hi)
  have hd' : topologicalKrullDim N = 1 := (normalization_dimension q hs).trans hd
  let C : SchemeFoundations.Specs.IntegralCurves.NormalProperCurve k :=
    { scheme := N, structureMap := ν ≫ q, isCurve := ⟨hint, inferInstance, inferInstance, hd'⟩,
      normal := hn }
  letI : Smooth (ν ≫ q) := CurveModel.smooth _ C.isCurve hn
  obtain ⟨n, j, hj⟩ := CurveModel.projective k C
  have hproj : ClassicallyProjective (ν ≫ q) := ⟨n, j.left, hj, Over.w j⟩
  obtain ⟨h, hdeg⟩ := hM X i hi
  rw [Category.assoc] at hdeg
  exact ⟨h, smoothVanishing (ν ≫ q) hproj hd' _ hdeg⟩


open private cohomological pushforwardCohomology coherent_tensor_line tensorRight
  tensorRightCongr tensorRightComp tensorRightUnit from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private coherent_isQuasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private pullbackPowerIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple

def Vanishes (M : LineBundle E) (F : E.Modules) : Prop :=
  ∃ N : ℕ, ∀ m ≥ N, IsZero ((cohomology (X := E) ⊤ 1).obj
    (tensor F (tensorPower M.val m)))

lemma baseZero (p : E ⟶ Spec (.of k)) (F : E.Modules) :
    IsZero ((baseCohomology p ⊤ 1).obj F) ↔
      IsZero ((cohomology (X := E) ⊤ 1).obj F) := by
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

lemma tensorEquiv (M : LineBundle E) : (tensorRight M.val).IsEquivalence := by
  obtain ⟨e, _, he⟩ := LineBundles.dualEvaluation E M.val M.property
  let d := dual M.val
  let a := LineBundles.tensorSymmetry M.val d ≪≫ asIso e
  let T := CategoryTheory.Equivalence.mk (tensorRight M.val) (tensorRight d)
    (tensorRightComp _ _ ≪≫ tensorRightCongr a ≪≫ tensorRightUnit E).symm
    (tensorRightComp _ _ ≪≫ tensorRightCongr (asIso e) ≪≫ tensorRightUnit E)
  exact T.isEquivalence_functor

lemma extension (p : E ⟶ Spec (.of k)) (M : LineBundle E)
    (S : ShortComplex E.Modules) (hS : S.ShortExact)
    (h₁ : Vanishes M S.X₁) (h₃ : Vanishes M S.X₃) : Vanishes M S.X₂ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₃
  refine ⟨max a b, fun m hm => ?_⟩
  let L := linePower M m
  letI := tensorEquiv L
  have ht := hS.map_of_exact (tensorRight L.val)
  have h := ((cohomological p).exact₂ ht 1).exact
  apply (baseZero p _).mp
  have hA := (baseZero p _).mpr (ha m ((le_max_left _ _).trans hm))
  have hB := (baseZero p _).mpr (hb m ((le_max_right _ _).trans hm))
  exact h.isZero_X₂ (hA.eq_of_src _ _) (hB.eq_of_tgt _ _)

/-- Affine pushforward and twisting commute for the vanishing test. -/
lemma pushVanishes [IsLocallyNoetherian X] (p : E ⟶ Spec (.of k))
    (i : X ⟶ E) [IsAffineHom i] (M : LineBundle E) (F : X.Modules)
    (hF : IsCoherent F) (h : Vanishes (LineBundles.pullbackLineBundle i M) F) :
    Vanishes M ((Scheme.Modules.pushforward i).obj F) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun m hm => ?_⟩
  let L := linePower M m
  let G := tensor F ((modulePullback i).obj L.val)
  letI : G.IsQuasicoherent := coherent_isQuasicoherent (coherent_tensor_line hF
    (LineBundles.pullbackIsLineBundle i L.val L.property))
  obtain ⟨a, _⟩ := LinearAlgebraicGroups.LinePushforwardProjection.projectionFormula
    i F L.val L.property
  let b := LineBundles.tensorIso (Iso.refl F) (pullbackPowerIso i M m)
  apply (baseZero p _).mp
  exact ((baseZero (i ≫ p) _).mpr (hN m hm)).of_iso
    ((baseCohomology p ⊤ 1).mapIso a ≪≫ pushforwardCohomology i p G 1 ≪≫
      (baseCohomology (i ≫ p) ⊤ 1).mapIso b)

open private finitePresentation_of_coherent coherent_of_finitePresentation
  moduleSupport zero_pullback_of_support_disjoint shortExact_of_epi from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open private adjunctionUnit closedUnit_epi supportTerm supportTerm_coherent
  supportTerm_eventually_zero from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSupportFiltration

lemma zeroVanishes (p : E ⟶ Spec (.of k)) (M : LineBundle E) (F : E.Modules)
    (h : IsZero F) : Vanishes M F := by
  refine ⟨0, fun m _ => ?_⟩
  let L := linePower M m
  letI := tensorEquiv L
  letI : (baseCohomology p ⊤ 1).Additive := (cohomological p).additive 1
  exact (baseZero p _).mp ((baseCohomology p ⊤ 1).map_isZero ((tensorRight L.val).map_isZero h))

lemma ofEpi (p : E ⟶ Spec (.of k)) (M : LineBundle E) {F G : E.Modules}
    (f : F ⟶ G) [Epi f] (hk : Vanishes M (kernel f)) (hg : Vanishes M G) :
    Vanishes M F :=
  extension p M (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) (shortExact_of_epi f) hk hg

/-- For the reduction immersion this is the filtration by powers of
the nilradical. Each next term is the kernel of reduction of the last. -/
lemma supported [IsNoetherian E] (p : E ⟶ Spec (.of k)) (M : LineBundle E)
    (i : X ⟶ E) [IsClosedImmersion i]
    (hX : EventuallyVanishing (LineBundles.pullbackLineBundle i M))
    (F : E.Modules) (hF : IsCoherent F) (hs : moduleSupport F ⊆ Set.range i) :
    Vanishes M F := by
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  letI := finitePresentation_of_coherent CoherentModules.coherent_iff_finite_affine_sections hF
  let U : E.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hu : Set.range U.ι = (Set.range i)ᶜ := U.range_ι
  have hd : Disjoint (Set.range U.ι) (moduleSupport F) := by
    rw [hu]
    exact Set.disjoint_left.mpr fun _ h h' => h (hs h')
  obtain ⟨n, hn⟩ := supportTerm_eventually_zero i U.ι hu F
    (zero_pullback_of_support_disjoint U.ι F hd)
  have step (m : ℕ) (h : Vanishes M (supportTerm i F (m+1))) :
      Vanishes M (supportTerm i F m) := by
    let A := supportTerm i F m
    letI : A.IsFinitePresentation := supportTerm_coherent i F m
    let G := (modulePullback i).obj A
    letI : G.IsFinitePresentation :=
      LinearAlgebraicGroups.Representation.EquivariantCoherentClosedImage.pullback_finitePresentation i A
    have hg := coherent_of_finitePresentation CoherentModules.coherent_iff_finite_affine_sections G
    let f := adjunctionUnit i A
    letI : Epi f := closedUnit_epi i A
    have hv : Vanishes M ((Scheme.Modules.pushforward i).obj G) := pushVanishes p i M G hg (hX G hg)
    rw [supportTerm] at h
    exact ofEpi p M f h hv
  change Vanishes M (supportTerm i F 0)
  exact Nat.decreasingInduction (m := 0) (n := n)
    (motive := fun m _ => Vanishes M (supportTerm i F m))
    (fun m _ => step m) (zeroVanishes p M _ hn) (Nat.zero_le n)


open private coherent_kernel_to_quasicoherent support_subset_of_mono
  pushforward_support_subset support_restrict support_kernel_cokernel_excludes_of_restrict
  restrict_unit_isIso isZero_of_support_empty pointClosure_integral from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open TopologicalSpace

def OnSupport (M : LineBundle E) (T : Set E) : Prop :=
  ∀ F : E.Modules, IsCoherent F → moduleSupport F ⊆ T → Vanishes M F

lemma ofMono (p : E ⟶ Spec (.of k)) (M : LineBundle E) {F G : E.Modules}
    (f : F ⟶ G) [Mono f] (hf : Vanishes M F) (hc : Vanishes M (cokernel f)) :
    Vanishes M G :=
  extension p M (ShortComplex.mk f (cokernel.π f) (cokernel.condition f))
    { exact := ShortComplex.exact_cokernel f } hf hc

lemma union [IsNoetherian E] (p : E ⟶ Spec (.of k)) (M : LineBundle E)
    {A B : Set E} (ha : IsClosed A) (hb : IsClosed B)
    (hA : OnSupport M A) (hB : OnSupport M B) : OnSupport M (A ∪ B) := by
  intro F hf hs
  let U : E.Opens := ⟨Aᶜ, ha.isOpen_compl⟩
  let G := (Scheme.Modules.pushforward U.ι).obj (F.restrict U.ι)
  let f : F ⟶ G := (Scheme.Modules.restrictAdjunction U.ι).unit.app F
  letI := coherent_isQuasicoherent hf
  letI : (F.restrict U.ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor U.ι F
  letI : G.IsQuasicoherent :=
    LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension.openPushforward_isQuasicoherent
      U.ι (F.restrict U.ι)
  have hk := coherent_kernel_to_quasicoherent CoherentModules.coherent_iff_finite_affine_sections
    f hf (fun _ hv => Scheme.Modules.isQuasicoherent_restrictFunctor hv.fromSpec G)
  apply ofMono p M (kernel.ι f)
  · apply hA _ hk
    intro x hx
    by_contra hn
    exact (support_kernel_cokernel_excludes_of_restrict U.ι f ⟨x, hn⟩
      (restrict_unit_isIso U.ι F)).1 hx
  · apply hB _ (CoherentModules.coherent_kernel_cokernel (kernel.ι f) hk hf).2
    let l := (Abelian.coimageIsoImage' f).hom ≫ Limits.image.ι f
    refine (support_subset_of_mono l).trans ?_
    apply pushforward_support_subset U.ι _ (⟨B, hb⟩ : Closeds E)
    rw [support_restrict]
    exact fun x hx => (hs hx).resolve_left x.property

open private pointClosure from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open private powerCongr from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Serre

lemma transport {L M : LineBundle E} (e : M.val ≅ L.val)
    (h : EventuallyVanishing L) : EventuallyVanishing M := by
  intro F hF
  obtain ⟨n, hn⟩ := h F hF
  refine ⟨n, fun m hm => ?_⟩
  exact (hn m hm).of_iso ((cohomology ⊤ 1).mapIso
    (LineBundles.tensorIso (Iso.refl F) (powerCongr e m)))

lemma components [IsNoetherian E] (p : E ⟶ Spec (.of k)) (M : LineBundle E)
    (h : ∀ (C : Scheme.{u}) [IsIntegral C] (i : C ⟶ E) [IsClosedImmersion i],
      Set.range i ∈ irreducibleComponents E →
      EventuallyVanishing (LineBundles.pullbackLineBundle i M)) :
    EventuallyVanishing M := by
  have part (A : Set E) (ha : A ∈ irreducibleComponents E) : OnSupport M A := by
    obtain ⟨x, hx⟩ := QuasiSober.sober ha.1 (isClosed_of_mem_irreducibleComponents _ ha)
    let C := Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedSubscheme E (pointClosure x)
    let i := Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedImmersion E (pointClosure x)
    letI : IsIntegral C := pointClosure_integral x
    obtain ⟨_, hi, hr, _⟩ := ReducedClosedSubschemes.reduced_closed_structure E (pointClosure x)
    letI : IsClosedImmersion i := hi
    have he : Set.range i = A := hr.trans hx
    rw [← he] at ha ⊢
    exact supported p M i (h C i ha)
  have aux (s : Set (Set E)) (hs : s.Finite) (ht : s ⊆ irreducibleComponents E) :
      OnSupport M (⋃₀ s) := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      rw [Set.sUnion_empty]
      exact fun F _ hf => zeroVanishes p M F (isZero_of_support_empty F
        (Set.eq_empty_of_subset_empty hf))
    | @insert A s _ hs ih =>
      rw [Set.sUnion_insert]
      obtain ⟨ha, ht⟩ := Set.insert_subset_iff.mp ht
      exact union p M (isClosed_of_mem_irreducibleComponents _ ha)
        (hs.isClosed_sUnion fun B hB => isClosed_of_mem_irreducibleComponents _ (ht hB))
        (part A ha) (ih ht)
  have hu := aux _ NoetherianSpace.finite_irreducibleComponents (Set.Subset.refl _)
  rw [sUnion_irreducibleComponents] at hu
  exact fun F hf => hu F hf (Set.subset_univ _)

def IntegralDescent : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p], IsIntegralCurve p →
    ∀ L : LineBundle X,
      EventuallyVanishing (LineBundles.pullbackLineBundle (fromNormalization X) L) →
      EventuallyVanishing L

theorem vanishing_of_descent (d : IntegralDescent.{u}) :
    Specs.GeoVolumeTwo.CurveThickening.vanishing.{u} := by
  intro k _ _ E p hp M hM
  letI := proper_of_projective p hp.2
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  letI := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian E := ⟨⟩
  apply components p M
  intro C _ i _ hi
  have hd : topologicalKrullDim C = 1 :=
    i.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans (hp.1.2.2 _ hi)
  obtain ⟨hl, hv⟩ := normalizedComponent p hp M hM i hi
  apply d (i ≫ p) ⟨inferInstance, inferInstance, inferInstance, hd⟩
  exact transport (L := ⟨_, hl⟩) ((Scheme.Modules.pullbackComp (fromNormalization C) i).app M.val) hv


open scoped AlgebraicGeometry
open Scheme.Modules
open private finiteComplement restrictTargetIso_comm restrictTargetIso η from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
open private coherent_of_iso pushforwardSquare pushforwardSquare_isIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open Specs.SchemeFoundations.ReducedClosedSubschemes (reducedClosedImmersion reducedClosedSubscheme)
open private supportInclusion supportInclusion_mono supportInclusion_range
  closedChartIdeal chart_support_subset pow_smul_eq_bot_of_support_subset from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSupportFiltration

lemma affineVanishes [IsAffine E] [IsLocallyNoetherian E] (M : LineBundle E) :
    EventuallyVanishing M := by
  intro F hF
  refine ⟨0, fun m _ => ?_⟩
  letI := coherent_isQuasicoherent (coherent_tensor_line hF (linePower M m).property)
  exact AffineAcyclicity.affineAcyclicity E (tensor F (linePower M m).val) 1 Nat.one_pos

lemma finiteSupport [IsNoetherian E] (p : E ⟶ Spec (.of k)) [IsProper p]
    (M : LineBundle E) (A : Set E) (ha : IsClosed A) (hf : A.Finite) :
    OnSupport M A := by
  let T : Closeds E := ⟨A, ha⟩
  let Z := reducedClosedSubscheme E T
  let i := reducedClosedImmersion E T
  obtain ⟨_, hi, hr, _⟩ := ReducedClosedSubschemes.reduced_closed_structure E T
  letI : IsClosedImmersion i := hi
  have he : Set.range i = A := hr
  letI : Finite Z := (Set.finite_range_iff i.isClosedEmbedding.injective).mp (he.symm ▸ hf)
  letI : LocallyQuasiFinite (i ≫ p) :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun _ => Set.toFinite _
  letI : IsFinite (i ≫ p) := isFinite_of_isProper_of_locallyQuasiFinite _
  letI : IsAffine Z := isAffine_of_isAffineHom (i ≫ p)
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  rw [← he]
  exact supported p M i (affineVanishes _)

variable {Y : Scheme.{u}}

open private pushforwardEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists
lemma unitIso (f : Y ⟶ X) (U : X.Opens) [IsIso (f ∣_ U)] (F : X.Modules) :
    IsIso ((restrictFunctor U.ι).map (η f F)) := by
  let j := f ∣_ U
  letI : (pushforward j).IsEquivalence := (pushforwardEquiv (asIso j)).isEquivalence_functor
  have he : IsIso ((restrictFunctor U.ι).map (η f F) ≫ (restrictTargetIso f U F).hom) := by
    rw [restrictTargetIso_comm]
    unfold η
    infer_instance
  exact IsIso.of_isIso_comp_right _ (restrictTargetIso f U F).hom

lemma pushCoherent [IsLocallyNoetherian X] (f : Y ⟶ X) [IsFinite f]
    (G : Y.Modules) (hg : IsCoherent G) : IsCoherent ((pushforward f).obj G) := by
  obtain ⟨e, _⟩ := DerivedSchemeSections.degreeZero.2 f
  exact coherent_of_iso (e.app _)
    (ProperCohomologyFiniteness.coherentHigherDirectImage f _ hg 0)

lemma supportOutside {A B : X.Modules} (U : X.Opens) (f : A ⟶ B)
    (hf : IsIso ((restrictFunctor U.ι).map f)) :
    moduleSupport (kernel f) ⊆ (U : Set X)ᶜ ∧ moduleSupport (cokernel f) ⊆ (U : Set X)ᶜ :=
  ⟨fun x hx hu => (support_kernel_cokernel_excludes_of_restrict U.ι f ⟨x, hu⟩ hf).1 hx,
   fun x hx hu => (support_kernel_cokernel_excludes_of_restrict U.ι f ⟨x, hu⟩ hf).2 hx⟩


variable {Z W : Scheme.{u}}

lemma chartLocus (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens) [IsAffine U.toScheme]
    (x : PrimeSpectrum Γ(U.toScheme, ⊤)) :
    x ∈ PrimeSpectrum.zeroLocus (closedChartIdeal i U : Set Γ(U.toScheme, ⊤)) ↔
      U.ι (U.toScheme.isoSpec.inv x) ∈ Set.range i := by
  let j := i ∣_ U
  let V := (i ⁻¹ᵁ U).toScheme
  letI : IsAffine V := IsAffineOpen.preimage (show IsAffineOpen U from inferInstanceAs
    (IsAffine U.toScheme)) i
  rw [← range_comap_of_surjective _ _ (IsClosedImmersion.isAffine_surjective_of_isAffine j).2]
  have eq (y : Spec Γ(V, ⊤)) :
      U.toScheme.isoSpec.inv (Spec.map j.appTop y) = j (V.isoSpec.inv y) :=
    congrArg (fun g : Spec Γ(V, ⊤) ⟶ U.toScheme => g y) (Scheme.isoSpec_inv_naturality j)
  constructor
  · rintro ⟨y, rfl⟩
    change U.ι (U.toScheme.isoSpec.inv (Spec.map j.appTop y)) ∈ _
    rw [eq]
    refine ⟨(i ⁻¹ᵁ U).ι (V.isoSpec.inv y), ?_⟩
    change ((i ⁻¹ᵁ U).ι ≫ i) _ = (j ≫ U.ι) _
    rw [← (isPullback_morphismRestrict i U).w]
  · rintro ⟨z, hz⟩
    obtain ⟨v, _, hv⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_morphismRestrict i U).flip z (U.toScheme.isoSpec.inv x) hz
    refine ⟨V.isoSpec.hom v, ?_⟩
    apply U.toScheme.isoSpec.inv.isOpenEmbedding.injective
    change U.toScheme.isoSpec.inv (Spec.map j.appTop (V.isoSpec.hom v)) = _
    rw [eq]
    have hh : V.isoSpec.inv (V.isoSpec.hom v) = v := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    rw [hh]
    exact hv

lemma chartRadical (f : Y ⟶ X) [IsAffineHom f] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : W ⟶ Y) [IsClosedImmersion j] (hr : Set.range j = f ⁻¹' Set.range i)
    {U : X.Opens} (hu : IsAffineOpen U) :
    closedChartIdeal j (f ⁻¹ᵁ U) ≤
      ((closedChartIdeal i U).map (f ∣_ U).appTop.hom).radical := by
  letI : IsAffine U.toScheme := hu
  let V := f ⁻¹ᵁ U
  letI : IsAffine V.toScheme := hu.preimage f
  let g := f ∣_ U
  rw [← PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
  intro x hx
  have hm : PrimeSpectrum.comap g.appTop.hom x ∈
      PrimeSpectrum.zeroLocus (closedChartIdeal i U : Set Γ(U.toScheme, ⊤)) :=
    fun _ ha => hx (Ideal.mem_map_of_mem _ ha)
  rw [chartLocus] at hm ⊢
  rw [hr]
  change (V.toScheme.isoSpec.inv ≫ V.ι ≫ f) x ∈ Set.range i
  change (Spec.map g.appTop ≫ U.toScheme.isoSpec.inv ≫ U.ι) x ∈ Set.range i at hm
  rw [← Category.assoc, Scheme.isoSpec_inv_naturality, Category.assoc] at hm
  rwa [← (isPullback_morphismRestrict f U).w]


lemma killRestriction {R S : Type u} [CommRing R] [CommRing S]
    [IsNoetherianRing S] (r : R →+* S) (I : Ideal R) (J : Ideal S)
    (hr : J ≤ (I.map r).radical) (Q : ModuleCat.{u} R)
    (hQ : ∃ d : ℕ, I ^ d • (⊤ : Submodule R Q) = ⊥) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ {A B : ModuleCat.{u} S} (a : A ⟶ B)
      (_ : LinearMap.range a.hom = J ^ m • (⊤ : Submodule S B))
      (b : (ModuleCat.restrictScalars r).obj B ⟶ Q),
        (ModuleCat.restrictScalars r).map a ≫ b = 0 := by
  obtain ⟨d, hd⟩ := hQ
  obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  refine ⟨t*d, fun m hm A B a ha b => ?_⟩
  have hl : J ^ m ≤ (I ^ d).map r := by
    rw [Ideal.map_pow]
    exact (Ideal.pow_le_pow_right hm).trans (by rw [pow_mul]; exact pow_le_pow_left' ht d)
  letI := r.toAlgebra
  letI : Module R B := Module.compHom B r
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hin : LinearMap.range a.hom ≤ (I ^ d).map r • (⊤ : Submodule S B) := by
    rw [ha]
    exact Submodule.smul_mono_left hl
  have hmap : Submodule.map b.hom (I ^ d • (⊤ : Submodule R ((ModuleCat.restrictScalars r).obj B))) ≤ ⊥ := by
    rw [Submodule.map_smul'']
    exact (Submodule.smul_mono le_rfl le_top).trans_eq hd
  ext x
  have hx : a.hom x ∈ (((I ^ d).map (algebraMap R S) • (⊤ : Submodule S B)).restrictScalars R) :=
    hin (LinearMap.mem_range_self a.hom x)
  rw [Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top] at hx
  exact hmap ⟨a.hom x, hx, rfl⟩


open private ev flatPullback_preservesFiniteLimits from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSupportFiltration
open private affine_isIso_of_top pullback_open_isQuasicoherent from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentClosedImage
open private isIso_of_open_cover from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension

abbrev chart (U : X.Opens) := modulePullback U.ι ⋙ ev (⊤ : U.toScheme.Opens)

lemma chartKill [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsAffineHom f] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : W ⟶ Y) [IsClosedImmersion j] (hr : Set.range j = f ⁻¹' Set.range i)
    (G : Y.Modules) [G.IsFinitePresentation] (Q : X.Modules) [Q.IsFinitePresentation]
    (hs : moduleSupport Q ⊆ Set.range i) (q : (pushforward f).obj G ⟶ Q)
    {U : X.Opens} (hu : IsAffineOpen U) :
    ∃ n : ℕ, ∀ m ≥ n,
      (chart U).map ((pushforward f).map (supportInclusion j G m) ≫ q) = 0 := by
  let O : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have ho : Set.range O.ι = (Set.range i)ᶜ := O.range_ι
  have hd : Disjoint (Set.range O.ι) (moduleSupport Q) := by
    rw [ho]
    exact Set.disjoint_left.mpr fun _ h h' => h (hs h')
  letI : IsAffine U.toScheme := hu
  let V := f ⁻¹ᵁ U
  letI : IsAffine V.toScheme := hu.preimage f
  letI : IsNoetherianRing Γ(U.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  letI : IsNoetherianRing Γ(V.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  letI := LinearAlgebraicGroups.Representation.EquivariantCoherentClosedImage.pullback_finitePresentation U.ι Q
  letI : Module.Finite Γ(U.toScheme, ⊤) ((chart U).obj Q) :=
    LinearAlgebraicGroups.ProjectiveFiniteness.finite_sections_of_isAffineOpen
      ((modulePullback U.ι).obj Q) (isAffineOpen_top _)
  have hk := pow_smul_eq_bot_of_support_subset (closedChartIdeal i U)
    (IsNoetherian.noetherian _) (chart_support_subset i O.ι ho Q
      (zero_pullback_of_support_disjoint O.ι Q hd) hu)
  obtain ⟨n, hn⟩ := killRestriction _ _ _ (chartRadical f i j hr hu) ((chart U).obj Q) hk
  refine ⟨n, fun m hm => ?_⟩
  let a := supportInclusion j G m
  let sq := isPullback_morphismRestrict f U
  let β := pushforwardSquare sq.w
  let T := ev (⊤ : U.toScheme.Opens)
  letI := pushforwardSquare_isIso sq G
  let b := T.map (β.app G)
  have hb : IsIso b := inferInstance
  have he : (chart U).map ((pushforward f).map a) ≫ b =
      T.map (β.app _) ≫ (ModuleCat.restrictScalars (f ∣_ U).appTop.hom).map
        ((chart V).map a) := T.map_comp _ _ |>.symm.trans
          ((congrArg T.map (β.naturality a)).trans (T.map_comp _ _))
  have hz := hn m hm ((chart V).map a) (supportInclusion_range j G (hu.preimage f) m)
    (inv b ≫ (chart U).map q)
  rw [Functor.map_comp, ← IsIso.hom_inv_id_assoc b ((chart U).map q), ← Category.assoc, he,
    Category.assoc, hz, comp_zero]


lemma chartKernelIso [IsLocallyNoetherian X] {A B : X.Modules} (a : A ⟶ B)
    (ha : IsCoherent A) (hb : IsCoherent B) {U : X.Opens} (hu : IsAffineOpen U)
    (h : (chart U).map a = 0) : IsIso ((modulePullback U.ι).map (kernel.ι a)) := by
  letI : IsAffine U.toScheme := hu
  letI := coherent_isQuasicoherent ha
  letI := coherent_isQuasicoherent (CoherentModules.coherent_kernel_cokernel a ha hb).1
  letI := pullback_open_isQuasicoherent U.ι A
  letI := pullback_open_isQuasicoherent U.ι (kernel a)
  letI := flatPullback_preservesFiniteLimits U.ι
  letI : PreservesFiniteLimits (ev (⊤ : U.toScheme.Opens)) := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation U.toScheme.ringCatSheaf (.op ⊤)))
  letI : PreservesFiniteLimits (chart U) := by unfold chart modulePullback; infer_instance
  have hz : IsIso ((chart U).map (kernel.ι a)) := by
    rw [← kernelComparison_comp_ι]
    letI := kernel.ι_of_zero h
    infer_instance
  have htop : IsIso (((modulePullback U.ι).map (kernel.ι a)).app ⊤) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ((ConcreteCategory.isIso_iff_bijective ((chart U).map (kernel.ι a))).mp hz)
  exact @affine_isIso_of_top _ _ _ _ _ _ _ htop


lemma finiteRestriction [IsNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsFinite f] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : W ⟶ Y) [IsClosedImmersion j] (hr : Set.range j = f ⁻¹' Set.range i)
    (G : Y.Modules) [G.IsFinitePresentation] (Q : X.Modules) (hq : IsCoherent Q)
    (hs : moduleSupport Q ⊆ Set.range i) (q : (pushforward f).obj G ⟶ Q) :
    ∃ n : ℕ, (pushforward f).map (supportInclusion j G n) ≫ q = 0 := by
  letI := finitePresentation_of_coherent CoherentModules.coherent_iff_finite_affine_sections hq
  choose n hn using fun U : X.affineOpens => chartKill f i j hr G Q hs q U.property
  obtain ⟨s, hs⟩ := X.isBasis_affineOpens.isOpenCover.exists_finite_of_compactSpace
  let N := s.sup n
  let a := (pushforward f).map (supportInclusion j G N) ≫ q
  letI := supportTerm_coherent j G N
  have ha := pushCoherent f _ (coherent_of_finitePresentation
    CoherentModules.coherent_iff_finite_affine_sections (supportTerm j G N))
  have hi : IsIso (kernel.ι a) := by
    refine isIso_of_open_cover _ _ hs ?_
    intro z
    exact chartKernelIso a ha hq z.val.property (hn z.val N (Finset.le_sup z.property))
  exact ⟨N, (cancel_epi (kernel.ι a)).mp ((kernel.condition a).trans
    comp_zero.symm)⟩

lemma inclusionIso (j : W ⟶ Y) [IsClosedImmersion j] (G : Y.Modules)
    (V : Y.Opens) (hd : Disjoint (V : Set Y) (Set.range j)) (n : ℕ) :
    IsIso ((modulePullback V.ι).map (supportInclusion j G n)) := by
  let P := modulePullback V.ι
  letI : PreservesFiniteLimits P := flatPullback_preservesFiniteLimits V.ι
  induction n with
  | zero =>
    change IsIso (P.map (𝟙 G))
    rw [P.map_id]
    infer_instance
  | succ n ih =>
    let A := supportTerm j G n
    let m := adjunctionUnit j A
    let T : Closeds Y := ⟨Set.range j, j.isClosedEmbedding.isClosed_range⟩
    have hs := pushforward_support_subset j ((modulePullback j).obj A) T
      (fun y _ => Set.mem_range_self y)
    have hz := zero_pullback_of_support_disjoint V.ι _ (Disjoint.mono
      (show Set.range V.ι ⊆ (V : Set Y) by rw [V.range_ι]) hs hd)
    have hm : P.map m = 0 := hz.eq_of_tgt _ _
    letI := kernel.ι_of_zero hm
    change IsIso (P.map (kernel.ι m ≫ supportInclusion j G n))
    rw [Functor.map_comp, ← kernelComparison_comp_ι]
    infer_instance

lemma pushIso (f : Y ⟶ X) (U : X.Opens) {F G : Y.Modules} (a : F ⟶ G)
    (ha : IsIso ((modulePullback (f ⁻¹ᵁ U).ι).map a)) :
    IsIso ((restrictFunctor U.ι).map ((pushforward f).map a)) := by
  let sq := isPullback_morphismRestrict f U
  let β := pushforwardSquare sq.w
  letI := pushforwardSquare_isIso sq F
  letI := pushforwardSquare_isIso sq G
  have hb : IsIso ((modulePullback U.ι).map ((pushforward f).map a)) := by
    have he : IsIso ((modulePullback U.ι).map ((pushforward f).map a) ≫ β.app G) := by
      rw [show (modulePullback U.ι).map ((pushforward f).map a) ≫ β.app G =
        β.app F ≫ (pushforward (f ∣_ U)).map ((modulePullback (f ⁻¹ᵁ U).ι).map a)
      from β.naturality a]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (β.app G)
  let e := restrictFunctorIsoPullback U.ι
  have he : IsIso ((restrictFunctor U.ι).map ((pushforward f).map a) ≫
      e.hom.app ((pushforward f).obj G)) := by
    rw [e.hom.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (e.hom.app ((pushforward f).obj G))


open private restrict_preservesFiniteLimits from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage

lemma sandwich [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k)) (L : LineBundle X)
    (U : X.Opens) (hu : OnSupport L (U : Set X)ᶜ)
    {A B Q : X.Modules} (a : A ⟶ B) [Mono a] (ha : IsCoherent A)
    (hb : IsCoherent B) (hq : IsCoherent Q) (q : B ⟶ Q) (hz : a ≫ q = 0)
    (hi : IsIso ((restrictFunctor U.ι).map a)) (hv : Vanishes L A) :
    Vanishes L (kernel q) := by
  let b := kernel.lift q a hz
  have he : b ≫ kernel.ι q = a := kernel.lift_ι _ _ _
  letI : Mono b := mono_of_mono_fac he
  apply ofMono p L b hv
  have hk := (CoherentModules.coherent_kernel_cokernel q hb hq).1
  apply hu _ (CoherentModules.coherent_kernel_cokernel b ha hk).2
  let R := restrictFunctor U.ι
  letI : PreservesFiniteLimits R := restrict_preservesFiniteLimits _
  have hr : R.map b ≫ R.map (kernel.ι q) = R.map a := by rw [← Functor.map_comp, he]
  letI : Epi (R.map (kernel.ι q)) := epi_of_epi_fac hr
  letI : IsIso (R.map (kernel.ι q)) := isIso_of_mono_of_epi _
  have hi' : IsIso (R.map b) := IsIso.of_isIso_fac_right hr
  exact (supportOutside U b hi').2

lemma fromImage (p : X ⟶ Spec (.of k)) (L : LineBundle X) {F B : X.Modules}
    (a : F ⟶ B) (hk : Vanishes L (kernel a)) (hi : Vanishes L (kernel (cokernel.π a))) :
    Vanishes L F := by
  apply ofMono p L (kernel.ι a) hk
  obtain ⟨N,hN⟩ := hi
  refine ⟨N, fun m hm => ?_⟩
  exact (hN m hm).of_iso ((cohomology ⊤ 1).mapIso
    (LineBundles.tensorIso (Abelian.coimageIsoImage a) (Iso.refl _)))


/-- The high power of the ideal of the exceptional set upstairs kills
the map to Q after pushforward. The remaining quotient of the kernel
has finite support, so extension gives vanishing for the entire kernel. -/
lemma defectKernel [IsNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Spec (.of k)) (L : LineBundle X) (f : Y ⟶ X) [IsFinite f]
    (hv : EventuallyVanishing (LineBundles.pullbackLineBundle f L))
    (U : X.Opens) (hu : OnSupport L (U : Set X)ᶜ)
    (G : Y.Modules) (hg : IsCoherent G) (Q : X.Modules) (hq : IsCoherent Q)
    (hs : moduleSupport Q ⊆ (U : Set X)ᶜ) (q : (pushforward f).obj G ⟶ Q) :
    Vanishes L (kernel q) := by
  let T : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  let S : Closeds Y := ⟨f ⁻¹' (T : Set X), T.isClosed.preimage f.continuous⟩
  let i := reducedClosedImmersion X T
  let j := reducedClosedImmersion Y S
  obtain ⟨_, hi, ei, _⟩ := ReducedClosedSubschemes.reduced_closed_structure X T
  obtain ⟨_, hj, ej, _⟩ := ReducedClosedSubschemes.reduced_closed_structure Y S
  letI : IsClosedImmersion i := hi
  letI : IsClosedImmersion j := hj
  have hx : Set.range i = (U : Set X)ᶜ := ei
  have hy : Set.range j = f ⁻¹' Set.range i := by rw [hx]; exact ej
  letI := finitePresentation_of_coherent CoherentModules.coherent_iff_finite_affine_sections hg
  obtain ⟨n, hn⟩ := finiteRestriction f i j hy G Q hq (hx.symm ▸ hs) q
  let A := supportTerm j G n
  letI : A.IsFinitePresentation := supportTerm_coherent j G n
  have ha := coherent_of_finitePresentation CoherentModules.coherent_iff_finite_affine_sections A
  let a := supportInclusion j G n
  letI : Mono a := supportInclusion_mono j G n
  have hd : Disjoint ((f ⁻¹ᵁ U) : Set Y) (Set.range j) := by
    rw [hy, hx]
    exact Set.disjoint_left.mpr fun _ h h' => h' h
  exact sandwich p L U hu ((pushforward f).map a) (pushCoherent f A ha)
    (pushCoherent f G hg) hq q hn (pushIso f U a (inclusionIso j G _ hd n))
    (pushVanishes p f L A ha (hv A ha))

theorem integralDescent : IntegralDescent.{u} := by
  intro k _ _ X _ p _ hc L hv F hf
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  letI := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := ⟨⟩
  let f := fromNormalization X
  letI : IsFinite f := (FiniteNormalizationTheorem.finiteNormalization k X p).2.2.1
  letI := LocallyOfFiniteType.isLocallyNoetherian f
  let U : X.Opens := ⟨X.normalLocus, NormalizationOnNormalLocus.isOpen_normalLocus k X p⟩
  letI : IsIso (f ∣_ U) := NormalizationOnNormalLocus.isIso_restrict_normalLocus k X p U rfl
  have hu := finiteSupport p L _ U.isOpen.isClosed_compl (finiteComplement hc.2.2.2 U
    (NormalizationOnNormalLocus.genericPoint_mem_normalLocus X))
  letI := finitePresentation_of_coherent CoherentModules.coherent_iff_finite_affine_sections hf
  let G := (modulePullback f).obj F
  letI : G.IsFinitePresentation :=
    LinearAlgebraicGroups.Representation.EquivariantCoherentClosedImage.pullback_finitePresentation f F
  have hg := coherent_of_finitePresentation CoherentModules.coherent_iff_finite_affine_sections G
  let a := η f F
  obtain ⟨hk, hq⟩ := CoherentModules.coherent_kernel_cokernel a hf (pushCoherent f G hg)
  obtain ⟨sk, sq⟩ := supportOutside U a (unitIso f U F)
  exact fromImage p L a (hu _ hk sk) (defectKernel p L f hv U hu G hg _ hq sq (cokernel.π a))

theorem vanishing : Specs.GeoVolumeTwo.CurveThickening.vanishing.{u} :=
  vanishing_of_descent integralDescent

/-- A finite-support quotient of the finite pushforward is reached on
global sections after twisting. In particular this applies to the cokernel
of the normalization unit. The ideal power used in finiteRestriction
establishes vanishing for the kernel before taking the connecting map. -/
theorem defectSurjective [IsNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] (L : LineBundle X) (f : Y ⟶ X) [IsFinite f]
    (hv : EventuallyVanishing (LineBundles.pullbackLineBundle f L))
    (U : X.Opens) (hu : (U : Set X)ᶜ.Finite)
    (G : Y.Modules) (hg : IsCoherent G) (Q : X.Modules) (hq : IsCoherent Q)
    (hs : moduleSupport Q ⊆ (U : Set X)ᶜ) (q : (pushforward f).obj G ⟶ Q) [Epi q] :
    ∃ N : ℕ, ∀ m ≥ N, Function.Surjective
      ((LineBundles.tensorMap q (𝟙 (tensorPower L.val m))).app ⊤) := by
  obtain ⟨N, hn⟩ := defectKernel p L f hv U
    (finiteSupport p L _ U.isOpen.isClosed_compl hu) G hg Q hq hs q
  refine ⟨N, fun m hm => ?_⟩
  let K := linePower L m
  letI := tensorEquiv K
  let T := tensorRight K.val
  have ht := (shortExact_of_epi q).map_of_exact T
  obtain ⟨_, c⟩ := DerivedSchemeSections.cohomologyLongExact.1 (⊤ : X.Opens)
  have hex := (c.exact₃ ht 0).exact
  have he : Epi ((cohomology ⊤ 0).map (T.map q)) :=
    (ShortComplex.exact_iff_epi _ ((hn m hm).eq_of_tgt _ _)).mp hex
  obtain ⟨e, _⟩ := DerivedSchemeSections.degreeZero.1 (⊤ : X.Opens)
  have hh : Epi ((DerivedSchemeSections.sections ⊤).map (T.map q)) :=
    epi_of_epi_fac (e.hom.naturality (T.map q)).symm
  exact (ModuleCat.epi_iff_surjective _).mp hh

end GeoVolumeTwo.CurveThickening
