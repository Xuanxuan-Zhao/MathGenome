import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModPerfect
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.GeoVolumeTwo.MODA02 Specs.GeoVolumeTwo.CurveCoh
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.CoherentBaseChange
open SchemeFoundations.PerfectComplex hiding baseChange
open private SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange
  SchemeFoundations.PerfectComplex.finite_homology
  SchemeFoundations.PerfectComplex.comparison_of_flat
  SchemeFoundations.PerfectComplex.finrank_extend_algebraMap
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions
universe u
noncomputable section
namespace GeoVolumeTwo.CurveCoh
variable {A : CommRingCat.{u}} {Y : Scheme.{u}} {p : Y ⟶ Spec A} {F : Y.Modules}
  {K : Cochain (↑A)}

open private SchemeFoundations.SmoothCenterBlowupCanonical.lineBundle_quasicoherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical

lemma rankPush [IsProper p] (hl : SchemeFoundations.LineBundleSpecs.IsLineBundle F)
    (r : ℕ) (hf : Module.Finite A ((baseCohomology p ⊤ 0).obj F))
    (hp : Module.Projective A ((baseCohomology p ⊤ 0).obj F))
    (hr : ∀ t : PrimeSpectrum A, Module.rankAtStalk ((baseCohomology p ⊤ 0).obj F) t = r) :
    IsLocallyFreeOfRank ((Scheme.Modules.pushforward p).obj F) r := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨e⟩ := SchemeFoundations.SeparatedCohomologyLocalization.associatedHigherDirectImage
    p F (SchemeFoundations.SmoothCenterBlowupCanonical.lineBundle_quasicoherent hl) 0
  let a := e ≪≫ (Scheme.Modules.pushforward p).rightDerivedZeroIsoSelf.app F
  have h := (QCoh.rank A ((baseCohomology p ⊤ 0).obj F) r).mpr
    ⟨hf,hp, fun t => by rw [← Module.rankAtStalk_eq]; exact hr t⟩
  intro t
  obtain ⟨U,ht,⟨b⟩⟩ := h t
  exact ⟨U,ht,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso a.symm ≪≫ b⟩⟩

lemma sections [IsProper p] (hl : SchemeFoundations.LineBundleSpecs.IsLineBundle F) (hK : BoundedFiniteProjective K) (h : Computes p F K)
    (hg : ∀ r s, good p F r s ↔ Specs.GeoVolumeTwo.ModPerfect.concentrated K r s) :
    Sections p F K := by
  intro r s hs
  obtain ⟨c,hc,hf,hp,hr,hi⟩ := ModPerfect.sections K hK r s ((hg r s).mp hs)
  refine ⟨c,hc,hf,hp,hr,hi,?_⟩
  let B := Localization.Away c
  let L := bc (algebraMap A B) K
  intro φ T N
  obtain ⟨e⟩ := h T 0
  change L.homology 0 ≅ N at e
  have hf' := Module.Finite.equiv e.toLinearEquiv
  have hp' := Module.Projective.of_equiv e.toLinearEquiv
  have hr' (t : PrimeSpectrum B) : Module.rankAtStalk N t = r := by
    rw [Module.rankAtStalk_eq_of_equiv e.symm.toLinearEquiv]
    exact hr t
  have : IsProper T.structureMap := MorphismProperty.of_isPullback T.cartesian inferInstance
  refine ⟨rankPush (p := T.structureMap)
    (SchemeFoundations.LineBundles.pullbackIsLineBundle T.projection F hl) r hf' hp' hr',
    hf',hp',hr',?_⟩
  intro D g S
  obtain ⟨d⟩ := h S 0
  have hcomp := hi g.hom
  exact ⟨(extension g).mapIso e.symm ≪≫ @asIso _ _ _ _ _ hcomp ≪≫
    (HomologicalComplex.homologyFunctor _ _ (0 : ℤ)).mapIso
      ((extendComplexComp φ g).symm.app K) ≪≫ d⟩


lemma fieldRank {E D : Type u} [Field E] [Field D] (K : Cochain (↑A))
    (φ : A ⟶ CommRingCat.of E) (ψ : E →+* D) (i : ℤ) :
    Module.finrank E ((bc φ.hom K).homology i) =
    Module.finrank D ((bc (φ ≫ CommRingCat.ofHom ψ).hom K).homology i) := by
  let := ψ.toAlgebra
  let M := bc φ.hom K
  let g := CommRingCat.ofHom ψ
  have hf : ψ.Flat := by unfold RingHom.Flat; infer_instance
  have hcomp := SchemeFoundations.PerfectComplex.comparison_of_flat ψ hf (M.sc i)
  let a : (extend ψ).obj (M.homology i) ≅ (bc (φ ≫ g).hom K).homology i :=
    @asIso _ _ _ _ _ hcomp ≪≫
      HomologicalComplex.homologyMapIso ((extendComplexComp φ g).symm.app K) i
  refine Eq.trans ?_ a.toLinearEquiv.finrank_eq
  exact (SchemeFoundations.PerfectComplex.finrank_extend_algebraMap (B := D)
    (M.homology i) |>.trans Module.finrank_baseChange).symm

lemma fiberRank {B : CommRingCat.{u}} (φ : A ⟶ B) (K : Cochain (↑A))
    (s : PrimeSpectrum B) (i : ℤ) :
    fiberDimension K i (s.comap φ.hom) = fiberDimension (bc φ.hom K) i s := by
  let t := s.comap φ.hom
  let g := CommRingCat.ofHom (algebraMap A t.asIdeal.ResidueField)
  let h := CommRingCat.ofHom (algebraMap B s.asIdeal.ResidueField)
  let ψ := Ideal.ResidueField.map t.asIdeal s.asIdeal φ.hom rfl
  have w : g ≫ CommRingCat.ofHom ψ = φ ≫ h := by
    exact CommRingCat.hom_ext (RingHom.ext (Ideal.ResidueField.map_algebraMap _ _ _ rfl))
  have e := fieldRank K g ψ i
  rw [w] at e
  exact e.trans (HomologicalComplex.homologyMapIso ((extendComplexComp φ h).app K) i).toLinearEquiv.finrank_eq

open private GeoVolumeTwo.ModPerfect.projects from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModPerfect
open scoped TensorProduct
lemma freeTensor {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : ModuleCat.{u} R) (h : Module.Free S ((extend (algebraMap R S)).obj M)) :
    Module.Free S (S ⊗[R] M) := by
  exact (congrArg (fun alg : Algebra R S =>
    letI := alg
    Module.Free S (S ⊗[R] M)) (toAlgebra_algebraMap (R := R) (S := S))).mp h

lemma localFree (hK : BoundedFiniteProjective K) (s : PrimeSpectrum A) (r : ℕ)
    (hs : Specs.GeoVolumeTwo.ModPerfect.concentrated K r s) (i : ℤ) :
    s ∈ Module.freeLocus A (K.homology i) := by
  let B := Localization.AtPrime s.asIdeal
  let f := algebraMap A B
  obtain ⟨c,hc,H⟩ := GeoVolumeTwo.ModPerfect.projects K hK s hs.2
  obtain ⟨hf,hp,_⟩ := H f (IsLocalization.map_units B (⟨c,hc⟩ : s.asIdeal.primeCompl)) i
  have hflat : f.Flat := RingHom.flat_algebraMap_iff.mpr (by infer_instance)
  have hcomp := SchemeFoundations.PerfectComplex.comparison_of_flat f hflat (K.sc i)
  have hf' : Module.Free B ((bc f K).homology i) := Module.free_of_flat_of_isLocalRing
  have : Module.Free B (((K.sc i).map (extend f)).homology) := hf'
  have hu : Module.Free B ((extend f).obj (K.homology i)) :=
    Module.Free.of_equiv (@asIso _ _ _ _ _ hcomp).symm.toLinearEquiv
  rw [Module.mem_freeLocus_iff_tensor _ B]
  exact freeTensor (K.homology i) hu

lemma universal (hK : BoundedFiniteProjective K) (h : BaseChangeOnFreeOpen p F K)
    {B : CommRingCat.{u}} (φ : A ⟶ B) : Universal p F φ (bc φ.hom K) := by
  intro r Z T g a b sq hg q
  let U : (Spec A).Opens := ⟨_, ModPerfect.locus K hK r⟩
  apply h U (fun i s hs => localFree hK s r hs i) sq _ q
  rintro _ ⟨t,rfl⟩
  change Specs.GeoVolumeTwo.ModPerfect.concentrated K r (PrimeSpectrum.comap φ.hom (g t))
  unfold Specs.GeoVolumeTwo.ModPerfect.concentrated
  exact ⟨(fiberRank φ K (g t) 0).trans (hg t).1,
    fun i hi => (fiberRank φ K (g t) i).trans ((hg t).2 i hi)⟩

lemma dimensions (h : Computes p F K) : Dimensions p F := by
  intro E D _ _ φ ψ T S q
  obtain ⟨e⟩ := h T q
  obtain ⟨d⟩ := h S q
  exact e.symm.toLinearEquiv.finrank_eq.trans ((fieldRank K φ ψ q).trans d.toLinearEquiv.finrank_eq)

lemma consequences [IsProper p] (hl : SchemeFoundations.LineBundleSpecs.IsLineBundle F) (hK : BoundedFiniteProjective K) (h : Computes p F K)
    (hn : ∀ s i, i < 0 → fiberDimension K i s = 0) : Consequences p F K := by
  have hd (s : PrimeSpectrum A) (q : ℕ) : dim p F s q = fiberDimension K q s :=
    (h (residueExtension p s) q).some.symm.toLinearEquiv.finrank_eq
  have hg (r s) : good p F r s ↔ Specs.GeoVolumeTwo.ModPerfect.concentrated K r s := by
    simp only [good,Specs.GeoVolumeTwo.ModPerfect.concentrated,hd,Nat.cast_zero]
    refine and_congr_right fun _ => ⟨fun ha i hi => ?_, fun ha q hq => ha q (by omega)⟩
    by_cases hneg : i < 0
    · exact hn s i hneg
    simpa only [Int.toNat_of_nonneg (le_of_not_gt hneg)] using ha i.toNat (by omega)
  refine ⟨?_,hg,fun r => ?_,sections hl hK h hg,?_,dimensions h⟩
  · intro s q
    let k := s.asIdeal.ResidueField
    let M := bc (algebraMap A k) K
    have hM := SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange (algebraMap A k) K hK
    have : Module.Finite k (M.sc (q : ℤ)).X₂ := (hM.2 q).1
    have : Module.Finite k (M.homology (q : ℤ)) :=
      SchemeFoundations.PerfectComplex.finite_homology (M.sc (q : ℤ))
    exact Module.Finite.equiv (h (residueExtension p s) q).some.toLinearEquiv
  · simp_rw [hg]
    exact ModPerfect.locus K hK r
  · refine (show (fun s => ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (dim p F s q : ℤ)) =
        (fun s => ∑ᶠ i : ℤ, (-1 : ℤ) ^ i.natAbs * (fiberDimension K i s : ℤ)) from ?_).symm ▸
      ModPerfect.euler K hK
    funext s
    let f := fun i : ℤ => (-1 : ℤ) ^ i.natAbs * (fiberDimension K i s : ℤ)
    calc
      _ = ∑ᶠ q : ℕ, f q := by simp [f,hd]
      _ = ∑ᶠ i ∈ Set.range (Nat.cast : ℕ → ℤ), f i := (finsum_mem_range (f := f) Nat.cast_injective).symm
      _ = ∑ᶠ i, f i := by
        rw [finsum_mem_def]
        apply finsum_congr
        intro i
        by_cases hi : i < 0
        · simp [f,hn s i hi]
        exact Set.indicator_of_mem (show i ∈ Set.range (Nat.cast : ℕ → ℤ) from ⟨i.toNat,Int.toNat_of_nonneg (le_of_not_gt hi)⟩) f

open SchemeFoundations.LineBundles
open private SchemeFoundations.LineBundles.frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
lemma lineFlat (p : Y ⟶ Spec A) [Flat p] (M : LineBundle Y) : RelativelyFlat p M.val := by
  intro x
  obtain ⟨V,hV,⟨e⟩⟩ := M.property x
  let t := (sectionEquiv M.val V).symm e.inv
  have ht : IsIso ((sectionEquiv M.val V) t) := by
    unfold t
    rw [Equiv.apply_symm_apply]
    infer_instance
  let E := SchemeFoundations.LineBundles.frameStalkEquiv t ht x hV
  let R := (Spec A).presheaf.stalk (p x)
  let S := Y.presheaf.stalk x
  let := (p.stalkMap x).hom.toAlgebra
  have hf : Module.Flat R S := Flat.stalkMap p x
  let a := (ModuleCat.restrictScalars (p.stalkMap x).hom).mapIso E.toModuleIso
  exact @Module.Flat.of_linearEquiv R S _ _ _ _ _ _ hf a.symm.toLinearEquiv

open LinearAlgebraicGroups.Specs.OrderedCechComparison in
lemma negative (hm : HasPerfectModel p F K) {B : CommRingCat.{u}} (φ : A ⟶ B)
    (s : PrimeSpectrum B) (i : ℤ) (hi : i < 0) :
    fiberDimension (bc φ.hom K) i s = 0 := by
  obtain ⟨k,U,_,_,f,_,ht,_⟩ := hm
  let ψ := CommRingCat.ofHom (algebraMap B s.asIdeal.ResidueField)
  let C := (groundCech p U F).obj
  have hz : IsZero (C.X i) := HomologicalComplex.isZero_extend_X (cechNat p U F)
    intEmbedding i (by
      intro n
      have h : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
      rw [h]; omega)
  let D := (extendComplex (φ ≫ ψ)).obj C
  have hD : IsZero (D.X i) := (extension (φ ≫ ψ)).map_isZero hz
  have hq := ht (φ ≫ ψ)
  let a := HomologicalComplex.homologyMapIso ((extendComplexComp φ ψ).symm.app K) i ≪≫
    asIso (HomologicalComplex.homologyMap ((extendComplex (φ ≫ ψ)).map f) i)
  have : Subsingleton ((bc (algebraMap B s.asIdeal.ResidueField) (bc φ.hom K)).homology i) := ModuleCat.isZero_iff_subsingleton.mp
    (((hD.of_mono (D.iCycles i)).of_epi (D.homologyπ i)).of_iso a)
  exact Module.finrank_zero_of_subsingleton

lemma projectiveFlat (S : Scheme.{u}) (n : ℕ) : Flat (projectiveSpace S n).hom := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S n
  have : IsZariskiLocalAtSource (@Flat.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) C.opens C.cover ?_
  intro i
  obtain ⟨e,h,_⟩ := C.affineCoordinates i
  rw [← C.over, ← h]
  infer_instance

lemma transport {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ)
    {L : T.scheme.Modules} (e : T.coefficient F ≅ L)
    (h : ∀ {D : CommRingCat.{u}} (ψ : B ⟶ D) (S : BaseExtension p (φ ≫ ψ)) (q : ℕ),
      Nonempty ((bc ψ.hom (bc φ.hom K)).homology (q : ℤ) ≅
        (baseCohomology S.structureMap ⊤ q).obj (S.coefficient F))) :
    Computes T.structureMap L (bc φ.hom K) := by
  intro D ψ U q
  let S : BaseExtension p (φ ≫ ψ) :=
    ⟨U.scheme,U.projection ≫ T.projection,U.structureMap,
      by rw [Spec.map_comp]; exact U.cartesian.paste_horiz T.cartesian⟩
  obtain ⟨a⟩ := h ψ S q
  exact ⟨a ≪≫ (baseCohomology U.structureMap ⊤ q).mapIso
    ((Scheme.Modules.pullbackComp U.projection T.projection).symm.app F ≪≫
      (modulePullback U.projection).mapIso e)⟩

variable {k : Type u} [CommRing k] (X : SchemeOverRing k)
def stageExtension {R : Type u} [CommRing R] [Algebra k R] (A : Subalgebra k R) :
    BaseExtension (pullback.snd X.hom (baseMap A)) (CommRingCat.ofHom A.val.toRingHom) where
  scheme := family X R
  projection := change X A
  structureMap := pullback.snd X.hom (baseMap R)
  cartesian := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback X.hom (baseMap A))
    · rw [show change X A ≫ pullback.fst _ _ = pullback.fst X.hom (baseMap R) by simp [change]]
      unfold baseMap
      rw [← Spec.map_comp]
      exact IsPullback.of_hasPullback X.hom (baseMap R)
    · simp [change,inclusion]

theorem result [IsNoetherianRing k] [IsProper X.hom] [Flat X.hom] : Result X := by
  intro R _ _ L f
  obtain ⟨A,hA,M,⟨e⟩⟩ := MODA02.descent k R X L
  have := (Subalgebra.fg_iff_finiteType A).mp hA
  have hN := Algebra.FiniteType.isNoetherianRing k A
  let p := pullback.snd X.hom (baseMap A)
  have : IsLocallyNoetherian (family X A) := LocallyOfFiniteType.isLocallyNoetherian p
  have hc := SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent M.val M.property
  obtain ⟨P,hP,hm,ht,_,hu⟩ := CohBase.proper p M.val hc (lineFlat p M)
  let φ := CommRingCat.ofHom A.val.toRingHom
  have hK := SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange φ.hom P hP
  have h {D : CommRingCat.{u}} (ψ : CommRingCat.of R ⟶ D) (T : BaseExtension p (φ ≫ ψ)) (q : ℕ) :
      Nonempty ((bc ψ.hom (bc φ.hom P)).homology (q : ℤ) ≅
        (baseCohomology T.structureMap ⊤ q).obj (T.coefficient M.val)) :=
    ⟨HomologicalComplex.homologyMapIso ((extendComplexComp φ ψ).symm.app P) _ ≪≫ (ht T q).some⟩
  have H : Computes f L.val (bc φ.hom P) := transport (K := P) (F := M.val) (stageExtension X A) e h
  exact ⟨_,hK,⟨A,hA,hN,M,⟨e⟩,P,hP,hm,rfl,universal hP hu φ⟩,H,consequences L.property hK H (negative hm φ)⟩

theorem curve : Specs.GeoVolumeTwo.CurveCoh.curve.{u} := by
  intro k _ _ X h _
  have := SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective X.hom h.2
  have : Smooth X.hom := h.1.2.smooth
  exact result X

theorem line : Specs.GeoVolumeTwo.CurveCoh.line.{u} := by
  let S := Spec (CommRingCat.of (ULift.{u} ℤ))
  have := SchemeFoundations.ProperProjectiveSpace.isProper S 1
  have := projectiveFlat S 1
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  exact result (projectiveSpace S 1)

end GeoVolumeTwo.CurveCoh
