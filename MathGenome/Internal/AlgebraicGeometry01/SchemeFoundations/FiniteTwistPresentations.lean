import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.FiniteTwistPresentations
open Specs.SchemeFoundations.ProjTwistingLine
  (restrictModule restrictRing pullbackOpen standardOpen standardOpen_le chartRatio)
open scoped AlgebraicGeometry DirectSum TensorProduct

noncomputable section

universe u v

namespace SchemeFoundations.FiniteTwistPresentations

set_option linter.style.haveILetI false

open private globalLaurent globalLaurent_eq lowerLaurent laurentOfCoeffs_coeff chart_affine
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology

variable {A : CommRingCat.{u}} {n : ℕ}

private theorem integerExponent_injective : Function.Injective (integerExponent n) := by
  intro x y h
  ext i
  exact Int.ofNat_inj.mp (congrFun h i)

private def naturalExponent (e : Index n → ℤ) : Index n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i).toNat

private theorem integerExponent_naturalExponent (e : Index n → ℤ) (he : ∀ i, 0 ≤ e i) :
    integerExponent n (naturalExponent e) = e := by
  funext i
  exact Int.toNat_of_nonneg (he i)

private theorem lower_nonnegative {d : ℤ} (hd : n ≠ 0 ∨ 0 ≤ d) (e : Lower n d) :
    ∀ i, 0 ≤ e.val.val i := by
  rcases e.property with hn | h
  · subst n
    have hd' : 0 ≤ d := hd.resolve_left (fun h => h rfl)
    intro i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi, show e.val.val 0 = d by simpa [Index] using e.val.property]
    exact hd'
  · exact h

private theorem lower_naturalExponent_injective {d : ℤ} (hd : n ≠ 0 ∨ 0 ≤ d) :
    Function.Injective (fun e : Lower n d => naturalExponent e.val.val) := by
  intro e f h
  apply Subtype.ext
  apply Subtype.ext
  have h' := congrArg (integerExponent n) h
  rwa [integerExponent_naturalExponent _ (lower_nonnegative hd e),
    integerExponent_naturalExponent _ (lower_nonnegative hd f)] at h'

/-- In positive projective dimension, or in nonnegative degree for the one-chart case,
the cohomology basis gives actual homogeneous polynomial sections. -/
theorem exists_polynomial_section (M : ProjectiveComparison A n) {d : ℤ}
    (hd : n ≠ 0 ∨ 0 ≤ d) (v : GlobalSections M.p d) :
    ∃ f : Polynomial A n, Homogeneous d f ∧ RepresentsPolynomial M d f v := by
  classical
  let c := M.lower d (sectionUnit M.p d v)
  let e : Lower n d → Index n →₀ ℕ := fun a => naturalExponent a.val.val
  let f : Polynomial A n := AddMonoidAlgebra.coeffEquiv.symm (Finsupp.mapDomain e c)
  have hcomp (a : Lower n d) : integerExponent n (e a) = a.val.val :=
    integerExponent_naturalExponent _ (lower_nonnegative hd a)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero
      (show (Finsupp.mapDomain e c) x ≠ 0 from hx)
    rw [hcomp]
    exact a.val.property
  · intro a
    change c a = Finsupp.mapDomain e c (e a)
    exact (Finsupp.mapDomain_apply_of_injective (lower_naturalExponent_injective hd) c a).symm
  · intro s hs
    change globalLaurent M d hs v = _
    rw [globalLaurent_eq]
    ext x
    rw [lowerLaurent, laurentOfCoeffs_coeff]
    change Finsupp.mapDomain (fun a : Lower n d => a.val.val) c x =
      Finsupp.mapDomain (integerExponent n) (Finsupp.mapDomain e c) x
    rw [← Finsupp.mapDomain_comp]
    congr 2
    exact (funext hcomp).symm

namespace PolynomialMatrix

variable {m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ}

theorem finiteCokernel (B : PolynomialMatrix A n a b) :
    Module.Finite (Polynomial A n) B.Cokernel :=
  inferInstanceAs (Module.Finite (Polynomial A n) ((Fin m → Polynomial A n) ⧸
    LinearMap.range B.linear))

end PolynomialMatrix

/-- The fixed projective model is locally Noetherian over a Noetherian coefficient ring. -/
theorem locallyNoetherian [IsNoetherianRing A] (M : ProjectiveComparison A n) :
    IsLocallyNoetherian (P M.p) := by
  letI := projectiveSpace_proper A n
  letI : IsLocallyNoetherian
      (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).left :=
    LocallyOfFiniteType.isLocallyNoetherian
      (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).hom
  exact isLocallyNoetherian_of_isOpenImmersion M.C.compare.inv

theorem compactSpace (M : ProjectiveComparison A n) : CompactSpace (P M.p) := by
  letI := projectiveSpace_proper A n
  haveI : CompactSpace
      (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).left :=
    QuasiCompact.compactSpace_of_compactSpace
      (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).hom
  exact M.C.compare.hom.homeomorph.compactSpace


section CoordinateSections

private theorem ratio_eq_localizationElem
    {R : Type u} [CommRing R] {S : Type v} [SetLike S R] [AddSubgroupClass S R]
    (g : ℕ → S) [GradedRing g] {p q : R} (hp : p ∈ g 1) (hq : q ∈ g 1) :
    Specs.SchemeFoundations.ProjTwistingLine.ratio g hp hq =
      HomogeneousLocalization.Away.isLocalizationElem hp hq := by
  unfold Specs.SchemeFoundations.ProjTwistingLine.ratio HomogeneousLocalization.Away.isLocalizationElem
  simp only [pow_one]

set_option backward.isDefEq.respectTransparency false in
private theorem basicOpen_ratio
    {R : Type u} [CommRing R] {S : Type v} [SetLike S R] [AddSubgroupClass S R]
    (g : ℕ → S) [GradedRing g] {p q : R} (hp : p ∈ g 1) (hq : q ∈ g 1) :
    (Proj g).basicOpen (Proj.awayToSection g p
      (Specs.SchemeFoundations.ProjTwistingLine.ratio g hp hq)) =
      Proj.basicOpen g p ⊓ Proj.basicOpen g q := by
  let U := Proj.basicOpen g p
  let E := Proj.basicOpenIsoSpec g p hp Nat.one_pos
  let j := Proj.awayι g p hp Nat.one_pos
  let t := Specs.SchemeFoundations.ProjTwistingLine.ratio g hp hq
  let s := Proj.awayToSection g p t
  have he : E.hom ⁻¹ᵁ PrimeSpectrum.basicOpen t = U.ι ⁻¹ᵁ (Proj g).basicOpen s := by
    change (Proj.basicOpenToSpec g p) ⁻¹ᵁ PrimeSpectrum.basicOpen t =
      U.ι ⁻¹ᵁ (Proj g).basicOpen s
    rw [Proj.basicOpenToSpec, Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen,
      Scheme.Opens.toSpecΓ_preimage_basicOpen]
  have hj : j ⁻¹ᵁ (Proj g).basicOpen s = PrimeSpectrum.basicOpen t := by
    rw [show j = E.inv ≫ U.ι from rfl, Scheme.Hom.comp_preimage, ← he,
      ← Scheme.Hom.comp_preimage, E.inv_hom_id, Scheme.Hom.id_preimage]
  have ht : j ⁻¹ᵁ Proj.basicOpen g q = PrimeSpectrum.basicOpen t := by
    exact (Proj.awayι_preimage_basicOpen g hp Nat.one_pos hq Nat.one_pos).trans
      (congrArg PrimeSpectrum.basicOpen (ratio_eq_localizationElem g hp hq).symm)
  have h := congrArg (fun V => j ''ᵁ V) (hj.trans ht.symm)
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, j, Proj.opensRange_awayι] at h
  rwa [inf_eq_right.mpr (Scheme.basicOpen_le _ _)] at h

variable (M : ProjectiveComparison A n)

private abbrev twistingLine :=
  Specs.SchemeFoundations.ProjTwistingLine.twisting (Spec A) (polynomialAlgebra M.p)

private theorem pullbackTop :
    pullbackOpen (polynomialAlgebra M.p) (topAffine A) = ⊤ := by
  exact (Model M.p).hom.preimage_top

private def coordinateSection (i : Index n) : Γ(twistingLine M, ⊤) :=
  restrictModule (pullbackTop M).ge (M.D.sections (topAffine A) (coord M.p i))

set_option backward.isDefEq.respectTransparency false in
private theorem chartRatio_basicOpen (i j : Index n) :
    (P M.p).basicOpen (chartRatio M.G (topAffine A) (coord M.p i) (coord M.p j)) =
      chart M.G {i} ⊓ chart M.G {j} := by
  rw [singleton_chart, singleton_chart]
  let W := topAffine A
  let B := polynomialAlgebra M.p
  let f := coord M.p i
  let g := coord M.p j
  letI := B.graded W.1
  have e := basicOpen_ratio (B.grading W.1) f.property g.property
  let ι : Proj (B.grading W.1) ⟶ P M.p := M.G.ι.app W
  let z := Proj.awayToSection (B.grading W.1) f.val
    (Specs.SchemeFoundations.ProjTwistingLine.ratio (B.grading W.1) f.property g.property)
  have hz := Scheme.image_basicOpen (f := ι) z
  change (P M.p).basicOpen ((ι.appIso (Proj.basicOpen (B.grading W.1) f.val)).inv z) =
    (ι ''ᵁ Proj.basicOpen (B.grading W.1) f.val) ⊓
      (ι ''ᵁ Proj.basicOpen (B.grading W.1) g.val)
  rw [← hz, show (Proj (B.grading W.1)).basicOpen z =
    Proj.basicOpen (B.grading W.1) f.val ⊓ Proj.basicOpen (B.grading W.1) g.val from e]
  ext x
  change (∃ y, y ∈ Proj.basicOpen (B.grading W.1) f.val ⊓ Proj.basicOpen (B.grading W.1) g.val ∧ ι y = x) ↔ _
  simp only [Opens.mem_inf]
  constructor
  · rintro ⟨y, ⟨hy, hz⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, ⟨y, hz, rfl⟩⟩
  · rintro ⟨⟨y, hy, rfl⟩, ⟨z, hz, hz'⟩⟩
    have : z = y := (M.G.ι.app W).isOpenEmbedding.injective hz'
    exact ⟨y, ⟨hy, this ▸ hz⟩, rfl⟩


open private restrictModule_comp restrictModule_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private nonvanishing_criterion isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem frameOne_isFrame (i : Index n) :
    IsIso (sectionMap (frameOne M.D i)) := by
  have h := (isIso_sectionMap_iff _).mp (M.D.isFrame (topAffine A) (coord M.p i))
  apply (isIso_sectionMap_iff _).mpr
  intro W hW
  have hi := (singleton_chart M.G i).le
  specialize h W (hW.trans hi)
  change Function.Bijective (fun a : Γ(P M.p, W) =>
    a • restrictModule (hW.trans hi)
      (restrictModule (standardOpen_le M.G _ _) (M.D.sections (topAffine A) (coord M.p i)))) at h
  change Function.Bijective (fun a : Γ(P M.p, W) => a • restrictModule hW (frameOne M.D i))
  simpa only [frameOne, restrictModule_comp] using h

theorem twistingLine_isLineBundle : IsLineBundle (twistingLine M) := by
  intro x
  have h : x ∈ ⨆ i : Index n, chart M.G {i} := by rw [M.C.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  letI := frameOne_isFrame M i
  exact ⟨_, hi, ⟨(asIso (sectionMap (frameOne M.D i))).symm⟩⟩

private theorem coordinateSection_restrict (i j : Index n) :
    restrictModule le_top (coordinateSection M i) =
      restrictRing (singleton_chart M.G j).le
        (chartRatio M.G (topAffine A) (coord M.p j) (coord M.p i)) • frameOne M.D j := by
  have h := congrArg (restrictModule (singleton_chart M.G j).le)
    (M.D.value (topAffine A) (coord M.p j) (coord M.p i))
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at h
  simpa only [coordinateSection, frameOne, restrictModule_comp] using h

theorem nonvanishing_coordinate (i : Index n) :
    nonvanishing (coordinateSection M i) = chart M.G {i} := by
  ext x
  have hx : x ∈ ⨆ j : Index n, chart M.G {j} := by rw [M.C.cover]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  change x ∈ nonvanishing (coordinateSection M i) ↔ x ∈ chart M.G {i}
  rw [nonvanishing_criterion (twistingLine_isLineBundle M) (coordinateSection M i)
    (frameOne M.D j) (frameOne_isFrame M j) le_top le_rfl _
    (by
      rw [LineBundles.restrictSection_self]
      exact coordinateSection_restrict M i j) x hj]
  have h := chartRatio_basicOpen M j i
  have h' : (P M.p).basicOpen (restrictRing (singleton_chart M.G j).le
      (chartRatio M.G (topAffine A) (coord M.p j) (coord M.p i))) =
        chart M.G {j} ⊓ chart M.G {i} := by
    let e : op (Specs.SchemeFoundations.ProjTwistingLine.standardOpen M.G
        (topAffine A) (coord M.p j)) ≅ op (chart M.G {j}) :=
      eqToIso (congrArg op (singleton_chart M.G j).symm)
    have he := Scheme.basicOpen_res_eq (P M.p)
      (chartRatio M.G (topAffine A) (coord M.p j) (coord M.p i)) e.hom
    exact he.trans h
  rw [h', Opens.mem_inf]
  simp [hj]


end CoordinateSections

section Denominators

open Specs.SchemeFoundations.SectionDenominators (advance advance_self twist)
open private restrictModule_comp restrictModule_refl from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

variable (M : ProjectiveComparison A n)

private theorem coordinateSection_frame (i : Index n) :
    restrictModule le_top (coordinateSection M i) = frameOne M.D i := by
  simp only [coordinateSection, frameOne, restrictModule_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- Every section on a standard coordinate chart is the numerator of a section of a
nonnegative twist, after multiplication by a power of the coordinate frame. -/
theorem chart_section_has_numerator [IsNoetherianRing A] (F : (P M.p).Modules)
    (hF : F.IsQuasicoherent) (i : Index n) (z : Γ(F, chart M.G {i})) :
    ∃ (k : ℕ) (w : Γ(twist F (twistingLine M) k, ⊤)),
      (n = 0 → k = 0) ∧
      restrictModule le_top w = advance (F := F) (frameOne M.D i) 0 k k.zero_le z := by
  classical
  by_cases hn : n = 0
  · subst n
    have hi : i = 0 := Fin.eq_zero i
    subst i
    have htop : chart M.G ({0} : Finset (Index 0)) = ⊤ := by
      apply top_unique
      rw [← M.C.cover]
      exact iSup_le fun j => by rw [Fin.eq_zero j]
    let e : Γ(F, ⊤) ≅ Γ(F, chart M.G {0}) := F.presheaf.mapIso ((eqToIso htop).op)
    refine ⟨0, e.inv z, fun _ => rfl, ?_⟩
    rw [advance_self]
    exact Iso.inv_hom_id_apply e z
  · letI := locallyNoetherian M
    letI := compactSpace M
    let L : LineBundle (P M.p) := ⟨twistingLine M, twistingLine_isLineBundle M⟩
    let s := coordinateSection M i
    have he := (SchemeFoundations.SectionDenominators.denominators (P M.p) L s F hF).2.1
    generalize hV : nonvanishing s = V at he
    have hv : V = chart M.G {i} := hV.symm.trans (nonvanishing_coordinate M i)
    clear hV
    subst V
    obtain ⟨k, w, hw⟩ := he z
    refine ⟨k, w, fun h => (hn h).elim, ?_⟩
    change restrictModule le_top w = advance (F := F) (restrictModule le_top s) 0 k k.zero_le z at hw
    rw [show restrictModule le_top s = frameOne M.D i from coordinateSection_frame M i] at hw
    exact hw

end Denominators


section TensorSections

open MonoidalCategory
open SchemeFoundations.LineBundles (tensorAssociator tensorMap tensorIso tensorUnitRight
  tensorUnitLeft tensorSymmetry tensorMap_section restrictSection_tensorSection)
open Specs.SchemeFoundations.SectionDenominators (twist advance advance_succ advance_self)

open private sheafify sheafifyAdj sheafifyIso associated sheafifyUnit pTensor
  tensorSheafifyLeftIso tensorSheafifyRightIso CommModules
  tensorUnitLeft_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private tensorUnitRight_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false

local instance : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

local instance : SymmetricCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)

private theorem tensorToSheaf_eq_unit (F G : X.Modules) :
    tensorToSheaf F G = sheafifyUnit (tensorPresheaf F G) := by
  change (sheafifyAdj X).homEquiv _ _ (𝟙 _) = _
  rw [Adjunction.homEquiv_unit]
  exact Category.comp_id _

private theorem sheafify_apply {F G : X.PresheafOfModules} (f : F ⟶ G)
    (U : X.Opens) (s : F.obj (op U)) :
    (show associated F ⟶ associated G from (sheafify X).map f).app U ((sheafifyUnit F).app (op U) s) =
      (sheafifyUnit G).app (op U) (f.app (op U) s) := by
  have h := (sheafifyAdj X).unit.naturality f
  exact (congr($(h).app (op U) s)).symm

private theorem tensorSymmetry_section (F G : X.Modules) (U : X.Opens)
    (s : Γ(F, U)) (t : Γ(G, U)) :
    (tensorSymmetry F G).hom.app U (tensorSection F G U s t) =
      tensorSection G F U t s := by
  unfold tensorSection
  rw [tensorToSheaf_eq_unit, tensorToSheaf_eq_unit]
  exact sheafify_apply (β_ (show CommModules X from F.val) (show CommModules X from G.val)).hom U _

private theorem tensorSheafifyLeft_section (F : X.PresheafOfModules) (G : X.Modules)
    (U : X.Opens) (s : F.obj (op U)) (t : Γ(G, U)) :
    (tensorSheafifyLeftIso F G).hom.app U
      ((sheafifyUnit (pTensor F G.val)).app (op U) (s ⊗ₜ[Γ(X, U)] t)) =
        tensorSection (associated F) G U ((sheafifyUnit F).app (op U) s) t := by
  unfold tensorSection
  rw [tensorToSheaf_eq_unit]
  exact sheafify_apply (MonoidalCategory.tensorHom (sheafifyUnit F) (𝟙 G.val)) U _

private theorem tensorSheafifyRight_section (F : X.Modules) (G : X.PresheafOfModules)
    (U : X.Opens) (s : Γ(F, U)) (t : G.obj (op U)) :
    (tensorSheafifyRightIso F G).hom.app U
      ((sheafifyUnit (pTensor F.val G)).app (op U) (s ⊗ₜ[Γ(X, U)] t)) =
        tensorSection F (associated G) U s ((sheafifyUnit G).app (op U) t) := by
  unfold tensorSheafifyRightIso
  simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [show (sheafifyIso (β_ (show CommModules X from F.val) (show CommModules X from G))).hom.app U
      ((sheafifyUnit (pTensor F.val G)).app (op U) (s ⊗ₜ[Γ(X, U)] t)) =
        (sheafifyUnit (pTensor G F.val)).app (op U) (t ⊗ₜ[Γ(X, U)] s) from
      sheafify_apply (β_ (show CommModules X from F.val) (show CommModules X from G)).hom U _]
  rw [tensorSheafifyLeft_section, tensorSymmetry_section]

theorem tensorAssociator_section (F G H : X.Modules) (U : X.Opens)
    (r : Γ(F, U)) (s : Γ(G, U)) (t : Γ(H, U)) :
    (tensorAssociator F G H).hom.app U (tensorSection (tensor F G) H U (tensorSection F G U r s) t) =
      tensorSection F (tensor G H) U r (tensorSection G H U s t) := by
  let P : X.PresheafOfModules := tensorPresheaf F G
  let Q : X.PresheafOfModules := tensorPresheaf G H
  let η := fun (R : X.PresheafOfModules) => (sheafifyUnit R).app (op U)
  let lhs := η (pTensor P H.val) ((r ⊗ₜ[Γ(X, U)] s) ⊗ₜ[Γ(X, U)] t)
  let rhs := η (pTensor F.val Q) (r ⊗ₜ[Γ(X, U)] (s ⊗ₜ[Γ(X, U)] t))
  let E := tensorSheafifyLeftIso P H
  let E' := tensorSheafifyRightIso F Q
  let K := sheafifyIso (α_ (show CommModules X from F.val)
    (show CommModules X from G.val) (show CommModules X from H.val))
  have he : E.hom.app U lhs =
      tensorSection (tensor F G) H U (tensorSection F G U r s) t := by
    exact (tensorSheafifyLeft_section P H U (r ⊗ₜ[Γ(X, U)] s) t).trans (by
      unfold tensorSection
      rw [tensorToSheaf_eq_unit F G]
      exact congrArg (fun f => f.app (op U) ((η P (r ⊗ₜ[Γ(X, U)] s)) ⊗ₜ[Γ(X, U)] t))
        (tensorToSheaf_eq_unit (tensor F G) H).symm)
  have hcancel : E.inv.app U (E.hom.app U lhs) = lhs := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]
    rfl
  have hmiddle : K.hom.app U lhs = rhs :=
    sheafify_apply (α_ (show CommModules X from F.val)
      (show CommModules X from G.val) (show CommModules X from H.val)).hom U
      ((r ⊗ₜ[Γ(X, U)] s) ⊗ₜ[Γ(X, U)] t)
  change E'.hom.app U (K.hom.app U (E.inv.app U
    (tensorSection (tensor F G) H U (tensorSection F G U r s) t))) = _
  rw [← he, hcancel, hmiddle]
  exact (tensorSheafifyRight_section F Q U r (s ⊗ₜ[Γ(X, U)] t)).trans (by congr 1)

open SchemeFoundations.SectionDenominators (twistTensorPowerIso)

theorem twistTensorPowerIso_advance (F L : X.Modules) (U : X.Opens)
    (t : Γ(L, U)) (k : ℕ) (z : Γ(F, U)) :
    (twistTensorPowerIso F L k).hom.app U (advance (F := F) t 0 k k.zero_le z) =
      tensorSection F (tensorPower L k) U z (tensorFrame t k) := by
  induction k with
  | zero =>
    rw [advance_self]
    change (tensorUnitRight F).inv.app U z = tensorSection F (unit X) U z (1 : Γ(X, U))
    have he : (tensorUnitRight F).hom.app U (tensorSection F (unit X) U z (1 : Γ(X, U))) = z := by
      rw [tensorUnitRight_section, one_smul]
    exact (congrArg (fun p : Γ(F, U) => (tensorUnitRight F).inv.app U p) he).symm.trans (by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]
      rfl)
  | succ k ih =>
    rw [advance_succ]
    change (tensorAssociator F (tensorPower L k) L).hom.app U
      ((tensorIso (twistTensorPowerIso F L k) (Iso.refl L)).hom.app U
        (tensorSection (twist F L k) L U (advance t 0 k k.zero_le z) t)) = _
    change (tensorAssociator F (tensorPower L k) L).hom.app U
      ((tensorMap (twistTensorPowerIso F L k).hom (𝟙 L)).app U
        (tensorSection (twist F L k) L U (advance t 0 k k.zero_le z) t)) = _
    rw [tensorMap_section, ih, tensorAssociator_section]
    rfl


end TensorSections

section CoherentSheaves

open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn chart)

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

open private finiteSectionsFromSpec finiteOfFiniteTilde coherent_of_iso coherent_of_locally_coherent
  coherent_isQuasicoherent restrictFiniteLimits restrictAdditive from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private sections_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators

variable {X : Scheme.{u}}

theorem lineBundle_coherent [IsLocallyNoetherian X] (L : X.Modules) (hL : IsLineBundle L) :
    CoherentModules.IsCoherent L := by
  apply coherent_of_locally_coherent
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hL x
  exact ⟨U, hx, coherent_of_iso e.symm (CoherentModules.coherent_structure_sheaf U.toScheme)⟩

theorem biproduct_coherent [IsLocallyNoetherian X] {I : Type} [Finite I] (L : I → X.Modules)
    (hL : ∀ i, CoherentModules.IsCoherent (L i)) : CoherentModules.IsCoherent (⨁ L) := by
  apply (CoherentModules.coherent_iff_finite_affine_sections X _).mpr
  intro U hU
  let R := Γ(X, U)
  let F := chart hU
  let T := tilde.functor R
  let D : I → ModuleCat.{u} R := fun i => moduleSpecΓFunctor.obj (F.obj (L i))
  have h (i : I) := ((CoherentModules.coherent_iff_finite_affine_sections X _).mp (hL i)) U hU
  letI (i : I) : IsIso (F.obj (L i)).fromTildeΓ := (h i).1
  letI (i : I) : Module.Finite R (D i) := (finiteSectionsFromSpec (L i) hU).mpr (h i).2
  letI : PreservesFiniteLimits F := restrictFiniteLimits hU.fromSpec
  letI : F.Additive := restrictAdditive hU.fromSpec
  letI : PreservesBiproduct L F := preservesBiproduct_of_preservesProduct F
  letI : PreservesBiproduct D T := preservesBiproduct_of_preservesCoproduct T
  letI := Fintype.ofFinite I
  letI : Module.Finite R (biproduct (C := ModuleCat.{u} R) D) := Module.Finite.of_surjective (ModuleCat.biproductIsoPi D).inv.hom
    (ConcreteCategory.bijective_of_isIso (ModuleCat.biproductIsoPi D).inv).2
  let e : tilde (⨁ D) ≅ F.obj (⨁ L) :=
    T.mapBiproduct D ≪≫ biproduct.mapIso (fun i => asIso (F.obj (L i)).fromTildeΓ) ≪≫
      (F.mapBiproduct L).symm
  exact ⟨isIso_fromTildeΓ_iff.mpr ⟨_, ⟨e⟩⟩,
    (finiteSectionsFromSpec (⨁ L) hU).mp (finiteOfFiniteTilde e)⟩

private theorem affine_chart_hom_ext {F G : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (hf : IsIso (F.restrict hU.fromSpec).fromTildeΓ) (f g : F ⟶ G)
    (h : f.app U = g.app U) : (chart hU).map f = (chart hU).map g := by
  let C := chart hU
  let Γ₀ := moduleSpecΓFunctor (R := Γ(X, U))
  let T := tilde.functor Γ(X, U)
  obtain ⟨e, _⟩ := AffineModuleOperations.chart_sections hU
  have he : Γ₀.map (C.map f) = Γ₀.map (C.map g) := by
    apply (cancel_mono (e.hom.app G)).mp
    rw [← Functor.comp_map, ← Functor.comp_map, e.hom.naturality, e.hom.naturality]
    ext x
    exact congrArg (fun q : Γ(F, U) ⟶ Γ(G, U) => q (e.hom.app F x)) h
  apply (cancel_epi (F.restrict hU.fromSpec).fromTildeΓ).mp
  let η := (tilde.adjunction (R := Γ(X, U))).counit
  have hf' : T.map (Γ₀.map (C.map f)) ≫ η.app (C.obj G) = η.app (C.obj F) ≫ C.map f :=
    η.naturality (C.map f)
  have hg' : T.map (Γ₀.map (C.map g)) ≫ η.app (C.obj G) = η.app (C.obj F) ≫ C.map g :=
    η.naturality (C.map g)
  rw [he] at hf'
  exact hf'.symm.trans hg'

private theorem chart_map_hom_ext {F G : X.Modules} {U W : X.Opens}
    (hU : IsAffineOpen U) (hW : W ≤ U) (f g : F ⟶ G)
    (h : (chart hU).map f = (chart hU).map g) : f.app W = g.app W := by
  let i := hU.fromSpec
  let V := i ⁻¹ᵁ W
  have hi : i ''ᵁ V = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_eq_right.mpr hW]
  have hv : f.app (i ''ᵁ V) = g.app (i ''ᵁ V) := by
    have hx := congrArg (fun t => (show F.restrict i ⟶ G.restrict i from t).app V) h
    ext x
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (F.restrictAppIso i V).hom).2 x
    have hval := congrArg (fun t => (G.restrictAppIso i V).hom (t y)) hx
    exact hval
  exact hi ▸ hv

theorem epi_of_affine_chart_surjective {E F : X.Modules} (q : E ⟶ F) (hF : F.IsQuasicoherent)
    {I : Type u} (U : I → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : (⨆ i, U i) = ⊤) (hs : ∀ i, Function.Surjective (q.app (U i))) :
    Epi q := by
  constructor
  intro G f g h
  have hc (i : I) : (chart (hU i)).map f = (chart (hU i)).map g := by
    apply affine_chart_hom_ext (hU i) (by infer_instance)
    ext x
    obtain ⟨y, rfl⟩ := hs i x
    exact congrArg (fun p : E ⟶ G => p.app (U i) y) h
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  let V := fun i => W ⊓ U i
  have hV : (⨆ i, V i) = W := by simp [V, ← inf_iSup_eq, hcover]
  apply sections_ext V hV
  intro i
  let le : V i ≤ W := inf_le_left
  have hf := PresheafOfModules.naturality_apply f.val (homOfLE le).op x
  have hg := PresheafOfModules.naturality_apply g.val (homOfLE le).op x
  exact hf.symm.trans ((congrArg (fun t : Γ(F, V i) ⟶ Γ(G, V i) => t (restrictModule le x))
    (chart_map_hom_ext (hU i) inf_le_right f g (hc i))).trans hg)


end CoherentSheaves

section NumeratorMaps

open SchemeFoundations.LineBundles (tensorUnitLeft tensorUnitRight tensorAssociator tensorMap tensorMap_section)
open SchemeFoundations.SectionDenominators (twistTensorPowerIso)
open Specs.SchemeFoundations.SectionDenominators (twist advance)
open private unitSectionMap unitSectionMap_app tensorUnitLeft_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private tensorUnitRight_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private restrictModule_refl from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private laurentMonomial laurentMonomial_add unitExponent
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

set_option backward.isDefEq.respectTransparency false

variable (M : ProjectiveComparison A n)

private abbrev coordinateFrame (i : Index n) (d : ℤ) :
    Γ(modelTwist M.p d, chart M.G {i}) :=
  signedFrame (frameOne M.D i)
    ((homToSheaf _ _).app (op (chart M.G {i})) (M.T.dualMap i)) d

private theorem frame_coordinates (i : Index n) (d : ℤ) :
    (M.T.sections d (Finset.singleton_nonempty i)).toLinearMap (coordinateFrame M i d) =
      twistGenerator (Finset.mem_singleton_self i) d := by
  simpa only [restrictModule_refl] using M.T.frame d (Finset.mem_singleton_self i)

private theorem cast_twist_coordinates {d e : ℤ} (h : d = e)
    {s : Finset (Index n)} (hs : s.Nonempty) (z : Γ(modelTwist M.p d, chart M.G s)) :
    ((M.T.sections e hs).toLinearMap
      ((eqToHom (congrArg (modelTwist M.p) h)).app (chart M.G s) z)).val =
        ((M.T.sections d hs).toLinearMap z).val := by
  subst e
  rfl

private def twistPairing (d e : ℤ) (h : d + e = 0) :
    tensor (modelTwist M.p d) (modelTwist M.p e) ⟶ unit (P M.p) :=
  (M.T.mulIso d e).hom ≫ eqToHom (congrArg (modelTwist M.p) h)

private theorem twistPairing_frame (d e : ℤ) (h : d + e = 0) (i : Index n) :
    (twistPairing M d e h).app (chart M.G {i})
      (tensorSection _ _ _ (coordinateFrame M i d) (coordinateFrame M i e)) =
        (1 : Γ(P M.p, chart M.G {i})) := by
  let s : Finset (Index n) := {i}
  let hs : s.Nonempty := Finset.singleton_nonempty i
  let E := M.T.sections 0 hs
  apply E.bijective.injective
  apply Subtype.ext
  change ((M.T.sections 0 hs).toLinearMap
    ((eqToHom (congrArg (modelTwist M.p) h)).app (chart M.G s)
      ((M.T.mulIso d e).hom.app (chart M.G s)
        (tensorSection _ _ _ (coordinateFrame M i d) (coordinateFrame M i e))))).val =
    ((M.T.sections 0 hs).toLinearMap (coordinateFrame M i 0)).val
  rw [cast_twist_coordinates M h hs, M.T.mul, frame_coordinates, frame_coordinates, frame_coordinates]
  change laurentMonomial (d • unitExponent i) * laurentMonomial (e • unitExponent i) =
    laurentMonomial ((0 : ℤ) • unitExponent i)
  rw [← laurentMonomial_add, ← add_smul, h]

private def numeratorMap (F : (P M.p).Modules) (k : ℕ)
    (w : Γ(twist F (twistingLine M) k, ⊤)) : modelTwist M.p (-(k : ℤ)) ⟶ F :=
  (tensorUnitLeft _).inv ≫
    tensorMap (unitSectionMap _ ((twistTensorPowerIso F (twistingLine M) k).hom.app ⊤ w)) (𝟙 _) ≫
    (tensorAssociator F (modelTwist M.p (k : ℤ)) (modelTwist M.p (-(k : ℤ)))).hom ≫
    tensorMap (𝟙 F) (twistPairing M (k : ℤ) (-(k : ℤ)) (add_neg_cancel _)) ≫
    (tensorUnitRight F).hom

private theorem numeratorMap_frame (F : (P M.p).Modules) (i : Index n) (k : ℕ)
    (z : Γ(F, chart M.G {i})) (w : Γ(twist F (twistingLine M) k, ⊤))
    (hw : restrictModule le_top w = advance (F := F) (frameOne M.D i) 0 k k.zero_le z) :
    (numeratorMap M F k w).app (chart M.G {i}) (coordinateFrame M i (-(k : ℤ))) = z := by
  let U := chart M.G {i}
  let x := coordinateFrame M i (-(k : ℤ))
  let E := tensorUnitLeft (modelTwist M.p (-(k : ℤ)))
  have he : E.inv.app U x = tensorSection (unit (P M.p)) _ U (1 : Γ(P M.p, U)) x := by
    have hh : E.hom.app U (tensorSection (unit (P M.p)) _ U (1 : Γ(P M.p, U)) x) = x := by
      rw [tensorUnitLeft_section, one_smul]
    exact (congrArg (fun v => E.inv.app U v) hh).symm.trans (by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]
      rfl)
  have hres := PresheafOfModules.naturality_apply
    (twistTensorPowerIso F (twistingLine M) k).hom.val (homOfLE (show U ≤ ⊤ from le_top)).op w
  change (twistTensorPowerIso F (twistingLine M) k).hom.app U (restrictModule le_top w) =
    restrictModule le_top ((twistTensorPowerIso F (twistingLine M) k).hom.app ⊤ w) at hres
  rw [hw, twistTensorPowerIso_advance] at hres
  change tensorSection F (modelTwist M.p (k : ℤ)) U z (coordinateFrame M i (k : ℤ)) = _ at hres
  unfold numeratorMap
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  change (tensorUnitRight F).hom.app U ((tensorMap (𝟙 F) (twistPairing M _ _ _)).app U
    ((tensorAssociator F (modelTwist M.p (k : ℤ)) (modelTwist M.p (-(k : ℤ)))).hom.app U
      ((tensorMap (unitSectionMap _ _) (𝟙 _)).app U (E.inv.app U x)))) = _
  rw [he, tensorMap_section, unitSectionMap_app, one_smul]
  change (tensorUnitRight F).hom.app U ((tensorMap (𝟙 F) (twistPairing M _ _ _)).app U
    ((tensorAssociator F (modelTwist M.p (k : ℤ)) (modelTwist M.p (-(k : ℤ)))).hom.app U
      (tensorSection _ _ U (restrictModule le_top _) x))) = _
  rw [← hres, tensorAssociator_section, tensorMap_section]
  change (tensorUnitRight F).hom.app U
    (tensorSection F (unit (P M.p)) U z
      ((twistPairing M (k : ℤ) (-(k : ℤ)) _).app U
        (tensorSection _ _ U (coordinateFrame M i (k : ℤ)) (coordinateFrame M i (-(k : ℤ)))))) = z
  rw [twistPairing_frame, tensorUnitRight_section, one_smul]

end NumeratorMaps


section Surjection

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private chart_covers from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)

variable (M : ProjectiveComparison A n)

private theorem modelTwist_isLineBundle (d : ℤ) : IsLineBundle (modelTwist M.p d) := by
  intro x
  have hx : x ∈ ⨆ i : Index n, chart M.G {i} := by rw [M.C.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  letI := M.T.isFrame i d
  exact ⟨_, hi, ⟨(asIso (sectionMap (coordinateFrame M i d))).symm⟩⟩

set_option maxHeartbeats 900000 in
private theorem finiteTwistSurjection_onModel [IsNoetherianRing A] (F : (P M.p).Modules)
    (hF : CoherentModules.IsCoherent F) :
    ∃ (m : ℕ) (a : Fin m → ℤ) (q : TwistSum M.p a ⟶ F),
      Epi q ∧ CoherentModules.IsCoherent (kernel q) ∧ (n = 0 → ∀ i, a i = 0) := by
  classical
  letI := locallyNoetherian M
  have hqc := coherent_isQuasicoherent hF
  let U := fun i : Index n => chart M.G {i}
  have hU (i : Index n) : IsAffineOpen (U i) := chart_affine M.C (Finset.singleton_nonempty i)
  have gens (i : Index n) :
      ∃ (m : ℕ) (z : Fin m → Γ(F, U i)), Submodule.span Γ(P M.p, U i) (Set.range z) = ⊤ := by
    letI : Module.Finite Γ(P M.p, U i) ((sectionsOn (P M.p) (U i)).obj F) :=
      ((CoherentModules.coherent_iff_finite_affine_sections _ _).mp hF _ (hU i)).2
    exact Module.Finite.exists_fin (R := Γ(P M.p, U i)) (M := (sectionsOn (P M.p) (U i)).obj F)
  choose m z hz using gens
  choose k w hk hw using fun i (j : Fin (m i)) => chart_section_has_numerator M F hqc i (z i j)
  let I := Σ i : Index n, Fin (m i)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let a : Fin (Fintype.card I) → ℤ := fun l => -(k (e.symm l).1 (e.symm l).2 : ℤ)
  let maps (l : Fin (Fintype.card I)) : modelTwist M.p (a l) ⟶ F :=
    numeratorMap M F _ (w (e.symm l).1 (e.symm l).2)
  let q : TwistSum M.p a ⟶ F := biproduct.desc maps
  have hs (i : Index n) : Function.Surjective (q.app (U i)) := by
    let qU : Γ(TwistSum M.p a, U i) →ₗ[Γ(P M.p, U i)] Γ(F, U i) :=
      (q.val.app (op (U i))).hom
    change Function.Surjective qU
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hz i]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let l := e ⟨i, j⟩
    refine ⟨(biproduct.ι (fun l => modelTwist M.p (a l)) l).app (U i)
      (coordinateFrame M i (a l)), ?_⟩
    change (q.app (U i)) ((biproduct.ι (fun l => modelTwist M.p (a l)) l).app (U i)
      (coordinateFrame M i (a l))) = z i j
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, show q = biproduct.desc maps from rfl,
      biproduct.ι_desc]
    have hloc := numeratorMap_frame M F i (k i j) (z i j) (w i j) (hw i j)
    let evaluate (t : I) : Γ(F, U i) :=
      (numeratorMap M F (k t.1 t.2) (w t.1 t.2)).app (U i)
        (coordinateFrame M i (-(k t.1 t.2 : ℤ)))
    change evaluate (e.symm (e ⟨i, j⟩)) = z i j
    exact (congrArg evaluate (e.symm_apply_apply ⟨i, j⟩)).trans hloc
  have hq : Epi q := epi_of_affine_chart_surjective q hqc (fun i : J.{u} n => U i.down)
    (fun i => hU i.down) (chart_covers M.C) (fun i => hs i.down)
  have hE := biproduct_coherent (fun l => modelTwist M.p (a l))
    (fun l => lineBundle_coherent _ (modelTwist_isLineBundle M (a l)))
  exact ⟨_, a, q, hq, (CoherentModules.coherent_kernel_cokernel q hE hF).1,
    fun h l => by simp [a, hk (e.symm l).1 (e.symm l).2 h]⟩

theorem finiteTwistSurjection : SurjectionStatement.{u} := by
  intro A _ n
  obtain ⟨M⟩ := ProjectiveTwistCohomology.projectiveComparison A n
  exact ⟨M, finiteTwistSurjection_onModel M⟩

end Surjection


section GradedCokernels

variable {m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ}

open private allowedExponents_mul allowedExponents_add allowedExponents_single chartExponent
  chartExponent_apply sum_chartExponent laurentMonomial laurentMonomial_add laurentMonomial_nsmul
  polynomialToLaurent_chartProduct chartProduct_mem
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

private theorem polynomialLaurent_injective :
    Function.Injective (polynomialLaurent A n) :=
  AddMonoidAlgebra.mapDomain_injective integerExponent_injective

private theorem allowed_polynomialLaurent {d : ℤ} {f : Polynomial A n} (hf : Homogeneous d f)
    (s : Finset (Index n)) : HasAllowedExponents s d (polynomialLaurent A n f) := by
  intro x hx
  change Finsupp.mapDomain (integerExponent n) f.coeff x ≠ 0 at hx
  obtain ⟨y, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hx
  rw [Finsupp.mapDomain_apply_of_injective integerExponent_injective] at hx
  exact ⟨hf y hx, fun i _ => Int.natCast_nonneg _⟩

private theorem homogeneous_of_allowed {d : ℤ} {f : Polynomial A n} {s : Finset (Index n)}
    (h : HasAllowedExponents s d (polynomialLaurent A n f)) : Homogeneous d f := by
  intro e he
  apply (h (integerExponent n e) ?_).1
  change Finsupp.mapDomain (integerExponent n) f.coeff (integerExponent n e) ≠ 0
  rwa [Finsupp.mapDomain_apply_of_injective integerExponent_injective]

private theorem allowed_sum {ι : Type*} (t : Finset ι) (s : Finset (Index n))
    (d : ℤ) (f : ι → LaurentPolynomial A (Index n)) (h : ∀ j ∈ t, HasAllowedExponents s d (f j)) :
    HasAllowedExponents s d (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (show HasAllowedExponents s d (0 : LaurentPolynomial A (Index n)) from
      fun _ h => (h rfl).elim)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact allowedExponents_add (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The polynomial matrix acting on localized Laurent sections of the signed twists. -/
def chartMatrix (B : PolynomialMatrix A n a b) (s : Finset (Index n)) :
    ChartFree A s b →ₗ[RingOn A s] ChartFree A s a where
  toFun x i :=
    ⟨∑ j, polynomialLaurent A n (B.entry i j) * (x j).val,
      allowed_sum _ s _ _ (fun j _ => by
        have h := allowedExponents_mul (allowed_polynomialLaurent (B.homogeneous i j) s)
          (x j).property
        rwa [sub_add_cancel] at h)⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    change (∑ j, polynomialLaurent A n (B.entry i j) * ((x j).val + (y j).val)) = _
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  map_smul' c x := by
    funext i
    apply Subtype.ext
    change (∑ j, polynomialLaurent A n (B.entry i j) * (c.val * (x j).val)) =
      c.val * (∑ j, polynomialLaurent A n (B.entry i j) * (x j).val)
    simp only [Finset.mul_sum, mul_left_comm]

theorem chartMatrix_apply (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (x : ChartFree A s b) (i : Fin m) :
    (chartMatrix B s x i).val = ∑ j, polynomialLaurent A n (B.entry i j) * (x j).val := rfl

theorem matrix_preserves_degree (B : PolynomialMatrix A n a b) (d : ℤ)
    (x : Fin r → Polynomial A n) (hx : x ∈ freeDegree b d) :
    B.linear x ∈ freeDegree a d := by
  intro i
  apply homogeneous_of_allowed (s := ∅)
  change HasAllowedExponents ∅ (d + a i)
    (polynomialLaurent A n (∑ j, B.entry i j * x j))
  simp only [map_sum, map_mul]
  apply allowed_sum
  intro j _
  have h := allowedExponents_mul (allowed_polynomialLaurent (B.homogeneous i j) ∅)
    (allowed_polynomialLaurent (hx j) ∅)
  simpa only [show a i - b j + (d + b j) = d + a i by omega] using h

private def total (e : Index n →₀ ℕ) : ℤ := ∑ i, integerExponent n e i

private theorem total_add (e f : Index n →₀ ℕ) : total (e + f) = total e + total f := by
  simp only [total, map_add, Pi.add_apply, Finset.sum_add_distrib]

private def polyProjection (d : ℤ) : Polynomial A n →+ Polynomial A n :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.filterAddHom (fun e => total e = d)).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private theorem polyProjection_coeff (d : ℤ) (f : Polynomial A n) (e : Index n →₀ ℕ) :
    (polyProjection d f).coeff e = if total e = d then f.coeff e else 0 :=
  Finsupp.filter_apply _ _ _

private theorem polyProjection_mul {v : Polynomial A n} {d : ℤ}
    (hv : Homogeneous d v) (k : ℤ) (x : Polynomial A n) :
    polyProjection (k + d) (v * x) = v * polyProjection k x := by
  ext1 e
  rw [polyProjection_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  simp_rw [polyProjection_coeff]
  by_cases he : total e = k + d
  · rw [ite_eq_left he]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases h0 : v.coeff c.1 = 0
    · simp [h0]
    have h := congrArg total (Finset.mem_antidiagonal.mp hc)
    rw [total_add, show total c.1 = d from hv _ h0, he] at h
    rw [ite_eq_left (by omega : total c.2 = k)]
  · rw [ite_eq_right he]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    by_cases h0 : v.coeff c.1 = 0
    · simp [h0]
    have h := congrArg total (Finset.mem_antidiagonal.mp hc)
    rw [total_add, show total c.1 = d from hv _ h0] at h
    rw [ite_eq_right (by omega : total c.2 ≠ k), mul_zero]

private def freeProjection (a : Fin m → ℤ) (d : ℤ) :
    (Fin m → Polynomial A n) →+ (Fin m → Polynomial A n) where
  toFun x i := polyProjection (d + a i) (x i)
  map_zero' := by funext i; exact map_zero (polyProjection (d + a i))
  map_add' x y := by funext i; exact map_add (polyProjection (d + a i)) (x i) (y i)

private theorem freeProjection_mem (a : Fin m → ℤ) (d : ℤ) (x : Fin m → Polynomial A n) :
    freeProjection a d x ∈ freeDegree a d := by
  intro i e he
  change (polyProjection (d + a i) (x i)).coeff e ≠ 0 at he
  rw [polyProjection_coeff] at he
  change total e = d + a i
  by_contra h
  exact he (ite_eq_right h)

private theorem freeProjection_of_mem (a : Fin m → ℤ) {d : ℤ}
    {x : Fin m → Polynomial A n} (hx : x ∈ freeDegree a d) (k : ℤ) :
    freeProjection a k x = if k = d then x else 0 := by
  ext i e : 2
  change (polyProjection (k + a i) (x i)).coeff e = _
  rw [polyProjection_coeff]
  by_cases he : (x i).coeff e = 0
  · split_ifs <;> simp_all
  · have h : total e = d + a i := hx i e he
    rw [h]
    by_cases hkd : k = d
    · simp [hkd]
    · rw [ite_eq_right hkd, ite_eq_right (by omega : d + a i ≠ k + a i)]
      simp

private theorem freeProjection_matrix (B : PolynomialMatrix A n a b) (d : ℤ)
    (x : Fin r → Polynomial A n) :
    freeProjection a d (B.linear x) = B.linear (freeProjection b d x) := by
  funext i
  change polyProjection (d + a i) (∑ j, B.entry i j * x j) =
    ∑ j, B.entry i j * polyProjection (d + b j) (x j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← polyProjection_mul (B.homogeneous i j),
    show d + b j + (a i - b j) = d + a i by omega]

private def degreesIn (a : Fin m → ℤ) (x : Fin m → Polynomial A n) : Finset ℤ :=
  Finset.univ.biUnion fun i => (x i).support.image fun e => total e - a i

private theorem sum_freeProjection (a : Fin m → ℤ) (x : Fin m → Polynomial A n) :
    ∑ d ∈ degreesIn a x, freeProjection a d x = x := by
  ext i e : 2
  rw [Finset.sum_apply, MvPolynomial.coeff_sum]
  change (∑ d ∈ degreesIn a x, (polyProjection (d + a i) (x i)).coeff e) = _
  simp_rw [polyProjection_coeff]
  by_cases he : (x i).coeff e = 0
  · simp [he]
  · have hmem : total e - a i ∈ degreesIn a x :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩⟩
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · rw [ite_eq_left (by omega)]
    · intro d _ hd
      exact ite_eq_right (by omega)

private abbrev polynomialQuotientMap (B : PolynomialMatrix A n a b) :=
  (LinearMap.range B.linear).mkQ

private def quotientProjection (B : PolynomialMatrix A n a b) (d : ℤ) :
    B.Cokernel →+ B.Cokernel :=
  QuotientAddGroup.lift _ ((polynomialQuotientMap B).toAddMonoidHom.comp (freeProjection a d))
    (by
      rintro x ⟨y, rfl⟩
      change polynomialQuotientMap B (freeProjection a d (B.linear y)) = 0
      rw [freeProjection_matrix, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨_, rfl⟩)

private theorem quotientProjection_mk (B : PolynomialMatrix A n a b) (d : ℤ)
    (x : Fin m → Polynomial A n) :
    quotientProjection B d (polynomialQuotientMap B x) =
      polynomialQuotientMap B (freeProjection a d x) := rfl

private theorem quotientProjection_of_mem (B : PolynomialMatrix A n a b) {d : ℤ}
    {x : B.Cokernel} (hx : x ∈ B.degree d) (k : ℤ) :
    quotientProjection B k x = if k = d then x else 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  change quotientProjection B k (polynomialQuotientMap B y) = _
  rw [quotientProjection_mk, freeProjection_of_mem a hy]
  split
  · rfl
  · exact map_zero _

open DirectSum in
private theorem quotient_directSum (B : PolynomialMatrix A n a b) :
    DirectSum.IsInternal (fun d => B.degree d) := by
  classical
  constructor
  · let c := DirectSum.coeAddMonoidHom (fun d => B.degree d)
    have h (d : ℤ) (x : ⨁ k, B.degree k) :
        quotientProjection B d (c x) = (x d).val := by
      induction x using DirectSum.induction_on with
      | zero => simp [c]
      | of k y =>
        rw [show c (DirectSum.of (fun i => B.degree i) k y) = y.val by
          exact DirectSum.coeAddMonoidHom_of _ _ _]
        rw [quotientProjection_of_mem B y.property]
        by_cases hd : d = k
        · subst d
          simp
        · rw [ite_eq_right hd, DirectSum.of_eq_of_ne _ _ _ hd]
          rfl
      | add x y hx hy => simp only [map_add, hx, hy]; rfl
    intro x y he
    ext d
    exact (h d x).symm.trans ((congrArg (quotientProjection B d) he).trans (h d y))
  · intro z
    obtain ⟨x, rfl⟩ := (LinearMap.range B.linear).mkQ_surjective z
    refine ⟨∑ d ∈ degreesIn a x, DirectSum.of (fun k => B.degree k) d
      ⟨polynomialQuotientMap B (freeProjection a d x), _, freeProjection_mem a d x, rfl⟩, ?_⟩
    rw [map_sum]
    simp_rw [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum, sum_freeProjection]

private theorem homogeneous_smul {v : Polynomial A n} {d e : ℤ}
    (hv : Homogeneous e v) (x : Fin m → Polynomial A n) (hx : x ∈ freeDegree a d) :
    v • x ∈ freeDegree a (e + d) := by
  intro i
  change Homogeneous ((e + d) + a i) (v * x i)
  apply homogeneous_of_allowed (s := ∅)
  rw [map_mul, add_assoc]
  exact allowedExponents_mul (allowed_polynomialLaurent hv ∅)
    (allowed_polynomialLaurent (hx i) ∅)

theorem gradedCokernel (B : PolynomialMatrix A n a b) : B.IsGraded := by
  refine ⟨matrix_preserves_degree B, quotient_directSum B, ?_⟩
  rintro v e d x hv ⟨y, hy, rfl⟩
  refine ⟨v • y, homogeneous_smul hv y hy, ?_⟩
  exact map_smul (polynomialQuotientMap B) v y

private theorem polynomialLaurent_power (s : Finset (Index n)) (k : ℕ) :
    polynomialLaurent A n (chartProduct A s ^ k) = laurentMonomial (k • chartExponent s) := by
  rw [map_pow, laurentMonomial_nsmul]
  congr 1
  exact polynomialToLaurent_chartProduct s

private theorem exists_poly_of_nonnegative {f : LaurentPolynomial A (Index n)}
    (hf : ∀ e, f.coeff e ≠ 0 → ∀ i, 0 ≤ e i) :
    ∃ g : Polynomial A n, polynomialLaurent A n g = f := by
  have h : f.coeff ∈ Set.range (Finsupp.mapDomain (integerExponent n)) :=
    (Finsupp.mem_range_mapDomain_iff _ integerExponent_injective _).2 fun e he => by
      by_contra hc
      exact he ⟨naturalExponent e, integerExponent_naturalExponent e (hf e hc)⟩
  obtain ⟨g, hg⟩ := h
  exact ⟨AddMonoidAlgebra.coeffEquiv.symm g, AddMonoidAlgebra.ext hg⟩

private theorem clear_denominator (a : Fin m → ℤ) (s : Finset (Index n))
    (x : ChartFree A s a) :
    ∃ (k : ℕ) (y : Fin m → Polynomial A n),
      ∀ i, polynomialLaurent A n (y i) = polynomialLaurent A n (chartProduct A s ^ k) * (x i).val := by
  classical
  let bound (w : Index n → ℤ) := ∑ j, (-(w j)).toNat
  let piece (i : Fin m) := ∑ w ∈ (x i).val.coeff.support, bound w
  let k := ∑ i, piece i
  refine ⟨k, ?_⟩
  choose y hy using fun i : Fin m =>
    exists_poly_of_nonnegative (f := polynomialLaurent A n (chartProduct A s ^ k) * (x i).val)
      (by
        intro e he j
        rw [polynomialLaurent_power, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at he
        let w : Index n → ℤ := -(k • chartExponent s) + e
        change (x i).val.coeff w ≠ 0 at he
        by_cases hj : j ∈ s
        · have h₁ : (-(w j)).toNat ≤ bound w :=
            Finset.single_le_sum (f := fun j => (-(w j)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have h₂ : bound w ≤ piece i :=
            Finset.single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr he)
          have h₃ : piece i ≤ k :=
            Finset.single_le_sum (f := piece) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hw : w j = -(k : ℤ) + e j := by simp [w, chartExponent_apply, hj]
          omega
        · have hw : w j = e j := by simp [w, chartExponent_apply, hj]
          rw [← hw]
          exact ((x i).property w he).2 j hj)
  exact ⟨y, hy⟩

private theorem homogeneous_chartProduct (s : Finset (Index n)) (k : ℕ) :
    Homogeneous ((k : ℤ) * s.card) (chartProduct A s ^ k) := by
  have h : (chartProduct A s ^ k) ∈ MvPolynomial.homogeneousSubmodule (Index n) A (k * s.card) :=
    SetLike.pow_mem_graded k (chartProduct_mem s)
  intro e he
  have he' := (show MvPolynomial.IsHomogeneous (chartProduct A s ^ k) (k * s.card) from h) he
  rw [show (1 : Index n → ℕ) = (fun _ => 1) from rfl, ← Finsupp.degree_eq_weight_one,
    Finsupp.degree_eq_sum] at he'
  change (∑ i, (e i : ℤ)) = (k : ℤ) * s.card
  exact_mod_cast he'

private theorem cleared_degree (a : Fin m → ℤ) (s : Finset (Index n))
    (x : ChartFree A s a) (k : ℕ) (y : Fin m → Polynomial A n)
    (hy : ∀ i, polynomialLaurent A n (y i) =
      polynomialLaurent A n (chartProduct A s ^ k) * (x i).val) :
    y ∈ freeDegree a ((k : ℤ) * s.card) := by
  intro i
  apply homogeneous_of_allowed (s := s)
  rw [hy i]
  exact allowedExponents_mul (allowed_polynomialLaurent (homogeneous_chartProduct s k) s)
    (x i).property

private theorem denominator_mul (s : Finset (Index n)) (k l : ℕ) :
    denominator A s k * denominator A s l = denominator A s (k + l) := by
  apply Subtype.ext
  exact (pow_add (chartProduct A s) k l).symm

private theorem fraction_eq (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (x : ChartFree A s a) (k l : ℕ) (y z : Fin m → Polynomial A n)
    (hy : ∀ i, polynomialLaurent A n (y i) =
      polynomialLaurent A n (chartProduct A s ^ k) * (x i).val)
    (hz : ∀ i, polynomialLaurent A n (z i) =
      polynomialLaurent A n (chartProduct A s ^ l) * (x i).val) :
    LocalizedModule.mk (polynomialQuotientMap B y) (denominator A s k) =
      LocalizedModule.mk (polynomialQuotientMap B z) (denominator A s l) := by
  refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, ← map_smul]
  congr 1
  funext i
  apply polynomialLaurent_injective
  change polynomialLaurent A n (chartProduct A s ^ l * y i) =
    polynomialLaurent A n (chartProduct A s ^ k * z i)
  rw [map_mul, map_mul, hy, hz, mul_left_comm]

private def freeFraction (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (x : ChartFree A s a) : ChartLocalization B s :=
  LocalizedModule.mk (polynomialQuotientMap B (Classical.choose (Classical.choose_spec
    (clear_denominator a s x)))) (denominator A s (Classical.choose (clear_denominator a s x)))

private theorem freeFraction_apply (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (x : ChartFree A s a) (k : ℕ) (y : Fin m → Polynomial A n)
    (hy : ∀ i, polynomialLaurent A n (y i) =
      polynomialLaurent A n (chartProduct A s ^ k) * (x i).val) :
    freeFraction B s x =
      LocalizedModule.mk (polynomialQuotientMap B y) (denominator A s k) :=
  fraction_eq B s x _ k _ y (Classical.choose_spec (Classical.choose_spec
    (clear_denominator a s x))) hy

private def freeFractionHom (B : PolynomialMatrix A n a b) (s : Finset (Index n)) :
    ChartFree A s a →+ ChartLocalization B s where
  toFun := freeFraction B s
  map_zero' := by
    rw [freeFraction_apply B s 0 0 0 (by intro i; simp), map_zero, LocalizedModule.zero_mk]
  map_add' x x' := by
    obtain ⟨k, y, hy⟩ := clear_denominator a s x
    obtain ⟨l, z, hz⟩ := clear_denominator a s x'
    have hh (i : Fin m) : polynomialLaurent A n
        ((chartProduct A s ^ l • y + chartProduct A s ^ k • z) i) =
        polynomialLaurent A n (chartProduct A s ^ (k + l)) * ((x + x') i).val := by
      change polynomialLaurent A n (chartProduct A s ^ l * y i + chartProduct A s ^ k * z i) =
        polynomialLaurent A n (chartProduct A s ^ (k + l)) * ((x i).val + (x' i).val)
      rw [pow_add, map_add, map_mul, map_mul, map_mul, hy, hz]
      ring
    rw [freeFraction_apply B s x k y hy, freeFraction_apply B s x' l z hz,
      freeFraction_apply B s (x + x') _ _ hh, LocalizedModule.mk_add_mk, denominator_mul]
    congr 1

private theorem freeFraction_matrix (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (x : ChartFree A s b) : freeFractionHom B s (chartMatrix B s x) = 0 := by
  obtain ⟨k, y, hy⟩ := clear_denominator b s x
  change freeFraction B s (chartMatrix B s x) = 0
  rw [freeFraction_apply B s _ k (B.linear y)]
  · have hq : polynomialQuotientMap B (B.linear y) = 0 :=
      (Submodule.Quotient.mk_eq_zero (p := LinearMap.range B.linear)).mpr ⟨y, rfl⟩
    rw [hq, LocalizedModule.zero_mk]
  · intro i
    rw [chartMatrix_apply, Finset.mul_sum]
    change polynomialLaurent A n (∑ j, B.entry i j * y j) = _
    simp_rw [map_sum, map_mul, hy]
    apply Finset.sum_congr rfl
    intro j _
    ring

private abbrev ChartQuotient (B : PolynomialMatrix A n a b) (s : Finset (Index n)) :=
  moduleQuotient (R := RingOn A s) (E := ChartFree A s a) (LinearMap.range (chartMatrix B s))

private def chartFractionHom (B : PolynomialMatrix A n a b) (s : Finset (Index n)) :
    ChartQuotient B s →+ ChartLocalization B s :=
  QuotientAddGroup.lift _ (freeFractionHom B s) (by
    rintro _ ⟨x, rfl⟩
    exact freeFraction_matrix B s x)

private def chartQuotientMap (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (x : ChartFree A s a) : ChartQuotient B s :=
  Quotient.mk'' x

private theorem chartQuotientMap_surjective (B : PolynomialMatrix A n a b) (s : Finset (Index n)) :
    Function.Surjective (chartQuotientMap B s) := by
  intro q
  refine Quotient.inductionOn q (fun x => ?_)
  exact ⟨x, rfl⟩

private theorem chartFractionHom_mk (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (x : ChartFree A s a) : chartFractionHom B s (chartQuotientMap B s x) = freeFraction B s x :=
  rfl

private theorem negativeChartPower_allowed (s : Finset (Index n)) (k : ℕ) :
    HasAllowedExponents s (-((k : ℤ) * s.card)) (laurentMonomial (A := A) (-(k • chartExponent s))) := by
  apply allowedExponents_single
  constructor
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, show ∀ i, (k • chartExponent s) i =
      (k : ℤ) * chartExponent s i from fun _ => rfl, ← Finset.mul_sum, sum_chartExponent]
  · intro i hi
    change 0 ≤ -((k : ℤ) * chartExponent s i)
    simp [chartExponent_apply, hi]

private theorem negativeChartPower_mul (s : Finset (Index n)) (k : ℕ) :
    laurentMonomial (A := A) (-(k • chartExponent s)) *
      polynomialLaurent A n (chartProduct A s ^ k) = 1 := by
  rw [polynomialLaurent_power, ← laurentMonomial_add, neg_add_cancel]
  rfl

set_option maxHeartbeats 600000 in
private theorem freeFraction_kernel (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (x : ChartFree A s a) (h : freeFraction B s x = 0) :
    ∃ y : ChartFree A s b, chartMatrix B s y = x := by
  obtain ⟨k, y, hy⟩ := clear_denominator a s x
  rw [freeFraction_apply B s x k y hy] at h
  rw [← LocalizedModule.zero_mk (denominator A s 0), LocalizedModule.mk_eq] at h
  obtain ⟨⟨v, l, rfl⟩, hv⟩ := h
  simp only [Submonoid.smul_def, denominator, pow_zero, one_smul, smul_zero, ← map_smul] at hv
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hv
  let d : ℤ := ((k + l : ℕ) : ℤ) * s.card
  have hy' : chartProduct A s ^ l • y ∈ freeDegree a d := by
    simpa only [d, Nat.cast_add, add_mul, add_comm ((k : ℤ) * s.card)] using
      homogeneous_smul (homogeneous_chartProduct s l) y (cleared_degree a s x k y hy)
  have hz' : B.linear (freeProjection b d z) = chartProduct A s ^ l • y := by
    rw [← freeProjection_matrix, hz, freeProjection_of_mem a hy', ite_eq_left rfl]
  let u := polynomialLaurent A n (chartProduct A s ^ (k + l))
  let u' : LaurentPolynomial A (Index n) := laurentMonomial (-((k + l) • chartExponent s))
  have hu : u' * u = 1 := negativeChartPower_mul s (k + l)
  let z' : ChartFree A s b := fun j =>
    ⟨u' * polynomialLaurent A n (freeProjection b d z j), by
      have h := allowedExponents_mul (negativeChartPower_allowed (A := A) s (k + l))
        (allowed_polynomialLaurent (freeProjection_mem b d z j) s)
      change HasAllowedExponents s (b j) (u' * polynomialLaurent A n (freeProjection b d z j))
      simpa only [d, u', neg_add_cancel_left] using h⟩
  refine ⟨z', ?_⟩
  funext i
  apply Subtype.ext
  rw [chartMatrix_apply]
  have he := congrArg (fun w : Fin m → Polynomial A n => polynomialLaurent A n (w i)) hz'
  change polynomialLaurent A n (∑ j, B.entry i j * freeProjection b d z j) =
    polynomialLaurent A n (chartProduct A s ^ l * y i) at he
  rw [map_mul, hy, ← mul_assoc, ← map_mul, ← pow_add, add_comm l k] at he
  change (∑ j, polynomialLaurent A n (B.entry i j) *
    (u' * polynomialLaurent A n (freeProjection b d z j))) = _
  calc
    _ = ∑ j, u' * polynomialLaurent A n (B.entry i j * freeProjection b d z j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, mul_left_comm]
    _ = u' * (u * (x i).val) := by rw [← Finset.mul_sum, ← map_sum, he]
    _ = _ := by rw [← mul_assoc, hu, one_mul]

set_option maxHeartbeats 650000 in
private theorem fractionHom_injective (B : PolynomialMatrix A n a b) (s : Finset (Index n)) :
    Function.Injective (chartFractionHom B s) := by
  apply (injective_iff_map_eq_zero (chartFractionHom B s)).mpr
  intro q
  obtain ⟨x, rfl⟩ := chartQuotientMap_surjective B s q
  rw [chartFractionHom_mk B s x]
  intro h
  obtain ⟨y, rfl⟩ := freeFraction_kernel B s x h
  change Quotient.mk'' (chartMatrix B s y) = _
  exact (QuotientAddGroup.eq_zero_iff _).mpr (show chartMatrix B s y ∈
    (LinearMap.range (chartMatrix B s)).toAddSubgroup from ⟨y, rfl⟩)

set_option maxHeartbeats 900000 in
private theorem fractionHom_range (B : PolynomialMatrix A n a b) (s : Finset (Index n))
    (q : ChartLocalization B s) :
    q ∈ (chartFractionHom B s).range ↔ ∃ k : ℕ, ∃ x ∈ B.degree ((k : ℤ) * s.card),
        q = LocalizedModule.mk x (denominator A s k) := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := chartQuotientMap_surjective B s z
    rw [chartFractionHom_mk B s x]
    obtain ⟨k, y, hy⟩ := clear_denominator a s x
    exact ⟨k, polynomialQuotientMap B y, ⟨y, cleared_degree a s x k y hy, rfl⟩,
      freeFraction_apply B s x k y hy⟩
  · rintro ⟨k, _, ⟨y, hy, rfl⟩, rfl⟩
    let v : LaurentPolynomial A (Index n) := laurentMonomial (-(k • chartExponent s))
    have hv : HasAllowedExponents s (-((k : ℤ) * s.card)) v :=
      negativeChartPower_allowed s k
    let x : ChartFree A s a := fun i => ⟨v * polynomialLaurent A n (y i), by
      have h := allowedExponents_mul hv (allowed_polynomialLaurent (hy i) s)
      change HasAllowedExponents s (a i) (v * polynomialLaurent A n (y i))
      simpa only [neg_add_cancel_left] using h⟩
    refine ⟨chartQuotientMap B s x, (chartFractionHom_mk B s x).trans (freeFraction_apply B s x k y ?_)⟩
    intro i
    change polynomialLaurent A n (y i) = polynomialLaurent A n (chartProduct A s ^ k) *
      (laurentMonomial (-(k • chartExponent s)) * polynomialLaurent A n (y i))
    rw [polynomialLaurent_power, ← mul_assoc, ← laurentMonomial_add, add_neg_cancel]
    exact (one_mul _).symm

/-- Applying degree-zero localization to the presentation gives the chart cokernels. -/
def localizedPresentation (B : PolynomialMatrix A n a b) : LocalizedPresentation B where
  matrix := chartMatrix B
  matrix_apply := chartMatrix_apply B
  fractionMap := chartFractionHom B
  fractionMap_injective := fractionHom_injective B
  fractionMap_range := fractionHom_range B
  fractionMap_apply := freeFraction_apply B

end GradedCokernels

section PolynomialMorphisms

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

open SchemeFoundations.LineBundles (tensorMap tensorMap_section)
open private multiplyBySection_apply chart_covers from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private sections_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private laurentMonomial laurentMonomial_add unitExponent
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

set_option backward.isDefEq.respectTransparency false

variable (M : ProjectiveComparison A n)

private def sectionOfTwistHom {a b : ℤ} (f : modelTwist M.p b ⟶ modelTwist M.p a) :
    GlobalSections M.p (a - b) :=
  let e := M.T.mulIso b (-b) ≪≫ eqToIso (congrArg (modelTwist M.p) (add_neg_cancel b))
  let c := e.inv.app ⊤ (1 : Γ(P M.p, ⊤))
  (eqToHom (congrArg (modelTwist M.p) (sub_eq_add_neg a b).symm)).app ⊤
    ((M.T.mulIso a (-b)).hom.app ⊤ ((tensorMap f (𝟙 _)).app ⊤ c))

private theorem restrict_app {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G)
    {U V : X.Opens} (h : U ≤ V) (x : Γ(F, V)) :
    restrictModule h (f.app V x) = f.app U (restrictModule h x) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE h).op x).symm

private theorem sectionOfTwistHom_coordinates {a b : ℤ}
    (f : modelTwist M.p b ⟶ modelTwist M.p a) (i : Index n) :
    ((M.T.sections (a - b) (Finset.singleton_nonempty i)).toLinearMap
      (restrictModule le_top (sectionOfTwistHom M f))).val =
      ((M.T.sections a (Finset.singleton_nonempty i)).toLinearMap
        (f.app (chart M.G {i}) (coordinateFrame M i b))).val *
        (twistGenerator (A := A) (Finset.mem_singleton_self i) (-b)).val := by
  let U := chart M.G {i}
  let hs := Finset.singleton_nonempty i
  let e := M.T.mulIso b (-b) ≪≫ eqToIso (congrArg (modelTwist M.p) (add_neg_cancel b))
  have he : e.inv.app U (1 : Γ(P M.p, U)) =
      tensorSection _ _ U (coordinateFrame M i b) (coordinateFrame M i (-b)) := by
    have hpair := twistPairing_frame M b (-b) (add_neg_cancel b) i
    change e.hom.app U (tensorSection _ _ U (coordinateFrame M i b) (coordinateFrame M i (-b))) =
      (1 : Γ(P M.p, U)) at hpair
    exact (congrArg (fun z => e.inv.app U z) hpair).symm.trans (by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]
      rfl)
  have hone : restrictModule (M := unit (P M.p)) (show U ≤ ⊤ from le_top)
      (1 : Γ(P M.p, ⊤)) = (1 : Γ(P M.p, U)) :=
    map_one ((P M.p).presheaf.map (homOfLE le_top).op).hom
  unfold sectionOfTwistHom
  rw [restrict_app, restrict_app, restrict_app, restrict_app, hone, he, tensorMap_section]
  change ((M.T.sections (a - b) hs).toLinearMap
    ((eqToHom (congrArg (modelTwist M.p) (sub_eq_add_neg a b).symm)).app U
      ((M.T.mulIso a (-b)).hom.app U
        (tensorSection _ _ U (f.app U (coordinateFrame M i b)) (coordinateFrame M i (-b)))))).val = _
  rw [cast_twist_coordinates M (sub_eq_add_neg a b).symm hs, M.T.mul, frame_coordinates]

private theorem affine_cover_hom_ext {X : Scheme.{u}} {F G : X.Modules}
    (hF : F.IsQuasicoherent) {I : Type u} (U : I → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hc : (⨆ i, U i) = ⊤) (f g : F ⟶ G)
    (hh : ∀ i, f.app (U i) = g.app (U i)) : f = g := by
  have he (i : I) := affine_chart_hom_ext (hU i) (by infer_instance) f g (hh i)
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  let W := fun i => V ⊓ U i
  have hW : (⨆ i, W i) = V := by simp [W, ← inf_iSup_eq, hc]
  apply sections_ext W hW
  intro i
  change restrictModule (show W i ≤ V from inf_le_left) (f.app V x) =
    restrictModule (show W i ≤ V from inf_le_left) (g.app V x)
  rw [restrict_app, restrict_app, chart_map_hom_ext (hU i) inf_le_right f g (he i)]

private theorem hom_eq_multiplyBySection {a b : ℤ}
    (f : modelTwist M.p b ⟶ modelTwist M.p a) :
    f = multiplyBySection M.T (sectionOfTwistHom M f) ≫
      eqToHom (congrArg (modelTwist M.p) (sub_add_cancel a b)) := by
  apply affine_cover_hom_ext (M.quasicoherent b) (Cover M.G) (fun i =>
    chart_affine M.C (Finset.singleton_nonempty i.down)) (chart_covers M.C)
  intro i
  let U := chart M.G {i.down}
  let x := coordinateFrame M i.down b
  have he (z : Γ(modelTwist M.p b, U)) :
      ∃ r : Γ(P M.p, U), r • x = z := by
    have h := ((isIso_sectionMap_iff x).mp (M.T.isFrame i.down b) U le_rfl).2 z
    simpa only [LineBundles.restrictSection_self] using h
  ext z
  obtain ⟨r, rfl⟩ := he z
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  congr 1
  let hs := Finset.singleton_nonempty i.down
  apply (M.T.sections a hs).bijective.injective
  apply Subtype.ext
  change ((M.T.sections a hs).toLinearMap (f.app U x)).val =
    ((M.T.sections a hs).toLinearMap
      ((eqToHom (congrArg (modelTwist M.p) (sub_add_cancel a b))).app U
        ((multiplyBySection M.T (sectionOfTwistHom M f)).app U x))).val
  rw [cast_twist_coordinates M (sub_add_cancel a b) hs, multiplyBySection_apply, M.T.mul,
    sectionOfTwistHom_coordinates, frame_coordinates]
  change _ = _ * laurentMonomial (-b • unitExponent i.down) * laurentMonomial (b • unitExponent i.down)
  rw [mul_assoc, ← laurentMonomial_add, ← add_smul, neg_add_cancel, zero_smul]
  exact (mul_one _).symm

end PolynomialMorphisms

section AffineCokernels

open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn chart)
open private restrictAdditive from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private chartSectionsIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {U : X.Opens}
variable {D E F : X.Modules} {f : D ⟶ E} {q : E ⟶ F}

private theorem sections_zero (w : f ≫ q = 0) :
    (sectionsOn X U).map f ≫ (sectionsOn X U).map q = 0 := by
  rw [← Functor.map_comp, w]
  rfl

set_option maxHeartbeats 850000 in
/-- Evaluating a quasi-coherent presentation on an affine open preserves its cokernel. -/
def affineSections_isCokernel (hU : IsAffineOpen U)
    (hD : D.IsQuasicoherent) (hE : E.IsQuasicoherent) (hF : F.IsQuasicoherent)
    (w : f ≫ q = 0) (hq : IsColimit (CokernelCofork.ofπ q w)) :
    IsColimit (CokernelCofork.ofπ ((sectionsOn X U).map q) (sections_zero w)) := by
  let S := sectionsOn X U
  let C := chart hU
  let R := Γ(X, U)
  let T := tilde.functor R
  let e := chartSectionsIso hU
  let η := (tilde.adjunction (R := R)).counit
  let E' (H : X.Modules) (hH : H.IsQuasicoherent) : T.obj (S.obj H) ≅ C.obj H :=
    (T.mapIso (e.app H).symm) ≪≫ asIso (show (tilde (moduleSpecΓFunctor.obj (C.obj H))) ⟶ C.obj H
      from (C.obj H).fromTildeΓ)
  have hn {H K : X.Modules} (hH : H.IsQuasicoherent) (hK : K.IsQuasicoherent) (g : H ⟶ K) :
      T.map (S.map g) ≫ (E' K hK).hom = (E' H hH).hom ≫ C.map g := by
    change T.map (S.map g) ≫ T.map (e.inv.app K) ≫ η.app (C.obj K) =
      (T.map (e.inv.app H) ≫ η.app (C.obj H)) ≫ C.map g
    rw [Category.assoc, ← Functor.map_comp_assoc, e.inv.naturality, Functor.map_comp, Category.assoc]
    exact congrArg (fun t => T.map (e.inv.app H) ≫ t) (η.naturality (C.map g))
  let c := CokernelCofork.ofπ (S.map q) (sections_zero w)
  letI : C.Additive := restrictAdditive hU.fromSpec
  let hc := CokernelCofork.mapIsColimit _ hq C
  have hC : IsColimit (c.map T) :=
    IsCokernel.ofIso _ hc _ (E' D hD).symm (E' E hE).symm (E' F hF).symm
      (by
        change (E' D hD).inv ≫ T.map (S.map f) = C.map f ≫ (E' E hE).inv
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hn hD hE f)
      (by
        change (E' E hE).inv ≫ T.map (S.map q) = C.map q ≫ (E' F hF).inv
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hn hE hF q)
  exact isColimitOfReflects T ((c.isColimitMapCoconeEquiv T).symm hC)

end AffineCokernels

private local instance chartRingInvPair (M : ProjectiveComparison A n) {s : Finset (Index n)}
    (hs : s.Nonempty) :
    RingHomInvPair (M.C.ringEquiv hs).toRingHom (M.C.ringEquiv hs).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (M.C.ringEquiv hs)

private local instance chartRingInvPairSymm (M : ProjectiveComparison A n) {s : Finset (Index n)}
    (hs : s.Nonempty) :
    RingHomInvPair (M.C.ringEquiv hs).symm.toRingHom (M.C.ringEquiv hs).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (M.C.ringEquiv hs)

section ChartCokernels

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)
open private multiplyBySection_apply from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology

private instance sectionsOn_additive (X : Scheme.{u}) (U : X.Opens) :
    (sectionsOn X U).Additive where
  map_add := rfl

private def biproductSections {X : Scheme.{u}} {m : ℕ} (L : Fin m → X.Modules) (U : X.Opens) :
    Γ(biproduct L, U) ≃ₗ[Γ(X, U)] (∀ i, Γ(L i, U)) := by
  let S := sectionsOn X U
  letI : PreservesBiproduct L S := preservesBiproduct_of_preservesProduct S
  let e := S.mapBiproduct L ≪≫ ModuleCat.biproductIsoPi (S.obj ∘ L)
  exact e.toLinearEquiv

private theorem biproductSections_apply {X : Scheme.{u}} {m : ℕ} (L : Fin m → X.Modules)
    (U : X.Opens) (x : Γ(biproduct L, U)) (i : Fin m) :
    biproductSections L U x i = (biproduct.π L i).app U x := by
  let S := sectionsOn X U
  letI : PreservesBiproduct L S := preservesBiproduct_of_preservesProduct S
  let D := S.obj ∘ L
  let p : (ModuleCat.of Γ(X, U) (∀ i, D i)) ⟶ D i := ModuleCat.ofHom (LinearMap.proj i)
  have hp : (ModuleCat.biproductIsoPi D).hom ≫ p = biproduct.π D i := by
    have hp' : (ModuleCat.biproductIsoPi D).inv ≫ biproduct.π D i = p :=
      ModuleCat.biproductIsoPi_inv_comp_π D i
    rw [← hp', Iso.hom_inv_id_assoc]
  have h : (S.mapBiproduct L ≪≫ ModuleCat.biproductIsoPi D).hom ≫ p =
      S.map (biproduct.π L i) := by
    rw [Iso.trans_hom, Category.assoc, hp, Functor.mapBiproduct_hom]
    exact biproduct.lift_π (f := D) (fun j => S.map (biproduct.π L j)) i
  exact congrArg (fun f : S.obj (biproduct L) ⟶ D i => f x) h

variable (M : ProjectiveComparison A n)
variable {m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ}
variable {s : Finset (Index n)} (hs : s.Nonempty)

private def twistSumSections (a : Fin m → ℤ) :
    Γ(TwistSum M.p a, chart M.G s) ≃ₛₗ[(M.C.ringEquiv hs).toRingHom] ChartFree A s a := by
  let e := biproductSections (fun i => modelTwist M.p (a i)) (chart M.G s)
  let l : (∀ i, Γ(modelTwist M.p (a i), chart M.G s)) →ₛₗ[(M.C.ringEquiv hs).toRingHom]
      ChartFree A s a := {
    toFun x i := (M.T.sections (a i) hs).toLinearMap (x i)
    map_add' x y := by funext i; exact map_add (M.T.sections (a i) hs).toLinearMap (x i) (y i)
    map_smul' c x := by funext i; exact (M.T.sections (a i) hs).toLinearMap.map_smulₛₗ c (x i) }
  have hl : Function.Bijective l :=
    (Equiv.piCongrRight (fun i => Equiv.ofBijective _ (M.T.sections (a i) hs).bijective)).bijective
  exact LinearEquiv.ofBijective (l.comp e.toLinearMap) (hl.comp e.bijective)

private theorem twistSumSections_apply (a : Fin m → ℤ)
    (x : Γ(TwistSum M.p a, chart M.G s)) (i : Fin m) :
    twistSumSections M hs a x i = (M.T.sections (a i) hs).toLinearMap
      ((biproduct.π (fun j => modelTwist M.p (a j)) i).app (chart M.G s) x) := by
  change (M.T.sections (a i) hs).toLinearMap
    (biproductSections (fun j => modelTwist M.p (a j)) (chart M.G s) x i) = _
  rw [biproductSections_apply]

private theorem cokernel_twist_convert
    (B : PolynomialMatrix A n a b) (f : TwistSum M.p b ⟶ TwistSum M.p a)
    (v : ∀ i j, GlobalSections M.p (a i - b j))
    (hv : ∀ i j, RepresentsPolynomial M (a i - b j) (B.entry i j) (v i j))
    (hf : ∀ i j, biproduct.ι (fun j => modelTwist M.p (b j)) j ≫ f ≫
      biproduct.π (fun i => modelTwist M.p (a i)) i =
      multiplyBySection M.T (v i j) ≫
        eqToHom (congrArg (modelTwist M.p) (sub_add_cancel (a i) (b j))))
    (x : Γ(TwistSum M.p b, chart M.G s)) :
    twistSumSections M hs a (f.app (chart M.G s) x) =
      chartMatrix B s (twistSumSections M hs b x) := by
  classical
  let U := chart M.G s
  let A' := fun i => modelTwist M.p (a i)
  let B' := fun j => modelTwist M.p (b j)
  have hm (i : Fin m) :
      f ≫ biproduct.π A' i =
        ∑ j, biproduct.π B' j ≫
          (multiplyBySection M.T (v i j) ≫ eqToHom (congrArg (modelTwist M.p) (sub_add_cancel (a i) (b j)))) := by
    conv_lhs => rw [← Category.id_comp (f ≫ biproduct.π A' i), ← biproduct.total (f := B')]
    rw [Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [Category.assoc, hf i j]
  funext i
  apply Subtype.ext
  rw [chartMatrix_apply, twistSumSections_apply]
  change ((M.T.sections (a i) hs).toLinearMap ((f ≫ biproduct.π A' i).app U x)).val = _
  have happ : (f ≫ biproduct.π A' i).app U x =
      ∑ j, (multiplyBySection M.T (v i j) ≫ eqToHom (congrArg (modelTwist M.p)
        (sub_add_cancel (a i) (b j)))).app U ((biproduct.π B' j).app U x) := by
    have h := congrArg (fun f : TwistSum M.p b ⟶ modelTwist M.p (a i) =>
      (sectionsOn (P M.p) U).map f) (hm i)
    rw [Functor.map_sum] at h
    exact (congrArg (fun f : (sectionsOn (P M.p) U).obj (TwistSum M.p b) ⟶
      (sectionsOn (P M.p) U).obj (modelTwist M.p (a i)) => f x) h).trans (by
      simp only [ModuleCat.hom_sum, LinearMap.sum_apply, Functor.map_comp, ConcreteCategory.comp_apply]
      rfl)
  rw [happ, map_sum, Submodule.coe_sum]
  change (∑ j, (((M.T.sections (a i) hs).toLinearMap
      ((multiplyBySection M.T (v i j) ≫ eqToHom (congrArg (modelTwist M.p)
        (sub_add_cancel (a i) (b j)))).app U ((biproduct.π B' j).app U x))).val :
          LaurentPolynomial A (Index n))) = _
  apply Finset.sum_congr rfl
  intro j _
  change ((M.T.sections (a i) hs).toLinearMap
    ((eqToHom (congrArg (modelTwist M.p) (sub_add_cancel (a i) (b j)))).app U
      ((multiplyBySection M.T (v i j)).app U ((biproduct.π B' j).app U x)))).val = _
  rw [cast_twist_coordinates M (sub_add_cancel (a i) (b j)) hs,
    multiplyBySection_apply, M.T.mul, (hv i j).2 s hs, twistSumSections_apply]

variable {F : (P M.p).Modules}
variable (B : PolynomialMatrix A n a b) (f : TwistSum M.p b ⟶ TwistSum M.p a)
variable (q : TwistSum M.p a ⟶ F)

private abbrev localMap (z : Finset (Index n)) :=
  (sectionsOn (P M.p) (chart M.G z)).map f

private def localCokernelIso (w : f ≫ q = 0)
    (hq : IsColimit (CokernelCofork.ofπ q w)) (hD : (TwistSum M.p b).IsQuasicoherent)
    (hE : (TwistSum M.p a).IsQuasicoherent) (hF : F.IsQuasicoherent) :
    (sectionsOn (P M.p) (chart M.G s)).obj F ≅
      ModuleCat.of Γ(P M.p, chart M.G s)
        (moduleQuotient (R := Γ(P M.p, chart M.G s))
          (E := (sectionsOn (P M.p) (chart M.G s)).obj (TwistSum M.p a))
          (LinearMap.range (localMap M f s).hom)) :=
  (affineSections_isCokernel (chart_affine M.C hs) hD hE hF w hq).coconePointUniqueUpToIso
    (ModuleCat.cokernelIsColimit (localMap M f s))

private theorem localCokernelIso_apply (w : f ≫ q = 0)
    (hq : IsColimit (CokernelCofork.ofπ q w)) (hD : (TwistSum M.p b).IsQuasicoherent)
    (hE : (TwistSum M.p a).IsQuasicoherent) (hF : F.IsQuasicoherent)
    (x : Γ(TwistSum M.p a, chart M.G s)) :
    (localCokernelIso M hs f q w hq hD hE hF).hom (q.app (chart M.G s) x) =
      Submodule.Quotient.mk x := by
  have h := (affineSections_isCokernel (chart_affine M.C hs) hD hE hF w hq).comp_coconePointUniqueUpToIso_hom
    (ModuleCat.cokernelIsColimit (localMap M f s))
    WalkingParallelPair.one
  exact congrArg (fun g => g x) h

include hs in
private theorem localCokernel_surjective (w : f ≫ q = 0)
    (hq : IsColimit (CokernelCofork.ofπ q w)) (hD : (TwistSum M.p b).IsQuasicoherent)
    (hE : (TwistSum M.p a).IsQuasicoherent) (hF : F.IsQuasicoherent) :
    Function.Surjective (q.app (chart M.G s)) := by
  let e := localCokernelIso M hs f q w hq hD hE hF
  intro z
  obtain ⟨x, hx⟩ := (LinearMap.range (localMap M f s).hom).mkQ_surjective (e.hom z)
  exact ⟨x, (ConcreteCategory.bijective_of_isIso e.hom).injective
    ((localCokernelIso_apply M hs f q w hq hD hE hF x).trans hx)⟩

private theorem localRange
    (h : ∀ x : Γ(TwistSum M.p b, chart M.G s),
      twistSumSections M hs a (f.app (chart M.G s) x) =
        chartMatrix B s (twistSumSections M hs b x)) :
    (LinearMap.range (localMap M f s).hom).map (twistSumSections M hs a).toLinearMap =
      LinearMap.range (chartMatrix B s) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨twistSumSections M hs b x, (h x).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := (twistSumSections M hs b).surjective z
    exact ⟨(localMap M f s) x, ⟨x, rfl⟩, h x⟩

private local instance ringEquivInvPair {R S : Type u} [CommRing R] [CommRing S]
    (r : R ≃+* S) : RingHomInvPair r.toRingHom r.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv r

private local instance ringEquivInvPairSymm {R S : Type u} [CommRing R] [CommRing S]
    (r : R ≃+* S) : RingHomInvPair r.symm.toRingHom r.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm r

private def compareQuotients {R S V Y W : Type u} [CommRing R] [CommRing S]
    [AddCommGroup V] [AddCommGroup Y] [AddCommGroup W]
    [Module R V] [Module S Y] [Module R W]
    (r : R ≃+* S) (P : Submodule R V) (Q : Submodule S Y)
    (e : V ≃ₛₗ[r.toRingHom] Y) (h : P.map e.toLinearMap = Q)
    (c : W ≃ₗ[R] moduleQuotient P) :
    ChartLinearEquiv r W (moduleQuotient Q) := by
  let d := c.trans (Submodule.Quotient.equiv P Q e h)
  exact ⟨d.toLinearMap, d.bijective⟩

private theorem compareQuotients_apply {R S V Y W : Type u} [CommRing R] [CommRing S]
    [AddCommGroup V] [AddCommGroup Y] [AddCommGroup W]
    [Module R V] [Module S Y] [Module R W]
    (r : R ≃+* S) (P : Submodule R V) (Q : Submodule S Y)
    (e : V ≃ₛₗ[r.toRingHom] Y) (h : P.map e.toLinearMap = Q)
    (c : W ≃ₗ[R] moduleQuotient P) (x : W) (y : V)
    (hy : c x = Submodule.Quotient.mk y) :
    (compareQuotients r P Q e h c).toLinearMap x =
      Submodule.Quotient.mk (e y) := by
  change (Submodule.Quotient.equiv P Q e h) (c x) = _
  rw [hy]
  rfl

set_option backward.isDefEq.respectTransparency true in
private def localComparison (w : f ≫ q = 0)
    (hq : IsColimit (CokernelCofork.ofπ q w)) (hD : (TwistSum M.p b).IsQuasicoherent)
    (hE : (TwistSum M.p a).IsQuasicoherent) (hF : F.IsQuasicoherent)
    (h : ∀ x : Γ(TwistSum M.p b, chart M.G s),
      twistSumSections M hs a (f.app (chart M.G s) x) =
        chartMatrix B s (twistSumSections M hs b x)) :
    ChartLinearEquiv (M.C.ringEquiv hs) (Γ(F, chart M.G s)) (ChartQuotient B s) := by
  let R := Γ(P M.p, chart M.G s)
  let S := RingOn A s
  let V := (sectionsOn (P M.p) (chart M.G s)).obj (TwistSum M.p a)
  let Y := ChartFree A s a
  let W := (sectionsOn (P M.p) (chart M.G s)).obj F
  exact @compareQuotients R S V Y W
    (inferInstanceAs (CommRing R)) (inferInstanceAs (CommRing S))
    (inferInstanceAs (AddCommGroup V)) (inferInstanceAs (AddCommGroup Y))
    (inferInstanceAs (AddCommGroup W))
    (inferInstanceAs (Module R V)) (inferInstanceAs (Module S Y))
    (inferInstanceAs (Module R W))
    (M.C.ringEquiv hs)
    (LinearMap.range (localMap M f s).hom) (LinearMap.range (chartMatrix B s))
    (twistSumSections M hs a) (localRange M hs B f h)
    (localCokernelIso M hs f q w hq hD hE hF).toLinearEquiv

set_option backward.isDefEq.respectTransparency true in
private theorem localComparison_apply (w : f ≫ q = 0)
    (hq : IsColimit (CokernelCofork.ofπ q w)) (hD : (TwistSum M.p b).IsQuasicoherent)
    (hE : (TwistSum M.p a).IsQuasicoherent) (hF : F.IsQuasicoherent)
    (h : ∀ x : Γ(TwistSum M.p b, chart M.G s),
      twistSumSections M hs a (f.app (chart M.G s) x) =
        chartMatrix B s (twistSumSections M hs b x))
    (x : Γ(TwistSum M.p a, chart M.G s)) :
    (localComparison M hs B f q w hq hD hE hF h).toLinearMap (q.app (chart M.G s) x) =
      chartQuotientMap B s (twistSumSections M hs a x) := by
  let R := Γ(P M.p, chart M.G s)
  let S := RingOn A s
  let V := (sectionsOn (P M.p) (chart M.G s)).obj (TwistSum M.p a)
  let Y := ChartFree A s a
  let W := (sectionsOn (P M.p) (chart M.G s)).obj F
  exact @compareQuotients_apply R S V Y W
    (inferInstanceAs (CommRing R)) (inferInstanceAs (CommRing S))
    (inferInstanceAs (AddCommGroup V)) (inferInstanceAs (AddCommGroup Y))
    (inferInstanceAs (AddCommGroup W))
    (inferInstanceAs (Module R V)) (inferInstanceAs (Module S Y))
    (inferInstanceAs (Module R W))
    (M.C.ringEquiv hs) (LinearMap.range (localMap M f s).hom)
    (LinearMap.range (chartMatrix B s)) (twistSumSections M hs a) (localRange M hs B f h)
    (localCokernelIso M hs f q w hq hD hE hF).toLinearEquiv (q.app (chart M.G s) x) x
    (localCokernelIso_apply M hs f q w hq hD hE hF x)

end ChartCokernels

section Presentation

set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

variable {m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ}
variable {s t : Finset (Index n)}

private def chartFreeRestrict (h : s ⊆ t) (a : Fin m → ℤ) :
    ChartFree A s a →+ ChartFree A t a where
  toFun x i := ⟨(x i).val, laurentChartAllowed_mono h (x i).property⟩
  map_zero' := by funext i; rfl
  map_add' x y := by funext i; rfl

private theorem chartFreeRestrict_matrix (h : s ⊆ t) (B : PolynomialMatrix A n a b)
    (x : ChartFree A s b) :
    chartFreeRestrict h a (chartMatrix B s x) = chartMatrix B t (chartFreeRestrict h b x) := by
  funext i
  exact Subtype.ext rfl

private theorem quotient_mk_eq_of_map {R S E G : Type u} [Ring R] [Ring S]
    [AddCommGroup E] [AddCommGroup G] [Module R E] [Module S G]
    (P : Submodule R E) (Q : Submodule S G) (f : E →+ G)
    (h : ∀ x ∈ P, f x ∈ Q) (x y : E)
    (heq : (Submodule.Quotient.mk x : moduleQuotient P) = Submodule.Quotient.mk y) :
    (Submodule.Quotient.mk (f x) : moduleQuotient Q) = Submodule.Quotient.mk (f y) := by
  apply (Submodule.Quotient.eq Q).mpr
  rw [← map_sub]
  exact h _ ((Submodule.Quotient.eq P).mp heq)

private theorem chartFreeRestrict_mem_range (h : s ⊆ t) (B : PolynomialMatrix A n a b)
    (x : ChartFree A s a) (hx : x ∈ LinearMap.range (chartMatrix B s)) :
    chartFreeRestrict h a x ∈ LinearMap.range (chartMatrix B t) := by
  obtain ⟨w, hw⟩ := hx
  refine ⟨chartFreeRestrict h b w, ?_⟩
  exact (chartFreeRestrict_matrix h B w).symm.trans (congrArg (chartFreeRestrict h a) hw)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 400000 in
private theorem chartQuotientMap_eq_restrict (h : s ⊆ t) (B : PolynomialMatrix A n a b)
    (x y : ChartFree A s a) (heq : chartQuotientMap B s x = chartQuotientMap B s y) :
    chartQuotientMap B t (chartFreeRestrict h a x) =
      chartQuotientMap B t (chartFreeRestrict h a y) := by
  have hcomp := @quotient_mk_eq_of_map (RingOn A s) (RingOn A t)
    (ChartFree A s a) (ChartFree A t a)
    (inferInstanceAs (Ring (RingOn A s))) (inferInstanceAs (Ring (RingOn A t)))
    (inferInstanceAs (AddCommGroup (ChartFree A s a))) (inferInstanceAs (AddCommGroup (ChartFree A t a)))
    (inferInstanceAs (Module (RingOn A s) (ChartFree A s a)))
    (inferInstanceAs (Module (RingOn A t) (ChartFree A t a)))
    (LinearMap.range (chartMatrix B s)) (LinearMap.range (chartMatrix B t))
    (chartFreeRestrict h a) (chartFreeRestrict_mem_range h B) x y
  have hout := hcomp heq
  exact hout

private theorem twistSumSections_restrict (M : ProjectiveComparison A n) (h : s ⊆ t)
    (hs : s.Nonempty) (a : Fin m → ℤ) (x : Γ(TwistSum M.p a, chart M.G s)) :
    twistSumSections M (hs.mono h) a (restrictModule (M.C.antitone h) x) =
      chartFreeRestrict h a (twistSumSections M hs a x) := by
  funext i
  apply Subtype.ext
  rw [twistSumSections_apply, ← restrict_app]
  change ((M.T.sections (a i) (hs.mono h)).toLinearMap
    (restrictModule (M.C.antitone h) ((biproduct.π (fun j => modelTwist M.p (a j)) i).app
      (chart M.G s) x))).val = (twistSumSections M hs a x i).val
  rw [M.T.restrict (a i) h hs, twistSumSections_apply]
  rfl

set_option maxHeartbeats 1600000 in
theorem finiteTwistPresentation : PresentationStatement.{u} := by
  classical
  intro A _ n
  obtain ⟨M⟩ := ProjectiveTwistCohomology.projectiveComparison A n
  refine ⟨M, ?_⟩
  intro F hF
  letI := locallyNoetherian M
  obtain ⟨m, a, q, hq, hk, ha⟩ := finiteTwistSurjection_onModel M F hF
  obtain ⟨r, b, p, hp, _, hb⟩ := finiteTwistSurjection_onModel M (kernel q) hk
  let f := p ≫ kernel.ι q
  have hzero : f ≫ q = 0 := by simp [f]
  let hq' : IsColimit (CokernelCofork.ofπ q hzero) :=
    isCokernelEpiComp
      (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι q) (kernel.condition q))
        (kernelIsKernel q)) p rfl
  let entries (i : Fin m) (j : Fin r) : modelTwist M.p (b j) ⟶ modelTwist M.p (a i) :=
    biproduct.ι (fun j => modelTwist M.p (b j)) j ≫ f ≫
      biproduct.π (fun i => modelTwist M.p (a i)) i
  let v (i : Fin m) (j : Fin r) := sectionOfTwistHom M (entries i j)
  have hv (i : Fin m) (j : Fin r) :
      n ≠ 0 ∨ 0 ≤ a i - b j := by
    by_cases hn : n = 0
    · exact Or.inr (by simp [ha hn i, hb hn j])
    · exact Or.inl hn
  choose pol hpol hrep using fun i j => exists_polynomial_section M (hv i j) (v i j)
  let B : PolynomialMatrix A n a b := ⟨pol, hpol⟩
  have hentries (i : Fin m) (j : Fin r) :
      entries i j = multiplyBySection M.T (v i j) ≫
        eqToHom (congrArg (modelTwist M.p) (sub_add_cancel (a i) (b j))) :=
    hom_eq_multiplyBySection M (entries i j)
  have qcD : (TwistSum M.p b).IsQuasicoherent :=
    coherent_isQuasicoherent (biproduct_coherent _
      (fun j => lineBundle_coherent _ (modelTwist_isLineBundle M (b j))))
  have qcE : (TwistSum M.p a).IsQuasicoherent :=
    coherent_isQuasicoherent (biproduct_coherent _
      (fun i => lineBundle_coherent _ (modelTwist_isLineBundle M (a i))))
  have qcF := coherent_isQuasicoherent hF
  let comparison (s : Finset (Index n)) (hs : s.Nonempty) :=
    localComparison M hs B f q hzero hq' qcD qcE qcF
      (cokernel_twist_convert M hs B f v hrep hentries)
  refine ⟨{
    generators := m
    relations := r
    a := a
    b := b
    zero_degrees := fun h => ⟨ha h, hb h⟩
    q := q
    relationMap := f
    zero := hzero
    cokernel := hq'
    B := B
    graded := gradedCokernel B
    finite := PolynomialMatrix.finiteCokernel B
    entrySection := v
    entry_polynomial := hrep
    entry_map := hentries
    localized := localizedPresentation B
    sections := fun {s} hs => comparison s hs
    quotient_on_chart := ?_
    restrict_on_chart := ?_ }⟩
  · intro s hs x
    change (comparison s hs).toLinearMap (q.app (chart M.G s) x) = _
    rw [localComparison_apply]
    congr 1
    funext i
    exact twistSumSections_apply M hs a x i
  · intro s t h hs x y hy
    obtain ⟨z, rfl⟩ := localCokernel_surjective M hs f q hzero hq' qcD qcE qcF x
    change (comparison s hs).toLinearMap (q.app (chart M.G s) z) = chartQuotientMap B s y at hy
    change (comparison t (hs.mono h)).toLinearMap (restrictModule (M.C.antitone h) (q.app (chart M.G s) z)) =
      chartQuotientMap B t (chartFreeRestrict h a y)
    rw [restrict_app, localComparison_apply, twistSumSections_restrict M h hs a z]
    have hrepz : chartQuotientMap B s (twistSumSections M hs a z) =
        chartQuotientMap B s y :=
      (localComparison_apply M hs B f q hzero hq' qcD qcE qcF _ z).symm.trans hy
    exact chartQuotientMap_eq_restrict h B _ _ hrepz
