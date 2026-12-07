import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankStratumDeterminant
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonicalImage
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CanonicalIdealPowerTwist
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalCartierImage
import Mathlib.Algebra.Category.ModuleCat.Products
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.SmoothDimensionStrata
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.SchemeFoundations.SmoothCenterBlowupCanonical
open Specs.SchemeFoundations.SmoothCenterBlowupStrata (blowupOpen)
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.DivisorSpecs

namespace SchemeFoundations.SmoothCenterBlowupCanonicalAssembly

open Specs.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly hiding canonicalForms

universe u
variable {X Y S : Scheme.{u}}

abbrev canonicalForms {X S : Scheme.{u}} (s : X ⟶ S) : X.Modules :=
  Specs.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly.canonicalForms s

private lemma isIso_of_app_bijective {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ W : X.Opens, Function.Bijective (f.app W)) : IsIso f := by
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    (fun W ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (h W))

private lemma preimage_other_stratum (s : X ⟶ S) [Smooth s] {d e : ℕ} (h : d ≠ e)
    (W : X.Opens) (hW : W ≤ dimensionStratum s d) :
    (dimensionStratum s e).ι ⁻¹ᵁ W = ⊥ := by
  have hd := (SchemeFoundations.SmoothDimensionStrata.strataCover s).2 h
  apply bot_unique
  intro w hw
  have hd' := disjoint_iff.mp hd
  have hm : w.1 ∈ dimensionStratum s d ⊓ dimensionStratum s e := ⟨hW hw, w.2⟩
  rw [hd'] at hm
  exact hm.elim

set_option backward.isDefEq.respectTransparency false in
private lemma strataProjection_bijective (s : X ⟶ S) [Smooth s] (d : ℕ)
    (W : X.Opens) (hW : W ≤ dimensionStratum s d) :
    Function.Bijective ((toStratum s d).app W) := by
  classical
  let Z (j : ℕ) := (Scheme.Modules.pushforward (dimensionStratum s j).ι).obj
    (relativeDifferentialForms ((dimensionStratum s j).ι ≫ s) j)
  let F := SheafOfModules.evaluation X.ringCatSheaf (op W)
  let e := PreservesProduct.iso F Z ≪≫ ModuleCat.piIsoPi (fun j ↦ F.obj (Z j))
  have he (a : Γ(canonicalForms s, W)) :
      (toStratum s d).app W a = e.hom a d := by
    have he' := congrArg (fun f : F.obj (∏ᶜ Z) ⟶ F.obj (Z d) ↦ f a)
      (piComparison_comp_π F Z d)
    change (piComparison F Z ≫ Pi.π _ d) a = _ at he'
    change _ = (piComparison F Z ≫ (ModuleCat.piIsoPi (fun j ↦ F.obj (Z j))).hom ≫
      ModuleCat.ofHom (LinearMap.proj d)) a
    rw [ModuleCat.piIsoPi_hom_ker_subtype, he']
    rfl
  have hsub (j : ℕ) (hj : d ≠ j) : Subsingleton (F.obj (Z j)) := by
    let T := dimensionStratum s j
    let M := relativeDifferentialForms (T.ι ≫ s) j
    change Subsingleton Γ(M, T.ι ⁻¹ᵁ W)
    rw [preimage_other_stratum s hj W hW]
    exact Module.subsingleton Γ(T.toScheme, ⊥) Γ(M, ⊥)
  constructor
  · intro a b hab
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    funext j
    by_cases hj : d = j
    · subst j
      simpa only [he] using hab
    · exact (hsub j hj).elim _ _
  · intro b
    let v (j : ℕ) : F.obj (Z j) := if h : d = j then h ▸ b else 0
    refine ⟨e.inv v, ?_⟩
    rw [he]
    have hv : e.hom (e.inv v) = v := by
      change (e.inv ≫ e.hom) v = v
      simp
    rw [hv]
    simp [v]

set_option backward.isDefEq.respectTransparency false in
private lemma stratumComparison_isIso (s : X ⟶ S) [Smooth s] (d : ℕ) :
    IsIso (stratumComparison s d) := by
  apply isIso_of_app_bijective
  intro W
  let j := (dimensionStratum s d).ι
  have h := strataProjection_bijective s d (j ''ᵁ W) ((dimensionStratum s d).ι_image_le W)
  have h' : Function.Bijective (((Scheme.Modules.restrictFunctor j).map
      (toStratum s d)).app W) := h
  haveI : IsIso ((Scheme.Modules.restrictAdjunction j).counit.app
      (relativeDifferentialForms (j ≫ s) d)) := inferInstance
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictAdjunction j).counit.app
      (relativeDifferentialForms (j ≫ s) d)).app W)).comp h'

open private smoothCanonicalLine from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical

private theorem forms_isLineBundle (s : X ⟶ S) [Smooth s] :
    IsLineBundle (canonicalForms s) := by
  intro x
  let d := dimensionRank s x
  let U := dimensionStratum s d
  have h := SchemeFoundations.SmoothDimensionStrata.strata s d
  have hx : x ∈ U := by
    change x ∈ (U : Set X)
    rw [h.1]
    rfl
  let e := @asIso _ _ _ _ (stratumComparison s d) (stratumComparison_isIso s d)
  obtain ⟨W, hW, ⟨b⟩⟩ := smoothCanonicalLine (U.ι ≫ s) d h.2.2 ⟨x, hx⟩
  let V := U.ι ''ᵁ W
  let a := U.ι.isoImage W
  have hw : x ∈ V := ⟨⟨x, hx⟩, hW, rfl⟩
  refine ⟨V, hw, ⟨?_⟩⟩
  let j := a.inv ≫ W.ι
  letI : IsOpenImmersion j := IsOpenImmersion.comp _ _
  have hj : j ≫ U.ι = V.ι := U.ι.isoImage_inv_ι W
  exact ((Scheme.Modules.restrictFunctorCongr hj).app (canonicalForms s)).symm ≪≫
    (Scheme.Modules.restrictFunctorComp j U.ι).app _ ≪≫
    (Scheme.Modules.restrictFunctor j).mapIso e ≪≫
    (Scheme.Modules.restrictFunctorComp a.inv W.ι).app _ ≪≫
    (Scheme.Modules.restrictFunctor a.inv).mapIso b ≪≫
    Scheme.Modules.restrictUnitIso a.inv


section RationalDivisor

open private frameStalkEquiv germ_restrict germ_smul isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private lemma generic_mem [IsIntegral X] {U : X.Opens} (h : (U : Set X).Nonempty) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

private lemma exists_localFrame {M : X.Modules} (hM : IsLineBundle M) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : Γ(M, U)), IsIso (sectionMap m) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hM x
  let b := SchemeFoundations.LineBundles.sectionEquiv M U
  refine ⟨U, hx, b.symm e.inv, ?_⟩
  change IsIso (b (b.symm e.inv))
  rw [Equiv.apply_symm_apply]
  infer_instance

private lemma exists_rationalCoefficient [IsIntegral X] {M : X.Modules}
    {U : X.Opens} (hη : genericPoint X ∈ U) (m : Γ(M, U)) (hm : IsIso (sectionMap m))
    (τ : RationalSection M) (hτ : τ ≠ 0) :
    ∃ a : X.functionFieldˣ, τ = (a : X.functionField) • germ (genericPoint X) hη m := by
  let e := frameStalkEquiv m hm (genericPoint X) hη
  obtain ⟨a, ha⟩ := e.surjective τ
  have ha' : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact hτ ha.symm
  exact ⟨Units.mk0 a ha', ha.symm⟩

private lemma coefficient_unique [IsIntegral X] {M : X.Modules} {U : X.Opens}
    (hη : genericPoint X ∈ U) (m : Γ(M, U)) (hm : IsIso (sectionMap m))
    {a b : X.functionField}
    (h : a • germ (genericPoint X) hη m = b • germ (genericPoint X) hη m) : a = b :=
  (frameStalkEquiv m hm (genericPoint X) hη).injective h

set_option backward.isDefEq.respectTransparency false in
private lemma frameCoefficients_agree [IsIntegral X] {M : X.Modules}
    {U V : X.Opens} (m : Γ(M, U)) (n : Γ(M, V))
    (hm : IsIso (sectionMap m)) (hn : IsIso (sectionMap n))
    (x : X) (hxU : x ∈ U) (hxV : x ∈ V)
    (hηU : genericPoint X ∈ U) (hηV : genericPoint X ∈ V)
    (a b : X.functionFieldˣ)
    (hab : (a : X.functionField) • germ (genericPoint X) hηU m =
      (b : X.functionField) • germ (genericPoint X) hηV n) :
    equationClass x a = equationClass x b := by
  let W := U ⊓ V
  let hW : x ∈ W := ⟨hxU, hxV⟩
  let hηW : genericPoint X ∈ W := ⟨hηU, hηV⟩
  let j : W ⟶ U := homOfLE inf_le_left
  let l : W ⟶ V := homOfLE inf_le_right
  let m' := restrictSection j m
  let n' := restrictSection l n
  have hm' := (isIso_sectionMap_iff m).mp hm W inf_le_left
  have hn' := (isIso_sectionMap_iff n).mp hn W inf_le_right
  obtain ⟨r, hr⟩ := hn'.surjective m'
  obtain ⟨s, hs⟩ := hm'.surjective n'
  have hr' : r • n' = m' := hr
  have hs' : s • m' = n' := hs
  have hrs : r * s = 1 := hm'.injective (show (r * s) • m' = (1 : Γ(X, W)) • m' by
    rw [mul_smul, hs', hr', one_smul])
  let v : Γ(X, W)ˣ := ⟨r, s, hrs, (mul_comm s r).trans hrs⟩
  let w := Units.map (X.presheaf.germ W x hW).hom.toMonoidHom v
  let wK := Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom w
  apply (QuotientGroup.mk'_eq_mk' (N := localUnits X x)).mpr
  refine ⟨wK, ⟨w, rfl⟩, ?_⟩
  apply Units.ext
  letI : Nonempty W := ⟨⟨x, hW⟩⟩
  change (a : X.functionField) *
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hW r) =
      (b : X.functionField)
  rw [X.algebraMap_germ_eq_germToFunctionField hW r]
  apply coefficient_unique hηV n hn
  have hg : germ (genericPoint X) hηU m =
      X.germToFunctionField W r • germ (genericPoint X) hηV n := by
    rw [← germ_restrict m j (genericPoint X) hηW,
      ← germ_restrict n l (genericPoint X) hηW]
    change germ (genericPoint X) hηW m' = _ • germ (genericPoint X) hηW n'
    rw [← hr', germ_smul]
  rw [hg, ← mul_smul] at hab
  exact hab

set_option backward.isDefEq.respectTransparency false in
private lemma divisor_exists [IsIntegral X] {M : X.Modules} (hM : IsLineBundle M)
    (τ : RationalSection M) (hτ : τ ≠ 0) : ∃ D, IsDivisorOf τ D := by
  classical
  choose U hx m hm using exists_localFrame hM
  let hη (x : X) : genericPoint X ∈ U x := generic_mem ⟨x, hx x⟩
  choose a ha using fun x ↦ exists_rationalCoefficient (hη x) (m x) (hm x) τ hτ
  let D : CartierDiv X := Additive.ofMul
    ⟨fun x ↦ equationClass x.1 (a x.1), fun x ↦ by
      refine ⟨U x.1, hx x.1, homOfLE le_top, a x.1, fun y ↦ ?_⟩
      exact frameCoefficients_agree (m y.1) (m x.1) (hm y.1) (hm x.1)
        y.1 (hx y.1) y.2 (hη y.1) (hη x.1) (a y.1) (a x.1)
        ((ha y.1).symm.trans (ha x.1))⟩
  refine ⟨D, fun V hηV n hn ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_rationalCoefficient hηV n hn τ hτ
  refine ⟨b, hb, fun y ↦ ?_⟩
  exact frameCoefficients_agree (m y.1) n (hm y.1) hn y.1 (hx y.1) y.2
    (hη y.1) hηV (a y.1) b ((ha y.1).symm.trans hb)

private lemma divisor_unique [IsIntegral X] {M : X.Modules} (hM : IsLineBundle M)
    {τ : RationalSection M} {D D' : CartierDiv X}
    (hD : IsDivisorOf τ D) (hD' : IsDivisorOf τ D') : D = D' := by
  apply Additive.toMul.injective
  apply Subtype.ext
  funext x
  obtain ⟨U, hx, m, hm⟩ := exists_localFrame hM x.1
  let hη := generic_mem (U := U) ⟨x.1, hx⟩
  obtain ⟨a, ha, hE⟩ := hD U hη m hm
  obtain ⟨b, hb, hE'⟩ := hD' U hη m hm
  have hab : a = b := Units.ext (coefficient_unique hη m hm (ha.symm.trans hb))
  exact (hE ⟨x.1, hx⟩).trans (hab ▸ (hE' ⟨x.1, hx⟩).symm)

private lemma divisor_smul [IsIntegral X] {M : X.Modules}
    {τ : RationalSection M} {D : CartierDiv X} (hD : IsDivisorOf τ D)
    (a : X.functionFieldˣ) :
    IsDivisorOf ((a : X.functionField) • τ)
      (D + principalCartierHom X (Additive.ofMul a)) := by
  intro U hη m hm
  obtain ⟨b, hb, hE⟩ := hD U hη m hm
  refine ⟨b * a, ?_, fun x ↦ ?_⟩
  · rw [hb, Units.val_mul, mul_comm, mul_smul]
  · change D.toMul.val ⟨x.1, trivial⟩ * equationClass x.1 a = equationClass x.1 (b * a)
    rw [hE x, map_mul]

/-- A rational section of a line defines a Cartier divisor. Scaling the
section changes the divisor by the corresponding principal divisor. -/
theorem rationalDivisor : rationalDivisorType.{u} := by
  intro X _ M hM
  refine ⟨fun τ hτ ↦ ?_, fun τ a D D' hD hD' ↦ ?_⟩
  · obtain ⟨D, hD⟩ := divisor_exists hM τ hτ
    exact ⟨D, hD, fun D' hD' ↦ divisor_unique hM hD' hD⟩
  · exact divisor_unique hM hD' (divisor_smul hD a)

end RationalDivisor


section OpenDeterminant

open private affineDifferentialFrame isIso_sectionMap_wedgeFrame
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical
open private pullback_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private isIso_sectionMap_iff isIso_of_locally_app
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private lemma standardSmooth_differentialFrame {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n R A] :
    ∃ (b : Module.Basis (Fin n) A Ω[A⁄R]) (z : Fin n → A),
      ∀ j, b j = KaehlerDifferential.D R A (z j) := by
  classical
  obtain ⟨ι, σ, _, _, P, hP⟩ := ‹Algebra.IsStandardSmoothOfRelativeDimension n R A›.out
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let J := ((Set.range P.map)ᶜ : Set ι)
  have hcard : Fintype.card J = n := by
    rw [← hP]
    simp only [J, Fintype.card_compl_set, Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
      Set.card_range_of_injective P.map_inj]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨P.basisKaehler.reindex e, fun j ↦ P.val (e.symm j),
    fun j ↦ by rw [Module.Basis.reindex_apply, P.basisKaehler_apply]⟩

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private lemma differentialWedge_isFrame (s : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U ≤ s ⁻¹ᵁ V) {n : ℕ}
    (x : Fin n → Γ(X, U))
    (b : Module.Basis (Fin n) Γ(X, U) (CommRingCat.KaehlerDifferential (s.appLE V U h)))
    (hb : ∀ j, b j = CommRingCat.KaehlerDifferential.d (f := s.appLE V U h) (x j)) :
    IsIso (sectionMap (M := relativeDifferentialForms s n) (U := U)
      (exteriorProduct (relativeDifferentials s) n U
      (fun j ↦ (relativeDifferential s).d (x j)))) := by
  obtain ⟨a, ha⟩ := affineDifferentialFrame s U V hU hV h b
  obtain ⟨c, hc⟩ := SchemeFoundations.exteriorPower_hasDeterminantFrame _ _ _ a
  let T := Over.mk (𝟙 U)
  have he : c.basis T 0 = exteriorProduct (relativeDifferentials s) n U
      (fun j ↦ (relativeDifferential s).d (x j)) := by
    refine (hc T).trans ?_
    apply congrArg (exteriorProduct (relativeDifferentials s) n U)
    funext j
    exact (ha x hb T j).trans (congrArg (relativeDifferential s).d (by simp [T]))
  exact he ▸ isIso_sectionMap_wedgeFrame c

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_app_of_frames {M N : X.Modules} (g : M ⟶ N)
    {V : X.Opens} (m : Γ(M, V)) (n : Γ(N, V))
    (hm : IsIso (sectionMap m)) (hn : IsIso (sectionMap n))
    (he : g.app V m = n) (W : X.Opens) (hWV : W ≤ V) :
    IsIso (g.app W) := by
  let j : W ⟶ V := homOfLE hWV
  have hr : g.app W (restrictSection j m) = restrictSection j n := by
    change g.app W (M.presheaf.map j.op m) = N.presheaf.map j.op n
    rw [← he]
    exact congrArg (fun f : M.presheaf.obj (op V) ⟶ N.presheaf.obj (op W) ↦ f m)
      (g.mapPresheaf.naturality j.op)
  have heq : (fun r : Γ(X, W) ↦ r • restrictSection j n) =
      (g.app W) ∘ (fun r : Γ(X, W) ↦ r • restrictSection j m) := by
    funext r
    exact ((g.app_smul r (restrictSection j m)).trans (congrArg (r • ·) hr)).symm
  have hs := (isIso_sectionMap_iff m).mp hm W hWV
  have ht := (isIso_sectionMap_iff n).mp hn W hWV
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ((hs.of_comp_iff _).mp (heq ▸ ht))

set_option backward.isDefEq.respectTransparency false in
private lemma image_app_isIso (j : Y ⟶ X) [IsOpenImmersion j] (W : Y.Opens) :
    IsIso (j.app (j ''ᵁ W)) := by
  let ψ := Y.presheaf.map (eqToHom (j.preimage_image_eq W).symm).op
  have h : IsIso (j.app (j ''ᵁ W) ≫ ψ) := by
    rw [← j.appIso_hom]
    infer_instance
  exact (isIso_comp_right_iff _ ψ).mp h

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem determinant_isIso_openImmersion (s : X ⟶ S) (j : Y ⟶ X)
    [IsOpenImmersion j] (n : ℕ) [SmoothOfRelativeDimension n (j ≫ s)]
    (δ : (Scheme.Modules.pullback j).obj (relativeDifferentialForms s n) ⟶
      relativeDifferentialForms (j ≫ s) n)
    (hδ : IsDeterminantPullback s j n δ) : IsIso δ := by
  apply isIso_of_locally_app δ
  intro y
  obtain ⟨T, hT, W, hW, hy, hWT, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := j ≫ s) y
  let U := j ''ᵁ W
  let V := j ⁻¹ᵁ U
  have hVW : V = W := j.preimage_image_eq W
  have hyV : y ∈ V := hVW.symm ▸ hy
  have hV : IsAffineOpen V := hVW.symm ▸ hW
  have hU : IsAffineOpen U := hW.image_of_isOpenImmersion j
  have hUT : U ≤ s ⁻¹ᵁ T := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact hWT hz
  have hVT : V ≤ (j ≫ s) ⁻¹ᵁ T := fun z hz ↦ hUT hz
  have hstd' : ((j ≫ s).appLE T V hVT).hom.IsStandardSmoothOfRelativeDimension n := by
    have htrans (L : Y.Opens) (e : L = W) (hL : L ≤ (j ≫ s) ⁻¹ᵁ T) :
        ((j ≫ s).appLE T L hL).hom.IsStandardSmoothOfRelativeDimension n := by
      subst L
      exact hstd
    exact htrans V hVW hVT
  let p := s.appLE T U hUT
  let q := j.app U
  let p' := (j ≫ s).appLE T V hVT
  have hp : p ≫ q = p' := by
    exact (congrArg (p ≫ ·) (j.app_eq_appLE (U := U))).trans
      (Scheme.Hom.appLE_comp_appLE j s T U V hUT le_rfl)
  letI : IsIso q := image_app_isIso j W
  let a := (asIso q).commRingCatIsoToRingEquiv
  have hp₀ : p.hom.IsStandardSmoothOfRelativeDimension n := by
    have h := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).left
      p'.hom a.symm hstd'
    convert h using 1
    ext r
    have hpᵣ := congrArg (fun t : Γ(S, T) ⟶ Γ(Y, V) ↦ t r) hp
    change p r = a.symm (p' r)
    rw [← hpᵣ]
    exact (a.symm_apply_apply (p r)).symm
  let R := Γ(S, T)
  let A := Γ(X, U)
  let D := Γ(Y, V)
  letI : Algebra R A := p.hom.toAlgebra
  letI : Algebra R D := p'.hom.toAlgebra
  letI : Algebra A D := q.hom.toAlgebra
  letI : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hp).symm
  letI : Algebra.IsStandardSmoothOfRelativeDimension n R A := hp₀
  letI : Algebra.Etale A D := RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso q)
  obtain ⟨b, x, hb⟩ := standardSmooth_differentialFrame (R := R) (A := A) n
  let b' := (b.baseChange D).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A D)
  have hb' (i : Fin n) : b' i = KaehlerDifferential.D R D (q (x i)) := by
    dsimp only [b']
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  let m : Γ(relativeDifferentialForms s n, U) := exteriorProduct (relativeDifferentials s) n U
    (fun i ↦ (relativeDifferential s).d (x i))
  let m' : Γ(relativeDifferentialForms (j ≫ s) n, V) :=
    exteriorProduct (relativeDifferentials (j ≫ s)) n V
    (fun i ↦ (relativeDifferential (j ≫ s)).d (q (x i)))
  have hm : IsIso (sectionMap m) := differentialWedge_isFrame s U T hU hT hUT x b hb
  have hm' : IsIso (sectionMap m') :=
    differentialWedge_isFrame (j ≫ s) V T hV hT hVT (q ∘ x) b' hb'
  let v := pullSection j (relativeDifferentialForms s n) U m
  exact ⟨V, hyV, isIso_app_of_frames δ v m' (pullback_frame j m hm) hm' (hδ U x)⟩

/-- Gluing across the disjoint open rank strata gives a line bundle. -/
theorem canonicalLine : canonicalLineType.{u} := by
  intro X S s _
  refine ⟨forms_isLineBundle s, fun d ↦ ⟨stratumComparison_isIso s d, ?_⟩, ?_⟩
  · let j := (dimensionStratum s d).ι
    haveI : SmoothOfRelativeDimension d (j ≫ s) :=
      (SchemeFoundations.SmoothDimensionStrata.strata s d).2.2
    obtain ⟨β, hβ⟩ := SchemeFoundations.SmoothCenterBlowupCanonical.exists_determinantPullback s j d
    exact ⟨β, determinant_isIso_openImmersion s j d β hβ, hβ⟩
  · exact ⟨SchemeFoundations.exteriorPowerZeroIso _⟩

end OpenDeterminant


section CanonicalWedge

open private adjoint_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence
open private restrictPullbackSection_hom isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private lemma stratumPullSection_bijective (s : X ⟶ S) (d : ℕ) (M : X.Modules)
    (W : X.Opens) (hW : W ≤ dimensionStratum s d) :
    Function.Bijective (pullSection (dimensionStratum s d).ι M W) := by
  let j := (dimensionStratum s d).ι
  have he : j ''ᵁ (j ⁻¹ᵁ W) = W := by
    rw [j.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hW]
  let q := M.presheaf.map (eqToHom he).op
  let f := ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M).app (j ⁻¹ᵁ W)
  have h : (fun v ↦ f (q v)) = pullSection j M W :=
    funext (restrictPullbackSection_hom j M W)
  rw [← h]
  exact (ConcreteCategory.bijective_of_isIso f).comp
    (ConcreteCategory.bijective_of_isIso q)

set_option backward.isDefEq.respectTransparency false in
private lemma canonicalWedge_isFrame (s : X ⟶ S) [Smooth s] (d : ℕ)
    (U : X.Opens) (hU : U ≤ dimensionStratum s d) (x : Fin d → Γ(X, U))
    (m : Γ(canonicalForms s, U)) (hm : IsCanonicalWedge s d U x m)
    (hx : IsIso (sectionMap (M := relativeDifferentialForms s d) (U := U)
      (exteriorProduct (relativeDifferentials s) d U
      (fun j ↦ (relativeDifferential s).d (x j))))) : IsIso (sectionMap m) := by
  let j := (dimensionStratum s d).ι
  let M := relativeDifferentialForms s d
  obtain ⟨β, hβ, hFormula⟩ := (canonicalLine s).2.1 d |>.2
  letI := hβ
  let b := (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ β
  let w : Γ(M, U) := exteriorProduct (relativeDifferentials s) d U
    (fun j ↦ (relativeDifferential s).d (x j))
  have hw : b.app U w = (toStratum s d).app U m := by
    exact (adjoint_app j β U w).trans ((hFormula U x).trans hm.symm)
  apply (isIso_sectionMap_iff m).mpr
  intro W hW
  let l : W ⟶ U := homOfLE hW
  have hEq : b.app W (restrictSection l w) = (toStratum s d).app W (restrictSection l m) := by
    change b.app W (M.presheaf.map l.op w) =
      (toStratum s d).app W ((canonicalForms s).presheaf.map l.op m)
    let r := ((Opens.map j.base).map l).op
    have hbW : b.app W (M.presheaf.map l.op w) = _ :=
      congrArg (fun f : Γ(M, U) ⟶ Γ(relativeDifferentialForms (j ≫ s) d, j ⁻¹ᵁ W) ↦ f w)
        (b.mapPresheaf.naturality l.op)
    have hpW : (toStratum s d).app W ((canonicalForms s).presheaf.map l.op m) = _ :=
      congrArg (fun f : Γ(canonicalForms s, U) ⟶
        Γ(relativeDifferentialForms (j ≫ s) d, j ⁻¹ᵁ W) ↦ f m)
        ((toStratum s d).mapPresheaf.naturality l.op)
    exact hbW.trans ((congrArg ((relativeDifferentialForms (j ≫ s) d).presheaf.map r) hw).trans hpW.symm)
  have hB : Function.Bijective (b.app W) := by
    have h : (fun v : Γ(M, W) ↦ b.app W v) =
        (fun v : Γ(M, W) ↦ β.app (j ⁻¹ᵁ W) (pullSection j M W v)) :=
      funext (adjoint_app j β W)
    have hβW := ConcreteCategory.bijective_of_isIso (β.app (j ⁻¹ᵁ W))
    change Function.Bijective (fun v : Γ(M, W) ↦ b.app W v)
    rw [h]
    exact hβW.comp (stratumPullSection_bijective s d M W (hW.trans hU))
  have hA := strataProjection_bijective s d W (hW.trans hU)
  apply (hA.of_comp_iff' _).mp
  have he : (fun r : Γ(X, W) ↦ (toStratum s d).app W (r • restrictSection l m)) =
      fun r ↦ b.app W (r • restrictSection l w) := by
    funext r
    rw [(toStratum s d).app_smul, b.app_smul, hEq]
  rw [Function.comp_def, he]
  exact hB.comp ((isIso_sectionMap_iff w).mp hx W hW)

end CanonicalWedge


section PureDimension

open private adjoint_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence

set_option backward.isDefEq.respectTransparency false in
/-- In pure relative dimension the canonical line is the usual top exterior power. -/
theorem canonicalForms_pureDimension : canonicalFormsPureDimensionType.{u} := by
  intro X S s d _
  letI : Smooth s := SmoothOfRelativeDimension.smooth d s
  have hU (U : X.Opens) : U ≤ dimensionStratum s d := by
    intro x hx
    change x ∈ (dimensionStratum s d : Set X)
    rw [(SmoothDimensionStrata.strata s d).1]
    exact SmoothDimensionStrata.rankOfRelativeDimension s d x
  let M := Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentialForms s d
  let j := (dimensionStratum s d).ι
  obtain ⟨β, hβ, hFormula⟩ := (canonicalLine s).2.1 d |>.2
  letI := hβ
  let b := (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ β
  haveI : IsIso b := by
    apply isIso_of_app_bijective
    intro U
    have h : (fun v : Γ(M, U) ↦ b.app U v) =
        fun v ↦ β.app (j ⁻¹ᵁ U) (pullSection j M U v) :=
      funext (adjoint_app j β U)
    change Function.Bijective (fun v ↦ b.app U v)
    rw [h]
    exact (ConcreteCategory.bijective_of_isIso (β.app (j ⁻¹ᵁ U))).comp
      (stratumPullSection_bijective s d M U (hU U))
  haveI : IsIso (toStratum s d) :=
    isIso_of_app_bijective _ (fun U ↦ strataProjection_bijective s d U (hU U))
  let e : canonicalForms s ≅ M := asIso (toStratum s d) ≪≫ (asIso b).symm
  refine ⟨e, ?_⟩
  intro U x
  have he : e.inv ≫ toStratum s d = b := by simp [e]
  let w : Γ(M, U) := exteriorProduct
    (Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentials s) d U
    (fun j ↦ (Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferential s).d (x j))
  change (e.inv ≫ toStratum s d).app U w = _
  rw [he]
  exact (adjoint_app j β U _).trans (hFormula U x)

end PureDimension

set_option backward.isDefEq.respectTransparency false in
private theorem exists_gluedDeterminant (s : X ⟶ S) (f : Y ⟶ X) [Smooth s] [Smooth (f ≫ s)]
    (hRank : ∀ y, dimensionRank (f ≫ s) y = dimensionRank s (f y)) :
    ∃ δ : (Scheme.Modules.pullback f).obj (canonicalForms s) ⟶ canonicalForms (f ≫ s),
      ∀ (d : ℕ) (U : X.Opens) (_ : U ≤ dimensionStratum s d) (x : Fin d → Γ(X, U)),
        ∃ m : Γ(canonicalForms s, U), IsCanonicalWedge s d U x m ∧
          IsCanonicalWedge (f ≫ s) d (f ⁻¹ᵁ U) (fun i ↦ f.app U (x i))
            (δ.app (f ⁻¹ᵁ U) (pullSection f (canonicalForms s) U m)) := by
  obtain ⟨δ, hδ⟩ := SchemeFoundations.RankStratumDeterminant.exists_rankStratumDeterminant
    s f hRank (canonicalForms s) (toStratum s)
  refine ⟨δ, fun d U hU x ↦ ?_⟩
  let l := (dimensionStratum s d).ι
  let w := exteriorProduct (relativeDifferentials (l ≫ s)) d (l ⁻¹ᵁ U)
    (fun i ↦ (relativeDifferential (l ≫ s)).d (l.app U (x i)))
  obtain ⟨m, hm⟩ := (strataProjection_bijective s d U hU).surjective w
  refine ⟨m, hm, ?_⟩
  have hw := hδ d U hU x m hm
  change (δ ≫ toStratum (f ≫ s) d).app (f ⁻¹ᵁ U)
    (pullSection f (canonicalForms s) U m) = _ at hw
  unfold IsCanonicalWedge
  dsimp only
  rw [Scheme.Modules.Hom.comp_app] at hw
  exact hw


section LocalImage

open Specs.SchemeFoundations.SmoothCenterBlowupCanonicalImage
open private DeterminantFrame DeterminantFrame.mk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical

set_option backward.isDefEq.respectTransparency false in
private lemma canonicalFrameComparison (s : X ⟶ S) [Smooth s] :
    IsFrameComparison s (canonicalForms s) (toStratum s) := by
  intro d U hU
  refine ⟨strataProjection_bijective s d U hU, ?_⟩
  intro x m hm hx
  exact canonicalWedge_isFrame s d U hU x m hm hx

set_option backward.isDefEq.respectTransparency false in
private lemma canonicalLocalFrames {k : Type u} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)]
    (c : ℕ) (hc : 0 < c) (hcodim : ConstantCodimension (i I) c)
    (δ : (Scheme.Modules.pullback (π I)).obj (canonicalForms s) ⟶
      canonicalForms (π I ≫ s))
    (hδ : ∀ (d : ℕ) (U : X.Opens) (_ : U ≤ dimensionStratum s d)
      (x : Fin d → Γ(X, U)),
      ∃ m : Γ(canonicalForms s, U), IsCanonicalWedge s d U x m ∧
        IsCanonicalWedge (π I ≫ s) d (π I ⁻¹ᵁ U) (fun a ↦ (π I).app U (x a))
          (δ.app (π I ⁻¹ᵁ U) (pullSection (π I) (canonicalForms s) U m))) :
    ∀ y : B I, ∃ V : (B I).affineOpens, y ∈ V.1 ∧
      Nonempty (DeterminantFrame δ (exceptionalIdeal I) (c - 1) V) := by
  letI : Smooth (π I ≫ s) := (SmoothCenterBlowupStrata.smoothStrata s I c hc hcodim).1
  intro y
  obtain ⟨V, hy, a, m, n, ha, he, hm, hn, h⟩ :=
    SmoothCenterBlowupCanonicalImage.localDeterminantFrames.{u} s I c hc hcodim
      _ _ (toStratum s) (toStratum (π I ≫ s)) δ
      (canonicalFrameComparison s) (canonicalFrameComparison (π I ≫ s)) hδ y
  exact ⟨V, hy, ⟨DeterminantFrame.mk a ha he m n hm hn h⟩⟩

end LocalImage

section Factorization

open private DeterminantFrame determinantFrame_restrict determinantFrame_image image_idealPowerAction
  locallyInjective range_le_of_locally isoOfSameImage affineRange_of_local
  lineBundle_quasicoherent idealPowerAction
  idealPowerAction_section idealInclusion idealInclusion_section idealPowerSection
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical

set_option backward.isDefEq.respectTransparency false in
private lemma idealPowerAction_characterization (I : X.IdealSheafData)
    (n : ℕ) (N : X.Modules) :
    IsPowerInclusion I n N (idealPowerAction I n N) := by
  intro U a m
  have hp : powerSection (idealSection I U a) n = idealPowerSection (idealSection I U a) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [powerSection, idealPowerSection, ih]
  rw [hp, idealPowerAction_section, idealInclusion_section]

set_option backward.isDefEq.respectTransparency false in
private lemma sameImage_comp {M N L : X.Modules} (f : M ⟶ L) (g : N ⟶ L)
    (hf : ∀ U : X.Opens, Function.Injective (f.app U))
    (hg : ∀ U : X.Opens, Function.Injective (g.app U))
    (h : ∀ U : X.Opens, LinearMap.range (onSections f U) = LinearMap.range (onSections g U)) :
    (isoOfSameImage f g hf hg h).hom ≫ g = f := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  let e := LinearEquiv.ofInjective (onSections g U) (hg U)
  let t := (LinearEquiv.ofEq _ _ (h U)) (LinearEquiv.ofInjective (onSections f U) (hf U) m)
  change ((e (e.symm t)).val : Γ(L, U)) = t.val
  rw [e.apply_symm_apply]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem assembleDeterminantImage {I : X.IdealSheafData} {n : ℕ} {M N : X.Modules}
    (f : M ⟶ N) (hM : IsLineBundle M) (hN : IsLineBundle N)
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Nonempty (DeterminantFrame f I n U)) :
    Mono f ∧
    (∀ U : X.affineOpens, LinearMap.range (onSections f U.1) =
      (I.ideal U ^ n) • (⊤ : Submodule Γ(X, U.1) Γ(N, U.1))) ∧
    Mono (idealPowerAction I n N) ∧
    ∃ E : M ≅ tensor (tensorPower (idealModule I) n) N,
      E.hom ≫ idealPowerAction I n N = f := by
  let μ := idealPowerAction I n N
  have hloc (W : X.Opens) (x : X) (hx : x ∈ W) :
      ∃ V : X.affineOpens, V.1 ≤ W ∧ x ∈ V.1 ∧ Nonempty (DeterminantFrame f I n V) := by
    obtain ⟨U, hxU, ⟨F⟩⟩ := h x
    obtain ⟨r, hr, hxr⟩ := U.2.exists_basicOpen_le (⟨x, hx⟩ : W) hxU
    exact ⟨X.affineBasicOpen (U := U) r, hr, hxr, ⟨determinantFrame_restrict F (X.basicOpen_le r)⟩⟩
  have hf := locallyInjective (f := f) fun W x hx ↦ by
    obtain ⟨V, hV, hxV, ⟨F⟩⟩ := hloc W x hx
    exact ⟨V.1, hV, hxV, (determinantFrame_image F).1⟩
  have hμ := locallyInjective (f := μ) fun W x hx ↦ by
    obtain ⟨V, hV, hxV, ⟨F⟩⟩ := hloc W x hx
    exact ⟨V.1, hV, hxV, (image_idealPowerAction F).1⟩
  have hlocal (W : X.Opens) (x : X) (hx : x ∈ W) :
      ∃ V : X.Opens, ∃ (_ : V ≤ W), x ∈ V ∧
        LinearMap.range (onSections f V) = LinearMap.range (onSections μ V) := by
    obtain ⟨V, hV, hxV, ⟨F⟩⟩ := hloc W x hx
    exact ⟨V.1, hV, hxV, (determinantFrame_image F).2.trans (image_idealPowerAction F).2.symm⟩
  have heq (W : X.Opens) :
      LinearMap.range (onSections f W) = LinearMap.range (onSections μ W) := by
    apply le_antisymm
    · apply range_le_of_locally _ hμ
      intro U x hx
      obtain ⟨V, hV, hy, he⟩ := hlocal U x hx
      exact ⟨V, hV, hy, he.le⟩
    · apply range_le_of_locally _ hf
      intro U x hx
      obtain ⟨V, hV, hy, he⟩ := hlocal U x hx
      exact ⟨V, hV, hy, he.ge⟩
  let E := isoOfSameImage f μ hf hμ heq
  have hE : E.hom ≫ μ = f := sameImage_comp f μ hf hμ heq
  haveI : Mono μ := by
    constructor
    intro L g g' hw
    apply Scheme.Modules.hom_ext
    intro U
    ext m
    apply hμ U
    exact congrArg (fun a : L ⟶ N ↦ a.app U m) hw
  have hmono : Mono f := hE ▸ (inferInstance : Mono (E.hom ≫ μ))
  refine ⟨hmono, ?_, inferInstanceAs (Mono μ), E, hE⟩
  intro U
  apply affineRange_of_local f I (lineBundle_quasicoherent hM) (lineBundle_quasicoherent hN) n U
  intro x hx
  obtain ⟨V, hV, hxV, ⟨F⟩⟩ := hloc U.1 x hx
  obtain ⟨r, hr, hxr⟩ := U.2.exists_basicOpen_le (⟨x, hxV⟩ : V.1) hx
  exact ⟨r, hxr, (determinantFrame_image
    (determinantFrame_restrict (V := X.affineBasicOpen (U := U) r) F hr)).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The determinant of the Rees projection has image the prescribed exceptional
ideal power times the canonical line. -/
theorem canonicalComparison : canonicalComparisonType.{u} := by
  intro k _ _ X s I _ _ _ _ c hc hcodim
  have h := SchemeFoundations.SmoothCenterBlowupStrata.smoothStrata s I c hc hcodim
  letI : Smooth (π I ≫ s) := h.1
  have hrank := h.2.2.2.2.2
  obtain ⟨δ, hwedge⟩ := exists_gluedDeterminant s (π I) hrank
  have hX := forms_isLineBundle s
  have hB := forms_isLineBundle (π I ≫ s)
  have hW := SchemeFoundations.LineBundles.pullbackIsLineBundle (π I) _ hX
  have hJ := (SchemeFoundations.SmoothCenterBlowupCharts.exceptionalPullback I).1
  have hL := SchemeFoundations.SmoothCenterBlowupCharts.idealModuleLineBundle _ hJ
  have hframes := canonicalLocalFrames s I c hc hcodim δ hwedge
  obtain ⟨hmono, himage, hinc, F, hF⟩ := assembleDeterminantImage δ hW hB hframes
  obtain ⟨t, ht⟩ := SchemeFoundations.CanonicalIdealPowerTwist.compatibleTwist
    _ _ _ (c - 1) hL F (fun {_ _} ↦ powerSection) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  refine ⟨{
    sourceLine := hX
    targetLine := hB
    exceptionalCartier := hJ
    exceptionalLine := hL
    rank_eq := hrank
    determinant := δ
    mono_determinant := hmono
    wedge := hwedge
    affine_image := himage
    inclusion := idealPowerAction (exceptionalIdeal I) (c - 1) _
    is_inclusion := idealPowerAction_characterization _ _ _
    mono_inclusion := hinc
    factor := F
    factor_comm := hF
    twist := t
    twist_frame := ?_
  }⟩
  dsimp only
  intro V a b m w ev hEval hPair hFrame
  exact ht V (idealSection (exceptionalIdeal I) V a) b m w ev hEval hPair hFrame

end Factorization


section CodimensionOne

open SchemeFoundations.LineBundles (tensorUnitLeft)
open private tensorUnitLeft_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
/-- In codimension one the determinant comparison is an isomorphism. -/
theorem determinant_isIso_codimensionOne : determinantIsIsoCodimensionOneType.{u} := by
  intro X S s I C
  let N := canonicalForms (π I ≫ s)
  let T := tensorUnitLeft N
  let μ : tensor (unit (B I)) N ⟶ N := C.inclusion
  have h : T.inv ≫ μ = 𝟙 N := by
    apply Scheme.Modules.hom_ext
    intro U
    ext m
    let n := tensorSection (unit (B I)) N U (1 : Γ(B I, U)) m
    have hn : T.inv.app U m = n := by
      apply (ConcreteCategory.bijective_of_isIso (T.hom.app U)).injective
      calc
        T.hom.app U (T.inv.app U m) = m := congr($(T.inv_hom_id).app U m)
        _ = T.hom.app U n := by rw [show T.hom.app U n = (1 : Γ(B I, U)) • m from
            tensorUnitLeft_section N U 1 m, one_smul]
    have hm := C.is_inclusion U (0 : RingHom.ker ((e I).app U).hom) m
    change μ.app U n = (0 : Γ(B I, U)) ^ 0 • m at hm
    change μ.app U (T.inv.app U m) = m
    rw [hn, hm, pow_zero, one_smul]
  letI : IsIso μ := (isIso_comp_left_iff T.inv μ).mp (by rw [h]; infer_instance)
  change IsIso C.determinant
  rw [← C.factor_comm]
  change IsIso (C.factor.hom ≫ μ)
  infer_instance

end CodimensionOne

section IntegralComponents

open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)

private lemma dense_complement_cartier [IsReduced X] (J : X.IdealSheafData)
    (hJ : IsEffectiveCartier J) : Dense ((J.support : Set X)ᶜ) := by
  rw [dense_iff_inter_open]
  intro O hO hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨A, hxA, a, ha, hA⟩ := hJ x
  obtain ⟨r, hr, hxr⟩ := A.2.exists_basicOpen_le (⟨x, hx⟩ : (⟨O, hO⟩ : X.Opens)) hxA
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, Scheme.basicOpen_zero] at hxr
    exact hxr.elim
  have har : a * r ≠ 0 := fun h ↦ hr0 ((mem_nonZeroDivisors_iff_left.mp ha) r h)
  have hn : (X.basicOpen (a * r) : Set X).Nonempty := by
    rw [← Opens.ne_bot_iff_nonempty, Ne, basicOpen_eq_bot_iff]
    exact har
  obtain ⟨y, hy⟩ := hn
  rw [Scheme.basicOpen_mul] at hy
  have hyA : y ∈ A.1 := X.basicOpen_le a hy.1
  have hyJ : y ∉ J.support := by
    rw [J.mem_support_iff_of_mem hyA, hA, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
    exact fun hn ↦ hn hy.1
  exact ⟨y, hr hy.2, hyJ⟩

set_option backward.isDefEq.respectTransparency false in
private lemma generic_outside_center {k : Type u} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)]
    {c : ℕ} (hc : 0 < c) (hcodim : ConstantCodimension (i I) c)
    (U : X.Opens) [IsIntegral U.toScheme] :
    genericPoint U.toScheme ∉ (imageIdeal I U.ι).support := by
  intro h
  let y := genericPoint U.toScheme
  have hI : U.ι y ∈ I.support := by
    change y ∈ (I.comap U.ι).support at h
    rwa [Scheme.IdealSheafData.support_comap] at h
  change U.ι y ∈ (I.support : Set X) at hI
  rw [← Scheme.IdealSheafData.range_subschemeι] at hI
  obtain ⟨z, hz⟩ := hI
  have h := SchemeFoundations.SmoothDimensionStrata.codimension s (i I) c
  have hdim := h.2.mp (h.1.mp hcodim) z
  have hη : ringKrullDim (X.presheaf.stalk (U.ι y)) = 0 :=
    (ringKrullDim_eq_of_ringEquiv (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv).trans
      (ringKrullDim_eq_zero_of_field U.toScheme.functionField)
  rw [hz, hη] at hdim
  have h₀ : 0 ≤ ringKrullDim ((Z I).presheaf.stalk z) := ringKrullDim_nonneg_of_nontrivial
  have h₁ : (0 : WithBot ℕ∞) < c := by exact_mod_cast hc
  have h₂ := add_le_add_left h₀ (c : WithBot ℕ∞)
  rw [zero_add, ← hdim] at h₂
  exact (not_le_of_gt h₁) h₂

section

variable {T : Scheme.{u}} [IsIntegral T]

private lemma blowupIntegral_of_generic {I : T.IdealSheafData} [IsReduced (B I)]
    (hη : genericPoint T ∉ I.support) : IsIntegral (B I) ∧ IsDominant (π I) := by
  let U : T.Opens := I.support.compl
  let V : (B I).Opens := π I ⁻¹ᵁ U
  let f := π I ∣_ U
  haveI : IsIso f := SchemeFoundations.BlowupUniversalProperty.offCenter T I
  haveI : Nonempty U.toScheme := ⟨⟨genericPoint T, hη⟩⟩
  haveI : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  haveI : IrreducibleSpace V.toScheme := f.homeomorph.irreducibleSpace_iff.mpr inferInstance
  have hV : Dense (V : Set (B I)) := by
    have hE := (SchemeFoundations.SmoothCenterBlowupCharts.exceptionalPullback I).1
    have hd := dense_complement_cartier (exceptionalIdeal I) hE
    change Dense (((I.comap (π I)).support : Set (B I))ᶜ) at hd
    rwa [Scheme.IdealSheafData.support_comap] at hd
  have hIrred : IsIrreducible (V : Set (B I)) :=
    isIrreducible_iff_irreducibleSpace.mpr (show IrreducibleSpace V.toScheme from inferInstance)
  haveI : IrreducibleSpace (B I) := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set (B I))
    rw [← hV.closure_eq]
    exact hIrred.closure)
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced _, ⟨?_⟩⟩
  apply Dense.mono (s₁ := (U : Set T)) (s₂ := Set.range (π I))
  · intro x hx
    let z := (asIso f).inv ⟨x, hx⟩
    refine ⟨V.ι z, ?_⟩
    have h := congrArg (fun g : V.toScheme ⟶ T ↦ g z) (morphismRestrict_ι (π I) U)
    exact h.symm.trans (congrArg U.ι (show f ((asIso f).inv ⟨x, hx⟩) = ⟨x, hx⟩ by
      change ((asIso f).inv ≫ (asIso f).hom) ⟨x, hx⟩ = _
      rw [Iso.inv_hom_id]
      rfl))
  · exact U.isOpen.dense ⟨genericPoint T, hη⟩

end

end IntegralComponents


section RestrictBlowup

open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open Specs.SchemeFoundations.SmoothCenterBlowupStrata (openIdeal)
open SchemeFoundations.SmoothCenterBlowupStrata (openRestriction smoothStrata)
open private regularStalks_of_smooth
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

private lemma isReduced_smooth_scheme {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) [Smooth s] : IsReduced X := by
  letI (x : X) : IsDomain (X.presheaf.stalk x) := by
    letI := regularStalks_of_smooth s x
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  exact isReduced_of_isReduced_stalk X

set_option backward.isDefEq.respectTransparency false in
private lemma componentBlowup_integral {k : Type u} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)]
    {c : ℕ} (hc : 0 < c) (hC : ConstantCodimension (i I) c)
    (U : X.Opens) [IsIntegral U.toScheme] :
    IsIntegral (blowupOpen I U).toScheme ∧ IsDominant (π I ∣_ U) := by
  let J := openIdeal I U
  let V := blowupOpen I U
  letI : Smooth (π I ≫ s) := (smoothStrata s I c hc hC).1
  letI : IsReduced (B I) := isReduced_smooth_scheme (π I ≫ s)
  obtain ⟨r⟩ := openRestriction I U
  letI : IsReduced (B J) := isReduced_of_isOpenImmersion (r.blowupIso.hom ≫ V.ι)
  obtain ⟨hB, hπ⟩ := blowupIntegral_of_generic (I := J) (generic_outside_center s I hc hC U)
  haveI : IsIntegral (B J) := hB
  haveI : IsDominant (r.blowupIso.hom ≫ (π I ∣_ U)) := r.blowup_over.symm ▸ hπ
  exact ⟨IsIntegral.of_isIso r.blowupIso.hom, IsDominant.of_comp r.blowupIso.hom _⟩

set_option backward.isDefEq.respectTransparency false in
private lemma effectiveCartier_comap_flat (f : Y ⟶ X) [Flat f]
    (J : X.IdealSheafData) (hJ : IsEffectiveCartier J) :
    IsEffectiveCartier (imageIdeal J f) := by
  intro y
  obtain ⟨A, hA, a, ha, heq⟩ := hJ (f y)
  have hy : y ∈ f ⁻¹ᵁ A.1 := hA
  obtain ⟨V, hV, hyV, hVA⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hy
  let B : Y.affineOpens := ⟨V, hV⟩
  let q := f.appLE A.1 V hVA
  refine ⟨B, hyV, q a, ?_, ?_⟩
  · letI : Algebra Γ(X, A.1) Γ(Y, V) := q.hom.toAlgebra
    letI : Module.Flat Γ(X, A.1) Γ(Y, V) := f.flat_appLE A.2 hV hVA
    exact mem_nonZeroDivisors_iff_left.mpr fun r hr ↦
      (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(Y, V)) ha).right_eq_zero_of_smul hr
  · rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections J f A B hVA, heq,
      Ideal.map_span, Set.image_singleton]

end RestrictBlowup

section RationalPullback

open private adjoint_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence
open private germ_restrict germ_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
variable {M : X.Modules} {N : Y.Modules}

/-- The stalk map of the adjoint determinant, at the generic points. -/
private def pullRational (δ : (Scheme.Modules.pullback f).obj M ⟶ N) :
    ModuleStalk M (genericPoint X) ⟶ ModuleStalk N (genericPoint Y) :=
  (M.presheaf.stalkCongr (Inseparable.of_eq (generic_image f).symm)).hom ≫
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat (f (genericPoint Y))).map
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ δ).mapPresheaf) ≫
    N.presheaf.stalkPushforward AddCommGrpCat f.base (genericPoint Y)

set_option backward.isDefEq.respectTransparency false in
private lemma pullRational_germ (δ : (Scheme.Modules.pullback f).obj M ⟶ N)
    (U : X.Opens) (hη : genericPoint X ∈ U) (m : Γ(M, U)) :
    let hη' : genericPoint Y ∈ f ⁻¹ᵁ U := by simpa [generic_image f] using hη
    pullRational f δ (germ (genericPoint X) hη m) =
      germ (genericPoint Y) hη' (δ.app (f ⁻¹ᵁ U) (pullSection f M U m)) := by
  intro hη'
  let v : f (genericPoint Y) ⤳ genericPoint X := specializes_of_eq (generic_image f)
  let a := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ δ
  change (M.presheaf.germ U (genericPoint X) hη ≫ M.presheaf.stalkSpecializes v ≫
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat (f (genericPoint Y))).map a.mapPresheaf ≫
      N.presheaf.stalkPushforward AddCommGrpCat f.base (genericPoint Y)) m = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  change (a.app U ≫
    ((TopCat.Presheaf.pushforward AddCommGrpCat f.base).obj N.presheaf).germ U
      (f (genericPoint Y)) (show f (genericPoint Y) ∈ U from hη') ≫
    N.presheaf.stalkPushforward AddCommGrpCat f.base (genericPoint Y)) m = _
  rw [TopCat.Presheaf.stalkPushforward_germ]
  change germ (genericPoint Y) hη' (a.app U m) = _
  rw [adjoint_app]

private lemma isRationalPullback_pullRational (δ : (Scheme.Modules.pullback f).obj M ⟶ N)
    (τ : RationalSection M) : IsRationalPullback f δ τ (pullRational f δ τ) := by
  obtain ⟨U, hx, m, rfl⟩ := M.presheaf.exists_germ_eq τ
  exact ⟨U, hx, m, rfl, pullRational_germ f δ U hx m⟩

set_option backward.isDefEq.respectTransparency false in
private lemma functionFieldPullback_germ (U : X.Opens) (hη : genericPoint X ∈ U)
    (r : Γ(X, U)) :
    let hη' : genericPoint Y ∈ f ⁻¹ᵁ U := by simpa [generic_image f] using hη
    functionFieldPullback f (X.presheaf.germ U (genericPoint X) hη r) =
      Y.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Y) hη' (f.app U r) := by
  intro hη'
  let v : f (genericPoint Y) ⤳ genericPoint X := specializes_of_eq (generic_image f)
  change (X.presheaf.germ U (genericPoint X) hη ≫ X.presheaf.stalkSpecializes v ≫
    f.stalkMap (genericPoint Y)) r = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma pullRational_smul (δ : (Scheme.Modules.pullback f).obj M ⟶ N)
    (a : X.functionField) (τ : RationalSection M) :
    pullRational f δ (a • τ) = functionFieldPullback f a • pullRational f δ τ := by
  obtain ⟨U, hη, m, rfl⟩ := M.presheaf.exists_germ_eq τ
  obtain ⟨W, hWU, hηW, r, hr⟩ := X.presheaf.exists_le_germ_eq a hη
  let l : W ⟶ U := homOfLE hWU
  let m' := restrictSection l m
  have he : M.presheaf.germ U (genericPoint X) hη m = germ (genericPoint X) hηW m' :=
    (germ_restrict m l (genericPoint X) hηW).symm
  rw [he, ← hr, ← germ_smul, pullRational_germ, pullRational_germ, functionFieldPullback_germ]
  rw [← germ_smul]
  apply congrArg (germ (M := N) (genericPoint Y) _)
  let b := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ δ
  have h := b.app_smul r m'
  change (show Γ(N, f ⁻¹ᵁ W) from b.app W (r • m')) =
    f.app W r • (show Γ(N, f ⁻¹ᵁ W) from b.app W m') at h
  simpa only [b, adjoint_app] using h

end RationalPullback


section ComponentDivisors

open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open SchemeFoundations.CartierAndWeilDivisors (effectiveCartierToCartier pullbackCartier)
open Specs.SchemeFoundations.RationalCartierImage
  (HasAffineImage HasEffectiveEquations HasPullbackEquations)
open SchemeFoundations.RationalCartierImage
  (restrictAffineImage divisorOfPullback cartierComparisonEquations)

private lemma lineBundle_restrict {M : X.Modules} (hM : IsLineBundle M)
    (j : Y ⟶ X) [IsOpenImmersion j] : IsLineBundle (M.restrict j) := by
  intro y
  obtain ⟨W, hyW, ⟨e⟩⟩ := SchemeFoundations.LineBundles.pullbackIsLineBundle j M hM y
  exact ⟨W, hyW, ⟨(Scheme.Modules.restrictFunctor W.ι).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M) ≪≫ e⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalDivisor_of_comparison (comparison : canonicalComparisonType.{u}) :
    canonicalDivisorType.{u} := by
  intro k _ _ X s I _ _ _ _ c hc hCod
  obtain ⟨C⟩ := comparison s I c hc hCod
  refine ⟨C, ?_⟩
  intro U _ _
  obtain ⟨hV, hf⟩ := componentBlowup_integral s I hc hCod U
  refine ⟨hV, hf, ?_⟩
  let V := blowupOpen I U
  let f := π I ∣_ U
  let _ : IsIntegral V.toScheme := hV
  let _ : IsDominant f := hf
  let J := imageIdeal (exceptionalIdeal I) V.ι
  let hJ : IsEffectiveCartier J :=
    effectiveCartier_comap_flat V.ι (exceptionalIdeal I) C.exceptionalCartier
  let E : CartierDiv V.toScheme := effectiveCartierToCartier ⟨J, hJ⟩
  let p : CartierDiv U.toScheme →+ CartierDiv V.toScheme := pullbackCartier f
  obtain ⟨hE, hp⟩ := cartierComparisonEquations f hJ
  refine ⟨hJ, E, p, hE, hp, ?_⟩
  intro τ hτ
  let M := (canonicalForms s).restrict U.ι
  let N := (canonicalForms (π I ≫ s)).restrict V.ι
  let δ := componentDeterminant C U
  have hM : IsLineBundle M := lineBundle_restrict C.sourceLine U.ι
  have hN : IsLineBundle N := lineBundle_restrict C.targetLine V.ι
  have hδ : HasAffineImage δ J (c - 1) :=
    restrictAffineImage V.ι C.determinant (exceptionalIdeal I) (c - 1)
      (pullbackRestrict (π I) U (canonicalForms s)) C.affine_image
  let F : RationalSection M ⟶ RationalSection N := pullRational f δ
  obtain ⟨hF, hDiv⟩ := divisorOfPullback f hM hN δ J (c - 1) hJ hδ F
    (pullRational_smul f δ) (pullRational_germ f δ) E p hE hp τ hτ
  obtain ⟨D, hD⟩ := divisor_exists hM τ hτ
  obtain ⟨D', hD'⟩ := divisor_exists hN (F τ) hF
  exact ⟨F τ, D, D', hF, isRationalPullback_pullRational f δ τ, hD, hD', hDiv D D' hD hD'⟩

end ComponentDivisors

/-- The Cartier divisor identity for rational top forms on each integral component. -/
theorem canonicalDivisor : canonicalDivisorType.{u} :=
  canonicalDivisor_of_comparison canonicalComparison


section CartierClasses

/-- The Cartier class of a rational representative depends only on its line bundle. -/
theorem rationalDivisorClass_eq : rationalDivisorClassEqType.{u} := by
  intro X _ M hM τ τ' D D' hD hD'
  obtain ⟨U, hη, m, hm⟩ := exists_localFrame hM (genericPoint X)
  obtain ⟨a, ha, _⟩ := hD U hη m hm
  obtain ⟨b, hb, _⟩ := hD' U hη m hm
  have hτ : τ' = (↑(b / a) : X.functionField) • τ := by
    rw [ha, hb, smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ a.ne_zero]
  have hscale : IsDivisorOf ((↑(b / a) : X.functionField) • τ) D' := hτ ▸ hD'
  have h := (rationalDivisor M hM).2 τ (b / a) D D' hD hscale
  exact (QuotientAddGroup.mk'_eq_mk' _).mpr
    ⟨principalCartierHom X (Additive.ofMul (b / a)),
      AddMonoidHom.mem_range.mpr ⟨_, rfl⟩, h.symm⟩

open SchemeFoundations.CartierAndWeilDivisors (pullbackCartier pullbackCartier_equation)
open Specs.SchemeFoundations.RationalCartierImage (HasPullbackEquations)

/-- The equations on inverse-image opens determine Cartier pullback. -/
private theorem pullbackCartier_eq_of_equations [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] {p : CartierDiv X →+ CartierDiv Y}
    (hp : HasPullbackEquations f p) : p = pullbackCartier f := by
  apply AddMonoidHom.ext
  intro D
  apply Additive.toMul.injective
  apply Subtype.ext
  funext y
  obtain ⟨U, hy, j, a, ha⟩ := D.toMul.property ⟨f y.1, trivial⟩
  have h : HasEquation D U a := fun x ↦ ha x
  exact (hp D U a h ⟨y.1, hy⟩).trans
    ((pullbackCartier_equation f D U a h ⟨y.1, hy⟩).symm)

private lemma pullbackCartier_principal_eq [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (a : X.functionFieldˣ) :
    pullbackCartier f (principalCartierHom X (Additive.ofMul a)) =
      principalCartierHom Y (Additive.ofMul (Units.map (functionFieldPullback f).toMonoidHom a)) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  funext y
  exact pullbackCartier_equation f _ ⊤ a (fun _ ↦ rfl) y

/-- Dominant pullback sends a Cartier divisor class to the class of its pullback. -/
private def pullbackCartierClass [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] :
    (CartierDiv X ⧸ (principalCartierHom X).range) →+
      (CartierDiv Y ⧸ (principalCartierHom Y).range) :=
  QuotientAddGroup.map _ _ (pullbackCartier f) (by
    intro D hD
    obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hD
    exact AddMonoidHom.mem_range.mpr
      ⟨Additive.ofMul (Units.map (functionFieldPullback f).toMonoidHom a.toMul),
        (pullbackCartier_principal_eq f a.toMul).symm⟩)

/-- The Cartier divisor equality induces the corresponding identity of classes. -/
theorem cartierClassComparison : cartierClassComparisonType.{u} := by
  intro X Y _ _ f _ p hp
  have he := pullbackCartier_eq_of_equations f hp
  subst p
  refine ⟨pullbackCartierClass f, fun D ↦ rfl, ?_⟩
  intro D D' E n h
  rw [h, map_add, map_nsmul]
  rfl

end CartierClasses

end SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
