import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableCoefficients_RepresentedDuality
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableCoefficients_MappingTower
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableCoefficients_StagePairing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
import Batteries.Tactic.OpenPrivate

/-! Natural duality for represented stable ordinary mod-two cohomology.

The stage computation uses positive-prism homology and the unrestricted
duals of the stage vector spaces. Loop differences give injectivity once
the evaluations have been identified with the stable Hom sum. Forward
level shifts handle negative degrees, and levelwise weak equivalences
transport the result from CW replacements.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableChains.Specs (modTwoHomology chainsDiagram chainsDiagramMap)
open JointGeometry.CellularSpectrum.Specs (inducedHomology)
open JointGeometry.Homology.Specs (reducedH reducedHomologyFunctor)
open JointGeometry.EMSpaces.Specs (F₂)

universe u

namespace JointGeometry.StableCoefficients.RepresentedDuality

set_option backward.isDefEq.respectTransparency false

private abbrev L := stableLocalization.{u}
private abbrev H (E : ConvenientSpectrum.{u}) (q : ℤ) :=
  modTwoHomology E.obj q →ₗ[F₂] F₂
private abbrev C (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (q : ℤ) :=
  StableExact.Specs.Cohomology E (EM.Specs.spectrum D) q

open private inducedHomology_comp from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_StableInvariance
open private stageHomologyIso_natural from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_SphereWedges
open private mappingPathLiftMap cwAdmitsSpectrumLifts from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

private theorem inducedHomology_homotopy {E F : Spectrum.{u}} {f g : E ⟶ F}
    (h : StableModels.Specs.SpectrumHomotopy f g) (q : ℤ) :
    inducedHomology F₂ f q = inducedHomology F₂ g q := by
  unfold inducedHomology
  congr 1
  apply NatTrans.ext
  funext n
  change homologyMap ((chainsDiagramMap F₂ f).app n) q =
    homologyMap ((chainsDiagramMap F₂ g).app n) q
  apply (cancel_mono (StableChains.stageHomologyIso F₂ F n q).hom).mp
  rw [stageHomologyIso_natural, stageHomologyIso_natural]
  congr 1
  let htop : TopCat.Homotopy (TopCat.ofHom (f.level n).hom) (TopCat.ofHom (g.level n).hom) :=
    (h.level n).toHomotopy
  exact (P202.PrismHomotopy.homology F₂ F₂ htop (q + n)).2

private abbrev restrict [Preadditive stableCategory.{u}] (D : EM.Specs.Family.{u})
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (q : ℤ) :
    C D F q →+ C D E q where
  toFun := StableExact.Specs.restriction f (EM.Specs.spectrum D) q
  map_zero' := comp_zero
  map_add' x y := Preadditive.comp_add _ _ _ _ x y

private def dualRestriction {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (q : ℤ) :
    H F q →+ H E q where
  toFun a := a.comp (inducedHomology F₂ f.hom q).hom
  map_zero' := rfl
  map_add' _ _ := rfl

private def replacement (E : ConvenientSpectrum.{u}) :=
  (CWReplacement.cwReplacement E).choose

private def replacementMap (E : ConvenientSpectrum.{u}) : replacement E ⟶ E :=
  (CWReplacement.cwReplacement E).choose_spec.choose

private theorem replacement_cw (E : ConvenientSpectrum.{u}) :
    HasCWStructure (replacement E).obj :=
  (CWReplacement.cwReplacement E).choose_spec.choose_spec.1

private theorem replacement_level (E : ConvenientSpectrum.{u}) :
    ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence ((replacementMap E).hom.level n).hom :=
  (CWReplacement.cwReplacement E).choose_spec.choose_spec.2.1

private instance replacement_stable (E : ConvenientSpectrum.{u}) : IsIso (L.map (replacementMap E)) :=
  convenientStableEquivalence.Q_inverts _ (CWReplacement.cwReplacement E).choose_spec.choose_spec.2.2

private instance replacement_homology (E : ConvenientSpectrum.{u}) (q : ℤ) :
    IsIso (inducedHomology F₂ (replacementMap E).hom q) :=
  CellularSpectrum.StableInvariance.inducedHomology_isIso_of_levelWeakEquivalence
    F₂ _ (replacement_level E) q

private def restrictReplacement [Preadditive stableCategory.{u}] (D : EM.Specs.Family.{u})
    (E : ConvenientSpectrum.{u}) (q : ℤ) : C D E q ≃+ C D (replacement E) q :=
  AddEquiv.ofBijective (restrict D (replacementMap E) q) (by
    let i := asIso (L.map (replacementMap E))
    let j : C D E q ≃ C D (replacement E) q :=
      i.symm.homCongr (Iso.refl _)
    have h (a : C D E q) : j a = restrict D (replacementMap E) q a := by
      change i.hom ≫ a ≫ 𝟙 _ = i.hom ≫ a
      rw [Category.comp_id]
    exact (funext h) ▸ j.bijective)

private def dualReplacement (E : ConvenientSpectrum.{u}) (q : ℤ) :
    H E q ≃+ H (replacement E) q :=
  (LinearEquiv.arrowCongr (asIso (inducedHomology F₂ (replacementMap E).hom q)).toLinearEquiv.symm
    (LinearEquiv.refl F₂ F₂)).toAddEquiv

/-- A comparison on CW sources transports across the actual levelwise weak
equivalences. The naturality square uses a strict lift up to homotopy. -/
theorem naturalDuality_of_cw (p : Preadditive stableCategory.{u})
    (e : letI := p
      ∀ (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}), HasCWStructure E.obj →
        ∀ q : ℤ, C D E q ≃+ H E q)
    (he : ∀ (D : EM.Specs.Family.{u}) {E F : ConvenientSpectrum.{u}}
      (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj) (f : E ⟶ F) (q : ℤ)
      (a : C D F q),
      e D E hE q (StableExact.Specs.restriction f (EM.Specs.spectrum D) q a) =
        dualRestriction f q (e D F hF q a)) :
    Specs.Expected.naturalDuality.{u} := by
  letI := p
  classical
  let cmp (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (q : ℤ) :=
    ((restrictReplacement D E q).trans (e D (replacement E) (replacement_cw E) q)).trans
      (dualReplacement E q).symm
  refine ⟨p, cmp, ?_⟩
  intro D E F f q a
  obtain ⟨g, ⟨hg⟩⟩ := mappingPathLiftMap (replacementMap F).hom
    (cwAdmitsSpectrumLifts (replacement_cw E)) (replacement_level F) (replacementMap E ≫ f).hom
  let g' : replacement E ⟶ replacement F := ⟨g⟩
  have hs : L.map g' ≫ L.map (replacementMap F) = L.map (replacementMap E) ≫ L.map f := by
    rw [← L.map_comp, ← L.map_comp]
    exact StableModels.localized_maps_eq_of_homotopy (f := g' ≫ replacementMap F)
      (g := replacementMap E ≫ f) hg
  have hh : inducedHomology F₂ g q ≫ inducedHomology F₂ (replacementMap F).hom q =
      inducedHomology F₂ (replacementMap E).hom q ≫ inducedHomology F₂ f.hom q := by
    rw [← inducedHomology_comp, ← inducedHomology_comp]
    exact inducedHomology_homotopy hg q
  apply (dualReplacement E q).injective
  simp only [cmp, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  change e D (replacement E) (replacement_cw E) q (L.map (replacementMap E) ≫ (L.map f ≫ a)) =
    ((cmp D F q a).comp (inducedHomology F₂ f.hom q).hom).comp
      (inducedHomology F₂ (replacementMap E).hom q).hom
  rw [← Category.assoc, ← hs, Category.assoc]
  change e D (replacement E) (replacement_cw E) q
      (StableExact.Specs.restriction g' (EM.Specs.spectrum D) q (L.map (replacementMap F) ≫ a)) = _
  rw [he D (replacement_cw E) (replacement_cw F)]
  have hc : e D (replacement F) (replacement_cw F) q (L.map (replacementMap F) ≫ a) =
      (dualReplacement F q) (cmp D F q a) :=
    ((dualReplacement F q).apply_symm_apply _).symm
  rw [hc]
  change ((cmp D F q a).comp (inducedHomology F₂ (replacementMap F).hom q).hom).comp
      (inducedHomology F₂ g q).hom = _
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, hh]


section StageAssembly

/-- The map from the actual sequence of stage homology groups to its colimit,
restricted to a tail, still determines a functional uniquely. -/
def tailIndex (m : ℕ) : ℕ ⥤ ℕ :=
  (show Monotone (fun n : ℕ => m + n) from fun _ _ h => Nat.add_le_add_left h m).functor

instance (m : ℕ) : (tailIndex m).Final :=
  (Monotone.final_functor_iff (show Monotone (fun n : ℕ => m + n) from
      fun _ _ h => Nat.add_le_add_left h m)).2
    (fun n => ⟨n, Nat.le_add_left n m⟩)

private abbrev diagram (E : ConvenientSpectrum.{u}) (q : ℤ) : ℕ ⥤ ModuleCat.{u} F₂ :=
  chainsDiagram F₂ E.obj ⋙ homologyFunctor _ _ q

/-- Dualizing the cofinal comparison identifies full stable functionals with
the compatible families on the tail of the actual homology diagram. -/
theorem dualTail_bijective (E : ConvenientSpectrum.{u}) (q : ℤ) (m : ℕ) :
    Function.Bijective (fun a : H E q =>
      (⟨fun n => a.comp (colimit.ι (diagram E q) (m + n)).hom,
        fun n => by
          ext x
          exact congrArg a (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
            (colimit.w (diagram E q) ((tailIndex m).map (homOfLE (Nat.le_succ n)))).symm) x)⟩ :
        {b : ∀ n, ((tailIndex m ⋙ diagram E q).obj n) →ₗ[F₂] F₂ // ∀ n,
          b n = (b (n+1)).comp ((tailIndex m ⋙ diagram E q).map
            (homOfLE (Nat.le_succ n))).hom})) := by
  let X := tailIndex m ⋙ diagram E q
  let t := (Functor.Final.colimitIso (tailIndex m) (diagram E q)).toLinearEquiv
  let U := ModuleCat.of F₂ (ULift.{u} F₂)
  let lift : F₂ ≃ₗ[F₂] U := ULift.moduleEquiv.symm
  let fromColim : H E q ≃ₗ[F₂] (↥(colimit X) →ₗ[F₂] U) := LinearEquiv.arrowCongr t.symm lift
  let lower : {b : ∀ n, X.obj n →ₗ[F₂] U // ∀ n,
      b n = (b (n+1)).comp (X.map (homOfLE (Nat.le_succ n))).hom} ≃
      {b : ∀ n, X.obj n →ₗ[F₂] F₂ // ∀ n,
      b n = (b (n+1)).comp (X.map (homOfLE (Nat.le_succ n))).hom} :=
    { toFun := fun b => ⟨fun n => lift.symm.toLinearMap.comp (b.val n), fun n => by
        apply LinearMap.ext
        intro x
        exact congrArg lift.symm (LinearMap.congr_fun (b.property n) x)⟩
      invFun := fun b => ⟨fun n => lift.toLinearMap.comp (b.val n), fun n => by
        apply LinearMap.ext
        intro x
        exact congrArg lift (LinearMap.congr_fun (b.property n) x)⟩
      left_inv := by
        intro b; apply Subtype.ext; funext n; apply LinearMap.ext; intro x
        exact lift.apply_symm_apply _
      right_inv := by intro b; apply Subtype.ext; funext n; ext x; exact lift.symm_apply_apply _ }
  convert lower.bijective.comp ((dualColimit_bijective X U).comp fromColim.bijective) using 1
  funext a
  apply Subtype.ext
  funext n
  ext x
  change a (colimit.ι (diagram E q) (m+n) x) =
    lift.symm (lift (a (t (colimit.ι X n x))))
  rw [lift.symm_apply_apply]
  congr 1
  exact (ConcreteCategory.congr_hom
    (Functor.Final.ι_colimitIso_hom (tailIndex m) (diagram E q) n) x).symm

/-- The loop coordinates may be changed independently at each suspended
stage. The difference equation is solved on the unrestricted product. -/
theorem originDifference_of_duals (E F : ConvenientSpectrum.{u})
    (V : ℕ → Type u) [∀ n, AddCommGroup (V n)] [∀ n, Module F₂ (V n)]
    (t : ∀ n, V n →ₗ[F₂] V (n+1))
    (src : ∀ n, OriginLoop (E.obj.stage n) (F.obj.stage n) ≃ (V n →ₗ[F₂] F₂))
    (dst : ∀ n,
      ((stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n)) ⟶
        (stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n))) ≃
        (V n →ₗ[F₂] F₂))
    (hcomp : ∀ n g h, dst n (g ≫ h) = dst n g + dst n h)
    (hl : ∀ n g, dst n ((stageMappingLeft E F n).map g) = src n g)
    (hr : ∀ n g, dst n (rightOriginLoop E F n g) = (src (n+1) g).comp (t n)) :
    OriginDifferenceSurjective E F := by
  apply originDifferenceSurjective_of_coordinates E F _ _ src dst hcomp (fun _ => id)
    (fun n a => a.comp (t n)) hl hr
  intro d
  obtain ⟨a, ha⟩ := dualTowerDifference_surjective F₂ V t (fun n => -(d n))
  refine ⟨a, funext fun n => ?_⟩
  change (a (n+1)).comp (t n) - a n = d n
  calc
    _ = -(a n - (a (n+1)).comp (t n)) := (neg_sub _ _).symm
    _ = -(-d n) := congrArg Neg.neg (congrFun ha n)
    _ = _ := neg_neg _

/-- Pairing all stages gives a surjection onto the full stable homology dual.
The origin-loop calculation identifies its zero fiber with the constant
stable map. -/
private theorem evaluation_surjective_and_zero
    {E F : ConvenientSpectrum.{u}} (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj)
    (q : ℤ)
    (coords : ∀ n, basedHomotopyClasses (E.obj.stage n) (F.obj.stage n) ≃
      ((diagram E q).obj n →ₗ[F₂] F₂))
    (compat : ∀ a : ∀ n, basedHomotopyClasses (E.obj.stage n) (F.obj.stage n),
      (∃ c : CoherentStageClasses E F, c.val = a) ↔
        ∀ n, coords n (a n) =
          (coords (n+1) (a (n+1))).comp ((diagram E q).map (homOfLE (Nat.le_succ n))).hom)
    (hzero : ∀ n, coords n (Quotient.mk _ (BasedMap.const (E.obj.stage n) (F.obj.stage n))) = 0)
    (hloops : OriginDifferenceSurjective E F) :
    ∃ eval : stableMap E F → H E q,
      Function.Surjective eval ∧
      (∀ a, eval a = 0 ↔ a = L.map (constantSpectrumMap E F)) ∧
      ∀ a n, (eval a).comp (colimit.ι (diagram E q) n).hom =
        coords n (localizedStageClass hE hF a n) := by
  classical
  let V := diagram E q
  let W := ModuleCat.of F₂ (ULift.{u} F₂)
  let r : F₂ ≃ₗ[F₂] W := ULift.moduleEquiv.symm
  let chart (a : stableMap E F) := localizedStageEvaluation hE hF a
  have co (a : stableMap E F) :
      ∀ n, coords n ((chart a).val n) =
        (coords (n+1) ((chart a).val (n+1))).comp (V.map (homOfLE (Nat.le_succ n))).hom :=
    (compat (chart a).val).mp ⟨chart a, rfl⟩
  let lifted (a : stableMap E F) :
      {b : ∀ n, V.obj n →ₗ[F₂] W // ∀ n,
        b n = (b (n+1)).comp (V.map (homOfLE (Nat.le_succ n))).hom} :=
    ⟨fun n => r.toLinearMap.comp (coords n ((chart a).val n)), fun n => by
      apply LinearMap.ext
      intro x
      exact congrArg r (LinearMap.congr_fun (co a n) x)⟩
  have hcol := dualColimit_bijective V W
  let pr := Equiv.ofBijective _ hcol
  let ev (a : stableMap E F) : H E q := r.symm.toLinearMap.comp (pr.symm (lifted a))
  have hEval (a : stableMap E F) (n : ℕ) :
      (ev a).comp (colimit.ι V n).hom = coords n (localizedStageClass hE hF a n) := by
    have h := congrFun (congrArg Subtype.val (pr.apply_symm_apply (lifted a))) n
    change (pr.symm (lifted a)).comp (colimit.ι V n).hom = _ at h
    apply LinearMap.ext
    intro x
    exact (congrArg r.symm (LinearMap.congr_fun h x)).trans (r.symm_apply_apply _)
  refine ⟨ev, ?_, ?_, hEval⟩
  · intro b
    let family n := (coords n).symm (b.comp (colimit.ι V n).hom)
    obtain ⟨c, hc⟩ := (compat family).mpr (fun n => by
      simp only [family, Equiv.apply_symm_apply]
      ext x
      exact congrArg b (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (colimit.w V (homOfLE (Nat.le_succ n))).symm) x))
    obtain ⟨g, hgc, hg⟩ := c.property
    obtain ⟨a, ha⟩ := localizedStageClass_realizes hE hF g hg
    refine ⟨a, ?_⟩
    have h (n : ℕ) : (ev a).comp (colimit.ι V n).hom = b.comp (colimit.ι V n).hom := by
      rw [hEval, ha n, ← hgc n]
      exact (congrArg (coords n) (congrFun hc n)).trans ((coords n).apply_symm_apply _)
    have he : ModuleCat.ofHom (r.toLinearMap.comp (ev a)) =
        ModuleCat.ofHom (r.toLinearMap.comp b) := by
      apply colimit.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact congrArg r (LinearMap.congr_fun (h n) x)
    apply LinearMap.ext
    intro x
    apply r.injective
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) x
  · intro a
    rw [localizedStageClass_detectsZero hE hF hloops]
    constructor
    · intro hz n
      apply (coords n).injective
      rw [← hEval, hz, LinearMap.zero_comp, hzero]
    · intro ha
      apply LinearMap.ext
      have hh : ModuleCat.ofHom (r.toLinearMap.comp (ev a)) =
          ModuleCat.ofHom (0 : modTwoHomology E.obj q →ₗ[F₂] W) := by
        apply colimit.hom_ext
        intro n
        have hz := (hEval a n).trans ((congrArg (coords n) (ha n)).trans (hzero n))
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change r ((ev a) (colimit.ι V n x)) = 0
        exact (congrArg r (LinearMap.congr_fun hz x)).trans r.map_zero
      intro x
      apply r.injective
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) x).trans r.map_zero.symm

end StageAssembly

section Shift

open JointGeometry.StableModels.SuspensionGeometry.Specs (forwardShiftFunctor)
open private localizedForward localizedForward_fac from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

private theorem forward_convenientShift (E : ConvenientSpectrum.{u}) (q : ℤ) :
    forwardShiftFunctor.obj (convenientShift q E) = convenientShift (q+1) E := by
  apply ObjectProperty.FullSubcategory.ext
  cases q with
  | ofNat n =>
      change forwardShift (forwardShift^[n] E.obj) = forwardShift^[n+1] E.obj
      rw [Function.iterate_succ_apply']
  | negSucc n =>
      change forwardShift (backwardShift^[n+1] E.obj) = shift (Int.negSucc n + 1) E.obj
      rw [Function.iterate_succ_apply']
      have h (X : Spectrum.{u}) : forwardShift (backwardShift X) = X := by
        cases X
        rfl
      rw [h]
      cases n <;> rfl

private def shiftHomEquiv (E F : ConvenientSpectrum.{u}) :
    stableMap E F ≃ stableMap (forwardShiftFunctor.obj E) (forwardShiftFunctor.obj F) := by
  let S := StableModels.stableShiftEquivalence.{u}
  let i : L ⋙ S.functor ≅ forwardShiftFunctor ⋙ L := eqToIso localizedForward_fac
  exact (S.fullyFaithfulFunctor.homEquiv).trans ((i.app E).homCongr (i.app F))

private theorem shiftHomEquiv_strict {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    shiftHomEquiv E F (L.map f) = L.map (forwardShiftFunctor.map f) := by
  let S := StableModels.stableShiftEquivalence.{u}
  let i : L ⋙ S.functor ≅ forwardShiftFunctor ⋙ L := eqToIso localizedForward_fac
  change (i.app E).inv ≫ S.functor.map (L.map f) ≫ (i.app F).hom = _
  have h := i.hom.naturality f
  change S.functor.map (L.map f) ≫ (i.app F).hom =
    (i.app E).hom ≫ L.map (forwardShiftFunctor.map f) at h
  rw [h, Iso.inv_hom_id_assoc]

/-- Dropping one level in both objects preserves represented classes. The
target becomes the prescribed shift in degree `q+1`, including at negative
degrees. -/
def shiftRepresented (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (q : ℤ) :
    C D E q ≃ C D (forwardShiftFunctor.obj E) (q+1) :=
  (shiftHomEquiv E (convenientShift q (EM.Specs.spectrum D))).trans
    ((Iso.refl _).homCongr (eqToIso (congrArg L.obj (forward_convenientShift _ q))))

theorem shiftRepresented_natural (D : EM.Specs.Family.{u}) {E F : ConvenientSpectrum.{u}}
    (f : E ⟶ F) (q : ℤ) (a : C D F q) :
    shiftRepresented D E q (StableExact.Specs.restriction f (EM.Specs.spectrum D) q a) =
      StableExact.Specs.restriction (forwardShiftFunctor.map f) (EM.Specs.spectrum D) (q + 1)
        (shiftRepresented D F q a) := by
  let S := StableModels.stableShiftEquivalence.{u}
  let i : L ⋙ S.functor ≅ forwardShiftFunctor ⋙ L := eqToIso localizedForward_fac
  let G := convenientShift q (EM.Specs.spectrum D)
  let b := eqToHom (congrArg L.obj (forward_convenientShift (EM.Specs.spectrum D) q))
  change 𝟙 _ ≫ ((i.app E).inv ≫ S.functor.map (L.map f ≫ a) ≫ (i.app G).hom) ≫ b =
    L.map (forwardShiftFunctor.map f) ≫
      𝟙 _ ≫ ((i.app F).inv ≫ S.functor.map a ≫ (i.app G).hom) ≫ b
  have h := i.inv.naturality f
  change L.map (forwardShiftFunctor.map f) ≫ (i.app F).inv =
    (i.app E).inv ≫ S.functor.map (L.map f) at h
  simp only [Category.id_comp, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (L.map (forwardShiftFunctor.map f)) (i.app F).inv, h, Category.assoc]

end Shift

/-- Place the CW structure on the actual stage, using its based homeomorphism
to the chosen CW presentation. -/
private def transportBasedCW (X : BasedCW.{u}) (Y : BasedSpace.{u})
    (e : X.toBasedSpace ≃ₜ Y) (he : e X.point = Y.point) : BasedCW.{u} := by
  letI := X.cells
  letI := X.hausdorff
  let P := e.toEquiv.toPartialEquiv
  let cellMap (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set X.toBasedSpace) n) :=
    (Topology.CWComplex.map n i).trans P
  have img (n i) (s : Set (Fin n → ℝ)) :
      cellMap n i '' s = e.symm ⁻¹' (Topology.CWComplex.map n i '' s) := by
    change (e ∘ Topology.CWComplex.map n i) '' s = _
    rw [Set.image_comp]
    exact e.toEquiv.image_eq_preimage_symm _
  let cells : Topology.CWComplex (Set.univ : Set Y) :=
    { cell := Topology.CWComplex.cell (Set.univ : Set X.toBasedSpace)
      map := cellMap
      source_eq := fun n i => by
        simp [cellMap, P, PartialEquiv.trans_source, Topology.CWComplex.source_eq]
      continuousOn := fun n i =>
        e.continuous.comp_continuousOn (Topology.CWComplex.continuousOn n i)
      continuousOn_symm := fun n i => by
        have h := (Topology.CWComplex.continuousOn_symm n i).comp
          e.symm.continuous.continuousOn
          (show Set.MapsTo e.symm (cellMap n i).target (Topology.CWComplex.map n i).target by
            simp [cellMap, P, PartialEquiv.trans_target, Set.mapsTo_preimage])
        exact h
      pairwiseDisjoint' := by
        intro a ha b hb hab
        change Disjoint (cellMap a.1 a.2 '' _) (cellMap b.1 b.2 '' _)
        rw [img, img]
        exact (X.cells.pairwiseDisjoint' ha hb hab).preimage e.symm
      mapsTo' := fun n i => by
        obtain ⟨I, hI⟩ := X.cells.mapsTo' n i
        refine ⟨I, fun x hx => ?_⟩
        simp only [img, ← Set.preimage_iUnion]
        simp only [Set.mem_preimage, cellMap, PartialEquiv.trans_apply]
        change e.symm (e (Topology.CWComplex.map n i x)) ∈ _
        rw [e.symm_apply_apply]
        exact hI hx
      closed' := fun A _ hc => by
        have ht : IsClosed (e ⁻¹' A) := by
          apply X.cells.closed' _ (Set.subset_univ _)
          intro n i
          have h := (hc n i).preimage e.continuous
          rwa [img, Set.preimage_inter, ← Set.preimage_comp,
            e.symm_comp_self, Set.preimage_id] at h
        have h := e.isClosedEmbedding.isClosed_iff_image_isClosed.mp ht
        rwa [e.image_preimage A] at h
      union' := by
        simp only [img, ← Set.preimage_iUnion, X.cells.union', Set.preimage_univ] }
  refine ⟨Y, e.symm.isEmbedding.t2Space, cells, ?_⟩
  letI := cells
  obtain ⟨i, hi⟩ := X.pointCell
  refine ⟨i, ?_⟩
  change Y.point ∈ cellMap _ _ '' _
  rw [img, ← he, Set.mem_preimage, e.symm_apply_apply]
  exact hi

open private pullback_const from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_SuspensionPinch

section StagePairing

open JointGeometry.CellularSpectrum.Suspension.Specs (Realizes homologyMapOf)
open scoped unitInterval

/-- The constant stage representative has zero evaluation. -/
private theorem evaluateConstant (D : EM.Specs.Family.{u}) (X : BasedCW.{u}) (d : ℕ) :
    representedStageEvaluation D X d
      (Quotient.mk _ (BasedMap.const X.toBasedSpace (D.K d).toBasedSpace)) = 0 := by
  rw [representedStageEvaluation_class]
  rw [pullback_const D, map_zero]

/-- The ordinary evaluation of an origin loop is additive for groupoid
composition. It takes values in the full dual of suspended stage homology. -/
def loopPairing (D : EM.Specs.Family.{u}) (X : BasedCW.{u}) (d : ℕ) :
    OriginLoop X.toBasedSpace (D.K d).toBasedSpace ≃
      (reducedH F₂ (suspension X.toBasedSpace).space d →ₗ[F₂] F₂) :=
  letI := (basedCW_isCGWH X).1
  originLoopEquiv.trans
    (representedStageEvaluation D (RelativeExcision.SuspensionPairs.suspensionCW X) d)

theorem loopPairing_comp (D : EM.Specs.Family.{u}) (X : BasedCW.{u}) (d : ℕ)
    (g h : OriginLoop X.toBasedSpace (D.K d).toBasedSpace) :
    loopPairing D X d (g ≫ h) = loopPairing D X d g + loopPairing D X d h := by
  letI := (basedCW_isCGWH X).1
  let Y := RelativeExcision.SuspensionPairs.suspensionCW X
  let e : OriginLoop X.toBasedSpace (D.K d).toBasedSpace ≃
      basedHomotopyClasses Y.toBasedSpace (D.K d).toBasedSpace := originLoopEquiv
  obtain ⟨f, hf⟩ := Quotient.exists_rep (e g)
  obtain ⟨k, hk⟩ := Quotient.exists_rep (e h)
  have hg : g = Quotient.mk _ (suspensionLoopPath f) := by
    rw [← e.symm_apply_apply g, ← hf]
    rfl
  have hh : h = Quotient.mk _ (suspensionLoopPath k) := by
    rw [← e.symm_apply_apply h, ← hk]
    rfl
  rw [hg, hh]
  change representedStageEvaluation D Y d (Quotient.mk _ (suspensionPinchSum f k)) =
    representedStageEvaluation D Y d (Quotient.mk _ (loopSuspensionMap (suspensionLoopPath f))) +
    representedStageEvaluation D Y d (Quotient.mk _ (loopSuspensionMap (suspensionLoopPath k)))
  rw [show (Quotient.mk _ (loopSuspensionMap (suspensionLoopPath f)) :
      basedHomotopyClasses Y.toBasedSpace (D.K d).toBasedSpace) = Quotient.mk _ f
      from e.apply_symm_apply (Quotient.mk _ f),
    show (Quotient.mk _ (loopSuspensionMap (suspensionLoopPath k)) :
      basedHomotopyClasses Y.toBasedSpace (D.K d).toBasedSpace) = Quotient.mk _ k
      from e.apply_symm_apply (Quotient.mk _ k)]
  exact pinchPairing D Y rfl d f k _ (suspensionPinchSum_apply f k)


private theorem loopSuspension_precomp (X Y : BasedCW.{u}) {T : BasedSpace.{u}}
    (i : BasedMap X.toBasedSpace Y.toBasedSpace) (p : OriginPath Y.toBasedSpace T) :
    letI := (basedCW_isCGWH X).1
    letI := (basedCW_isCGWH Y).1
    loopSuspensionMap (precompOriginPath i p) = (loopSuspensionMap p).comp (suspMap i) := by
  letI := (basedCW_isCGWH X).1
  letI := (basedCW_isCGWH Y).1
  obtain ⟨q, hq, he⟩ := loopStructureComparison.2 i p
  have hp : precompOriginPath i p = q := Path.ext (funext fun t => (hq t).symm)
  rw [hp, he]

/-- The right comparison on origin loops acts by restricting linear
functionals along the suspended source structure map. -/
theorem loopPairing_precomp (D : EM.Specs.Family.{u}) (X Y : BasedCW.{u}) (d : ℕ)
    (i : BasedMap X.toBasedSpace Y.toBasedSpace)
    (p : OriginPath Y.toBasedSpace (D.K d).toBasedSpace) :
    loopPairing D X d (Quotient.mk _ (precompOriginPath i p)) =
      (loopPairing D Y d (Quotient.mk _ p)).comp (homologyMapOf F₂ (suspMap i) d).hom := by
  letI := (basedCW_isCGWH X).1
  letI := (basedCW_isCGWH Y).1
  let U := RelativeExcision.SuspensionPairs.suspensionCW X
  let V := RelativeExcision.SuspensionPairs.suspensionCW Y
  change representedStageEvaluation D U d (Quotient.mk _ (loopSuspensionMap (precompOriginPath i p))) =
    (representedStageEvaluation D V d (Quotient.mk _ (loopSuspensionMap p))).comp _
  rw [loopSuspension_precomp X Y i p]
  exact representedStageEvaluation_natural D (X := U) (Y := V) d (suspMap i) (loopSuspensionMap p)

private theorem swapSuspensions_involutive (X : BasedSpace.{u}) :
    (swapSuspensions X).comp (swapSuspensions X) = BasedMap.id _ := by
  apply BasedMap.ext
  intro z
  induction z using Quot.ind with
  | mk z =>
    obtain ⟨s, z⟩ := z
    induction z using Quot.ind
    rfl

open private homologyMapOf_comp from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_SphereWedges

private theorem swapSuspensions_homology_inv (X : BasedSpace.{u}) (d : ℤ) :
    homologyMapOf F₂ (swapSuspensions X) d ≫ homologyMapOf F₂ (swapSuspensions X) d = 𝟙 _ := by
  rw [← homologyMapOf_comp, swapSuspensions_involutive]
  exact (reducedHomologyFunctor F₂ d).map_id _

/-- In the left comparison the two interval coordinates are exchanged.
The normalized suspension followed by this same exchange gives the inverse
change of coordinates on the homology side. -/
theorem loopPairing_suspendPostcomp (D : EM.Specs.Family.{u}) (X : BasedCW.{u}) (d : ℕ)
    (p : OriginPath X.toBasedSpace (D.K d).toBasedSpace)
    (s : reducedH F₂ (suspension X.toBasedSpace).space d ⟶
      reducedH F₂ (suspension (suspension X.toBasedSpace)).space ((d : ℤ)+1))
    (hs : Realizes F₂ s) :
    letI := (basedCW_isCGWH X).1
    (loopPairing D (RelativeExcision.SuspensionPairs.suspensionCW X) (d+1)
      (Quotient.mk _ (suspendPostcompOriginPath (D.sigma d) p))).comp
      (s ≫ homologyMapOf F₂ (swapSuspensions X.toBasedSpace) ((d : ℤ)+1)).hom =
      loopPairing D X d (Quotient.mk _ p) := by
  let U := RelativeExcision.SuspensionPairs.suspensionCW X
  let V := RelativeExcision.SuspensionPairs.suspensionCW U
  letI := (basedCW_isCGWH X).1
  letI : UCompactlyGeneratedSpace.{u} (suspension X.toBasedSpace) := (basedCW_isCGWH U).1
  obtain ⟨z, hz, he⟩ := loopStructureComparison.1 (D.sigma d) p
  have hp : suspendPostcompOriginPath (D.sigma d) p = z := Path.ext (funext fun t => (hz t).symm)
  let g := (D.sigma d).comp (suspMap (loopSuspensionMap p))
  change (representedStageEvaluation D V (d+1)
      (Quotient.mk _ (loopSuspensionMap (suspendPostcompOriginPath (D.sigma d) p)))).comp
      (s ≫ homologyMapOf F₂ (swapSuspensions X.toBasedSpace) ((d : ℤ)+1)).hom =
    representedStageEvaluation D U d (Quotient.mk _ (loopSuspensionMap p))
  rw [hp, he]
  rw [representedStageEvaluation_natural D (X := V) (Y := V)]
  have h := representedSuspensionPairing D U V rfl d (loopSuspensionMap p) s hs
  change (representedStageEvaluation D V (d+1) (Quotient.mk _ g)).comp s.hom = _ at h
  rw [← h]
  change ((representedStageEvaluation D V (d+1) (Quotient.mk _ g)).comp
      (homologyMapOf F₂ (swapSuspensions X.toBasedSpace) ((d : ℤ)+1)).hom).comp _ = _
  rw [LinearMap.comp_assoc, ← ModuleCat.hom_comp, Category.assoc,
    swapSuspensions_homology_inv, Category.comp_id]

end StagePairing

section PositiveStages

open JointGeometry.StableModels.SuspensionGeometry.Specs (forwardShiftFunctor)

open JointGeometry.CellularSpectrum.Suspension.Specs (Realizes homologyMapOf)
open JointGeometry.RelativeExcision.SuspensionPairs (suspensionCW)
open JointGeometry.StableChains (stageHomologyIso)

private def stageCW (E : ConvenientSpectrum.{u}) (hE : HasCWStructure E.obj) (n : ℕ) :
    BasedCW.{u} :=
  transportBasedCW (hE.choose n) (E.obj.stage n)
    (hE.choose_spec.choose n) (hE.choose_spec.choose_spec.1 n)

private def emStages (D : EM.Specs.Family.{u}) (d : ℕ) : ConvenientSpectrum.{u} :=
  ⟨⟨fun n => (D.K (d+n)).toBasedSpace, fun n => D.sigma (d+n)⟩,
    fun n => basedCW_isCGWH (D.K (d+n))⟩

private def emPresentation (D : EM.Specs.Family.{u}) (k : ℕ → ℕ)
    (hk : ∀ n, k (n+1) = k n + 1) : Spectrum.{u} :=
  ⟨fun n => (D.K (k n)).toBasedSpace, fun n =>
    (congrArg (fun j => (D.K j).toBasedSpace) (hk n).symm) ▸ D.sigma (k n)⟩

private theorem emPresentation_congr (D : EM.Specs.Family.{u})
    (k l : ℕ → ℕ) (e : k = l) (hk : ∀ n, k (n+1) = k n + 1)
    (hl : ∀ n, l (n+1) = l n + 1) : emPresentation D k hk = emPresentation D l hl := by
  subst l
  rfl

private theorem forward_emStages (D : EM.Specs.Family.{u}) (d : ℕ) :
    forwardShiftFunctor.obj (emStages D d) = emStages D (d+1) := by
  apply ObjectProperty.FullSubcategory.ext
  exact emPresentation_congr D (fun n => d + (n+1)) (fun n => (d+1)+n) (funext fun n => by omega) (fun _ => rfl) (fun _ => rfl)

theorem emStages_eq_shift (D : EM.Specs.Family.{u}) (d : ℕ) :
    emStages D d = convenientShift (d : ℤ) (EM.Specs.spectrum D) := by
  induction d with
  | zero =>
    apply ObjectProperty.FullSubcategory.ext
    exact emPresentation_congr D (fun n => 0 + n) id (funext Nat.zero_add) (fun _ => rfl) (fun _ => rfl)
  | succ d ih =>
    rw [← forward_emStages, ih, forward_convenientShift]
    rfl

private def stageGradeIso (E : ConvenientSpectrum.{u}) (d n : ℕ) :
    (diagram E d).obj n ≅ reducedH F₂ (E.obj.stage n).space ((d+n : ℕ) : ℤ) :=
  stageHomologyIso F₂ E.obj n (d : ℤ) ≪≫
    eqToIso (congrArg (reducedH F₂ (E.obj.stage n).space) (Int.natCast_add d n).symm)

private def stagePairing (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d n : ℕ) :
    basedHomotopyClasses (E.obj.stage n) ((emStages D d).obj.stage n) ≃
      ((diagram E d).obj n →ₗ[F₂] F₂) :=
  (representedStageEvaluation D (stageCW E hE n) (d+n)).trans
    (LinearEquiv.arrowCongr (stageGradeIso E d n).toLinearEquiv.symm
      (LinearEquiv.refl F₂ F₂)).toEquiv

private theorem stagePairing_apply (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d n : ℕ)
    (a : basedHomotopyClasses (E.obj.stage n) ((emStages D d).obj.stage n)) :
    stagePairing D E hE d n a =
      (representedStageEvaluation D (stageCW E hE n) (d+n) a).comp (stageGradeIso E d n).hom.hom :=
  rfl

private theorem stagePairing_zero (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d n : ℕ) :
    stagePairing D E hE d n (Quotient.mk _
      (BasedMap.const (E.obj.stage n) ((emStages D d).obj.stage n))) = 0 := by
  rw (config := {transparency := .default}) [stagePairing_apply, evaluateConstant D (stageCW E hE n) (d+n), LinearMap.zero_comp]

private def loopStageHomology (E : ConvenientSpectrum.{u}) (d n : ℕ) :=
  reducedH F₂ (suspension (E.obj.stage n)).space ((d+n : ℕ) : ℤ)

private def loopSuspendedStageHomology (E : ConvenientSpectrum.{u}) (d n : ℕ) :=
  reducedH F₂ (suspension (suspension (E.obj.stage n))).space ((d+(n+1) : ℕ) : ℤ)

/-- The suspended-stage homology used for the origin loops identifies by
ordinary suspension with homology one degree below the class evaluation.
In these coordinates the right action is precomposition by a linear map. -/
private theorem loopCorrections (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d : ℕ) : OriginDifferenceSurjective E (emStages D d) := by
  let X n := stageCW E hE n
  let Y n := suspensionCW (X n)
  let V := loopStageHomology E d
  let W := loopSuspendedStageHomology E d
  let A := emStages D d
  choose s hs using fun n => CellularSpectrum.Suspension.cwSuspensionIso F₂ (Y n) ((d+n : ℕ) : ℤ)
  let swap (n : ℕ) : W n ≅ W n :=
    ⟨homologyMapOf F₂ (swapSuspensions (E.obj.stage n)) _,
      homologyMapOf F₂ (swapSuspensions (E.obj.stage n)) _,
      swapSuspensions_homology_inv _ _, swapSuspensions_homology_inv _ _⟩
  let transport (n : ℕ) : V n ≅ W n :=
    s n ≪≫ swap n
  let src n := loopPairing D (X n) (d+n)
  let dst n := ((suspendedOriginEquiv E A n).trans (loopPairing D (Y n) (d+(n+1)))).trans
    (LinearEquiv.arrowCongr (transport n).toLinearEquiv.symm (LinearEquiv.refl F₂ F₂)).toEquiv
  let t (n : ℕ) : V n →ₗ[F₂] V (n+1) :=
    (transport n).hom ≫ homologyMapOf F₂ (suspMap (E.obj.structureMap n)) _
      |>.hom
  apply originDifference_of_duals E A (fun n => ↥(V n)) t src dst
  · intro n g h
    simp only [dst, Equiv.trans_apply, suspendedOriginEquiv_comp]
    rw (config := {transparency := .default}) [loopPairing_comp D (Y n) (d+(n+1))]
    rfl
  · intro n g
    induction g using Quotient.ind with
    | _ p =>
      letI := (E.property n).1
      have hp := suspendedOriginEquiv_left E A n p
      change (loopPairing D (Y n) (d+(n+1))
        (suspendedOriginEquiv E A n ((stageMappingLeft E A n).map (Quotient.mk _ p)))).comp
          (transport n).hom.hom = src n (Quotient.mk _ p)
      rw [hp]
      have htransport : (transport n).hom =
          (s n).hom ≫ homologyMapOf F₂ (swapSuspensions (E.obj.stage n)) ((d+n : ℕ) + 1) := by
        rfl
      rw [htransport]
      exact loopPairing_suspendPostcomp D (X n) (d+n) p (s n).hom (hs n)
  · intro n g
    induction g using Quotient.ind with
    | _ p =>
      change (loopPairing D (Y n) (d+(n+1))
        (suspendedOriginEquiv E A n (rightOriginLoop E A n (Quotient.mk _ p)))).comp
          (transport n).hom.hom = _
      rw [suspendedOriginEquiv_right]
      have hh := loopPairing_precomp D (Y n) (X (n+1)) (d+(n+1)) (E.obj.structureMap n) p
      exact congrArg (fun a => a.comp (transport n).hom.hom) hh

private theorem stageGradeStep (E : ConvenientSpectrum.{u}) (d n : ℕ)
    (s : reducedH F₂ (E.obj.stage n).space ((d+n : ℕ) : ℤ) ⟶
      reducedH F₂ (suspension (E.obj.stage n)).space ((d+n : ℕ) + 1))
    (hs : Realizes F₂ s) :
    (stageGradeIso E d n).inv ≫ (diagram E d).map (homOfLE (Nat.le_succ n)) ≫
      (stageGradeIso E d (n+1)).hom =
        s ≫ homologyMapOf F₂ (E.obj.structureMap n) ((d+n : ℕ) + 1) := by
  simp only [stageGradeIso, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  have h := stageHomologyTransition E.obj n (d : ℤ) s hs
  simp only [eqToHom_refl, Category.comp_id] at h
  exact h

private theorem stagePairing_compatible (D : EM.Specs.Family.{u})
    (E : ConvenientSpectrum.{u}) (hE : HasCWStructure E.obj) (d n : ℕ)
    (g : BasedMap (E.obj.stage n) ((emStages D d).obj.stage n))
    (g' : BasedMap (E.obj.stage (n+1)) ((emStages D d).obj.stage (n+1))) :
    ((g'.comp (E.obj.structureMap n)).hom.HomotopicRel
      ((D.sigma (d+n)).comp (suspMap g)).hom {(suspension (E.obj.stage n)).point}) ↔
    stagePairing D E hE d n (Quotient.mk _ g) =
      (stagePairing D E hE d (n+1) (Quotient.mk _ g')).comp
        ((diagram E d).map (homOfLE (Nat.le_succ n))).hom := by
  let X := stageCW E hE n
  let Y := stageCW E hE (n+1)
  let U := suspensionCW X
  let i := E.obj.structureMap n
  obtain ⟨s, hs⟩ := CellularSpectrum.Suspension.cwSuspensionIso F₂ X ((d+n : ℕ) : ℤ)
  let left : basedHomotopyClasses U.toBasedSpace (D.K (d+n+1)).toBasedSpace :=
    Quotient.mk _ ((D.sigma (d+n)).comp (suspMap g))
  let right : basedHomotopyClasses U.toBasedSpace (D.K (d+n+1)).toBasedSpace :=
    Quotient.mk _ (g'.comp i)
  let v := representedStageEvaluation D U (d+n+1)
  have hl : (v left).comp s.hom.hom = representedStageEvaluation D X (d+n) (Quotient.mk _ g) := by
    exact representedSuspensionPairing D X U rfl (d+n) g s.hom hs
  have hr : v right = (representedStageEvaluation D Y (d+(n+1)) (Quotient.mk _ g')).comp
      (homologyMapOf F₂ i ((d+n : ℕ) + 1)).hom :=
    representedStageEvaluation_natural D (X := U) (Y := Y) (d+(n+1)) i g'
  have ht : (diagram E d).map (homOfLE (Nat.le_succ n)) ≫ (stageGradeIso E d (n+1)).hom =
      (stageGradeIso E d n).hom ≫ s.hom ≫ homologyMapOf F₂ i ((d+n : ℕ) + 1) := by
    apply (cancel_epi (stageGradeIso E d n).inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact stageGradeStep E d n s.hom hs
  let c : (reducedH F₂ (suspension (E.obj.stage n)).space ((d+n : ℕ)+1) →ₗ[F₂] F₂) ≃ₗ[F₂]
      ((diagram E d).obj n →ₗ[F₂] F₂) :=
    LinearEquiv.arrowCongr ((stageGradeIso E d n) ≪≫ s).toLinearEquiv.symm
      (LinearEquiv.refl F₂ F₂)
  have hl' : stagePairing D E hE d n (Quotient.mk _ g) = c (v left) := by
    rw [stagePairing_apply]
    exact congrArg (fun b => b.comp (stageGradeIso E d n).hom.hom) hl.symm
  have hr' : (stagePairing D E hE d (n+1) (Quotient.mk _ g')).comp
      ((diagram E d).map (homOfLE (Nat.le_succ n))).hom = c (v right) := by
    rw [stagePairing_apply]
    apply LinearMap.ext
    intro x
    let ev := representedStageEvaluation D Y (d+(n+1)) (Quotient.mk _ g')
    change ev (((diagram E d).map (homOfLE (Nat.le_succ n)) ≫ (stageGradeIso E d (n+1)).hom) x) =
      v right (((stageGradeIso E d n).hom ≫ s.hom) x)
    rw [ht, hr]
    rfl
  rw [hl', hr', c.injective.eq_iff, v.injective.eq_iff]
  exact ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

private theorem stagePairing_family (D : EM.Specs.Family.{u})
    (E : ConvenientSpectrum.{u}) (hE : HasCWStructure E.obj) (d : ℕ)
    (a : ∀ n, basedHomotopyClasses (E.obj.stage n) ((emStages D d).obj.stage n)) :
    (∃ c : CoherentStageClasses E (emStages D d), c.val = a) ↔
      ∀ n, stagePairing D E hE d n (a n) =
        (stagePairing D E hE d (n+1) (a (n+1))).comp
          ((diagram E d).map (homOfLE (Nat.le_succ n))).hom := by
  constructor
  · rintro ⟨c, rfl⟩ n
    obtain ⟨g, hg, hc⟩ := c.property
    rw [hg n, hg (n+1)]
    exact (stagePairing_compatible D E hE d n (g n) (g (n+1))).mp (hc n)
  · intro h
    choose g hg using fun n => Quotient.exists_rep (a n)
    exact ⟨⟨a, g, fun n => (hg n).symm, fun n =>
      (stagePairing_compatible D E hE d n (g n) (g (n+1))).mpr (by rw [hg n, hg (n+1)]; exact h n)⟩,
      rfl⟩

open private shiftNat_omega from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM

private theorem emStages_omega (D : EM.Specs.Family.{u}) (d : ℕ) :
    IsOmegaSpectrum (emStages D d).obj := by
  rw [emStages_eq_shift]
  exact shiftNat_omega D d

private def positiveEvaluation (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d : ℕ) : stableMap E (emStages D d) → H E d :=
  (evaluation_surjective_and_zero hE (emStages_omega D d) d
    (stagePairing D E hE d) (stagePairing_family D E hE d)
    (stagePairing_zero D E hE d) (loopCorrections D E hE d)).choose

private theorem positiveEvaluation_properties (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d : ℕ) :
    Function.Surjective (positiveEvaluation D E hE d) ∧
    (∀ a, positiveEvaluation D E hE d a = 0 ↔ a = L.map (constantSpectrumMap E (emStages D d))) ∧
    ∀ a n, (positiveEvaluation D E hE d a).comp (colimit.ι (diagram E d) n).hom =
      stagePairing D E hE d n (localizedStageClass hE (emStages_omega D d) a n) :=
  (evaluation_surjective_and_zero hE (emStages_omega D d) d
    (stagePairing D E hE d) (stagePairing_family D E hE d)
    (stagePairing_zero D E hE d) (loopCorrections D E hE d)).choose_spec

private theorem stageGradeIso_natural {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (d n : ℕ) :
    homologyMap ((chainsDiagramMap F₂ f.hom).app n) (d : ℤ) ≫ (stageGradeIso F d n).hom =
      (stageGradeIso E d n).hom ≫ homologyMapOf F₂ (f.hom.level n) (d+n : ℕ) := by
  simp only [stageGradeIso, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
  exact stageHomologyIso_natural F₂ f.hom n d

private theorem stagePairing_natural (D : EM.Specs.Family.{u}) {E F : ConvenientSpectrum.{u}}
    (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj) (d n : ℕ) (f : E ⟶ F)
    (g : BasedMap (F.obj.stage n) (D.K (d+n)).toBasedSpace) :
    stagePairing D E hE d n (Quotient.mk _ (g.comp (f.hom.level n))) =
      (stagePairing D F hF d n (Quotient.mk _ g)).comp
        (homologyMap ((chainsDiagramMap F₂ f.hom).app n) (d : ℤ)).hom := by
  rw [stagePairing_apply, stagePairing_apply]
  have h := representedStageEvaluation_natural D (X := stageCW E hE n) (Y := stageCW F hF n)
    (d+n) (f.hom.level n) g
  rw (config := {transparency := .default}) [h]
  apply LinearMap.ext
  intro x
  exact congrArg (representedStageEvaluation D (stageCW F hF n) (d+n) (Quotient.mk _ g))
    (ConcreteCategory.congr_hom (stageGradeIso_natural f d n).symm x)

private theorem positiveEvaluation_natural (D : EM.Specs.Family.{u})
    {E F : ConvenientSpectrum.{u}} (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj)
    (d : ℕ) (f : E ⟶ F) (a : stableMap F (emStages D d)) :
    positiveEvaluation D E hE d (L.map f ≫ a) =
      (positiveEvaluation D F hF d a).comp (inducedHomology F₂ f.hom (d : ℤ)).hom := by
  let U := ModuleCat.of F₂ (ULift.{u} F₂)
  let r : F₂ ≃ₗ[F₂] U := ULift.moduleEquiv.symm
  let b := positiveEvaluation D E hE d (L.map f ≫ a)
  let c := positiveEvaluation D F hF d a
  have (n : ℕ) : b.comp (colimit.ι (diagram E d) n).hom =
      (c.comp (inducedHomology F₂ f.hom (d : ℤ)).hom).comp (colimit.ι (diagram E d) n).hom := by
    obtain ⟨g, hg, hg'⟩ := localizedStageClass_natural hE hF (emStages_omega D d) f a n
    rw [(positiveEvaluation_properties D E hE d).2.2, hg', stagePairing_natural D hE hF d n f,
      ← hg, ← (positiveEvaluation_properties D F hF d).2.2]
    apply LinearMap.ext
    intro x
    change c ((homologyMap ((chainsDiagramMap F₂ f.hom).app n) (d : ℤ) ≫ colimit.ι (diagram F d) n) x) =
      c ((colimit.ι (diagram E d) n ≫ inducedHomology F₂ f.hom (d : ℤ)) x)
    unfold inducedHomology
    rw [ι_colimMap]
    rfl
  have h : ModuleCat.ofHom (r.toLinearMap.comp b) =
      ModuleCat.ofHom ((r.toLinearMap.comp c).comp (inducedHomology F₂ f.hom (d : ℤ)).hom) := by
    apply colimit.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg r (LinearMap.congr_fun (this n) x)
  apply LinearMap.ext
  intro x
  apply r.injective
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x


open private suspensionSpectrum_hom_ext from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
open private localizedForward localizedForward_fac from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

private abbrev StableHom (E F : ConvenientSpectrum.{u}) := L.obj E ⟶ L.obj F

private theorem cast_id_heq {A B : BasedSpace.{u}} (h : A = B) :
    HEq (show BasedMap A B from h ▸ BasedMap.id A) (BasedMap.id A) := by
  subst B
  rfl

private theorem cast_map_comp_id {X A B : BasedSpace.{u}} (h : A = B) (g : BasedMap X A) :
    (show BasedMap A B from h ▸ BasedMap.id A).comp (g.comp (BasedMap.id X)) =
      (show BasedMap X B from h ▸ g) := by
  subst B
  rfl

private theorem forward_cw (E : ConvenientSpectrum.{u}) (hE : HasCWStructure E.obj) :
    HasCWStructure (forwardShiftFunctor.obj E).obj := by
  obtain ⟨X, e, hp, hi, hf⟩ := hE
  exact ⟨fun n => X (n+1), fun n => e (n+1), fun n => hp (n+1),
    fun n => hi (n+1), fun n => hf (n+1)⟩

private theorem eqToHom_level_heq {E F : ConvenientSpectrum.{u}} (h : E = F) (n : ℕ) :
    HEq ((eqToHom h).hom.level n) (BasedMap.id (E.obj.stage n)) := by
  cases h
  rfl

private def stepEM (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (d : ℕ) :
    StableHom E (emStages D d) ≃ StableHom (forwardShiftFunctor.obj E) (emStages D (d+1)) :=
  (shiftHomEquiv E (emStages D d)).trans
    ((Iso.refl _).homCongr (eqToIso (congrArg L.obj (forward_emStages D d))))

private theorem stepEM_add [Preadditive stableCategory.{u}]
    (hadd : ∀ e : stableCategory.{u} ≌ stableCategory.{u}, e.functor.Additive)
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (d : ℕ)
    (a b : StableHom E (emStages D d)) :
    stepEM D E d (a+b) = stepEM D E d a + stepEM D E d b := by
  let S := StableModels.stableShiftEquivalence.{u}
  letI : S.functor.Additive := hadd S
  let i : L ⋙ S.functor ≅ forwardShiftFunctor ⋙ L := eqToIso localizedForward_fac
  let F := emStages D d
  let b' := eqToHom (congrArg L.obj (forward_emStages D d))
  change 𝟙 _ ≫ ((i.app E).inv ≫ S.functor.map (a+b) ≫ (i.app F).hom) ≫ b' =
    (𝟙 _ ≫ ((i.app E).inv ≫ S.functor.map a ≫ (i.app F).hom) ≫ b') +
      (𝟙 _ ≫ ((i.app E).inv ≫ S.functor.map b ≫ (i.app F).hom) ≫ b')
  simp only [Category.id_comp, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

private theorem stepEM_strict (D : EM.Specs.Family.{u}) {E : ConvenientSpectrum.{u}} (d : ℕ)
    (f : E ⟶ emStages D d) :
    stepEM D E d (L.map f) = L.map (forwardShiftFunctor.map f ≫ eqToHom (forward_emStages D d)) := by
  change 𝟙 _ ≫ shiftHomEquiv E (emStages D d) (L.map f) ≫
    eqToHom (congrArg L.obj (forward_emStages D d)) = _
  rw [Category.id_comp, shiftHomEquiv_strict, L.map_comp, eqToHom_map]

private theorem stageClass_step (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d n : ℕ) (a : StableHom E (emStages D d)) :
    localizedStageClass (forward_cw E hE) (emStages_omega D (d+1)) (stepEM D E d a) n =
      Equiv.cast (congrArg (basedHomotopyClasses (E.obj.stage (n+1)))
        (congrArg (fun F : ConvenientSpectrum.{u} => F.obj.stage n) (forward_emStages D d)))
        (localizedStageClass hE (emStages_omega D d) a (n+1)) := by
  obtain ⟨f, rfl⟩ := (StableModels.cwOmegaMaps E (emStages D d) hE (emStages_omega D d)).1 a
  rw [stepEM_strict, localizedStageClass_map, localizedStageClass_map]
  let g := forwardShiftFunctor.map f
  generalize forward_emStages D d = h
  change Quotient.mk _ ((g ≫ eqToHom h).hom.level n) =
    Equiv.cast (congrArg (basedHomotopyClasses (E.obj.stage (n+1)))
      (congrArg (fun F : ConvenientSpectrum.{u} => F.obj.stage n) h)) (Quotient.mk _ (g.hom.level n))
  generalize emStages D (d+1) = B at h ⊢
  cases h
  rfl

private theorem evaluate_stage_zero_add [p : Preadditive stableCategory.{u}]
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d : ℕ) (a b : StableHom E (emStages D d)) :
    representedStageEvaluation D (stageCW E hE 0) d
        (localizedStageClass hE (emStages_omega D d) (a+b) 0) =
      representedStageEvaluation D (stageCW E hE 0) d
        (localizedStageClass hE (emStages_omega D d) a 0) +
      representedStageEvaluation D (stageCW E hE 0) d
        (localizedStageClass hE (emStages_omega D d) b 0) := by
  let X := stageCW E hE 0
  let j : convenientSuspensionSpectrum X ⟶ E :=
    ⟨StableModels.Specs.suspensionSpectrumExtension (BasedMap.id X.toBasedSpace)⟩
  let T := convenientShift (d : ℤ) (EM.Specs.spectrum D)
  let eT : emStages D d ⟶ T := eqToHom (emStages_eq_shift D d)
  obtain ⟨e, he, hadd⟩ := EM.ordinaryComparisonAdditive D
  let ev (c : StableHom E (emStages D d)) :=
    reducedFieldEvaluation X.space d (e X d (L.map j ≫ c ≫ L.map eT))
  have eq (c : StableHom E (emStages D d)) :
      representedStageEvaluation D X d (localizedStageClass hE (emStages_omega D d) c 0) = ev c := by
    obtain ⟨f, rfl⟩ := (StableModels.cwOmegaMaps E (emStages D d) hE (emStages_omega D d)).1 c
    have h : L.map j ≫ L.map f ≫ L.map eT = EM.Specs.classOfMap D X d (f.hom.level 0) := by
      rw [← L.map_comp, ← L.map_comp]
      apply congrArg L.map
      apply ObjectProperty.hom_ext
      apply suspensionSpectrum_hom_ext
      let hT := EM.Specs.stage_zero_shift_nat D d
      have hz : (eT.hom.level 0) = (hT.symm ▸ BasedMap.id (D.K d).toBasedSpace) := by
        apply eq_of_heq
        exact (eqToHom_level_heq (emStages_eq_shift D d) 0).trans (cast_id_heq hT.symm).symm
      change (eT.hom.level 0).comp ((f.hom.level 0).comp (BasedMap.id X.toBasedSpace)) =
        (hT.symm ▸ f.hom.level 0)
      rw [hz]
      exact cast_map_comp_id hT.symm (f.hom.level 0)
    rw (config := {transparency := .default}) [localizedStageClass_map, representedStageEvaluation_class]
    unfold ev
    rw [h, he.1]
  rw [eq, eq, eq]
  dsimp only [ev]
  rw [Preadditive.add_comp, Preadditive.comp_add, hadd p, map_add]

private theorem evaluate_change_chart (D : EM.Specs.Family.{u}) (X Y : BasedCW.{u})
    (h : X.toBasedSpace = Y.toBasedSpace) (d d' : ℕ) (hd : d = d')
    (a : basedHomotopyClasses X.toBasedSpace (D.K d).toBasedSpace) :
    let hH := congrArg₂ (fun (Z : BasedSpace.{u}) (m : ℕ) => reducedH F₂ Z.space m) h hd
    ((eqToIso hH).toLinearEquiv.arrowCongr (LinearEquiv.refl F₂ F₂))
      (representedStageEvaluation D X d a) =
    representedStageEvaluation D Y d' (Equiv.cast (congrArg₂ basedHomotopyClasses h
      (congrArg (fun j => (D.K j).toBasedSpace) hd)) a) := by
  subst d'
  obtain ⟨Z, tx, cx, px⟩ := X
  obtain ⟨Z', ty, cy, py⟩ := Y
  dsimp at h
  subst Z'
  induction a using Quotient.ind with
  | _ a =>
    change representedStageEvaluation D ⟨Z, tx, cx, px⟩ d (Quotient.mk _ a) =
      representedStageEvaluation D ⟨Z, ty, cy, py⟩ d (Quotient.mk _ a)
    rw [representedStageEvaluation_class, representedStageEvaluation_class]


private theorem evaluate_stage_add [Preadditive stableCategory.{u}]
    (hs : ∀ e : stableCategory.{u} ≌ stableCategory.{u}, e.functor.Additive)
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d n : ℕ) (a b : StableHom E (emStages D d)) :
    representedStageEvaluation D (stageCW E hE n) (d+n)
        (localizedStageClass hE (emStages_omega D d) (a+b) n) =
      representedStageEvaluation D (stageCW E hE n) (d+n)
        (localizedStageClass hE (emStages_omega D d) a n) +
      representedStageEvaluation D (stageCW E hE n) (d+n)
        (localizedStageClass hE (emStages_omega D d) b n) := by
  induction n generalizing E d with
  | zero => exact evaluate_stage_zero_add D E hE d a b
  | succ n ih =>
    let E' := forwardShiftFunctor.obj E
    let hE' := forward_cw E hE
    let X := stageCW E hE (n+1)
    let Y := stageCW E' hE' n
    have hn : d+(n+1) = (d+1)+n := by omega
    let hH := congrArg₂ (fun (Z : BasedSpace.{u}) (m : ℕ) => reducedH F₂ Z.space m)
      (show X.toBasedSpace = Y.toBasedSpace from rfl) hn
    let t : (reducedH F₂ X.space ((d+(n+1) : ℕ) : ℤ) →ₗ[F₂] F₂) ≃ₗ[F₂]
        (reducedH F₂ Y.space (((d+1)+n : ℕ) : ℤ) →ₗ[F₂] F₂) :=
      (eqToIso hH).toLinearEquiv.arrowCongr (LinearEquiv.refl F₂ F₂)
    have h (c : StableHom E (emStages D d)) :
        t (representedStageEvaluation D X (d+(n+1))
          (localizedStageClass hE (emStages_omega D d) c (n+1))) =
        representedStageEvaluation D Y ((d+1)+n)
          (localizedStageClass hE' (emStages_omega D (d+1)) (stepEM D E d c) n) := by
      rw [stageClass_step]
      exact evaluate_change_chart D X Y rfl _ _ hn _
    apply t.injective
    rw [map_add, h, h, h, stepEM_add hs]
    exact ih E' hE' (d+1) _ _

end PositiveStages

section HomologyShift

open JointGeometry.StableModels.SuspensionGeometry.Specs (forwardShiftFunctor)
open JointGeometry.CellularSpectrum.Suspension.Specs (Realizes homologyMapOf)
open private nextIndex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

private instance : nextIndex.Final :=
  (Monotone.final_functor_iff (show Monotone Nat.succ from fun _ _ h => Nat.succ_le_succ h)).2
    (fun n => ⟨n, Nat.le_succ n⟩)

private def gradedStage (E : ConvenientSpectrum.{u}) (q : ℤ) (n : ℕ) (j : ℤ)
    (h : q + n = j) : (diagram E q).obj n ≅ reducedH F₂ (E.obj.stage n).space j :=
  StableChains.stageHomologyIso F₂ E.obj n q ≪≫
    eqToIso (congrArg (reducedH F₂ (E.obj.stage n).space) h)

private theorem gradedStage_succ (E : ConvenientSpectrum.{u}) (q : ℤ) (n : ℕ) (j : ℤ)
    (h : q + n = j) (h' : q + (n+1 : ℕ) = j+1)
    (s : reducedH F₂ (E.obj.stage n).space j ⟶
      reducedH F₂ (suspension (E.obj.stage n)).space (j+1)) (hs : Realizes F₂ s) :
    (diagram E q).map (homOfLE (Nat.le_succ n)) ≫ (gradedStage E q (n+1) (j+1) h').hom =
      (gradedStage E q n j h).hom ≫ s ≫ homologyMapOf F₂ (E.obj.structureMap n) (j+1) := by
  subst j
  simp only [gradedStage, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
  have ht := stageHomologyTransition E.obj n q s hs
  have he := congrArg (fun f => (StableChains.stageHomologyIso F₂ E.obj n q).hom ≫ f) ht
  simp only [Iso.hom_inv_id_assoc, Category.assoc] at he
  exact he

private theorem gradedStage_natural {E F : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (q : ℤ) (n : ℕ) (j : ℤ) (h : q+n = j) :
    homologyMap ((chainsDiagramMap F₂ f.hom).app n) q ≫ (gradedStage F q n j h).hom =
      (gradedStage E q n j h).hom ≫ homologyMapOf F₂ (f.hom.level n) j := by
  subst j
  simpa only [gradedStage, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id] using
    (stageHomologyIso_natural F₂ f.hom n q)

private def shiftStageIso (E : ConvenientSpectrum.{u}) (q : ℤ) (n : ℕ) :
    (diagram (forwardShiftFunctor.obj E) (q+1)).obj n ≅ (nextIndex ⋙ diagram E q).obj n :=
  gradedStage (forwardShiftFunctor.obj E) (q+1) n (q+(n+1 : ℕ)) (by omega) ≪≫
    (gradedStage E q (n+1) (q+(n+1 : ℕ)) rfl).symm

private def shiftDiagramIso (E : ConvenientSpectrum.{u}) (hE : HasCWStructure E.obj) (q : ℤ) :
    diagram (forwardShiftFunctor.obj E) (q+1) ≅ nextIndex ⋙ diagram E q := by
  let α : diagram (forwardShiftFunctor.obj E) (q+1) ⟶ nextIndex ⋙ diagram E q :=
    NatTrans.ofSequence (fun n => (shiftStageIso E q n).hom) (by
      intro n
      let E' := forwardShiftFunctor.obj E
      let j := q + ((n+1 : ℕ) : ℤ)
      obtain ⟨s, hs⟩ := CellularSpectrum.Suspension.cwSuspensionIso F₂ (stageCW E hE (n+1)) j
      have h₁ := gradedStage_succ E' (q+1) n j (by dsimp [j]; omega)
        (by dsimp [j]; omega) s.hom hs
      have h₂ := gradedStage_succ E q (n+1) j rfl (by dsimp [j]; omega) s.hom hs
      let C₀ := gradedStage E' (q+1) n j (by dsimp [j]; omega)
      let D₀ := gradedStage E q (n+1) j rfl
      let L₁ := gradedStage E' (q+1) (n+1) (j+1) (by dsimp [j]; omega)
      let R₁ := gradedStage E q (n+2) (j+1) (by dsimp [j]; omega)
      have hl : (shiftStageIso E q (n+1)).hom = L₁.hom ≫ R₁.inv := by
        change (gradedStage E' (q+1) (n+1) (q + ((n+2 : ℕ) : ℤ)) _).hom ≫
            (gradedStage E q (n+2) (q + ((n+2 : ℕ) : ℤ)) rfl).inv = _
        simp only [gradedStage, L₁, R₁, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
          Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      change (diagram E' (q+1)).map (homOfLE (Nat.le_succ n)) ≫ (shiftStageIso E q (n+1)).hom =
        (C₀.hom ≫ D₀.inv) ≫ (diagram E q).map (homOfLE (Nat.le_succ (n+1)))
      rw [hl]
      apply (cancel_mono R₁.hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h₁, h₂, Iso.inv_hom_id_assoc]
      rfl)
  letI (n : ℕ) : IsIso (α.app n) := (shiftStageIso E q n).isIso_hom
  haveI := NatIso.isIso_of_isIso_app α
  exact asIso α

/-- Passing to the next spectrum level reindexes the actual homology
diagram, including the positive prism in its successor maps. -/
def shiftHomology (E : ConvenientSpectrum.{u}) (hE : HasCWStructure E.obj) (q : ℤ) :
    modTwoHomology (forwardShiftFunctor.obj E).obj (q+1) ≅ modTwoHomology E.obj q :=
  colim.mapIso (shiftDiagramIso E hE q) ≪≫ Functor.Final.colimitIso nextIndex (diagram E q)

private theorem shiftStageIso_natural {E F : ConvenientSpectrum.{u}} (f : E ⟶ F)
    (q : ℤ) (n : ℕ) :
    homologyMap ((chainsDiagramMap F₂ (forwardShiftFunctor.map f).hom).app n) (q+1) ≫
      (shiftStageIso F q n).hom =
      (shiftStageIso E q n).hom ≫ homologyMap ((chainsDiagramMap F₂ f.hom).app (n+1)) q := by
  let j := q + ((n+1 : ℕ) : ℤ)
  let e := gradedStage E q (n+1) j rfl
  let g := gradedStage F q (n+1) j rfl
  change _ ≫ (_ ≫ g.inv) = (_ ≫ e.inv) ≫ _
  apply (cancel_mono g.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [gradedStage_natural, gradedStage_natural, Iso.inv_hom_id_assoc]
  rfl

theorem shiftHomology_natural {E F : ConvenientSpectrum.{u}}
    (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj) (f : E ⟶ F) (q : ℤ) :
    inducedHomology F₂ (forwardShiftFunctor.map f).hom (q+1) ≫ (shiftHomology F hF q).hom =
      (shiftHomology E hE q).hom ≫ inducedHomology F₂ f.hom q := by
  have h (T : ConvenientSpectrum.{u}) (hT : HasCWStructure T.obj) (n : ℕ) :
      colimit.ι (diagram (forwardShiftFunctor.obj T) (q+1)) n ≫ (shiftHomology T hT q).hom =
        (shiftStageIso T q n).hom ≫ colimit.ι (diagram T q) (n+1) := by
    change _ ≫ colimMap (shiftDiagramIso T hT q).hom ≫ _ = _
    rw [ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom]
    rfl
  apply colimit.hom_ext
  intro n
  change colimit.ι (diagram (forwardShiftFunctor.obj E) (q+1)) n ≫
    inducedHomology F₂ (forwardShiftFunctor.map f).hom (q+1) ≫ (shiftHomology F hF q).hom =
    colimit.ι (diagram (forwardShiftFunctor.obj E) (q+1)) n ≫
      (shiftHomology E hE q).hom ≫ inducedHomology F₂ f.hom q
  rw [← Category.assoc _ (shiftHomology E hE q).hom, h]
  unfold inducedHomology
  rw (config := {transparency := .default}) [ι_colimMap_assoc,
    Category.assoc (shiftStageIso E q n).hom, ι_colimMap, h F hF n]
  change homologyMap ((chainsDiagramMap F₂ (forwardShiftFunctor.map f).hom).app n) (q+1) ≫
      (shiftStageIso F q n).hom ≫ colimit.ι (diagram F q) (n+1) =
    (shiftStageIso E q n).hom ≫ homologyMap ((chainsDiagramMap F₂ f.hom).app (n+1)) q ≫
      colimit.ι (diagram F q) (n+1)
  rw [← Category.assoc, shiftStageIso_natural, Category.assoc]

end HomologyShift

section Assembly

open JointGeometry.StableModels.SuspensionGeometry.Specs (forwardShiftFunctor)
open private localizedForward localizedForward_fac from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

private theorem positiveEvaluation_add [Preadditive stableCategory.{u}]
    (hs : ∀ e : stableCategory.{u} ≌ stableCategory.{u}, e.functor.Additive)
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d : ℕ) (a b : StableHom E (emStages D d)) :
    positiveEvaluation D E hE d (a+b) =
      positiveEvaluation D E hE d a + positiveEvaluation D E hE d b := by
  apply (dualTail_bijective E d 0).injective
  apply Subtype.ext
  funext n
  have hp := (positiveEvaluation_properties D E hE d).2.2
  change (positiveEvaluation D E hE d (a+b)).comp (colimit.ι (diagram E d) (0+n)).hom =
    (positiveEvaluation D E hE d a + positiveEvaluation D E hE d b).comp
      (colimit.ι (diagram E d) (0+n)).hom
  rw [LinearMap.add_comp, hp, hp, hp, stagePairing_apply, stagePairing_apply, stagePairing_apply,
    evaluate_stage_add hs, LinearMap.add_comp]

private def positiveDualityEM [Preadditive stableCategory.{u}]
    (hs : ∀ e : stableCategory.{u} ≌ stableCategory.{u}, e.functor.Additive)
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u})
    (hE : HasCWStructure E.obj) (d : ℕ) : StableHom E (emStages D d) ≃+ H E d := by
  let e : StableHom E (emStages D d) →+ H E d :=
    AddMonoidHom.mk' (positiveEvaluation D E hE d) (positiveEvaluation_add hs D E hE d)
  have hh := positiveEvaluation_properties D E hE d
  refine AddEquiv.ofBijective e ⟨?_, hh.1⟩
  intro a b h
  have hzero : e (a-b) = 0 := by rw [map_sub, h, sub_self]
  change positiveEvaluation D E hE d (a-b) = 0 at hzero
  have hj := (hh.2.1 _).mp hzero
  change a-b = L.map (StableExact.Biproducts.constantConvenientMap E (emStages D d)) at hj
  rw [StableExact.Biproducts.localizationMap_constant] at hj
  exact sub_eq_zero.mp hj

private def positiveTarget [Preadditive stableCategory.{u}]
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (d : ℕ) :
    C D E d ≃+ StableHom E (emStages D d) :=
  let i := eqToIso (congrArg L.obj (emStages_eq_shift D d))
  { toFun a := a ≫ i.inv
    invFun a := a ≫ i.hom
    left_inv a := by simp [Category.assoc]
    right_inv a := by simp [Category.assoc]
    map_add' a b := Preadditive.add_comp _ _ _ a b i.inv }

private theorem positiveTarget_natural [Preadditive stableCategory.{u}]
    (D : EM.Specs.Family.{u}) {E F : ConvenientSpectrum.{u}} (d : ℕ) (f : E ⟶ F)
    (a : C D F d) :
    positiveTarget D E d (StableExact.Specs.restriction f (EM.Specs.spectrum D) d a) =
      L.map f ≫ positiveTarget D F d a := by
  let i := eqToIso (congrArg L.obj (emStages_eq_shift D d))
  exact Category.assoc (L.map f) a i.inv

private def CWDualityAt [Preadditive stableCategory.{u}] (q : ℤ) : Prop :=
  ∃ e : ∀ (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}), HasCWStructure E.obj →
      C D E q ≃+ H E q,
    ∀ (D : EM.Specs.Family.{u}) {E F : ConvenientSpectrum.{u}}
      (hE : HasCWStructure E.obj) (hF : HasCWStructure F.obj) (f : E ⟶ F) (a : C D F q),
      e D E hE (StableExact.Specs.restriction f (EM.Specs.spectrum D) q a) =
        dualRestriction f q (e D F hF a)

private theorem positiveDuality [Preadditive stableCategory.{u}]
    (hs : ∀ e : stableCategory.{u} ≌ stableCategory.{u}, e.functor.Additive)
    (d : ℕ) : CWDualityAt d := by
  refine ⟨fun D E hE => (positiveTarget D E d).trans (positiveDualityEM hs D E hE d), ?_⟩
  intro D E F hE hF f a
  simp only [AddEquiv.trans_apply, positiveTarget_natural]
  exact positiveEvaluation_natural D hE hF d f (positiveTarget D F d a)

private theorem shiftRepresented_add [Preadditive stableCategory.{u}]
    (hs : ∀ e : stableCategory.{u} ≌ stableCategory.{u}, e.functor.Additive)
    (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) (q : ℤ) (a b : C D E q) :
    shiftRepresented D E q (a+b) = shiftRepresented D E q a + shiftRepresented D E q b := by
  let S := StableModels.stableShiftEquivalence.{u}
  letI : S.functor.Additive := hs S
  let i : L ⋙ S.functor ≅ forwardShiftFunctor ⋙ L := eqToIso localizedForward_fac
  let F := convenientShift q (EM.Specs.spectrum D)
  let t := eqToHom (congrArg L.obj (forward_convenientShift (EM.Specs.spectrum D) q))
  change 𝟙 _ ≫ ((i.app E).inv ≫ S.functor.map (a+b) ≫ (i.app F).hom) ≫ t =
    (𝟙 _ ≫ ((i.app E).inv ≫ S.functor.map a ≫ (i.app F).hom) ≫ t) +
      (𝟙 _ ≫ ((i.app E).inv ≫ S.functor.map b ≫ (i.app F).hom) ≫ t)
  simp only [Category.id_comp, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

private theorem CWDualityAt_pred [Preadditive stableCategory.{u}]
    (hs : ∀ e : stableCategory.{u} ≌ stableCategory.{u}, e.functor.Additive)
    (q : ℤ) (hq : CWDualityAt (q+1)) : CWDualityAt q := by
  obtain ⟨e, he⟩ := hq
  let shiftC (D : EM.Specs.Family.{u}) (E : ConvenientSpectrum.{u}) :
      C D E q ≃+ C D (forwardShiftFunctor.obj E) (q+1) :=
    { shiftRepresented D E q with map_add' := shiftRepresented_add hs D E q }
  let shiftH (E : ConvenientSpectrum.{u}) (hE : HasCWStructure E.obj) :
      H (forwardShiftFunctor.obj E) (q+1) ≃+ H E q :=
    (LinearEquiv.arrowCongr (shiftHomology E hE q).toLinearEquiv
      (LinearEquiv.refl F₂ F₂)).toAddEquiv
  refine ⟨fun D E hE => ((shiftC D E).trans (e D (forwardShiftFunctor.obj E) (forward_cw E hE))).trans
    (shiftH E hE), ?_⟩
  intro D E F hE hF f a
  change shiftH E hE (e D (forwardShiftFunctor.obj E) (forward_cw E hE)
    (shiftRepresented D E q (StableExact.Specs.restriction f (EM.Specs.spectrum D) q a))) = _
  rw [shiftRepresented_natural, he D (forward_cw E hE) (forward_cw F hF)]
  let v := e D (forwardShiftFunctor.obj F) (forward_cw F hF) (shiftRepresented D F q a)
  apply LinearMap.ext
  intro x
  change v (((shiftHomology E hE q).inv ≫ inducedHomology F₂
    (forwardShiftFunctor.map f).hom (q+1)) x) =
    v ((inducedHomology F₂ f.hom q ≫ (shiftHomology F hF q).inv) x)
  apply congrArg v
  apply ConcreteCategory.congr_hom
  apply (cancel_mono (shiftHomology F hF q).hom).mp
  rw [Category.assoc, Category.assoc, shiftHomology_natural hE hF, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Represented ordinary mod-two cohomology of a sequential spectrum is
naturally the full dual of its stabilized reduced homology. -/
theorem naturalDuality : Specs.Expected.naturalDuality.{u} := by
  obtain ⟨p, hp⟩ := StableExact.Additivity.stablePreadditive.{u}
  letI := p
  have h (q : ℤ) : CWDualityAt q := by
    cases q with
    | ofNat n => exact positiveDuality hp n
    | negSucc n =>
      induction n with
      | zero =>
        apply CWDualityAt_pred hp (-1)
        rw [show (-1 : ℤ)+1 = 0 by decide]
        exact positiveDuality hp 0
      | succ n ih =>
        exact CWDualityAt_pred hp (.negSucc (n+1)) ih
  apply naturalDuality_of_cw p (fun D E hE q => (h q).choose D E hE)
  intro D E F hE hF f q a
  exact (h q).choose_spec D hE hF f a

end Assembly

end JointGeometry.StableCoefficients.RepresentedDuality
