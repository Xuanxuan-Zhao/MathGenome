import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbertPolynomial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Serre
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Group.ForwardDiff
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPerfectCohomologyModel
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations
open SchemeFoundations.LineBundles (powerLineBundle dualLineBundle tensorLineBundle)
open SchemeFoundations.LineBundleSpecs (unit)
universe u
noncomputable section
namespace GeoVolumeTwo.HilbertPolynomial
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} {F G : X.Modules} {P Q : Polynomial ℚ}

theorem unique {L : X.Modules} (h : RepresentsHilbertPolynomial p L F P)
    (g : RepresentsHilbertPolynomial p L F Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℚ))).mono ?_
  rintro _ ⟨m, rfl⟩
  obtain ⟨_, hm⟩ := h m
  obtain ⟨_, gm⟩ := g m
  exact hm.trans gm.symm

theorem eventual [CompactSpace X] (hp : ClassicallyProjective p)
    {L : LineBundle X} (hL : IsAmple L) (hF : IsCoherent F)
    (h : RepresentsHilbertPolynomial p L.val F P) :
    ∃ N : ℕ, ∀ n ≥ N, P.eval (n : ℚ) =
      (cohomologyDimension p (tensor F (intPower L.val n)) 0 : ℚ) := by
  obtain ⟨N, hN⟩ := Serre.eventual p hp L hL F hF
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hf, he⟩ := h n
  rw [Int.cast_natCast] at he
  rw [he, eulerCharacteristic, finsum_eq_single _ 0]
  · simp
  intro q hq
  have hz := ModuleCat.isZero_iff_subsingleton.mp ((hN n hn).2 q (Nat.pos_of_ne_zero hq))
  have : Subsingleton ((baseCohomology p ⊤ q).obj (tensor F (intPower L.val n))) :=
    hz
  simp [cohomologyDimension, Module.finrank_zero_of_subsingleton]

private theorem picNat (L : LineBundle X) (n : ℕ) :
    picClass (powerLineBundle L (Int.ofNat n)) = picClass L ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, ← ih]
    rfl

theorem picPower (L : LineBundle X) (m : ℤ) :
    picClass (powerLineBundle L m) = picClass L ^ m := by
  cases m with
  | ofNat n => exact (picNat L n).trans (zpow_natCast _ _).symm
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact picNat (dualLineBundle L) (n+1)

theorem transport (e : F ≅ G) (hf : HasFiniteCohomology p F) :
    ∃ hg : HasFiniteCohomology p G, eulerCharacteristic p F hf = eulerCharacteristic p G hg := by
  let E (i : ℕ) := ((baseCohomology p ⊤ i).mapIso e).toLinearEquiv
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · have := hf.1 i
    exact Module.Finite.equiv (E i)
  · obtain ⟨N, hN⟩ := hf.2
    refine ⟨N, fun i hi => ?_⟩
    have := hN i hi
    exact (E i).symm.injective.subsingleton
  · apply finsum_congr
    intro i
    unfold cohomologyDimension
    rw [(E i).finrank_eq]

theorem power {L : LineBundle X} (h : RepresentsHilbertPolynomial p L.val F P) (a : ℤ) :
    RepresentsHilbertPolynomial p (intPower L.val a) F
      (P.comp (Polynomial.C (a : ℚ) * Polynomial.X)) := by
  intro m
  have he : picClass (powerLineBundle L (a*m)) =
      picClass (powerLineBundle (powerLineBundle L a) m) := by
    rw [picPower, picPower, picPower, zpow_mul]
  obtain ⟨e⟩ : Nonempty (intPower L.val (a*m) ≅ intPower (intPower L.val a) m) :=
    Quotient.exact he
  obtain ⟨hf, hv⟩ := h (a*m)
  obtain ⟨hg, hg'⟩ := transport (LineBundles.tensorIso (Iso.refl F) e) hf
  refine ⟨hg, ?_⟩
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    ← Int.cast_mul, hv, hg']

open private coherent_isQuasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private coherent_tensor_line from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness

theorem finite [IsProper p] (hF : IsCoherent F) : HasFiniteCohomology p F := by
  refine ⟨fun i => (ProperCohomologyFiniteness.affineFiniteness p F hF i).1, ?_⟩
  obtain ⟨n, U, hu, ha⟩ := ProperPerfectCohomologyModel.exists_finite_affine_cover p
  obtain ⟨cmp, -⟩ := AffineCoverCohomology.separatedCoverComparison p U hu ha
  refine ⟨n, fun i hi => ModuleCat.isZero_iff_subsingleton.mp ?_⟩
  let C := (Specs.SchemeFoundations.AffineCoverCohomology.orderedCechValue p U).obj F
  have hz : IsZero (C.X i) :=
    LinearAlgebraicGroups.OrderedCechComparison.isZero_sheafCech_X_of_card_le
      (X := Over.mk p) U F i (by simpa using hi)
  exact ((C.sc i).isZero_homology_of_isZero_X₂ hz).of_iso
    (cmp F (coherent_isQuasicoherent hF) i)

private theorem properOfProjective (hp : ClassicallyProjective p) : IsProper p := by
  obtain ⟨n, i, hi, he⟩ := hp
  have : IsProper (projectiveSpace (Spec (CommRingCat.of k)) n).hom :=
    ProperProjectiveSpace.isProper _ n
  exact he ▸ inferInstanceAs (IsProper (i ≫ (projectiveSpace _ n).hom))

theorem noetherian (hp : ClassicallyProjective p) : AlgebraicGeometry.IsNoetherian X := by
  have := properOfProjective hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  exact AlgebraicGeometry.IsNoetherian.mk

theorem finiteTwist (hp : ClassicallyProjective p) (L : LineBundle X) (hF : IsCoherent F)
    (m : ℤ) : HasFiniteCohomology p (tensor F (intPower L.val m)) := by
  have := properOfProjective hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact finite (coherent_tensor_line hF (LineBundles.powerIsLineBundle X _ L.property m))

theorem zeroTensor (hz : IsZero F) (M : X.Modules) : IsZero (tensor F M) := by
  rw [IsZero.iff_id_eq_zero]
  apply LineBundles.tensor_hom_ext
  intro U s t
  have hs : s = 0 := by
    have he := congrArg (fun f : F ⟶ F => f.app U s) (hz.eq_of_src (𝟙 F) 0)
    simpa using he
  simp [hs, LineBundleSpecs.tensorSection]

theorem zeroEuler {L : X.Modules} (hz : IsZero F) (m : ℤ)
    (hf : HasFiniteCohomology p (tensor F (intPower L m))) :
    eulerCharacteristic p _ hf = 0 := by
  have hdim (i : ℕ) : cohomologyDimension p (tensor F (intPower L m)) i = 0 := by
    have : (baseCohomology p ⊤ i).PreservesZeroMorphisms := by
      unfold baseCohomology Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue
        Specs.SchemeFoundations.DerivedSchemeSections.cohomologyValue
        SchemeFoundations.DerivedSchemeSections.baseScalars
      constructor
      intro A B
      rw [Functor.comp_map, Functor.rightDerived_map_eq _ _ _ (P := injectiveResolution A)
        (Q := injectiveResolution B) 0 (by simp)]
      simp
    have := ModuleCat.isZero_iff_subsingleton.mp
      ((baseCohomology p ⊤ i).map_isZero (zeroTensor hz (intPower L m)))
    exact Module.finrank_zero_of_subsingleton
  simp [eulerCharacteristic, hdim]

theorem zeroPolynomial {L : X.Modules} (hz : IsZero F)
    (h : RepresentsHilbertPolynomial p L F P) : P = 0 := by
  refine unique h ?_
  intro m
  obtain ⟨hf, -⟩ := h m
  refine ⟨hf, ?_⟩
  simp [zeroEuler hz m]

section Differences
open Polynomial

private theorem constant_of_diff_zero (f : ℤ → ℚ) (h : fwdDiff 1 f = 0) (m : ℤ) :
    f m = f 0 := by
  have step (z : ℤ) : f (z+1) = f z := sub_eq_zero.mp (congrFun h z)
  induction m using Int.inductionOn' with
  | b => exact 0
  | zero => rfl
  | succ z _ ih => exact (step z).trans ih
  | pred z _ ih => exact (show f (z-1) = f z by simpa using (step (z-1)).symm).trans ih

private theorem diffMonomial (d : ℕ) :
    (fwdDiff 1)^[d] (fun m : ℤ => (m : ℚ)^d) = fun _ => (d.factorial : ℚ) := by
  have commute (n : ℕ) (f : ℚ → ℚ) :
      (fwdDiff 1)^[n] (fun m : ℤ => f m) = fun m : ℤ => (fwdDiff 1)^[n] f m := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext z
      simp [fwdDiff]
  rw [commute d (fun x => x^d), fwdDiff_iter_eq_factorial]
  funext m
  simp

/-- Discrete integration over all integers, with the top coefficient retained. -/
theorem polynomial_of_difference (f : ℤ → ℚ) (d : ℕ) (c : ℚ)
    (h : (fwdDiff 1)^[d] f = fun _ => c) :
    ∃ P : Polynomial ℚ, (∀ m : ℤ, P.eval (m : ℚ) = f m) ∧
      P.natDegree ≤ d ∧ P.coeff d = c / d.factorial := by
  induction d generalizing f c with
  | zero =>
    change f = _ at h
    subst f
    exact ⟨C c, by simp⟩
  | succ d ih =>
    let a := c / ((d+1).factorial : ℚ)
    let g := f + (-a) • (fun m : ℤ => (m : ℚ)^(d+1))
    have hg : (fwdDiff 1)^[d+1] g = 0 := by
      unfold g
      rw [fwdDiff_iter_add, h, fwdDiff_iter_const_smul, diffMonomial]
      funext m
      simp [a, div_mul_cancel₀ c (show ((d+1).factorial : ℚ) ≠ 0 by positivity)]
    rw [Function.iterate_succ_apply'] at hg
    obtain ⟨R, hr, hd, -⟩ := ih g _ (funext (constant_of_diff_zero _ hg))
    refine ⟨R + C a * Polynomial.X^(d+1), ?_, natDegree_add_le_of_degree_le
      (hd.trans (Nat.le_succ _)) (natDegree_C_mul_X_pow_le _ _), ?_⟩
    · intro m
      simp [hr, g]
    · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd)]
      simp [a]

end Differences

open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open scoped TensorProduct
variable (K : Type u) [Field K] [Algebra k K]
set_option maxHeartbeats 800000 in
theorem extension [IsProper p] (hF : IsCoherent F) (hf : HasFiniteCohomology p F) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let B := moduleBaseChange (Over.mk p) g
    let q := structureMap (Over.mk p) g
    ∃ hg : HasFiniteCohomology q (B.obj F),
      eulerCharacteristic p F hf = eulerCharacteristic q (B.obj F) hg := by
  intro g B q
  let φ := algebraMap k K
  have hφ : φ.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  let : Algebra k K := φ.toAlgebra
  have comparison (i : ℕ) :
      Nonempty ((K ⊗[k] ((baseCohomology p ⊤ i).obj F)) ≃ₗ[K]
        ((baseCohomology q ⊤ i).obj (B.obj F))) := by
    have : QuasiCompact (Over.mk p).hom := inferInstanceAs (QuasiCompact p)
    have : QuasiSeparated (Over.mk p).hom := inferInstanceAs (QuasiSeparated p)
    obtain ⟨e, -⟩ := FlatAffineCochainBaseChange.flatBaseChange φ hφ
      (Over.mk p) F (coherent_isQuasicoherent hF) i
    let t := (ModuleCat.extendScalars φ).mapIso ((sectionCohomologyIso p i).app F).symm ≪≫
      e ≪≫ (sectionCohomologyIso q i).app (B.obj F)
    exact ⟨t.toLinearEquiv⟩
  have dim (i : ℕ) : cohomologyDimension p F i = cohomologyDimension q (B.obj F) i := by
    obtain ⟨e⟩ := comparison i
    unfold cohomologyDimension
    rw [← e.finrank_eq, Module.finrank_baseChange]
  have fin (i : ℕ) : Module.Finite K ((baseCohomology q ⊤ i).obj (B.obj F)) := by
    obtain ⟨e⟩ := comparison i
    have := hf.1 i
    exact Module.Finite.equiv e
  refine ⟨⟨fin, ?_⟩, ?_⟩
  · obtain ⟨N, hN⟩ := hf.2
    refine ⟨N, fun i hi => ?_⟩
    have := fin i
    have := hN i hi
    refine (Module.finrank_zero_iff (R := K)).mp ?_
    change cohomologyDimension q (B.obj F) i = 0
    rw [← dim]
    exact Module.finrank_zero_of_subsingleton
  · apply finsum_congr
    intro i
    rw [dim]

section Pull
open scoped AlgebraicGeometry
open LineBundles (pullbackTensorHom pullbackUnitIso tensorIso tensorUnitLeft tensorMap
  pullbackTensorHom_section tensorMap_section pullbackSection)
open private pullbackTensor_hom_ext pullbackUnitIso_section pullbackSection_map
  tensorUnitLeft_section pullbackTensorHom_naturality pullbackTensorHom_comp
  pullbackTensorHom_of_openImmersion isIso_of_locally_app isIso_app_of_restrictIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {Y : Scheme.{u}} (f : Y ⟶ X)
private theorem trivialPull (M : X.Modules) :
    IsIso (pullbackTensorHom f (unit X) M) := by
  let E := tensorIso (pullbackUnitIso f) (Iso.refl ((modulePullback f).obj M)) ≪≫
    tensorUnitLeft _
  have h : pullbackTensorHom f (unit X) M ≫ E.hom =
      (modulePullback f).map (tensorUnitLeft M).hom := by
    apply pullbackTensor_hom_ext f
    intro U r s
    dsimp only [E, Iso.trans_hom, modulePullback]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackTensorHom_section,
      pullbackSection_map, tensorUnitLeft_section]
    change (tensorUnitLeft _).hom.app _ ((tensorMap (pullbackUnitIso f).hom (𝟙 _)).app _
      (LineBundleSpecs.tensorSection _ _ _ (pullbackSection f r) (pullbackSection f s))) = _
    rw [tensorMap_section, tensorUnitLeft_section, pullbackUnitIso_section]
    exact (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app_smul r s).symm
  rw [← isIso_comp_right_iff _ E.hom, h]
  infer_instance

private theorem framedPull {L : X.Modules} (e : L ≅ unit X) (M : X.Modules) :
    IsIso (pullbackTensorHom f L M) := by
  let E := tensorIso ((modulePullback f).mapIso e) ((modulePullback f).mapIso (Iso.refl M))
  have h := pullbackTensorHom_naturality f e.hom (𝟙 M)
  change (modulePullback f).map (tensorIso e (Iso.refl M)).hom ≫ pullbackTensorHom f _ _ =
    pullbackTensorHom f L M ≫ E.hom at h
  have := trivialPull f M
  rw [← isIso_comp_right_iff _ E.hom, ← h]
  infer_instance

private theorem compCriterion {Z : Scheme.{u}} (i : Z ⟶ Y) (L M : X.Modules)
    [IsIso (pullbackTensorHom i ((modulePullback f).obj L) ((modulePullback f).obj M))] :
    IsIso (pullbackTensorHom (i ≫ f) L M) ↔
      IsIso ((modulePullback i).map (pullbackTensorHom f L M)) := by
  have : IsIso (tensorMap ((Scheme.Modules.pullbackComp i f).hom.app L)
      ((Scheme.Modules.pullbackComp i f).hom.app M)) :=
    (tensorIso ((Scheme.Modules.pullbackComp i f).app L)
      ((Scheme.Modules.pullbackComp i f).app M)).isIso_hom
  rw [pullbackTensorHom_comp, isIso_comp_left_iff, ← Category.assoc,
    isIso_comp_right_iff, isIso_comp_right_iff]

set_option maxHeartbeats 600000 in
theorem pullTensorLine {L : X.Modules} (hL : LineBundleSpecs.IsLineBundle L) (M : X.Modules) :
    IsIso (pullbackTensorHom f L M) := by
  apply isIso_of_locally_app
  intro y
  obtain ⟨U, hy, ⟨e⟩⟩ := hL (f y)
  let i := (f ⁻¹ᵁ U).ι
  let j := U.ι
  let g := f ∣_ U
  have := framedPull g ((Scheme.Modules.restrictFunctorIsoPullback j).symm.app L ≪≫ e)
    ((modulePullback j).obj M)
  have := pullbackTensorHom_of_openImmersion j L M
  have hj : IsIso (pullbackTensorHom (g ≫ j) L M) :=
    (compCriterion j g L M).mpr (by infer_instance)
  have := pullbackTensorHom_of_openImmersion i ((modulePullback f).obj L) ((modulePullback f).obj M)
  have hi := (compCriterion f i L M).mp ((morphismRestrict_ι f U) ▸ hj)
  have hr : IsIso ((Scheme.Modules.restrictFunctor i).map (pullbackTensorHom f L M)) := by
    let η := (Scheme.Modules.restrictFunctorIsoPullback i).hom
    rw [← isIso_comp_right_iff _ (η.app _), η.naturality]
    infer_instance
  exact ⟨f ⁻¹ᵁ U, hy, fun V hv => isIso_app_of_restrictIso _ hv hr⟩

theorem pullTwist (L : LineBundle X) (M : X.Modules) (m : ℤ) :
    Nonempty ((modulePullback f).obj (tensor M (intPower L.val m)) ≅
      tensor ((modulePullback f).obj M) (intPower ((modulePullback f).obj L.val) m)) := by
  have he : picClass (LineBundles.pullbackLineBundle f (powerLineBundle L m)) =
      picClass (powerLineBundle (LineBundles.pullbackLineBundle f L) m) := by
    change LineBundles.pullbackPic f (picClass (powerLineBundle L m)) = _
    rw [picPower, map_zpow, picPower]
    rfl
  obtain ⟨e⟩ : Nonempty ((modulePullback f).obj (intPower L.val m) ≅
    intPower ((modulePullback f).obj L.val) m) := Quotient.exact he
  have := pullTensorLine f (LineBundles.powerIsLineBundle X _ L.property m) M
  exact ⟨(modulePullback f).mapIso (LineBundles.tensorSymmetry _ _) ≪≫
    asIso (pullbackTensorHom f _ _) ≪≫ LineBundles.tensorSymmetry _ _ ≪≫
    tensorIso (Iso.refl _) e⟩

end Pull

theorem fieldExtension [IsProper p] {L : LineBundle X} (hF : IsCoherent F)
    (h : RepresentsHilbertPolynomial p L.val F P) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let B := moduleBaseChange (Over.mk p) g
    RepresentsHilbertPolynomial (structureMap (Over.mk p) g) (B.obj L.val) (B.obj F) P := by
  intro g B m
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨hf, he⟩ := h m
  obtain ⟨hg, he'⟩ := extension K
    (coherent_tensor_line hF (LineBundles.powerIsLineBundle X _ L.property m)) hf
  obtain ⟨e⟩ := pullTwist (projection (Over.mk p) g) L F m
  obtain ⟨ht, he''⟩ := transport e hg
  exact ⟨ht, he.trans (congrArg Int.cast (he'.trans he''))⟩

def chi (hp : ClassicallyProjective p) (L : LineBundle X) (hF : IsCoherent F) (m : ℤ) : ℚ :=
  eulerCharacteristic p _ (finiteTwist hp L hF m)

theorem integrate (hp : ClassicallyProjective p) (L : LineBundle X) (hF : IsCoherent F)
    (d : ℕ) (c : ℚ) (h : (fwdDiff 1)^[d] (chi hp L hF) = fun _ => c) :
    ∃ P : Polynomial ℚ, RepresentsHilbertPolynomial p L.val F P ∧
      P.natDegree ≤ d ∧ P.coeff d = c / d.factorial := by
  obtain ⟨P, he, hd, hc⟩ := polynomial_of_difference _ _ _ h
  exact ⟨P, fun m => ⟨finiteTwist hp L hF m, he m⟩, hd, hc⟩

theorem unitCoherent (hp : ClassicallyProjective p) : IsCoherent (unit X) := by
  have := properOfProjective hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact FiniteTwistPresentations.lineBundle_coherent _ (LineBundles.unitIsLineBundle X)

section Additivity
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open private rankExact rankMono from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
open private baseCohomologyIsCohomological from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
open private tensorRight tensorRightComp tensorRightCongr tensorRightUnit from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness

private theorem sumTo (h : HasFiniteCohomology p F) {n : ℕ}
    (hn : ∀ q ≥ n, Subsingleton ((baseCohomology p ⊤ q).obj F)) :
    eulerCharacteristic p F h =
      ∑ q ∈ Finset.range n, (-1 : ℤ)^q * (cohomologyDimension p F q : ℤ) := by
  apply finsum_eq_finsetSum_of_support_subset
  intro q hq
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! h
  have := hn q h
  apply hq
  simp [cohomologyDimension, Module.finrank_zero_of_subsingleton]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
theorem eulerAdd {S : ShortComplex X.Modules} (hs : S.ShortExact)
    (a : HasFiniteCohomology p S.X₁) (b : HasFiniteCohomology p S.X₂)
    (c : HasFiniteCohomology p S.X₃) :
    eulerCharacteristic p _ b = eulerCharacteristic p _ a + eulerCharacteristic p _ c := by
  let T := DerivedSchemeSections.baseCohomologySystem p ⊤
  have ht : IsCohomological T := baseCohomologyIsCohomological p
  let r {A B : ModuleCat.{u} k} (v : A ⟶ B) : ℤ := Module.finrank k (LinearMap.range v.hom)
  let δ : ℕ → ℤ := fun n => Nat.casesOn n 0 (fun i => r (T.δ hs i))
  let h (M : X.Modules) (i : ℕ) : ℤ := cohomologyDimension p M i
  have step (i : ℕ) : h S.X₂ i - h S.X₁ i - h S.X₃ i = -δ i - δ (i+1) := by
    have fb := b.1 i
    have fc := c.1 i
    have : Module.Finite k ((T.value i).obj S.X₂) := b.1 i
    have : Module.Finite k ((T.value i).obj S.X₃) := c.1 i
    have hb : h S.X₂ i = r ((T.value i).map S.f) + r ((T.value i).map S.g) :=
      rankExact (ht.exact₂ hs i)
    have hc : h S.X₃ i = r ((T.value i).map S.g) + δ (i+1) := rankExact (ht.exact₃ hs i)
    have ha : h S.X₁ i = δ i + r ((T.value i).map S.f) := by
      cases i with
      | zero =>
        have := ht.mono_zero hs
        change _ = 0 + _
        simp only [zero_add, r, rankMono]
        rfl
      | succ i =>
        have fa := a.1 (i+1)
        have : Module.Finite k ((T.value (i+1)).obj S.X₁) := a.1 _
        exact rankExact (ht.exact₁ hs i)
    omega
  obtain ⟨i, hi⟩ := a.2
  obtain ⟨j, hj⟩ := b.2
  obtain ⟨l, hl⟩ := c.2
  let N := i+j+l+1
  have endRank : δ N = 0 := by
    have : Subsingleton ((T.value N).obj S.X₁) := hi N (by unfold N; omega)
    exact Int.ofNat_eq_zero.mpr (Module.finrank_eq_zero_of_subsingleton k
      (LinearMap.range (T.δ hs (i+j+l)).hom))
  have telescopes (n : ℕ) :
      ∑ q ∈ Finset.range n, (-1 : ℤ)^q * (h S.X₂ q - h S.X₁ q - h S.X₃ q) =
        (-1 : ℤ)^n * δ n := by
    induction n with
    | zero => simp [δ]
    | succ n ih => rw [Finset.sum_range_succ, ih, step, pow_succ]; ring
  have eq := telescopes N
  simp only [endRank, mul_zero, mul_sub, Finset.sum_sub_distrib, h] at eq
  rw [sumTo b (n := N) (fun q hq => hj q (by unfold N at hq; omega)),
      sumTo a (n := N) (fun q hq => hi q (by unfold N at hq; omega)),
      sumTo c (n := N) (fun q hq => hl q (by unfold N at hq; omega))]
  omega

private def tensorEquivalence (L : LineBundle X) (m : ℤ) : X.Modules ≌ X.Modules := by
  have cancel (n : ℤ) :
      Nonempty (tensor (intPower L.val n) (intPower L.val (-n)) ≅ unit X) := by
    have he : picClass (tensorLineBundle (powerLineBundle L n) (powerLineBundle L (-n))) =
        picClass (LineBundles.trivialLineBundle X) := by
      change picClass (powerLineBundle L n) * picClass (powerLineBundle L (-n)) = 1
      rw [picPower, picPower, zpow_neg, mul_inv_cancel]
    exact Quotient.exact he
  let e := Classical.choice (cancel m)
  exact CategoryTheory.Equivalence.mk (tensorRight (intPower L.val m))
    (tensorRight (intPower L.val (-m)))
    (tensorRightComp _ _ ≪≫ tensorRightCongr e ≪≫ tensorRightUnit X).symm
    (tensorRightComp _ _ ≪≫ tensorRightCongr (LineBundles.tensorSymmetry _ _ ≪≫ e) ≪≫
      tensorRightUnit X)

theorem chiAdd (hp : ClassicallyProjective p) (L : LineBundle X)
    {S : ShortComplex X.Modules} (hs : S.ShortExact)
    (ha : IsCoherent S.X₁) (hb : IsCoherent S.X₂) (hc : IsCoherent S.X₃) :
    chi hp L hb = chi hp L ha + chi hp L hc := by
  funext m
  have he := eulerAdd (hs.map_of_exact (tensorEquivalence L m).functor)
    (finiteTwist hp L ha m) (finiteTwist hp L hb m) (finiteTwist hp L hc m)
  exact (congrArg (Int.cast : ℤ → ℚ) he).trans (Int.cast_add _ _)

end Additivity
section Devissage
open TopologicalSpace
open private moduleSupport stalk stalk_preservesFiniteColimits stalk_preservesFiniteLimits
  support_subset_of_mono support_kernel_cokernel_excludes_of_restrict
  support_congr support_restrict support_closed isZero_of_support_empty
  coherent_biprod coherent_span_of_restrict_iso restrict_preservesFiniteLimits
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open CoherentModules (coherent_kernel_cokernel coherent_extension coherent_iff_finite_affine_sections)

private theorem suppEpi (a : F ⟶ G) [Epi a] : moduleSupport G ⊆ moduleSupport F := by
  intro x hx hz
  have : PreservesFiniteColimits (stalk X x) := stalk_preservesFiniteColimits X x
  exact hx (IsZero.of_epi_eq_zero ((stalk X x).map a) (hz.eq_zero_of_src _))

private theorem suppSum (F G : X.Modules) :
    moduleSupport (F ⊞ G) ⊆ moduleSupport F ∪ moduleSupport G := by
  intro x hx
  by_contra h
  have hf : IsZero ((stalk X x).obj F) := by
    by_contra h'
    exact h (.inl h')
  have hg : IsZero ((stalk X x).obj G) := by
    by_contra h'
    exact h (.inr h')
  have : PreservesFiniteLimits (stalk X x) := stalk_preservesFiniteLimits X x
  apply hx
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biprod.total]
  have : PreservesFiniteColimits (stalk X x) := stalk_preservesFiniteColimits X x
  let := preservesBinaryBiproducts_of_preservesBinaryProducts (stalk X x)
  have : (stalk X x).Additive := Functor.additive_of_preservesBinaryBiproducts _
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, hf.eq_zero_of_tgt ((stalk X x).map (biprod.fst : F ⊞ G ⟶ F)), hg.eq_zero_of_tgt ((stalk X x).map (biprod.snd : F ⊞ G ⟶ G))]
  simp

private theorem monoFirst {C : Type*} [Category* C] {A B D : C} {a : A ⟶ B} {b : B ⟶ D}
    (h : IsIso (a ≫ b)) : Mono a := mono_of_mono a b

private theorem smallerSpan [IsLocallyNoetherian X] (hF : IsCoherent F) (hG : IsCoherent G)
    (U : X.Opens) (e : F.restrict U.ι ≅ G.restrict U.ι) :
    ∃ (H : X.Modules) (_ : IsCoherent H) (a : H ⟶ F) (b : H ⟶ G),
      moduleSupport H ⊆ moduleSupport F ∪ moduleSupport G ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map b) := by
  obtain ⟨D, a, b, ha, hb⟩ := coherent_span_of_restrict_iso
    coherent_iff_finite_affine_sections coherent_extension U.ι hF hG e
  let t := biprod.lift a b
  let i := Abelian.image.ι t
  let g := Abelian.factorThruImage t
  have he := coherent_biprod coherent_extension hF hG
  have hi : IsCoherent (Abelian.image t) := (coherent_kernel_cokernel (cokernel.π t) he
    (coherent_kernel_cokernel t D.property he).2).1
  refine ⟨_, hi, i ≫ biprod.fst, i ≫ biprod.snd,
    (support_subset_of_mono i).trans (suppSum _ _), ?_⟩
  let R := Scheme.Modules.restrictFunctor U.ι
  have h₁ : IsIso (R.map g ≫ R.map (i ≫ biprod.fst)) := by
    rw [← Functor.map_comp, ← Category.assoc, Abelian.image.fac, biprod.lift_fst]
    exact ha
  have h₂ : IsIso (R.map g ≫ R.map (i ≫ biprod.snd)) := by
    rw [← Functor.map_comp, ← Category.assoc, Abelian.image.fac, biprod.lift_snd]
    exact hb
  have : Mono (R.map g) := monoFirst h₁
  have : IsIso (R.map g) := isIso_of_mono_of_epi _
  exact ⟨(isIso_comp_left_iff _ _).mp h₁, (isIso_comp_left_iff _ _).mp h₂⟩

private def Killed (f : ℤ → ℚ) : Prop := ∃ n : ℕ, (fwdDiff 1)^[n] f = 0

private theorem killedSub {f g : ℤ → ℚ} (hf : Killed f) (hg : Killed g) :
    Killed (f - g) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  have stay (d : ℕ) : (fwdDiff 1)^[d] (0 : ℤ → ℚ) = 0 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply', ih]; ext; simp [fwdDiff]
  have h₁ : (fwdDiff 1)^[n+m] f = 0 := by
    rw [Nat.add_comm, Function.iterate_add_apply, hn, stay]
  have h₂ : (fwdDiff 1)^[n+m] g = 0 := by rw [Function.iterate_add_apply, hm, stay]
  refine ⟨n+m, ?_⟩
  have eq := fwdDiff_iter_add (1 : ℤ) (f-g) g (n+m)
  rwa [sub_add_cancel, h₁, h₂, add_zero, eq_comm] at eq

private theorem chiMap [IsLocallyNoetherian X] {W : (ℤ → ℚ) → Prop}
    (sub : ∀ {f g}, W f → W g → W (f-g)) (hp : ClassicallyProjective p)
    (L : LineBundle X) (a : F ⟶ G) (hF : IsCoherent F) (hG : IsCoherent G)
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (ha : IsIso ((Scheme.Modules.restrictFunctor j).map a)) (y : Y)
    (small : ∀ {H : X.Modules} (h : IsCoherent H), j y ∉ moduleSupport H →
      moduleSupport H ⊆ moduleSupport F ∪ moduleSupport G → W (chi hp L h)) :
    W (chi hp L hF - chi hp L hG) := by
  let R := Scheme.Modules.restrictFunctor j
  have : PreservesFiniteLimits R := restrict_preservesFiniteLimits _
  let g := Abelian.factorThruImage a
  let i := Abelian.image.ι a
  have his : IsIso (R.map g ≫ R.map i) := by rw [← Functor.map_comp, Abelian.image.fac]; exact ha
  have : Mono (R.map g) := monoFirst his
  have : IsIso (R.map g) := isIso_of_mono_of_epi _
  have hi := (isIso_comp_left_iff _ _).mp his
  have hI : IsCoherent (Abelian.image a) :=
    (coherent_kernel_cokernel (cokernel.π a) hG (coherent_kernel_cokernel a hF hG).2).1
  have hk := (coherent_kernel_cokernel g hF hI).1
  have hc := (coherent_kernel_cokernel i hI hG).2
  have h₁ := small hk
    (support_kernel_cokernel_excludes_of_restrict j g y inferInstance).1
    ((support_subset_of_mono (kernel.ι g)).trans Set.subset_union_left)
  have h₂ := small hc
    (support_kernel_cokernel_excludes_of_restrict j i y hi).2
    ((suppEpi (cokernel.π i)).trans Set.subset_union_right)
  have e₁ := chiAdd hp L (S := ShortComplex.mk (kernel.ι g) g (kernel.condition g))
    (.mk' (ShortComplex.exact_kernel g) inferInstance inferInstance) hk hF hI
  have e₂ := chiAdd hp L (S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i))
    (.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance) hI hG hc
  change chi hp L hF = chi hp L hk + chi hp L hI at e₁
  change chi hp L hG = chi hp L hI + chi hp L hc at e₂
  rw [e₁, e₂, add_comm (chi hp L hk), add_sub_add_left_eq_sub]
  exact sub h₁ h₂

private theorem shiftChi (hp : ClassicallyProjective p) (L : LineBundle X)
    (hF : IsCoherent F) (hG : IsCoherent (tensor F L.val)) (m : ℤ) :
    chi hp L hG m = chi hp L hF (m+1) := by
  have he : picClass (tensorLineBundle L (powerLineBundle L m)) =
      picClass (powerLineBundle L (m+1)) := by
    change picClass L * picClass (powerLineBundle L m) = _
    rw [picPower, picPower, zpow_add, zpow_one, mul_comm]
  obtain ⟨e⟩ : Nonempty (tensor L.val (intPower L.val m) ≅ intPower L.val (m+1)) :=
    Quotient.exact he
  obtain ⟨_, eq⟩ := transport (LineBundles.tensorAssociator _ _ _ ≪≫
    LineBundles.tensorIso (Iso.refl F) e) (finiteTwist hp L hG m)
  exact congrArg Int.cast eq

private theorem twistLocal (F : X.Modules) (L : LineBundle X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty ((tensor F L.val).restrict U.ι ≅ F.restrict U.ι) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := L.property x
  exact ⟨U, hx, ⟨LineBundles.tensorRestrictIso _ _ _ ≪≫
    LineBundles.tensorIso (Iso.refl _) e ≪≫ LineBundles.tensorUnitRight _⟩⟩

private theorem twistSupp (F : X.Modules) (L : LineBundle X) :
    moduleSupport (tensor F L.val) ⊆ moduleSupport F := by
  intro x hx
  obtain ⟨U, hu, ⟨e⟩⟩ := twistLocal F L x
  have eq := support_congr e
  rw [support_restrict, support_restrict] at eq
  have h : (⟨x, hu⟩ : U) ∈ U.ι ⁻¹' moduleSupport (tensor F L.val) := hx
  rw [eq] at h
  exact h

/-- On an open trivializing the line bundle, the sheaf agrees with its twist.
A coherent span gives two comparisons whose kernels and cokernels miss the
chosen point. Additivity puts their difference in the same subgroup. -/
private theorem differenceStep [IsNoetherian X] (hp : ClassicallyProjective p)
    (L : LineBundle X) (T : Closeds X) {W : (ℤ → ℚ) → Prop}
    (sub : ∀ {f g}, W f → W g → W (f-g))
    (ih : ∀ S : Closeds X, S < T → ∀ {M : X.Modules} (hm : IsCoherent M),
      moduleSupport M ⊆ (S : Set X) → W (chi hp L hm))
    (x : X) (hx : x ∈ T) (hF : IsCoherent F) (hT : moduleSupport F ⊆ (T : Set X)) :
    W (fwdDiff 1 (chi hp L hF)) := by
  obtain ⟨U, hu, ⟨e⟩⟩ := twistLocal F L x
  let G := tensor F L.val
  have hG : IsCoherent G := coherent_tensor_line hF L.property
  have hg : moduleSupport G ⊆ (T : Set X) := (twistSupp F L).trans hT
  obtain ⟨H, hH, a, b, hsub, ha, hb⟩ := smallerSpan hG hF U e
  have hh := hsub.trans (Set.union_subset hg hT)
  have sm {M : X.Modules} (hm : IsCoherent M) (hmx : x ∉ moduleSupport M)
      (hs : moduleSupport M ⊆ (T : Set X)) : W (chi hp L hm) := by
    let S : Closeds X := ⟨moduleSupport M, support_closed coherent_iff_finite_affine_sections hm⟩
    have hlt : S < T := lt_of_le_not_ge hs (fun hle => hmx (hle hx))
    exact ih S hlt hm Set.Subset.rfl
  have ca := chiMap sub hp L a hH hG U.ι ha ⟨x, hu⟩
    (fun hm hmx hs => sm hm hmx (hs.trans (Set.union_subset hh hg)))
  have cb := chiMap sub hp L b hH hF U.ι hb ⟨x, hu⟩
    (fun hm hmx hs => sm hm hmx (hs.trans (Set.union_subset hh hT)))
  have cd := sub cb ca
  rw [sub_sub_sub_cancel_left] at cd
  have eq : chi hp L hG - chi hp L hF = fwdDiff 1 (chi hp L hF) := by
    funext m
    exact congrArg (· - chi hp L hF m) (shiftChi hp L hF hG m)
  rw [eq] at cd
  exact cd

private theorem differenceVanishing [IsNoetherian X] (hp : ClassicallyProjective p)
    (L : LineBundle X) (T : Closeds X) :
    ∀ {F : X.Modules} (hF : IsCoherent F), moduleSupport F ⊆ (T : Set X) →
      Killed (chi hp L hF) := by
  induction T using WellFoundedLT.induction with
  | ind T ih =>
    intro F hF hT
    by_cases h : (moduleSupport F).Nonempty
    · obtain ⟨x, hx⟩ := h
      have cd := differenceStep hp L T killedSub ih x (hT hx) hF hT
      obtain ⟨n, hn⟩ := cd
      exact ⟨n+1, by rw [Function.iterate_succ_apply, hn]⟩
    · have hz := isZero_of_support_empty F (Set.not_nonempty_iff_eq_empty.mp h)
      refine ⟨0, ?_⟩
      change chi hp L hF = 0
      funext m
      simp [chi, zeroEuler hz m]

/-- Polynomiality holds for every line bundle, even without ampleness. -/
theorem polynomiality (hp : ClassicallyProjective p) (L : LineBundle X) (hF : IsCoherent F) :
    ∃ P : Polynomial ℚ, RepresentsHilbertPolynomial p L.val F P := by
  have := noetherian hp
  obtain ⟨n, hn⟩ := differenceVanishing hp L ⊤ hF (Set.subset_univ _)
  obtain ⟨P, hP, -⟩ := integrate hp L hF n 0 hn
  exact ⟨P, hP⟩

end Devissage

open private generates_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open scoped AlgebraicGeometry

private theorem sectionsNonzero (L : LineBundle X) (n : ℤ) (hn : ¬ IsZero F)
    {I : Type u} {s : I → Γ(tensor F (intPower L.val n), ⊤)}
    (hs : LineBundleSpecs.Generates _ s) :
    Nontrivial ((baseCohomology p ⊤ 0).obj (tensor F (intPower L.val n))) := by
  let M := tensor F (intPower L.val n)
  by_contra! hz
  obtain ⟨e, -⟩ := ZCoh.degreeZero.2 p ⊤
  have hsub : Subsingleton Γ(M, ⊤) := (e.app M).toLinearEquiv.symm.injective.subsingleton
  have hzero : IsZero M := by
    rw [IsZero.iff_id_eq_zero]
    exact (generates_iff s).mp hs _ _ (fun _ => Subsingleton.elim _ _)
  apply hn
  let E := tensorEquivalence L n
  rw [IsZero.iff_id_eq_zero]
  apply E.functor.map_injective
  exact hzero.eq_of_src _ _

open Filter in
theorem leadingPositive [CompactSpace X] (hp : ClassicallyProjective p) {L : LineBundle X}
    (hL : IsAmple L) (hF : IsCoherent F) (hn : ¬ IsZero F)
    (h : RepresentsHilbertPolynomial p L.val F P) : 0 < P.leadingCoeff := by
  obtain ⟨N, he⟩ := eventual hp hL hF h
  obtain ⟨M, hm⟩ := Serre.eventual p hp L hL F hF
  have pos (n : ℕ) (hb : max M N ≤ n) : 0 < P.eval (n : ℚ) := by
    obtain ⟨i, s, hs⟩ := (hm n ((le_max_left _ _).trans hb)).1
    have : Nontrivial ((baseCohomology p ⊤ 0).obj (tensor F (intPower L.val n))) :=
      sectionsNonzero L n hn hs
    have := (finiteTwist hp L hF n).1 0
    rw [he n ((le_max_right _ _).trans hb), Nat.cast_pos]
    exact Module.finrank_pos
  by_cases hd : 0 < P.degree
  · by_contra! hc
    have ht := (P.tendsto_atBot_of_leadingCoeff_nonpos hd hc).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
    obtain ⟨n, hb, he'⟩ := ((eventually_ge_atTop (max M N)).and (ht.eventually_lt_atBot 0)).exists
    exact (pos n hb).not_ge he'.le
  · have h0 := le_of_not_gt hd
    have hh := pos (max M N) le_rfl
    rwa [Polynomial.eq_C_of_degree_le_zero h0, Polynomial.eval_C,
      ← Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0] at hh

section DegreeBound
open TopologicalSpace
open Specs.SchemeFoundations.RankOneDevissage (CoherentModule TwoOutOfThree)
open CoherentModules (coherent_kernel_cokernel coherent_iff_finite_affine_sections)
open private property_of_support_union moduleSupport stalk support_closed isZero_of_support_empty from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage

theorem support_eq (M : X.Modules) : sheafSupport M = moduleSupport M := by
  ext x
  change Nontrivial (LineBundleSpecs.ModuleStalk M x) ↔ ¬ IsZero ((stalk X x).obj M)
  rw [AddCommGrpCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  rfl

theorem dimDrop {A : Type u} [TopologicalSpace A] {S T : Set A}
    (hs : IsClosed S) (ht : IsIrreducible T) (h : S ⊂ T) {n : ℕ}
    (hd : topologicalKrullDim T < ↑(n+1 : ℕ)) : topologicalKrullDim S < ↑n := by
  apply Order.krullDim_lt_coe_iff.mpr
  intro c
  let i := Set.inclusion h.1
  have hi := (Topology.IsEmbedding.inclusion h.1).isInducing
  let b := c.map _ (IrreducibleCloseds.map_strictMono_of_isInducing hi)
  have : IrreducibleSpace T := Subtype.irreducibleSpace ht
  let t : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
  have lt : b.last < t := by
    apply lt_of_le_not_ge (Set.subset_univ _)
    intro hle
    have he : (b.last : Set T) ⊆ Subtype.val ⁻¹' S := by
      change closure (i '' (c.last : Set S)) ⊆ _
      exact closure_minimal (by rintro _ ⟨s, -, rfl⟩; exact s.property)
        (hs.preimage continuous_subtype_val)
    exact h.2 fun x hx => he (hle (show (⟨x,hx⟩ : T) ∈ t from trivial))
  have hl := Order.krullDim_lt_coe_iff.mp hd (b.snoc t lt)
  exact Nat.lt_of_succ_lt_succ hl

private def Vanishes (d : ℕ) (f : ℤ → ℚ) := (fwdDiff 1)^[d] f = 0

private theorem vanishesSub {d : ℕ} {f g : ℤ → ℚ} (hf : Vanishes d f) (hg : Vanishes d g) :
    Vanishes d (f - g) := by
  have e := fwdDiff_iter_add (1 : ℤ) (f-g) g d
  rwa [sub_add_cancel, show (fwdDiff 1)^[d] f = 0 from hf,
    show (fwdDiff 1)^[d] g = 0 from hg, add_zero, eq_comm] at e

private theorem vanishesExact (hp : ClassicallyProjective p) (L : LineBundle X) (n : ℕ) :
    TwoOutOfThree (fun M : CoherentModule X => Vanishes n (chi hp L M.property)) := by
  intro S hs a b c
  have eq := chiAdd hp L hs a b c
  dsimp only [Vanishes]
  rw [eq, fwdDiff_iter_add]
  grind

theorem vanishesAbove [IsNoetherian X] (hp : ClassicallyProjective p)
    (L : LineBundle X) (T : Closeds X) (n : ℕ) :
    topologicalKrullDim (T : Set X) < ↑n →
    ∀ {F : X.Modules} (hF : IsCoherent F), moduleSupport F ⊆ (T : Set X) →
      Vanishes n (chi hp L hF) := by
  induction T using WellFoundedLT.induction generalizing n with
  | ind T ih =>
    intro hd F hF hT
    by_cases ht : (T : Set X).Nonempty
    · by_cases hi : IsIrreducible (T : Set X)
      · obtain ⟨x, hx⟩ := ht
        cases n with
        | zero =>
          have : IrreducibleSpace (T : Set X) := Subtype.irreducibleSpace hi
          let t : IrreducibleCloseds (T : Set X) :=
            ⟨_, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
          exact (Nat.not_lt_zero _ (Order.krullDim_lt_coe_iff.mp hd (.singleton _ t))).elim
        | succ n =>
          unfold Vanishes
          rw [Function.iterate_succ_apply]
          exact differenceStep hp L T (vanishesSub (d := n))
            (fun S hs => ih S hs n (dimDrop S.isClosed hi hs hd)) x hx hF hT
      · have hn : ¬ IsPreirreducible (T : Set X) := fun h => hi ⟨ht,h⟩
        rw [isPreirreducible_iff_isClosed_union_isClosed] at hn
        push Not at hn
        obtain ⟨A,B,ha,hb,hu,hna,hnb⟩ := hn
        let V : Closeds X := ⟨A,ha⟩
        let W : Closeds X := ⟨B,hb⟩
        have smaller (S : Closeds X) (h : ¬ (T : Set X) ⊆ S) :
            ∀ M : CoherentModule X, moduleSupport M.val ⊆ ((T ⊓ S : Closeds X) : Set X) →
              Vanishes n (chi hp L M.property) := by
          have lt : T ⊓ S < T := lt_of_le_not_ge inf_le_left (fun e => h (e.trans inf_le_right))
          have le := (Topology.IsEmbedding.inclusion
            (show ((T ⊓ S : Closeds X) : Set X) ⊆ T from lt.le)).isInducing.topologicalKrullDim_le
          exact fun M => ih _ lt n (le.trans_lt hd) M.property
        apply property_of_support_union coherent_iff_finite_affine_sections
          coherent_kernel_cokernel (vanishesExact hp L n) _ _ (smaller V hna) (smaller W hnb) ⟨F,hF⟩
        exact fun x hx => (hu (hT hx)).imp (fun h => ⟨hT hx,h⟩) (fun h => ⟨hT hx,h⟩)
    · have hz := isZero_of_support_empty F (Set.eq_empty_iff_forall_notMem.mpr
        (fun x hx => ht ⟨x,hT hx⟩))
      have e : chi hp L hF = 0 := by funext m; simp [chi,zeroEuler hz m]
      rw [e]
      unfold Vanishes
      clear hd
      induction n with
      | zero => rfl
      | succ n hn => rw [Function.iterate_succ_apply', hn]; ext; simp [fwdDiff]

theorem upperBound (hp : ClassicallyProjective p) {L : LineBundle X} (hF : IsCoherent F)
    (he : RepresentsHilbertPolynomial p L.val F P) (hne : P ≠ 0) :
    (P.natDegree : WithBot ℕ∞) ≤ topologicalKrullDim (sheafSupport F) := by
  have := noetherian hp
  rw [support_eq]
  by_contra! h
  let T : Closeds X := ⟨moduleSupport F, support_closed coherent_iff_finite_affine_sections hF⟩
  have hv := vanishesAbove hp L T P.natDegree h hF Set.Subset.rfl
  obtain ⟨Q,hq,-,hc⟩ := integrate hp L hF P.natDegree 0 hv
  rw [← unique he hq, zero_div] at hc
  exact hne (Polynomial.leadingCoeff_eq_zero.mp hc)

open private copies copies_coherent finrank_copies generic_comparison generic_moduleStalk_rank_one
  coherent_span_of_restrict_iso biprod_shortExact from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open private moduleStalk moduleStalkAdjunction moduleStalk_representatives moduleStalk_germ_smul
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
open private unitStalkEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
open CoherentModules (coherent_structure_sheaf coherent_extension)
open LineBundleSpecs (ModuleStalk StalkRing)

private theorem stalkIso {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
    (a : F ⟶ G) (ha : IsIso ((Scheme.Modules.restrictFunctor j).map a)) :
    IsIso ((moduleStalk (j y)).map a) := by
  have : IsIso ((forget₂ _ AddCommGrpCat).map ((moduleStalk (j y)).map a)) := by
    change IsIso ((stalk X (j y)).map a)
    let e := Scheme.Modules.restrictStalkNatIso j y
    have h : IsIso ((stalk Y y).map ((Scheme.Modules.restrictFunctor j).map a)) := inferInstance
    rw [← isIso_comp_left_iff (e.hom.app F), ← e.hom.naturality a, isIso_comp_right_iff]
    exact h
  exact isIso_of_reflects_iso _ (forget₂ _ AddCommGrpCat)

private theorem oneRank (X : Scheme.{u}) [IsIntegral X] :
    Specs.SchemeFoundations.RankOneDevissage.HasGenericRankOne (unit X) :=
  ⟨unitStalkEquiv (genericPoint X)⟩

private theorem rankStalk [IsIntegral X] {r : ℕ} (hr : HasGenericRank F r) :
    Module.finrank X.functionField ((moduleStalk (genericPoint X)).obj F) = r := by
  obtain ⟨b⟩ := hr
  let x := genericPoint X
  let e : ((moduleStalk x).obj F) ≃ₗ[X.functionField] (ModuleStalk F x) :=
    { __ := AddEquiv.refl _
      map_smul' := by
        intro r s
        obtain ⟨U,hu,a,t,rfl,rfl⟩ := moduleStalk_representatives x F r s
        exact (moduleStalk_germ_smul x F U hu a t).symm.trans
          (PresheafOfModules.germ_smul (R := X.presheaf) F.val x U hu a t) }
  exact e.finrank_eq.trans ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin r))

private theorem chiCopies [IsNoetherian X] (hp : ClassicallyProjective p)
    (L : LineBundle X) (hF : IsCoherent F) (n : ℕ) (hc : IsCoherent (copies F n)) :
    chi hp L hc = (n : ℚ) • chi hp L hF := by
  induction n with
  | zero =>
    funext m
    have hz : IsZero (copies F 0) := isZero_zero _
    simp [chi, zeroEuler hz m]
  | succ n ih =>
    have h := copies_coherent coherent_iff_finite_affine_sections coherent_structure_sheaf
      coherent_kernel_cokernel coherent_extension hF n
    have he : chi hp L hc = chi hp L h + chi hp L hF :=
      chiAdd hp L (biprod_shortExact (copies F n) F) h hc hF
    rw [he, ih, Nat.cast_succ, add_smul, one_smul]

private theorem smallSupport [IsNoetherian X] [IsIntegral X] (hp : ClassicallyProjective p)
    (L : LineBundle X) (hF : IsCoherent F) {d : ℕ} (hd : schemeDimension X = d)
    (hx : genericPoint X ∉ moduleSupport F) : Vanishes d (chi hp L hF) := by
  let T : Closeds X := ⟨moduleSupport F, support_closed coherent_iff_finite_affine_sections hF⟩
  have hu : topologicalKrullDim (Set.univ : Set X) < ↑(d+1 : ℕ) := by
    refine (topologicalKrullDim_subspace_le _ _).trans_lt ?_
    change schemeDimension X < _
    rw [hd, Nat.cast_lt]
    omega
  exact vanishesAbove hp L T d (dimDrop T.isClosed (IrreducibleSpace.isIrreducible_univ X)
    ⟨Set.subset_univ _, fun h => hx (h trivial)⟩ hu) hF Set.Subset.rfl

private theorem coeffVanish {d : ℕ} {f : ℤ → ℚ} (h : Vanishes d f)
    (e : ∀ m : ℤ, P.eval (m : ℚ) = f m) : P.coeff d = 0 := by
  obtain ⟨R,hr,-,hc⟩ := polynomial_of_difference f d 0 h
  have : P = R := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℚ))).mono ?_
    rintro _ ⟨m,rfl⟩
    exact (e m).trans (hr m).symm
  rw [this, hc, zero_div]

set_option maxHeartbeats 800000 in
theorem rankCoefficient [IsIntegral X] (hp : ClassicallyProjective p)
    {L : LineBundle X} (hF : IsCoherent F) {d r : ℕ} (hd : schemeDimension X = d)
    (hr : HasGenericRank F r) (he : RepresentsHilbertPolynomial p L.val F P)
    (hu : RepresentsHilbertPolynomial p L.val (unit X) Q) :
    P.coeff d = (r : ℚ) * Q.coeff d := by
  have := noetherian hp
  have ho := unitCoherent hp
  obtain ⟨n,Y,j,hj,y,hy,⟨e⟩⟩ := generic_comparison coherent_iff_finite_affine_sections
    coherent_structure_sheaf coherent_kernel_cokernel coherent_extension X
    ⟨unit X,ho⟩ ⟨F,hF⟩ (oneRank X)
  have hc := copies_coherent coherent_iff_finite_affine_sections coherent_structure_sheaf
    coherent_kernel_cokernel coherent_extension ho n
  obtain ⟨H,a,b,ha,hb⟩ := coherent_span_of_restrict_iso coherent_iff_finite_affine_sections
    coherent_extension j hF hc e
  have eq : n = r := by
    have h₁ := stalkIso j y a ha
    have h₂ := stalkIso j y b hb
    rw [hy] at h₁ h₂
    let D := moduleStalk (genericPoint X)
    have : D.IsLeftAdjoint := (moduleStalkAdjunction (genericPoint X)).isLeftAdjoint
    obtain ⟨t⟩ := generic_moduleStalk_rank_one (unit X) (oneRank X)
    have hn := (finrank_copies D (unit X) t.toModuleIso n).2
    let u := (asIso (D.map b)).symm ≪≫ asIso (D.map a)
    exact hn.symm.trans (u.toLinearEquiv.finrank_eq.trans (rankStalk hr))
  subst n
  have ca := chiMap (vanishesSub (d := d)) hp L a H.property hF j ha y
    (fun hm hx _ => smallSupport hp L hm hd (hy ▸ hx))
  have cb := chiMap (vanishesSub (d := d)) hp L b H.property hc j hb y
    (fun hm hx _ => smallSupport hp L hm hd (hy ▸ hx))
  have v := vanishesSub cb ca
  rw [sub_sub_sub_cancel_left, chiCopies hp L ho r hc] at v
  have h := coeffVanish (P := P - Polynomial.C (r : ℚ) * Q) v (by
    intro m
    obtain ⟨_,hm⟩ := he m
    obtain ⟨_,hn⟩ := hu m
    simp [hm, hn, chi])
  rwa [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_zero] at h

end DegreeBound
section Cut
open TopologicalSpace
open LineBundleSpecs (Section tensorSection nonvanishing restrictSection sectionMap ModuleStalk StalkRing)
open private unitSectionMap unitSectionMap_app tensorSection_smul germ_map germ_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private multiply_frame frame_restrict frame_coefficient tensorUnitRight_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private moduleSupport stalk stalk_preservesFiniteColimits support_closed support_restrict
  support_congr coherent_kernel_to_quasicoherent coherent_of_iso restrict_unit_isIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open CoherentModules (coherent_iff_finite_affine_sections coherent_kernel_cokernel)
variable {M : X.Modules}

private def cut (F : X.Modules) (s : Section M ⊤) : F ⟶ tensor F M :=
  (LineBundles.tensorUnitRight F).inv ≫ LineBundles.tensorMap (𝟙 F) (unitSectionMap M s)

private theorem cutApp (s : Section M ⊤) (V : X.Opens) (a : Section F V) :
    (cut F s).app V a = tensorSection F M V a (restrictSection (homOfLE le_top) s) := by
  have h : (LineBundles.tensorUnitRight F).inv.app V a =
      tensorSection F (unit X) V a (1 : Γ(X,V)) := by
    apply (ConcreteCategory.bijective_of_isIso ((LineBundles.tensorUnitRight F).hom.app V)).injective
    rw [tensorUnitRight_section, one_smul, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]
    rfl
  rw [cut, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, h,
    LineBundles.tensorMap_section, unitSectionMap_app, one_smul]
  rfl

private theorem cutOpen (F : X.Modules) (s : Section M ⊤) :
    IsIso ((Scheme.Modules.restrictFunctor (nonvanishing s).ι).map (cut F s)) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  let U := nonvanishing s
  let W := U.ι ''ᵁ V
  have hw : W ≤ U := by
    intro x hx
    obtain ⟨z, -, rfl⟩ := hx
    exact z.property
  have ht := frame_restrict (homOfLE hw) _
    (LineBundles.nonvanishingTrivializes X M ⊤ s le_top)
  have he : restrictSection (homOfLE hw) (restrictSection (homOfLE le_top) s) =
      restrictSection (homOfLE le_top) s := LineBundles.restrictSection_comp _ _ _
  rw [he] at ht
  change IsIso ((cut F s).app W)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hb := multiply_frame F _ ht
  convert hb using 1
  funext z
  exact cutApp s W z

/-- Discard the kernel of restriction to the nonvanishing locus. -/
private theorem saturate [IsNoetherian X] (hF : IsCoherent F) (s : Section M ⊤) (x : X)
    (hx : x ∈ moduleSupport F) (hu : x ∈ nonvanishing s) :
    ∃ (G : X.Modules) (_ : IsCoherent G) (a : F ⟶ G), Epi a ∧
      x ∈ moduleSupport G ∧ Mono (cut G s) := by
  let U := nonvanishing s
  let R := Scheme.Modules.restrictFunctor U.ι
  let J := Scheme.Modules.pushforward U.ι
  let A := Scheme.Modules.restrictAdjunction U.ι
  let f := A.unit.app F
  let G := Limits.image f
  let a := Limits.factorThruImage f
  let b := Limits.image.ι f
  have : F.IsQuasicoherent := coherent_isQuasicoherent hF
  have : (R.obj F).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor U.ι F
  have : (J.obj (R.obj F)).IsQuasicoherent :=
    LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension.openPushforward_isQuasicoherent
      U.ι (R.obj F)
  have hk := coherent_kernel_to_quasicoherent coherent_iff_finite_affine_sections f hF
    (fun _ hv => Scheme.Modules.isQuasicoherent_restrictFunctor hv.fromSpec (J.obj (R.obj F)))
  have hg : IsCoherent G := coherent_of_iso coherent_iff_finite_affine_sections
    (Abelian.coimageIsoImage' f) (coherent_kernel_cokernel (kernel.ι f) hk hF).2
  refine ⟨G,hg,a,inferInstance,?_,?_⟩
  · have h : IsIso (R.map a ≫ R.map b) := by
      rw [← Functor.map_comp, Limits.image.fac]
      exact restrict_unit_isIso U.ι F
    have : Mono (R.map a) := monoFirst h
    have : IsIso (R.map a) := isIso_of_mono_of_epi _
    have eq := support_congr (asIso (R.map a))
    change moduleSupport (F.restrict U.ι) = moduleSupport (G.restrict U.ι) at eq
    rw [support_restrict, support_restrict] at eq
    have hx' : (⟨x,hu⟩ : U) ∈ U.ι ⁻¹' moduleSupport F := hx
    rw [eq] at hx'
    exact hx'
  · constructor
    intro Z g h e
    have hcut : IsIso (R.map (cut G s)) := cutOpen G s
    have eq : R.map g = R.map h := by
      rw [← cancel_mono (R.map (cut G s)), ← Functor.map_comp, ← Functor.map_comp, e]
    apply (cancel_mono b).mp
    apply (A.homEquiv Z (R.obj F)).symm.injective
    dsimp only [R] at eq
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, eq]

private theorem cutImage (hM : LineBundleSpecs.IsLineBundle M) (s : Section M ⊤)
    (x : X) (hx : x ∉ nonvanishing s) (z : ModuleStalk F x) :
    (stalk X x).map (cut F s) z ∈ IsLocalRing.maximalIdeal (StalkRing x) •
      (⊤ : Submodule (StalkRing x) (ModuleStalk (tensor F M) x)) := by
  obtain ⟨U, hu, ⟨e⟩⟩ := hM x
  let t := (LineBundles.sectionEquiv M U).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((LineBundles.sectionEquiv M U) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨V,hv,hxv,a,rfl⟩ := F.presheaf.exists_le_germ_eq z hu
  let q := restrictSection (homOfLE hv) t
  obtain ⟨r,hr,he⟩ := frame_coefficient hM s q (frame_restrict _ t ht)
  have hn : X.presheaf.germ V x hxv r ∈ IsLocalRing.maximalIdeal (StalkRing x) := by
    change ¬ IsUnit (X.presheaf.germ V x hxv r)
    rw [← Scheme.mem_basicOpen X r x hxv, ← he]
    exact fun h => hx h.2
  have heq : (cut F s).app V a = r • tensorSection F M V a q := by
    rw [cutApp]
    change restrictSection (homOfLE le_top) s = r • q at hr
    rw [hr]
    simpa using tensorSection_smul V (1 : Γ(X,V)) r a q
  change (TopCat.Presheaf.stalkFunctor Ab x).map (cut F s).mapPresheaf
    (LineBundleSpecs.germ x hxv a) ∈ _
  rw [← germ_map, heq, germ_smul]
  exact Submodule.smul_mem_smul (M := ModuleStalk (tensor F M) x) hn (show LineBundleSpecs.germ x hxv (tensorSection F M V a q) ∈
    (⊤ : Submodule (StalkRing x) (ModuleStalk (tensor F M) x)) from trivial)

private theorem cutSupport [IsNoetherian X] (hF : IsCoherent F)
    (hM : LineBundleSpecs.IsLineBundle M) (s : Section M ⊤)
    (x : X) (hx : x ∈ moduleSupport F) (hn : x ∉ nonvanishing s) :
    x ∈ moduleSupport (cokernel (cut F s)) := by
  intro hz
  have : PreservesFiniteColimits (stalk X x) := stalk_preservesFiniteColimits X x
  have he : Epi ((stalk X x).map (cut F s)) :=
    Preadditive.epi_of_isZero_cokernel _ (hz.of_iso (PreservesCokernel.iso _ _).symm)
  have hsur := (AddCommGrpCat.epi_iff_surjective _).mp he
  have hnt : Nontrivial (ModuleStalk (tensor F M) x) := by
    change x ∈ sheafSupport (tensor F M)
    rw [support_eq]
    obtain ⟨U,hu,⟨e⟩⟩ := twistLocal F ⟨M,hM⟩ x
    have eq := support_congr e
    rw [support_restrict, support_restrict] at eq
    have h : (⟨x,hu⟩ : U) ∈ U.ι ⁻¹' moduleSupport F := hx
    rw [← eq] at h
    exact h
  have hf : Module.Finite (StalkRing x) (ModuleStalk (tensor F M) x) :=
    CartierRestrictionStalks.coherentStalkFinite _ (coherent_tensor_line hF hM) x
  apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (M := ModuleStalk (tensor F M) x) (IsLocalRing.maximalIdeal_le_jacobson (R := StalkRing x) _)
  apply le_antisymm _ le_top
  intro y _
  obtain ⟨z,rfl⟩ := hsur y
  exact cutImage hM s x hn z

private theorem represents_iff (hp : ClassicallyProjective p) (L : LineBundle X)
    (hF : IsCoherent F) : RepresentsHilbertPolynomial p L.val F P ↔
      ∀ m : ℤ, P.eval (m : ℚ) = chi hp L hF m :=
  ⟨fun h m => (h m).choose_spec, fun h m => ⟨finiteTwist hp L hF m, h m⟩⟩

private theorem nonnegative [CompactSpace X] (hp : ClassicallyProjective p)
    {L : LineBundle X} (hL : IsAmple L) (hF : IsCoherent F)
    (he : RepresentsHilbertPolynomial p L.val F P) : 0 ≤ P.leadingCoeff := by
  by_cases hz : IsZero F
  · simp [zeroPolynomial hz he]
  exact (leadingPositive hp hL hF hz he).le

private theorem quotientDegree [IsNoetherian X] (hp : ClassicallyProjective p)
    {L : LineBundle X} (hL : IsAmple L) (hF : IsCoherent F) (hG : IsCoherent G)
    (a : F ⟶ G) [Epi a] (he : RepresentsHilbertPolynomial p L.val F P)
    (hg : RepresentsHilbertPolynomial p L.val G Q) : Q.natDegree ≤ P.natDegree := by
  by_contra! h
  have hd := Polynomial.degree_lt_degree h
  have hk := (coherent_kernel_cokernel a hF hG).1
  have ha : chi hp L hF = chi hp L hk + chi hp L hG :=
    chiAdd hp L (S := ShortComplex.mk (kernel.ι a) a (kernel.condition a))
      (.mk' (ShortComplex.exact_kernel a) inferInstance inferInstance) hk hF hG
  have hr : RepresentsHilbertPolynomial p L.val (kernel a) (P-Q) := by
    apply (represents_iff hp L hk).mpr
    intro m
    rw [Polynomial.eval_sub, (represents_iff hp L hF).mp he, (represents_iff hp L hG).mp hg,
      ha, Pi.add_apply, add_sub_cancel_right]
  have nn := nonnegative hp hL hk hr
  rw [Polynomial.leadingCoeff_sub_of_degree_lt'] at nn
  · have hz : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp
      ((neg_nonneg.mp nn).antisymm (nonnegative hp hL hG hg))
    simp [hz] at h
  exact hd

private theorem cutPolynomial [IsNoetherian X] (hp : ClassicallyProjective p)
    (L : LineBundle X) (hF : IsCoherent F) (he : RepresentsHilbertPolynomial p L.val F P)
    (a : ℕ) (s : Section (intPower L.val a) ⊤) [Mono (cut F s)] :
    RepresentsHilbertPolynomial p L.val (cokernel (cut F s))
      (P.comp (Polynomial.X + Polynomial.C (a : ℚ)) - P) := by
  have ht := coherent_tensor_line hF (LineBundles.powerIsLineBundle X _ L.property a)
  have hc := (coherent_kernel_cokernel (cut F s) hF ht).2
  have ha : chi hp L ht = chi hp L hF + chi hp L hc :=
    chiAdd hp L (S := ShortComplex.mk (cut F s) (cokernel.π _) (cokernel.condition _))
      (.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance) hF ht hc
  apply (represents_iff hp L hc).mpr
  intro m
  have hpic : picClass (tensorLineBundle (powerLineBundle L a) (powerLineBundle L m)) =
      picClass (powerLineBundle L (m+a)) := by
    change picClass (powerLineBundle L a) * picClass (powerLineBundle L m) = _
    rw [picPower, picPower, picPower, zpow_add, mul_comm]
  obtain ⟨e⟩ : Nonempty (tensor (intPower L.val a) (intPower L.val m) ≅
    intPower L.val (m+a)) := Quotient.exact hpic
  obtain ⟨_,eq⟩ := transport (LineBundles.tensorAssociator _ _ _ ≪≫
    LineBundles.tensorIso (Iso.refl F) e) (finiteTwist hp L ht m)
  have hm : chi hp L ht m = chi hp L hF (m+a) := congrArg Int.cast eq
  rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, ← Int.cast_natCast, ← Int.cast_add, (represents_iff hp L hF).mp he,
    (represents_iff hp L hF).mp he, ← hm, ha, Pi.add_apply, add_sub_cancel_left]

private theorem translateDrop (Q : Polynomial ℚ) (a : ℕ)
    (hn : Q.comp (Polynomial.X + Polynomial.C (a : ℚ)) - Q ≠ 0) :
    (Q.comp (Polynomial.X + Polynomial.C (a : ℚ)) - Q).natDegree < Q.natDegree := by
  have hq : Q ≠ 0 := by intro h; simp [h] at hn
  have hl : (Q.comp (Polynomial.X + Polynomial.C (a : ℚ))).leadingCoeff = Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide), Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hc : Q.comp (Polynomial.X + Polynomial.C (a : ℚ)) ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (hl ▸ Polynomial.leadingCoeff_ne_zero.mpr hq)
  rw [Polynomial.natDegree_lt_natDegree_iff hn]
  apply Polynomial.degree_sub_lt_right _ hq hl
  rw [Polynomial.degree_eq_natDegree hc, Polynomial.degree_eq_natDegree hq,
    Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

/-- A section nonzero at the generic point of B and vanishing on A cuts the
saturated quotient by an injection. Nakayama keeps A in the cokernel support.
The cokernel polynomial is a translated difference, so its degree drops. -/
private theorem cutStep [IsNoetherian X] (hp : ClassicallyProjective p)
    (L : LineBundle X) (hL : IsAmple L) (hF : IsCoherent F)
    (he : RepresentsHilbertPolynomial p L.val F P)
    (A B : IrreducibleCloseds X) (hab : A < B) (hb : (B : Set X) ⊆ moduleSupport F) :
    ∃ (G : X.Modules) (Q : Polynomial ℚ), IsCoherent G ∧
      RepresentsHilbertPolynomial p L.val G Q ∧ (A : Set X) ⊆ moduleSupport G ∧
      Q.natDegree < P.natDegree := by
  obtain ⟨x,hx⟩ := QuasiSober.sober B.isIrreducible B.isClosed
  have hgen : IsGenericPoint x (B : Set X) := hx
  let V : X.Opens := ⟨(A : Set X)ᶜ,A.isClosed.isOpen_compl⟩
  have hxv : x ∈ V := fun ha => hab.not_ge ((hgen.mem_closed_set_iff A.isClosed).mp ha)
  obtain ⟨U,⟨-,a,-,s,hs⟩,hu,hv⟩ := Opens.isBasis_iff_nbhd.mp hL hxv
  have hpow := LineBundles.powerIsLineBundle X _ L.property (Int.ofNat a)
  obtain ⟨H,hh,b,hb',hxH,hm⟩ := saturate hF s x (hb hgen.mem) (hs.symm ▸ hu)
  obtain ⟨Q,hq⟩ := polynomiality hp L hh
  let G := cokernel (cut H s)
  have hg : IsCoherent G :=
    (coherent_kernel_cokernel (cut H s) hh (coherent_tensor_line hh hpow)).2
  have hB := (hgen.mem_closed_set_iff (support_closed coherent_iff_finite_affine_sections hh)).mp hxH
  have hA : (A : Set X) ⊆ moduleSupport G := by
    intro y hy
    exact cutSupport hh hpow s y (hB (hab.le hy)) (fun h => hv (hs ▸ h) hy)
  have hn : ¬ IsZero G := by
    intro hz
    obtain ⟨y,hy⟩ := A.isIrreducible.nonempty
    have : PreservesFiniteColimits (stalk X y) := stalk_preservesFiniteColimits X y
    exact hA hy ((stalk X y).map_isZero hz)
  have hc := cutPolynomial hp L hh hq a s
  have hl := leadingPositive hp hL hg hn hc
  exact ⟨G,_,hg,hc,hA,(translateDrop Q a (Polynomial.leadingCoeff_ne_zero.mp hl.ne')).trans_le
    (quotientDegree hp hL hF hh b he hq)⟩

private theorem chainBound [IsNoetherian X] (hp : ClassicallyProjective p)
    (L : LineBundle X) (hL : IsAmple L) (c : LTSeries (IrreducibleCloseds X)) :
    ∀ {F : X.Modules} {P : Polynomial ℚ}, IsCoherent F →
      RepresentsHilbertPolynomial p L.val F P →
      (c.last : Set X) ⊆ moduleSupport F → c.length ≤ P.natDegree := by
  induction c using RelSeries.inductionOn' with
  | singleton A => intros; exact Nat.zero_le _
  | snoc c B h ih =>
    intro F P hf he hb
    rw [RelSeries.last_snoc] at hb
    obtain ⟨G,Q,hg,hq,ha,hd⟩ := cutStep hp L hL hf he c.last B h hb
    exact Nat.succ_le_of_lt ((ih hg hq ha).trans_lt hd)

theorem lowerBound [CompactSpace X] (hp : ClassicallyProjective p)
    {L : LineBundle X} (hL : IsAmple L) (hF : IsCoherent F)
    (he : RepresentsHilbertPolynomial p L.val F P) :
    topologicalKrullDim (sheafSupport F) ≤ (P.natDegree : WithBot ℕ∞) := by
  have := noetherian hp
  rw [support_eq]
  apply iSup_le
  intro c
  let i := @Subtype.val X (moduleSupport F)
  have hi : Topology.IsInducing i := .subtypeVal
  let b := c.map _ (IrreducibleCloseds.map_strictMono_of_isInducing hi)
  have h : (b.last : Set X) ⊆ moduleSupport F := by
    change closure (i '' (c.last : Set (moduleSupport F))) ⊆ _
    exact closure_minimal (by rintro _ ⟨z,-,rfl⟩; exact z.property)
      (support_closed coherent_iff_finite_affine_sections hF)
  exact Nat.cast_le.mpr (chainBound hp L hL b hF he h)

end Cut

theorem degreeSupport [CompactSpace X] (hp : ClassicallyProjective p)
    {L : LineBundle X} (hL : IsAmple L) (hF : IsCoherent F)
    (he : RepresentsHilbertPolynomial p L.val F P) (hn : ¬ IsZero F) :
    topologicalKrullDim (sheafSupport F) = (P.natDegree : WithBot ℕ∞) :=
  (lowerBound hp hL hF he).antisymm (upperBound hp hF he
    (Polynomial.leadingCoeff_ne_zero.mp (leadingPositive hp hL hF hn he).ne'))

open private unitStalkEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks

private theorem unitSupport (X : Scheme.{u}) : sheafSupport (unit X) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  change Nontrivial (LineBundleSpecs.ModuleStalk (unit X) x)
  exact (unitStalkEquiv x).symm.injective.nontrivial

open private stalk stalk_preservesFiniteColimits from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
private theorem unitNonzero [IsIntegral X] : ¬ IsZero (unit X) := by
  intro hz
  have h : genericPoint X ∈ sheafSupport (unit X) := by rw [unitSupport]; trivial
  rw [support_eq] at h
  have : PreservesFiniteColimits (stalk X (genericPoint X)) :=
    stalk_preservesFiniteColimits X _
  exact h ((stalk X _).map_isZero hz)

theorem result : Specs.GeoVolumeTwo.HilbertPolynomial.result.{u} := by
  intro k _ X _ p hp L hL F hF
  obtain ⟨P,he⟩ := polynomiality hp L hF
  refine ⟨P, he, eventual hp hL hF he, fun hz => zeroPolynomial hz he,
    fun hn => ⟨degreeSupport hp hL hF he hn, leadingPositive hp hL hF hn he⟩,
    ?_, ?_, fun a _ => power he a⟩
  · intro _ d r hd hr
    have ho := unitCoherent hp
    obtain ⟨Q,hq⟩ := polynomiality hp L ho
    have hc := rankCoefficient hp hF hd hr he hq
    have hqd : Q.natDegree = d := by
      have h := degreeSupport hp hL ho hq unitNonzero
      rw [unitSupport, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph] at h
      exact Nat.cast_injective (R := WithBot ℕ∞) (h.symm.trans hd)
    have bound (hn : ¬ IsZero F) : P.natDegree ≤ d := by
      have h := topologicalKrullDim_subspace_le X (sheafSupport F)
      rw [degreeSupport hp hL hF he hn] at h
      exact Nat.cast_le.mp (h.trans_eq hd)
    refine ⟨Q,hq,hc,fun hpos => ?_,fun hzero hn => ?_⟩
    · have hqpos := leadingPositive hp hL ho unitNonzero hq
      rw [Polynomial.leadingCoeff, hqd] at hqpos
      have hpc : 0 < P.coeff d := by rw [hc]; positivity
      have hn : ¬ IsZero F := by
        intro hz
        simp [zeroPolynomial hz he] at hpc
      have hpd := (bound hn).antisymm (Polynomial.le_natDegree_of_ne_zero hpc.ne')
      exact ⟨hpd,hqd,by rwa [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hpd, hqd]⟩
    · apply lt_of_le_of_ne (bound hn)
      intro h
      have hpos := leadingPositive hp hL hF hn he
      rw [Polynomial.leadingCoeff, h, hc, hzero] at hpos
      simp at hpos
  · intro K _ _
    have := properOfProjective hp
    exact fieldExtension K hF he

end GeoVolumeTwo.HilbertPolynomial
