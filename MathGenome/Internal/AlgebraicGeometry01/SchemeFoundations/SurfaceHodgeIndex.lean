import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceHodgeIndex
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TraceDualityForLineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothEmbeddingAdjunction
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TraceDualityForLineBundles
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.SurfaceHodgeIndex

open _root_.Specs.SchemeFoundations.SurfaceHodgeIndex
open _root_.Specs.SchemeFoundations.SurfaceDivisorIntersection
open _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.Specs.SchemeFoundations.ChowFirstChernAction
open _root_.Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)

open private reducedClosure_genericImage from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
open private pointDim_generic coheight_eq_zero_iff_generic principalImage_eq_properPush
  residueDegree_preimmersion pointDim_lt_of_ne_generic pointDim_add_coheight from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private coheight_of_cyclePoint_one from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
open private pointDim_eq_height from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierCycleLocality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- The first assertion of SUR03 is independent of the ample divisor in the second. -/
theorem riemannRoch_conditional
    (rr : Specs.SchemeFoundations.SurfaceRiemannRoch.RiemannRochStatement.{u}) :
    RiemannRochStatement.{u} :=
  rr

private theorem pairing_radical_of_isotropic {G : Type u} [AddCommGroup G]
    (b : G →+ G →+ ℤ) (symm : ∀ x y, b x y = b y x) (H D : G)
    (positive : 0 < b H H) (orthogonal : b D H = 0) (isotropic : b D D = 0)
    (nonpositive : ∀ E, b E H = 0 → b E E ≤ 0) :
    ∀ F, b D F = 0 := by
  have orthogonal_radical (E : G) (hE : b E H = 0) : b D E = 0 := by
    have bound (t : ℤ) : b E E + 2 * t * b D E ≤ 0 := by
      have ht : b (E + t • D) H = 0 := by
        simp [hE, orthogonal, AddMonoidHom.add_apply]
      have h := nonpositive _ ht
      simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
        zsmul_eq_mul, Int.cast_id, symm E D, isotropic, mul_zero, add_zero] at h
      linarith only [h]
    by_contra hn
    have hE' := nonpositive E hE
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have ht := bound (b E E - 1)
      have hmul := mul_le_mul_of_nonpos_left (show b D E ≤ -1 by omega)
        (show 2 * (b E E - 1) ≤ 0 by omega)
      linarith only [ht, hmul, hE']
    · have ht := bound (1 - b E E)
      have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ b D E by omega)
        (show 0 ≤ 2 * (1 - b E E) by omega)
      linarith only [ht, hmul, hE']
  intro F
  let E := b H H • F - b F H • H
  have hE : b E H = 0 := by
    simp [E, AddMonoidHom.sub_apply, mul_comm]
  have h := orthogonal_radical E hE
  simp [E, orthogonal] at h
  exact h.resolve_left (ne_of_gt positive)

/-- A quadratic with a positive integer leading coefficient eventually exceeds
any fixed bound for either sign of its linear term. -/
private theorem quadratic_gt (a b c T : ℤ) (ha : 0 < a) :
    ∃ n : ℤ, T < a * n ^ 2 + b * n + c ∧ T < a * n ^ 2 - b * n + c := by
  let n := |b| + |c| + |T| + 1
  have hb := le_abs_self b
  have hb' := neg_le_abs b
  have hc := neg_le_abs c
  have hT := le_abs_self T
  have hn : 0 ≤ n := by
    dsimp [n]
    positivity
  have hna : n ≤ a * n := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hn
  have h₁ : 1 ≤ a * n + b := by
    dsimp [n] at hn hna ⊢
    have := abs_nonneg c
    have := abs_nonneg T
    omega
  have h₂ : 1 ≤ a * n - b := by
    dsimp [n] at hn hna ⊢
    have := abs_nonneg c
    have := abs_nonneg T
    omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ hn
  have h₄ := mul_le_mul_of_nonneg_left h₂ hn
  have h₅ : T < n + c := by
    dsimp [n]
    have := abs_nonneg b
    omega
  exact ⟨n, by nlinarith only [h₃, h₅], by nlinarith only [h₄, h₅]⟩

/-- Apply Riemann–Roch to the two opposite multiples shifted by the negative
ample class. Multiplication of complementary sections bounds their growth. -/
private theorem nonpositive_of_section_bounds {G : Type u} [AddCommGroup G]
    (b : G →+ G →+ ℤ) (symm : ∀ x y, b x y = b y x)
    (H K D : G) (χ h₀ : G → ℤ) (χ₀ : ℤ)
    (positive : 0 < b H H) (orthogonal : b D H = 0)
    (rr : ∀ E, 2 * (χ E - χ₀) = b E (E - K))
    (duality_bound : ∀ E, χ E ≤ h₀ E + h₀ (K - E))
    (h₀_nonneg : ∀ E, 0 ≤ h₀ E)
    (negative_vanishes : ∀ E, b E H < 0 → h₀ E = 0)
    (section_mult : ∀ E F, 0 < h₀ E → h₀ F ≤ h₀ (E + F)) :
    b D D ≤ 0 := by
  by_contra! hpos
  let B := (K + H) + (K + H)
  obtain ⟨n, hgrow₁, hgrow₂⟩ := quadratic_gt (b D D) (-(b D K)) (b H H + b H K)
    (2 * (h₀ B - χ₀)) hpos
  have shift_orthogonal (m : ℤ) : b (m • D - H) H < 0 := by
    simpa [AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply, orthogonal] using
      (neg_lt_zero.mpr positive)
  have expand (m : ℤ) :
      b (m • D - H) ((m • D - H) - K) =
        b D D * m ^ 2 + (-(b D K)) * m + (b H H + b H K) := by
    simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply,
      zsmul_eq_mul, Int.cast_id, symm H D, orthogonal, mul_zero, sub_zero]
    ring
  have large (m : ℤ)
      (hg : 2 * (h₀ B - χ₀) < b D D * m ^ 2 + (-(b D K)) * m + (b H H + b H K)) :
      h₀ B < h₀ (K - (m • D - H)) := by
    have he := rr (m • D - H)
    rw [expand] at he
    have hd := duality_bound (m • D - H)
    rw [negative_vanishes _ (shift_orthogonal m), zero_add] at hd
    linarith only [hg, he, hd]
  have g₁ := large n hgrow₁
  have g₂ := large (-n) (by simpa only [neg_sq, mul_neg, sub_eq_add_neg] using hgrow₂)
  let E := K - (n • D - H)
  let F := K - ((-n) • D - H)
  have hsum : E + F = B := by
    simp only [E, F, B, neg_zsmul]
    abel
  have he : 0 < h₀ E := (h₀_nonneg B).trans_lt g₁
  have hh := (section_mult E F he)
  rw [hsum] at hh
  exact (not_lt_of_ge hh) g₂

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

private def divisorClassHom : CartierDiv X →+ CartierPicardSpecs.CartierClassGroup X where
  toFun := divisorClass
  map_zero' := rfl
  map_add' _ _ := rfl

private def intersectionOnCycles [IsNoetherian X]
    {p : X ⟶ Spec (.of k)} {hd : topologicalKrullDim X = 2}
    (A : SurfaceChow p hd) (D : CartierDiv X) : Chow X 1 →+ ℤ where
  toFun z := A.degree (A.ring.mul (i := 1) (j := 1) (A.cycle (divisorClass D)) z)
  map_zero' := by rw [A.ring.mul_zero, map_zero]
  map_add' x y := by rw [A.ring.mul_add, map_add]

private theorem curve_generator [IsAlgClosed k] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd) (x : CyclePoint X 1) :
    ∃ (h : IsEffectiveCartier (reducedClosureι x.1).ker) (E : CartierDiv X),
      RepresentsEffective ⟨(reducedClosureι x.1).ker, h⟩ E ∧
      A.cycle (divisorClass E) = cycleClass 1 (Finsupp.single x 1) := by
  letI : IsIntegral (reducedClosure x.1) := ChowCycleGroups.reducedClosureIntegral x.1
  have hc : topologicalKrullDim (reducedClosure x.1) = 1 :=
    (ChowCycleGroups.reducedClosureDimension x.1).trans x.2.2
  obtain ⟨hI, E, he, ⟨hη, hcycle⟩, _⟩ :=
    SurfaceDivisorIntersection.curveRestriction p hp A (reducedClosureι x.1) hc
  have hgen : (⟨reducedClosureι x.1 (genericPoint (reducedClosure x.1)), hη⟩ :
      CyclePoint X 1) = x := Subtype.ext (reducedClosure_genericImage x.1)
  exact ⟨hI, E, he, hcycle.trans (congrArg (fun z ↦ cycleClass 1 (Finsupp.single z 1)) hgen)⟩

private theorem intersection_zero_of_numericallyTrivial [IsAlgClosed k] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd) (D : CartierDiv X)
    (hD : IsNumericallyTrivial A D) :
    ∀ F, intersectionPairingValue A (divisorClass D) (divisorClass F) = 0 := by
  let f := intersectionOnCycles A D
  have hf : f.comp (cycleClass 1) = 0 := by
    apply Finsupp.addHom_ext
    intro x r
    have hr : Finsupp.single x r = r • Finsupp.single x (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [hr, map_zsmul]
    suffices f (cycleClass 1 (Finsupp.single x 1)) = 0 by simp [this]
    letI : IsIntegral (reducedClosure x.1) := ChowCycleGroups.reducedClosureIntegral x.1
    have hc : topologicalKrullDim (reducedClosure x.1) = 1 :=
      (ChowCycleGroups.reducedClosureDimension x.1).trans x.2.2
    obtain ⟨hI, E, he, hcycle⟩ := curve_generator p hp A x
    rw [← hcycle]
    exact hD (reducedClosureι x.1) hc hI E he
  intro F
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (A.cycle (divisorClass F))
  change cycleClass 1 z = A.cycle (divisorClass F) at hz
  change f (A.cycle (divisorClass F)) = 0
  rw [← hz]
  exact DFunLike.congr_fun hf z

private theorem equality_criterion [IsAlgClosed k] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd) (H D : CartierDiv X)
    (hpos : 0 < intersectionPairingValue A (divisorClass H) (divisorClass H))
    (horth : intersectionPairingValue A (divisorClass D) (divisorClass H) = 0)
    (hnonpos : ∀ E : CartierDiv X,
      intersectionPairingValue A (divisorClass E) (divisorClass H) = 0 →
      intersectionPairingValue A (divisorClass E) (divisorClass E) ≤ 0) :
    intersectionPairingValue A (divisorClass D) (divisorClass D) = 0 ↔
      IsNumericallyTrivial A D := by
  refine ⟨?_, fun h ↦ intersection_zero_of_numericallyTrivial p hp A D h D⟩
  intro hzero
  have ⟨hsymm, b, hb⟩ := SurfaceDivisorIntersection.symmetricBilinear A
  let c := divisorClassHom (X := X)
  let B : CartierDiv X →+ CartierDiv X →+ ℤ :=
    { toFun := fun E ↦ (b (c E)).comp c
      map_zero' := by simp
      map_add' := by intro a b; ext x; simp }
  have hB (E F : CartierDiv X) :
      B E F = intersectionPairingValue A (divisorClass E) (divisorClass F) :=
    hb _ _
  have hrad (F : CartierDiv X) : B D F = 0 :=
    pairing_radical_of_isotropic B (fun E F ↦ by rw [hB, hB, hsymm]) H D
      (by rwa [hB]) (by rwa [hB]) (by rwa [hB])
      (fun E ↦ by simpa only [hB] using hnonpos E) F
  intro C i _ _ _ _ E _
  rw [← hB]
  exact hrad E

open _root_.Specs.SchemeFoundations.SmoothProjectiveDuality (HSheaf dualCoefficients)
open _root_.Specs.SchemeFoundations.SurfaceRiemannRoch (eulerCharacteristic)
open _root_.Specs.SchemeFoundations.TraceDualityForLineBundles
  (TraceDualityStatement cohomologyNatIso)

private theorem finrankZero {V : ModuleCat.{u} k} (hV : IsZero V) :
    Module.finrank k V = 0 := by
  letI := ModuleCat.isZero_iff_subsingleton.mp hV
  exact Module.finrank_zero_of_subsingleton

private theorem eulerCharacteristic_of_surface (p : X ⟶ Spec (.of k)) (L : X.Modules)
    (hv : ∀ q : ℕ, 2 < q → IsZero (HSheaf p L q)) :
    eulerCharacteristic p L =
      (Module.finrank k (HSheaf p L 0) : ℤ) - (Module.finrank k (HSheaf p L 1) : ℤ) +
        (Module.finrank k (HSheaf p L 2) : ℤ) := by
  classical
  unfold eulerCharacteristic
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ]
    ring
  · intro j hj
    by_contra hj'
    have hq : 3 ≤ j := by simpa using hj'
    have hzero := finrankZero (hv j hq)
    apply hj
    dsimp
    simp [hzero]

private theorem rank_bounds_of_trace (td : TraceDualityStatement.{u})
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hd : topologicalKrullDim X = 2) (L : X.Modules) (hL : IsLineBundle L) :
    (∀ q : ℕ, 2 < q → IsZero (HSheaf p L q)) ∧
      Module.finrank k (HSheaf p L 2) =
        Module.finrank k (HSheaf p
          (dualCoefficients (Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentialForms p 2)
            L) 0) := by
  obtain ⟨n, M, i, hi, e, B, Q, τ, h⟩ := td k X p 2 hp hd
  rw [← e]
  obtain ⟨_, pair, hperf, _, hz⟩ := h.2.2 L hL
  constructor
  · intro q hq
    have h := (hz (q : ℤ) (Or.inr (by exact_mod_cast hq))).1
    exact IsZero.of_iso h (cohomologyNatIso (i ≫ _) L q).symm
  · rw [← (cohomologyNatIso (i ≫ _) L 2).toLinearEquiv.finrank_eq,
      ← (cohomologyNatIso (i ≫ _) (dualCoefficients _ L) 0).toLinearEquiv.finrank_eq]
    letI := hperf 2
    have h := (pair 2).toPerfPair.finrank_eq
    rw [Subspace.dual_finrank_eq] at h
    have hindex : ((2 : ℕ) : ℤ) - 2 = ((0 : ℕ) : ℤ) := by decide
    rw [hindex] at h
    exact h

open private isIso_sectionMap_iff germ_restrict germ_smul frameStalkEquiv
  nonvanishing_criterion tensorUnitLeft_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private unitSectionMap unitSectionMap_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem local_section_coefficient {L : X.Modules} (s : Section L ⊤)
    {U : X.Opens} (t : Section L U) (ht : IsIso (sectionMap t)) :
    ∃ a : Γ(X, U), LineBundles.restrictSection (homOfLE le_top) s = a • t := by
  obtain ⟨a, ha⟩ := ((isIso_sectionMap_iff t).mp ht U le_rfl).2
    (LineBundles.restrictSection (homOfLE le_top) s)
  refine ⟨a, ?_⟩
  simpa only [LineBundles.restrictSection_self] using ha.symm

private theorem generic_germ_ne_zero {L : X.Modules} (hL : IsLineBundle L)
    (s : Section L ⊤) (hs : s ≠ 0) :
    germ (genericPoint X) (show genericPoint X ∈ (⊤ : X.Opens) by trivial) s ≠ 0 := by
  intro hz
  apply hs
  apply L.isSheaf.section_ext
  intro x _
  obtain ⟨U, hx, ⟨e⟩⟩ := hL x
  let t := (LineBundles.sectionEquiv L U).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((LineBundles.sectionEquiv L U) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨a, ha⟩ := local_section_coefficient s t ht
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, Set.mem_univ _, hx⟩
  have hg : germ (genericPoint X) hη (LineBundles.restrictSection (homOfLE le_top) s) =
      frameStalkEquiv t ht (genericPoint X) hη (X.presheaf.germ U _ hη a) := by
    rw [ha, germ_smul]
    rfl
  rw [germ_restrict, hz, ← map_zero (frameStalkEquiv t ht (genericPoint X) hη)] at hg
  have ha' : a = 0 := germ_injective_of_isIntegral X (genericPoint X) hη (by
    rw [map_zero]
    exact (frameStalkEquiv t ht _ hη).injective hg.symm)
  refine ⟨U, le_top, hx, ?_⟩
  change LineBundles.restrictSection (homOfLE le_top) s = _
  rw [ha, ha', zero_smul, map_zero]

private theorem generic_mem_nonvanishing {L : X.Modules} (hL : IsLineBundle L)
    (s : Section L ⊤) (hs : s ≠ 0) : genericPoint X ∈ nonvanishing s := by
  let η := genericPoint X
  obtain ⟨U, hη, ⟨e⟩⟩ := hL η
  let t := (LineBundles.sectionEquiv L U).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((LineBundles.sectionEquiv L U) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨a, ha⟩ := local_section_coefficient s t ht
  have ha' : X.presheaf.germ U η hη a ≠ 0 := by
    intro hz
    have hg := generic_germ_ne_zero hL s hs
    apply hg
    rw [← germ_restrict s (homOfLE le_top) η hη, ha, germ_smul, hz, zero_smul]
  apply (nonvanishing_criterion hL s t ht le_top le_rfl a (by simpa only [LineBundles.restrictSection_self] using ha) η hη).2
  rw [X.mem_basicOpen a η hη]
  exact isUnit_iff_ne_zero.mpr ha'

private theorem section_ne_zero_of_mem_nonvanishing {L : X.Modules} (hL : IsLineBundle L)
    (s : Section L ⊤) {x : X} (hx : x ∈ nonvanishing s) : s ≠ 0 := by
  intro hs
  rw [hs] at hx
  rw [LineBundles.nonvanishingGerm X L hL ⊤ 0 x trivial] at hx
  have hzero : germ x (show x ∈ (⊤ : X.Opens) by trivial) (0 : Section L ⊤) = 0 := by
    change (L.presheaf.germ ⊤ x trivial).hom (0 : Section L ⊤) = 0
    exact map_zero _
  unfold GermGenerates at hx
  rw [hzero, Submodule.span_zero_singleton] at hx
  obtain ⟨U, hxU, ⟨e⟩⟩ := hL x
  let t := (LineBundles.sectionEquiv L U).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((LineBundles.sectionEquiv L U) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  letI : Nontrivial (LineBundleSpecs.ModuleStalk L x) := (frameStalkEquiv t ht x hxU).symm.toEquiv.nontrivial
  exact bot_ne_top hx

private def sectionsOverField (p : X ⟶ Spec (.of k)) : X.Modules ⥤ ModuleCat.{u} k :=
  DerivedSchemeSections.sections ⊤ ⋙ DerivedSchemeSections.baseScalars p ⊤

private def hZeroIso (p : X ⟶ Spec (.of k)) (M : X.Modules) :
    HSheaf p M 0 ≅ (sectionsOverField p).obj M :=
  (DerivedSchemeSections.baseScalars p ⊤).mapIso
    ((DerivedSchemeSections.sections (⊤ : X.Opens)).rightDerivedZeroIsoSelf.app M)

private theorem rank_of_section (p : X ⟶ Spec (.of k))
    {L : X.Modules} (hL : IsLineBundle L) {M : X.Modules} (hM : IsLineBundle M)
    (s : Section L ⊤) (hs : s ≠ 0)
    [Module.Finite k (HSheaf p (tensor L M) 0)] :
    Module.finrank k (HSheaf p M 0) ≤ Module.finrank k (HSheaf p (tensor L M) 0) := by
  let f := (LineBundles.tensorUnitLeft M).inv ≫
    LineBundles.tensorMap (unitSectionMap L s) (𝟙 M)
  let F := sectionsOverField p
  let a := (hZeroIso p M).hom ≫ F.map f ≫ (hZeroIso p (tensor L M)).inv
  apply LinearMap.finrank_le_finrank_of_injective (f := a.hom)
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]
  intro t ht
  change a t = 0 at ht
  have h' : F.map f ((hZeroIso p M).hom t) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (hZeroIso p (tensor L M)).inv).1
    simpa only [a, ConcreteCategory.comp_apply, map_zero] using ht
  by_contra ht'
  let t' : Section M ⊤ := (hZeroIso p M).hom t
  have ht'' : t' ≠ 0 := by
    intro hh
    exact ht' ((ConcreteCategory.bijective_of_isIso (hZeroIso p M).hom).1
      (by simpa only [map_zero] using hh))
  have hf : f.app ⊤ t' = tensorSection L M ⊤ s t' := by
    have hu : (LineBundles.tensorUnitLeft M).inv.app ⊤ t' =
        tensorSection (unit X) M ⊤ (1 : Γ(X, ⊤)) t' := by
      apply (ConcreteCategory.bijective_of_isIso ((LineBundles.tensorUnitLeft M).hom.app ⊤)).1
      rw [tensorUnitLeft_section, one_smul, ← ConcreteCategory.comp_apply,
        ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
      rfl
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hu,
      LineBundles.tensorMap_section, unitSectionMap_app, one_smul,
      LineBundles.restrictSection_self, Scheme.Modules.Hom.id_app]
    rfl
  have hf' : f.app ⊤ t' = 0 := h'
  rw [hf] at hf'
  apply section_ne_zero_of_mem_nonvanishing
    (LineBundles.tensorIsLineBundle X L M hL hM) _ (x := genericPoint X) _ hf'
  change genericPoint X ∈ LineBundles.nonvanishing (LineBundles.tensorSection L M ⊤ s t')
  rw [LineBundles.nonvanishing_tensor hL hM]
  exact ⟨generic_mem_nonvanishing hL s hs, generic_mem_nonvanishing hM t' ht''⟩

open _root_.Specs.SchemeFoundations.RelativeDifferentialSheaf
  (IsLocallyFreeOfRank)
open _root_.Specs.SchemeFoundations.SmoothEmbeddingAdjunction (PureDimension projective)

private theorem canonical_divisor (p : X ⟶ Spec (.of k)) [Smooth p]
    (hp : ClassicallyProjective p) (hd : topologicalKrullDim X = 2) :
    ∃ K : CartierDiv X, Nonempty (associatedModule K ≅ Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentialForms p 2) := by
  have hpure : PureDimension X 2 := by
    intro T hT
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hT
    subst T
    exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq.trans hd
  obtain ⟨n, i, hi, rfl⟩ := hp
  let I := (projective k n).hom
  obtain ⟨q⟩ := SmoothEmbeddingAdjunction.shortExactConormalSequence k n i
  let S := ShortComplex.mk q.inclusion q.projection q.zero
  have hdn := (SmoothEmbeddingAdjunction.regularEmbedding k n 2 i hpure).1
  have hfirst := SmoothEmbeddingAdjunction.conormalRank k n 2 i hpure
  have hmid : IsLocallyFreeOfRank S.X₂ ((n - 2) + 2) := by
    rw [Nat.sub_add_cancel hdn]
    intro x
    obtain ⟨U, hx, ⟨b⟩⟩ := TopExteriorPullback.projectiveDifferentialsRank k n (i x)
    obtain ⟨c, _⟩ := TopExteriorPullback.pullbackLocalFrame i b
    exact ⟨i ⁻¹ᵁ U, hx, ⟨c⟩⟩
  have hrank := DeterminantExactSequence.quotientRank S q.exact (n - 2) 2
    hfirst hmid (SmoothEmbeddingAdjunction.smooth_differentials_finite_locally_free (i ≫ I))
  have htop := exteriorPower_isLocallyFreeOfRank_one hrank
  let W := Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentialForms (i ≫ I) 2
  have hw : IsLineBundle W := by
    intro x
    obtain ⟨U, hx, ⟨b⟩⟩ := htop x
    let t : Section W U := b.basis (Over.mk (𝟙 U)) 0
    have ht : IsIso (sectionMap t) := by
      apply (isIso_sectionMap_iff t).mpr
      intro V hV
      let o : Over U := Over.mk (homOfLE hV)
      let m : o ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE hV) (Subsingleton.elim _ _)
      have h := b.map_basis m 0
      change LineBundles.restrictSection (homOfLE hV) t = b.basis o 0 at h
      rw [h]
      let v : Module.Basis (Fin 1) Γ(X, V) (Section W V) := b.basis o
      let e₁ := (LinearEquiv.funUnique (Fin 1) Γ(X, V) Γ(X, V)).symm
      let e₂ : Γ(X, V) ≃ₗ[Γ(X, V)] Section W V := e₁.trans v.equivFun.symm
      have he (a : Γ(X, V)) : e₂ a = a • v 0 := by
        change v.equivFun.symm (fun _ ↦ a) = _
        rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_one]
      change Function.Bijective (fun a : Γ(X, V) ↦ a • v 0)
      rw [← funext he]
      exact e₂.bijective
    exact ⟨U, hx, ⟨(asIso (sectionMap t)).symm⟩⟩
  exact CartierPicard.representsLineBundles X ⟨W, hw⟩

private def associatedZeroIso : associatedModule (0 : CartierDiv X) ≅ unit X :=
  (Classical.choice (show Nonempty (unit X ≅ associatedModule (0 : CartierDiv X)) from by
    simpa using CartierPicard.principalIso (1 : X.functionFieldˣ))).symm

private def associatedAddIso (D E : CartierDiv X) :
    tensor (associatedModule D) (associatedModule E) ≅ associatedModule (D + E) :=
  (CartierAndWeilDivisors.associatedTensor X D E).choose

private def associatedNatMulIso (D : CartierDiv X) (m : ℕ) :
    tensorPower (associatedModule D) m ≅ associatedModule (m • D) :=
  match m with
  | 0 => (associatedZeroIso (X := X)).symm ≪≫ eqToIso (by rw [zero_smul])
  | n + 1 => LineBundles.tensorIso (associatedNatMulIso D n) (Iso.refl _) ≪≫
    associatedAddIso (n • D) D ≪≫ eqToIso (by rw [succ_nsmul])

private def associatedDualIso (D : CartierDiv X) :
    dual (associatedModule D) ≅ associatedModule (-D) := by
  let L := associatedModule D
  let N := associatedModule (-D)
  have heval := LineBundles.dualEvaluation X L
    (CartierAndWeilDivisors.associatedLine X D)
  let eval := heval.choose
  letI := heval.choose_spec.2
  let e : tensor L N ≅ unit X := associatedAddIso D (-D) ≪≫
    eqToIso (by rw [add_neg_cancel]) ≪≫ associatedZeroIso
  exact (LineBundles.tensorUnitRight _).symm ≪≫
    LineBundles.tensorIso (Iso.refl _) e.symm ≪≫ (LineBundles.tensorAssociator _ _ _).symm ≪≫
      LineBundles.tensorIso (asIso eval) (Iso.refl _) ≪≫ LineBundles.tensorUnitLeft N

private theorem duality_euler_bound (td : TraceDualityStatement.{u})
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hd : topologicalKrullDim X = 2) (D K : CartierDiv X)
    (e : associatedModule K ≅ Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentialForms p 2) :
    eulerCharacteristic p (associatedModule D) ≤
      (Module.finrank k (HSheaf p (associatedModule D) 0) : ℤ) +
        (Module.finrank k (HSheaf p (associatedModule (K - D)) 0) : ℤ) := by
  obtain ⟨hv, hr⟩ := rank_bounds_of_trace td p hp hd _
    (CartierAndWeilDivisors.associatedLine X D)
  rw [eulerCharacteristic_of_surface p _ hv, hr]
  let a : dualCoefficients (Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentialForms p 2) (associatedModule D) ≅
      associatedModule (K - D) :=
    LineBundles.tensorIso (associatedDualIso D) e.symm ≪≫
      LineBundles.tensorSymmetry _ _ ≪≫ associatedAddIso K (-D) ≪≫
        eqToIso (by rw [sub_eq_add_neg])
  have he : Module.finrank k
      (HSheaf p (dualCoefficients (Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentialForms p 2) (associatedModule D)) 0) =
      Module.finrank k (HSheaf p (associatedModule (K - D)) 0) :=
    ((Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ 0).mapIso
      a).toLinearEquiv.finrank_eq
  rw [he]
  omega

open scoped nonZeroDivisors
attribute [local instance] specializationOrder
open private sectionDivisor_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullSection_nonvanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
open _root_.Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)

private theorem regular_section_divisor [IsLocallyNoetherian X]
    (L : LineBundle X) (s : Section L.val ⊤) (hs : s ≠ 0) :
    ∃ (σ : RationalSection L.val) (T : CartierDiv X) (W : WeilDiv X),
      IsSectionDivisor σ T ∧ IsDivisorCycle T W ∧
        ∀ x : X, Order.coheight x = 1 →
          0 ≤ W.val x ∧ (x ∉ nonvanishing s → 0 < W.val x) := by
  let η := genericPoint X
  let σ : RationalSection L.val :=
    ⟨germ η (show η ∈ (⊤ : X.Opens) by trivial) s, generic_germ_ne_zero L.prop s hs⟩
  obtain ⟨T, hT, _⟩ := ChowFirstChernAction.sectionDivisorExists L σ
  obtain ⟨W, hW, _⟩ := ChowFirstChernAction.divisorCycleExists T
  refine ⟨σ, T, W, hT, hW, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, hη, t, ht, g, hg, heq⟩ := hT x
  obtain ⟨a, ha⟩ := local_section_coefficient s t ht
  let E := frameStalkEquiv t ht η hη
  have hga : (g : X.functionField) = X.presheaf.germ U η hη a := by
    apply E.injective
    change (g : X.functionField) • germ η hη t =
      X.presheaf.germ U η hη a • germ η hη t
    rw [← hg]
    change germ η (show η ∈ (⊤ : X.Opens) by trivial) s = _
    rw [← germ_restrict s (homOfLE le_top) η hη, ha, germ_smul]
  letI : Nonempty U := ⟨⟨x, hU⟩⟩
  have hea : (g : X.functionField) = X.germToFunctionField U a := hga
  let r := X.presheaf.germ U x hU a
  have her : algebraMap (X.presheaf.stalk x) X.functionField r = (g : X.functionField) :=
    (X.algebraMap_germ_eq_germToFunctionField hU a).trans hea.symm
  have hr : r ≠ 0 := by
    intro hz
    rw [hz, map_zero] at her
    exact g.ne_zero her.symm
  let r' : nonZeroDivisors (X.presheaf.stalk x) := ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩
  have ho := ChowCycleGroups.principalOrderLength x hx r' 1
  rw [IsLocalization.mk'_one] at ho
  change Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField r) x =
    ((Module.length (X.presheaf.stalk x)
      ((X.presheaf.stalk x) ⧸ Ideal.span {r})).toNat : ℤ) -
    ((Module.length (X.presheaf.stalk x)
      ((X.presheaf.stalk x) ⧸ Ideal.span {(1 : X.presheaf.stalk x)})).toNat : ℤ) at ho
  rw [Ideal.span_singleton_one, Module.length_eq_zero (R := X.presheaf.stalk x)
    (M := (X.presheaf.stalk x) ⧸ (⊤ : Ideal (X.presheaf.stalk x))),
    ENat.toNat_zero, Nat.cast_zero, sub_zero, her] at ho
  rw [hW x U hU g heq, ho]
  refine ⟨Int.natCast_nonneg _, fun hn ↦ ?_⟩
  have hnu : ¬IsUnit r := by
    intro hu
    apply hn
    apply (nonvanishing_criterion L.prop s t ht le_top le_rfl a
      (by simpa only [LineBundles.restrictSection_self] using ha) x hU).2
    exact (X.mem_basicOpen a x hU).2 hu
  have hproper : Ideal.span {r} ≠ ⊤ := fun he ↦ hnu (Ideal.span_singleton_eq_top.mp he)
  letI := Ideal.Quotient.nontrivial_iff.mpr hproper
  letI := krullDimLE_of_coheight_le (X := X) hx.le
  exact_mod_cast ENat.toNat_pos
    (ne_of_gt (Module.length_pos (R := X.presheaf.stalk x))) (Ring.ord_ne_top r'.prop)

private theorem surface_section_cycle [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (hd : topologicalKrullDim X = 2)
    (A : SurfaceChow p hd) (D : CartierDiv X) (s : Section (associatedModule D) ⊤)
    (hs : s ≠ 0) :
    ∃ w : Cycles X 1,
      A.cycle (divisorClass D) = cycleClass 1 w ∧ ∀ x : CyclePoint X 1,
        0 ≤ w x ∧ (x.1 ∉ nonvanishing s → 0 < w x) := by
  let L : LineBundle X := ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩
  obtain ⟨σ, T, W, hT, hW, he⟩ := regular_section_divisor L s hs
  obtain ⟨C, hC, _⟩ := ChowFirstChernAction.chernActionExists p L 2
  obtain ⟨t, ht⟩ := sectionDivisor_iso ((Scheme.Modules.pullbackId X).symm.app L.val) hT
  have hη : HasDimension (pointDim (genericPoint X)) 2 := by
    rw [pointDim_generic, hd]
    exact ⟨by decide, rfl⟩
  have h := hC (𝟙 X) hη t T W ht hW
  refine ⟨cutCycle 1 W.val, ?_, fun x ↦ he x.1 (coheight_of_cyclePoint_one p hd x)⟩
  rw [A.isDivisorClass D L ⟨Iso.refl _⟩ C hC]
  change C (cycleClass 2 (Finsupp.single ⟨genericPoint X, hη⟩ 1)) =
    cycleClass 1 (principalImage 1 (𝟙 X) W) at h
  change C (cycleClass 2 (Finsupp.single ⟨genericPoint X, hη⟩ 1)) = _
  rw [h, principalImage_eq_properPush p (𝟙 X) 1
    ⟨hη.1, (pointDim_generic X).symm.trans hη.2⟩, ProperPushforwardOnChow.properPushId]
  rfl

private theorem sum_of_cycle_coefficients {ι : Type u}
    (g : (ι →₀ ℤ) →+ ℤ) (w : ι →₀ ℤ) :
    g w = ∑ x ∈ w.support, w x * g (Finsupp.single x 1) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [show Finsupp.single x (w x) = w x • Finsupp.single x (1 : ℤ) by
    simp [Finsupp.smul_single], map_zsmul, zsmul_eq_mul, Int.cast_id]

private theorem cycle_sum_nonnegative {ι : Type u} (g : (ι →₀ ℤ) →+ ℤ)
    (hpos : ∀ x, 0 < g (Finsupp.single x 1)) (w : ι →₀ ℤ) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ g w := by
  rw [sum_of_cycle_coefficients]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (hpos x).le

private theorem cycle_sum_positive {ι : Type u} (g : (ι →₀ ℤ) →+ ℤ)
    (hpos : ∀ x, 0 < g (Finsupp.single x 1)) (w : ι →₀ ℤ) (hw : ∀ x, 0 ≤ w x)
    (x : ι) (hx : 0 < w x) : 0 < g w := by
  rw [sum_of_cycle_coefficients]
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (hw y) (hpos y).le)
    ⟨x, Finsupp.mem_support_iff.mpr hx.ne', mul_pos hx (hpos x)⟩

private theorem exists_nongeneric_point_of_curve {C : Scheme.{u}} [IsIntegral C]
    (hc : topologicalKrullDim C = 1) : ∃ x : C, x ≠ genericPoint C := by
  have hd : Order.krullDim C = 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C))]
    exact hc
  obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (n := 1)).mp
    (by rw [hd]; exact le_rfl)
  let a : Fin (l.length + 1) := ⟨0, by omega⟩
  let b : Fin (l.length + 1) := ⟨1, by omega⟩
  have hlt : l a < l b := l.strictMono (show a.val < b.val by change 0 < (1 : ℕ); decide)
  refine ⟨l a, fun he ↦ ?_⟩
  exact (not_lt_of_ge (show l b ≤ l a from he ▸ genericPoint_specializes _)) hlt

private theorem ample_section [CompactSpace X] (H : CartierDiv X) (hH : IsAmpleDivisor H)
    {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ m : ℕ, 0 < m ∧ ∃ s : Section (associatedModule (m • H)) ⊤,
      x ∈ nonvanishing s ∧ nonvanishing s ≤ U := by
  obtain ⟨hL, hAmple⟩ := hH
  obtain ⟨V, ⟨_, m, hm, s, hs⟩, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp hAmple hx
  let e := associatedNatMulIso H m
  let t : Section (associatedModule (m • H)) ⊤ := e.hom.app ⊤ s
  have ht : nonvanishing t = V := by
    exact (nonvanishing_iso
      (LineBundles.powerIsLineBundle X _ hL (Int.ofNat m))
      (CartierAndWeilDivisors.associatedLine X _) e s).trans hs
  exact ⟨m, hm, t, ht.symm ▸ hxV, ht.symm ▸ hVU⟩

private theorem point_is_closed_of_dimension_zero {C : Scheme.{u}} (x : CyclePoint C 0) :
    IsClosed ({x.1} : Set C) := by
  have hheight : Order.height x.1 = 0 := by
    have h := x.2.2
    rw [pointDim_eq_height] at h
    exact WithBot.coe_injective h
  have hm := Order.height_eq_zero.mp hheight
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm ?_ subset_closure
  intro y hy
  have hy' : y ≤ x.1 := specializes_iff_mem_closure.mpr hy
  exact Set.mem_singleton_iff.mpr (hm.eq_of_le hy')

private theorem curve_degree_positive_of_section [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (q : C ⟶ Spec (.of k)) [IsProper q] (hc : topologicalKrullDim C = 1)
    {M : C.Modules} {d : ℤ} (h : IsCurveDegree q M d) (s : Section M ⊤) (hs : s ≠ 0)
    (x : C) (hx : x ≠ genericPoint C) (hx' : x ∉ nonvanishing s) :
    0 < d := by
  obtain ⟨hM, _, hdegree⟩ := h
  obtain ⟨σ, T, W, hT, hW, hcoeff⟩ := regular_section_divisor ⟨M, hM⟩ s hs
  rw [hdegree σ T W hT hW]
  let w := cutCycle 0 W.val
  have point (z : C) (hz : z ≠ genericPoint C) :
      HasDimension (pointDim z) 0 ∧ Order.coheight z = 1 := by
    obtain ⟨r, c, hr, hco, hadd⟩ := pointDim_add_coheight q 1 hc z
    have hc' : c ≠ 0 := by
      intro h0
      exact hz ((coheight_eq_zero_iff_generic C z).1 (by simpa [h0] using hco))
    have hc'' : c = 1 := by omega
    have hr' : r = 0 := by omega
    exact ⟨⟨by decide, by simpa [hr'] using hr⟩, by simpa [hc''] using hco⟩
  have pos (z : CyclePoint C 0) : 0 < degree q (Finsupp.single z 1) := by
    rw [degree, Finsupp.liftAddHom_apply_single]
    have hclosed := point_is_closed_of_dimension_zero z
    let a := pointOfClosedPoint q z.1 hclosed
    have ha : a ≫ q = 𝟙 _ := pointOfClosedPoint_comp q z.1 hclosed
    letI : IsClosedImmersion a := isClosedImmersion_of_comp_eq_id q a ha
    let y := IsLocalRing.closedPoint k
    have hr := residueDegree_comp a q y
    rw [ha, Scheme.Hom.residueDegree_id, residueDegree_preimmersion a y,
      pointOfClosedPoint_apply, mul_one] at hr
    simp [← hr]
  apply cycle_sum_positive (degree q) pos w ?_ ⟨x, (point x hx).1⟩
    ((hcoeff x (point x hx).2).2 hx')
  intro z
  have hz : z.1 ≠ genericPoint C := by
    intro hη
    have he := z.2.2
    rw [hη, pointDim_generic, hc] at he
    contradiction
  exact (hcoeff z.1 (point z.1 hz).2).1

private theorem ample_intersection_curve_generators [IsAlgClosed k] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd)
    (H : CartierDiv X) (hH : IsAmpleDivisor H) (x : CyclePoint X 1) :
    0 < intersectionOnCycles A H (cycleClass 1 (Finsupp.single x 1)) := by
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  let C := reducedClosure x.1
  let i : C ⟶ X := reducedClosureι x.1
  letI : IsIntegral C := ChowCycleGroups.reducedClosureIntegral x.1
  have hc : topologicalKrullDim C = 1 :=
    (ChowCycleGroups.reducedClosureDimension x.1).trans x.2.2
  obtain ⟨y, hy⟩ := exists_nongeneric_point_of_curve hc
  have hclosed := IntegralCurves.isClosed_singleton_of_ne_genericPoint hc hy
  have hi : IsClosed ({i y} : Set X) := by
    rw [← Set.image_singleton]
    exact i.isClosedEmbedding.isClosedMap _ hclosed
  let U : X.Opens := ⟨{i y}ᶜ, hi.isOpen_compl⟩
  have hη : i (genericPoint C) ∈ U := fun h ↦
    hy ((i.isClosedEmbedding.injective (Set.mem_singleton_iff.mp h)).symm)
  obtain ⟨m, hm, s, hηs, hsU⟩ := ample_section H hH hη
  let t := pullSection i s
  have hline := CartierAndWeilDivisors.associatedLine X (m • H)
  have ht : nonvanishing t = i ⁻¹ᵁ nonvanishing s :=
    pullSection_nonvanishing i hline s
  have ht0 : t ≠ 0 := section_ne_zero_of_mem_nonvanishing
    (LineBundles.pullbackIsLineBundle i _ hline) t (by
      rw [ht]
      exact hηs)
  have hty : y ∉ nonvanishing t := by
    rw [ht]
    intro hy'
    exact (hsU hy') (Set.mem_singleton _)
  obtain ⟨hI, E, hE, ⟨hdim, hcycle⟩, _, hNoeth, _, _, hdeg⟩ :=
    SurfaceDivisorIntersection.curveRestriction p hp A i hc
  letI : IsNoetherian C := hNoeth
  have hgen : (⟨i (genericPoint C), hdim⟩ : CyclePoint X 1) = x :=
    Subtype.ext (reducedClosure_genericImage x.1)
  rw [hgen] at hcycle
  have hpos := curve_degree_positive_of_section (i ≫ p) hc (hdeg (m • H)).1 t ht0 y hy hty
  obtain ⟨_, b, hb⟩ := SurfaceDivisorIntersection.symmetricBilinear A
  let c := divisorClassHom (X := X)
  change 0 < intersectionPairingValue A (c (m • H)) (c E) at hpos
  rw [← hb] at hpos
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at hpos
  rw [hb] at hpos
  rw [← hcycle]
  exact pos_of_mul_pos_right hpos (by positivity)

private theorem exists_surface_curve_point (p : X ⟶ Spec (.of k)) [IsProper p]
    (hd : topologicalKrullDim X = 2) : Nonempty (CyclePoint X 1) := by
  have hkd : Order.krullDim X = 2 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
    exact hd
  obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (n := 2)).mp
    (by rw [hkd]; exact le_rfl)
  let a : Fin (l.length + 1) := ⟨0, by omega⟩
  let b : Fin (l.length + 1) := ⟨1, by omega⟩
  let c : Fin (l.length + 1) := ⟨2, by omega⟩
  let x := l b
  have h₁ : l a < x := l.strictMono (show a.val < b.val by change 0 < (1 : ℕ); decide)
  have h₂ : x < l c := l.strictMono (show b.val < c.val by change 1 < (2 : ℕ); decide)
  have hn : x ≠ genericPoint X := fun h ↦
    (not_lt_of_ge (show l c ≤ x from h ▸ genericPoint_specializes _)) h₂
  have hlt := pointDim_lt_of_ne_generic p 2 hd x hn
  have hgt : 0 < Order.height x := Order.height_pos.mpr
    (fun hh ↦ (not_lt_of_ge (hh h₁.le)) h₁)
  have hdim : pointDim x = 1 := by
    rw [pointDim_eq_height] at hlt ⊢
    have hle : Order.height x ≤ (1 : ℕ∞) := ENat.lt_two_iff.mp (WithBot.coe_lt_coe.mp hlt)
    have hge : (1 : ℕ∞) ≤ Order.height x := ENat.one_le_iff_ne_zero.mpr hgt.ne'
    have he : Order.height x = (1 : ℕ∞) :=
      @le_antisymm ℕ∞ (inferInstance : LinearOrder ℕ∞).toPartialOrder _ _ hle hge
    exact congrArg WithBot.some he
  exact ⟨⟨x, by decide, hdim⟩⟩

private theorem ample_square_positive [IsAlgClosed k] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd)
    (H : CartierDiv X) (hH : IsAmpleDivisor H) :
    0 < intersectionPairingValue A (divisorClass H) (divisorClass H) := by
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  obtain ⟨x⟩ := exists_surface_curve_point p hd
  let U : X.Opens := ⟨(closure ({x.1} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hx : x.1 ≠ genericPoint X := by
    intro h
    have he := x.2.2
    rw [h, pointDim_generic, hd] at he
    contradiction
  have hη : genericPoint X ∈ U := fun h ↦
    hx ((genericPoint_specializes x.1).antisymm (specializes_iff_mem_closure.mpr h)).eq.symm
  obtain ⟨m, hm, s, hηs, hsU⟩ := ample_section H hH hη
  have hs := section_ne_zero_of_mem_nonvanishing (CartierAndWeilDivisors.associatedLine X _) s hηs
  obtain ⟨w, hw, hw'⟩ := surface_section_cycle p hd A (m • H) s hs
  have hnx : x.1 ∉ nonvanishing s := fun h ↦
    (hsU h) (subset_closure (Set.mem_singleton _))
  have hval := cycle_sum_positive ((intersectionOnCycles A H).comp (cycleClass 1))
    (ample_intersection_curve_generators p hp A H hH) w (fun y ↦ (hw' y).1) x ((hw' x).2 hnx)
  change 0 < intersectionOnCycles A H (cycleClass 1 w) at hval
  rw [← hw] at hval
  obtain ⟨_, b, hb⟩ := SurfaceDivisorIntersection.symmetricBilinear A
  let c := divisorClassHom (X := X)
  change 0 < intersectionPairingValue A (c H) (c (m • H)) at hval
  rw [← hb] at hval
  simp only [map_nsmul, nsmul_eq_mul] at hval
  rw [hb] at hval
  exact pos_of_mul_pos_right hval (by positivity)

private theorem zero_sections_of_negative_intersection [IsAlgClosed k] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    {hd : topologicalKrullDim X = 2} (A : SurfaceChow p hd)
    (H : CartierDiv X) (hH : IsAmpleDivisor H) (D : CartierDiv X)
    (hn : intersectionPairingValue A (divisorClass D) (divisorClass H) < 0) :
    Module.finrank k (HSheaf p (associatedModule D) 0) = 0 := by
  by_contra hzero
  have hnt : Nontrivial (HSheaf p (associatedModule D) 0) := by
    rcases subsingleton_or_nontrivial (HSheaf p (associatedModule D) 0) with h | h
    · exact False.elim (hzero (Module.finrank_eq_zero_of_subsingleton k _))
    · exact h
  letI := hnt
  obtain ⟨s, hs⟩ := exists_ne (0 : HSheaf p (associatedModule D) 0)
  let t : Section (associatedModule D) ⊤ := (hZeroIso p _).hom s
  have ht : t ≠ 0 := by
    intro hh
    exact hs ((ConcreteCategory.bijective_of_isIso (hZeroIso p (associatedModule D)).hom).1
      (by simpa only [map_zero] using hh))
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  obtain ⟨w, hw, hw'⟩ := surface_section_cycle p hd A D t ht
  have hv := cycle_sum_nonnegative ((intersectionOnCycles A H).comp (cycleClass 1))
    (ample_intersection_curve_generators p hp A H hH) w (fun y ↦ (hw' y).1)
  change 0 ≤ intersectionOnCycles A H (cycleClass 1 w) at hv
  rw [← hw] at hv
  change 0 ≤ intersectionPairingValue A (divisorClass H) (divisorClass D) at hv
  exact (not_lt_of_ge ((SurfaceDivisorIntersection.symmetricBilinear A).1 _ _ ▸ hv)) hn

private theorem finite_hZero [IsNoetherian X] (p : X ⟶ Spec (.of k))
    (hp : ClassicallyProjective p) (L : X.Modules) (hL : IsLineBundle L) :
    Module.Finite k (HSheaf p L 0) := by
  obtain ⟨n, i, hi, rfl⟩ := hp
  exact SerreVanishingFiniteness.finiteCohomology (.of k) n i L
    (FiniteTwistPresentations.lineBundle_coherent L hL) 0

set_option maxHeartbeats 1000000 in
/-- The inequality and numerical equality criterion follow from trace duality
and the Riemann–Roch formula on the surface. -/
theorem hodgeIndex_conditional
    (td : TraceDualityStatement.{u})
    (rr : Specs.SchemeFoundations.SurfaceRiemannRoch.RiemannRochStatement.{u}) :
    HodgeIndexStatement.{u} := by
  intro k _ _ X _ p _ hp hd
  obtain ⟨hX, hA, hrr⟩ := rr k X p hp hd
  letI : IsNoetherian X := hX
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  obtain ⟨K, ⟨eK⟩⟩ := canonical_divisor p hp hd
  refine ⟨hX, hA, fun A H D hH horth ↦ ?_⟩
  obtain ⟨hsymm, b, hb⟩ := SurfaceDivisorIntersection.symmetricBilinear A
  let c := divisorClassHom (X := X)
  let B : CartierDiv X →+ CartierDiv X →+ ℤ :=
    { toFun := fun E ↦ (b (c E)).comp c
      map_zero' := by simp
      map_add' := by intro a b; ext x; simp }
  have hB (E F : CartierDiv X) :
      B E F = intersectionPairingValue A (divisorClass E) (divisorClass F) :=
    hb _ _
  have hpos := ample_square_positive p hp A H hH
  let χ (E : CartierDiv X) : ℤ := eulerCharacteristic p (associatedModule E)
  let h₀ (E : CartierDiv X) : ℤ := Module.finrank k (HSheaf p (associatedModule E) 0)
  let χ₀ := eulerCharacteristic p (unit X)
  have hneg (E : CartierDiv X) (hE : B E H < 0) : h₀ E = 0 := by
    rw [hB] at hE
    change (Module.finrank k (HSheaf p (associatedModule E) 0) : ℤ) = 0
    rw [zero_sections_of_negative_intersection p hp A H hH E hE, Nat.cast_zero]
  have hmult (E F : CartierDiv X) (hE : 0 < h₀ E) : h₀ F ≤ h₀ (E + F) := by
    have hnt : Nontrivial (HSheaf p (associatedModule E) 0) := by
      rcases subsingleton_or_nontrivial (HSheaf p (associatedModule E) 0) with hs | h
      · letI : Subsingleton (HSheaf p (associatedModule E) 0) := hs
        have hzero : h₀ E = 0 := by
          change (Module.finrank k (HSheaf p (associatedModule E) 0) : ℤ) = 0
          rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
        omega
      · exact h
    letI := hnt
    obtain ⟨s, hs⟩ := exists_ne (0 : HSheaf p (associatedModule E) 0)
    let t : Section (associatedModule E) ⊤ := (hZeroIso p _).hom s
    have ht : t ≠ 0 := by
      intro h
      exact hs ((ConcreteCategory.bijective_of_isIso (hZeroIso p (associatedModule E)).hom).1
        (by simpa only [map_zero] using h))
    have h₁ := CartierAndWeilDivisors.associatedLine X E
    have h₂ := CartierAndWeilDivisors.associatedLine X F
    have hline := LineBundles.tensorIsLineBundle X _ _ h₁ h₂
    letI := finite_hZero p hp _ hline
    have hle := rank_of_section p h₁ h₂ t ht
    rw [((Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ 0).mapIso
      (associatedAddIso E F)).toLinearEquiv.finrank_eq] at hle
    change (Module.finrank k (HSheaf p (associatedModule F) 0) : ℤ) ≤
      (Module.finrank k (HSheaf p (associatedModule (E + F)) 0) : ℤ)
    exact_mod_cast hle
  have hnonpos (E : CartierDiv X)
      (hE : intersectionPairingValue A (divisorClass E) (divisorClass H) = 0) :
      intersectionPairingValue A (divisorClass E) (divisorClass E) ≤ 0 := by
    rw [← hB]
    exact nonpositive_of_section_bounds B (fun a b ↦ by rw [hB, hB, hsymm]) H K E χ h₀ χ₀
      (by simpa only [hB] using hpos) (by simpa only [hB] using hE)
      (fun V ↦ (hrr A V K ⟨eK⟩).trans (hB _ _).symm)
      (fun V ↦ duality_euler_bound td p hp hd V K eK) (fun _ ↦ Int.natCast_nonneg _)
      hneg hmult
  exact ⟨hnonpos D horth, equality_criterion p hp A H D hpos horth hnonpos⟩

end

end SchemeFoundations.SurfaceHodgeIndex

universe v8_closure_862b2224e42f496d_u0
theorem _root_.«SchemeFoundations».«SurfaceHodgeIndex».«hodgeIndex» : _root_.«Specs».«SchemeFoundations».«SurfaceHodgeIndex».«HodgeIndexStatement».{v8_closure_862b2224e42f496d_u0} :=
  @_root_.«SchemeFoundations».«SurfaceHodgeIndex».«hodgeIndex_conditional».{v8_closure_862b2224e42f496d_u0} (@_root_.«SchemeFoundations».«TraceDualityForLineBundles».«traceDuality».{v8_closure_862b2224e42f496d_u0}) (@_root_.«SchemeFoundations».«SurfaceRiemannRoch».«riemannRoch».{v8_closure_862b2224e42f496d_u0})
theorem _root_.«SchemeFoundations».«SurfaceHodgeIndex».«riemannRoch» : _root_.«Specs».«SchemeFoundations».«SurfaceHodgeIndex».«RiemannRochStatement».{v8_closure_862b2224e42f496d_u0} :=
  @_root_.«SchemeFoundations».«SurfaceHodgeIndex».«riemannRoch_conditional».{v8_closure_862b2224e42f496d_u0} (@_root_.«SchemeFoundations».«SurfaceRiemannRoch».«riemannRoch».{v8_closure_862b2224e42f496d_u0})
