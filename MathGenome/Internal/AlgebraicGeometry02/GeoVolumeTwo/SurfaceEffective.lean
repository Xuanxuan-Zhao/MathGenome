import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfaceEffective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfacePairing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProjectiveDual
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierLineOfHyperplaneSection
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry nonZeroDivisors
open SchemeFoundations SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.SurfaceDivisorIntersection
open Specs.SchemeFoundations.SmoothProjectiveDuality (HSheaf)
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open SchemeFoundations.ChowCycleSpecs
open Specs.GeoVolumeTwo.LineMaps (RegularSection)
universe u
noncomputable section
namespace GeoVolumeTwo.SurfaceEffective
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open private local_section_coefficient generic_germ_ne_zero canonical_divisor duality_euler_bound
  surface_section_cycle curve_generator intersectionOnCycles cycle_sum_nonnegative divisorClassHom hZeroIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceHodgeIndex
open private isIso_sectionMap_iff tensor_frame tensorSection_smul germ_restrict
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private multiplyBySection multiplyBySection_app frame_bijective
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
open private SectionChart SectionChart.mk associatedModuleIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierLineOfHyperplaneSection

variable {X : Scheme.{u}} [IsIntegral X] {L : X.Modules}

private theorem largeMultiple (a b c : ℤ) (ha : 0 < a) :
    ∃ n : ℕ, 0 < n ∧ b - n * a < 0 ∧ 0 < 2 * c + n * (n * a - b) := by
  let n := (b + |2*c|).toNat + 1
  have hn : (1 : ℤ) ≤ n := by omega
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (show (0 : ℤ) ≤ n by omega)
  have hab := abs_nonneg (2*c)
  have hlow := neg_le_abs (2*c)
  have hg : |2*c| < (n : ℤ) * a - b := by omega
  have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ (n : ℤ) * a - b by omega)
  exact ⟨n, by omega, by omega, by omega⟩

/-- In local frames evaluation at a nonzero section is multiplication by its
coefficient, up to an invertible change of coordinates. -/
private theorem localEvaluation (hL : IsLineBundle L) (s : Section L ⊤) (hs : s ≠ 0)
    {M : X.Modules} (hM : IsLineBundle M) (e : LineBundleSpecs.tensor M L ≅ unit X)
    (W : X.Opens) (x : X) (hx : x ∈ W) :
    ∃ (U : X.affineOpens), x ∈ U.1 ∧ U.1 ≤ W ∧
      ∃ (t : Section L U.1) (_ : IsIso (sectionMap t)) (a : Γ(X, U.1)),
        restrictSection (homOfLE le_top) s = a • t ∧ a ≠ 0 ∧
        Function.Injective (((multiplyBySection M s) ≫ e.hom).app U.1) ∧
        ∀ b : Γ(X, U.1), (∃ m : Section M U.1,
          ((multiplyBySection M s) ≫ e.hom).app U.1 m = b) ↔ b ∈ Ideal.span {a} := by
  obtain ⟨V, hv, ⟨f⟩, ⟨g⟩⟩ := LineBundles.commonFrame hM hL x
  obtain ⟨U, hu, hxu, h⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ W ⊓ V from ⟨hx, hv⟩)
  have huv : U ≤ V := h.trans inf_le_right
  let m := (LineBundles.sectionEquiv M U).symm (LineBundles.restrictFrame huv f).inv
  let t := (LineBundles.sectionEquiv L U).symm (LineBundles.restrictFrame huv g).inv
  have hm : IsIso (sectionMap m) := by
    change IsIso ((LineBundles.sectionEquiv M U) m)
    rw [Equiv.apply_symm_apply]
    infer_instance
  have ht : IsIso (sectionMap t) := by
    change IsIso ((LineBundles.sectionEquiv L U) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨a, ha⟩ := local_section_coefficient s t ht
  let : Nonempty U := ⟨⟨x, hxu⟩⟩
  have hn : a ≠ 0 := by
    intro hz
    have hη : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, Set.mem_univ _, hxu⟩
    apply generic_germ_ne_zero hL s hs
    rw [← germ_restrict s (homOfLE (show U ≤ ⊤ from le_top)) _ hη, ha, hz, zero_smul]
    exact map_zero _
  let v := tensorSection M L U m t
  have hv' := frame_bijective v (tensor_frame hm ht)
  let F := multiplyBySection M s ≫ e.hom
  let q : Γ(X, U) → Γ(X, U) := fun r ↦ e.hom.app U (r • v)
  have hq : Function.Bijective q :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app U)).comp hv'
  have eq (r : Γ(X, U)) : F.app U (r • m) = a * q r := by
    change restrictSection (homOfLE le_top) s = a • t at ha
    change (multiplyBySection M s ≫ e.hom).app U (r • m) = a • e.hom.app U (r • v)
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, multiplyBySection_app,
      ha, show tensorSection M L U (r • m) (a • t) = (r * a) • v from tensorSection_smul U r a m t, ← e.hom.app_smul, smul_smul, mul_comm]
  refine ⟨⟨U, hu⟩, hxu, h.trans inf_le_left, t, ht, a, ha, hn, ?_, ?_⟩
  · intro y z hyz
    obtain ⟨r, rfl⟩ := (frame_bijective m hm).2 y
    obtain ⟨w, rfl⟩ := (frame_bijective m hm).2 z
    change F.app U (r • m) = F.app U (w • m) at hyz
    rw [eq, eq] at hyz
    rw [hq.1 (mul_left_cancel₀ hn hyz)]
  · intro b
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨r, rfl⟩ := (frame_bijective m hm).2 y
      exact ⟨q r, eq r⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨r, rfl⟩ := hq.2 w
      exact ⟨r • m, eq r⟩

/-- The image of the dual line under evaluation defines the effective representative. -/
theorem effectiveOfSection (D : CartierDiv X) (s : Section (associatedModule D) ⊤)
    (hs : s ≠ 0) :
    ∃ (I : EffectiveCartier X) (E : CartierDiv X), RepresentsEffective I E ∧
      divisorClass E = divisorClass D := by
  let B := associatedModule D
  have hB := CartierAndWeilDivisors.associatedLine X D
  let M := LineBundleSpecs.dual B
  have hM := LineBundles.dualIsLineBundle X B hB
  obtain ⟨ev, _, hev⟩ := LineBundles.dualEvaluation X B hB
  let e := asIso ev
  let F : M ⟶ unit X := multiplyBySection M s ≫ e.hom
  have hinj (W : X.Opens) : Function.Injective (F.app W) := by
    intro y z hyz
    apply M.isSheaf.section_ext
    intro x hx
    obtain ⟨U, hu, hw, _, _, _, _, _, hi, _⟩ := localEvaluation hB s hs hM e W x hx
    refine ⟨U.1, hw, hu, hi ?_⟩
    let r := (homOfLE hw).op
    exact (ConcreteCategory.congr_hom (F.mapPresheaf.naturality r) y).trans
      ((congrArg ((unit X).presheaf.map r) hyz).trans
        (ConcreteCategory.congr_hom (F.mapPresheaf.naturality r) z).symm)
  let R : RegularSection X := ⟨⟨M, hM⟩, F, hinj⟩
  obtain ⟨I, hi, _⟩ := (LineMaps.cartier X).1 R
  obtain ⟨toD, he⟩ := CartierAndWeilDivisors.effectiveToCartier X
  let E := toD I
  have hr : RepresentsEffective I E := he I
  have hiso : Nonempty (associatedModule E ≅ B) := by
    apply associatedModuleIso (σ := s)
    intro x
    obtain ⟨U, hu, _, t, ht, a, ha, hn, _, hgen⟩ := localEvaluation hB s hs hM e ⊤ x trivial
    let : Nonempty U.1 := ⟨⟨x, hu⟩⟩
    have heq : I.val.ideal U = Ideal.span {a} :=
      SetLike.ext fun b ↦ (hi U b).trans (hgen b)
    have h := hr U a (mem_nonZeroDivisors_iff_ne_zero.mpr hn) heq
    exact ⟨SectionChart.mk U.1 inferInstance t ht a ha _ h, hu⟩
  refine ⟨I, E, hr, ?_⟩
  apply (CartierPicard.classGroupIso X).injective
  unfold divisorClass
  rw [CartierPicard.classGroupIso_mk, CartierPicard.classGroupIso_mk,
    CartierPicard.toPic_apply E (CartierAndWeilDivisors.associatedLine X E),
    CartierPicard.toPic_apply D hB]
  exact congrArg Additive.ofMul (Quotient.sound (s := lineBundleIso X) hiso)

/-- The unit ideal has local equation one everywhere. -/
theorem zeroOfEmpty {I : EffectiveCartier X} {E : CartierDiv X} (h : RepresentsEffective I E)
    [IsEmpty I.val.subscheme] : E = 0 := by
  have ht : I.val = ⊤ := I.val.ker_subschemeι.symm.trans
    (Scheme.ker_eq_top_of_isEmpty I.val.subschemeι)
  apply Subtype.ext
  funext x
  obtain ⟨U, hu, _⟩ := I.property x.val
  let : Nonempty U.1 := ⟨⟨x.val, hu⟩⟩
  have he := h U 1 (one_mem _) (by rw [ht]; exact (Ideal.span_singleton_one).symm) ⟨x.val, hu⟩
  change E.toMul.val ⟨x.val, trivial⟩ = 1
  simpa only [map_one, Units.mk0_one] using he

theorem effectiveMultiple : Specs.GeoVolumeTwo.SurfaceEffective.effectiveMultiple.{u} := by
  intro k _ _ X _ _ p _ hp hd A D hpos hcurves
  let := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  obtain ⟨_, _, rr⟩ := SurfaceRiemannRoch.riemannRoch k X p hp hd
  obtain ⟨K, ⟨eK⟩⟩ := canonical_divisor p hp hd
  obtain ⟨_, b, hb⟩ := SurfacePairing.bilinear A
  let c := divisorClassHom (X := X)
  let B : CartierDiv X →+ CartierDiv X →+ ℤ :=
    { toFun := fun E ↦ (b (c E)).comp c
      map_zero' := by simp
      map_add' := by intro a b; ext x; simp }
  have hB (E F : CartierDiv X) :
      B E F = intersectionPairingValue A (divisorClass E) (divisorClass F) :=
    hb _ _
  have hDD : 0 < B D D := (hB D D).symm ▸ hpos
  -- A section has a nonnegative cycle, so its divisor pairs nonnegatively with D.
  have hgen (x : CyclePoint X 1) :
      0 < ((intersectionOnCycles A D).comp (cycleClass 1)) (Finsupp.single x 1) := by
    let := ChowCycleGroups.reducedClosureIntegral x.1
    have hc : topologicalKrullDim (reducedClosure x.1) = 1 :=
      (ChowCycleGroups.reducedClosureDimension x.1).trans x.2.2
    obtain ⟨h, E, he, hcy⟩ := curve_generator p hp A x
    change 0 < intersectionOnCycles A D (cycleClass 1 (Finsupp.single x 1))
    rw [← hcy]
    exact hcurves (reducedClosureι x.1) hc h E he
  have sec (E : CartierDiv X) (h : Module.finrank k (HSheaf p (associatedModule E) 0) ≠ 0) :
      ∃ s : Section (associatedModule E) ⊤, s ≠ 0 := by
    cases subsingleton_or_nontrivial (HSheaf p (associatedModule E) 0) with
    | inl hs => exact False.elim (h (Module.finrank_eq_zero_of_subsingleton k _))
    | inr ht =>
      obtain ⟨s, hs⟩ := exists_ne (0 : HSheaf p (associatedModule E) 0)
      refine ⟨(hZeroIso p _).hom s, fun he ↦ hs ?_⟩
      exact (ConcreteCategory.bijective_of_isIso (hZeroIso p (associatedModule E)).hom).1
        (by simpa only [map_zero] using he)
  let χ := Specs.SchemeFoundations.SurfaceRiemannRoch.eulerCharacteristic p (unit X)
  obtain ⟨n, hn, hneg, hg⟩ := largeMultiple (B D D) (B D K) χ hDD
  -- The dual term in the Euler bound vanishes since D · (K - nD) is negative.
  have hz : Module.finrank k (HSheaf p (associatedModule (K - n • D)) 0) = 0 := by
    by_contra h
    obtain ⟨s, hs⟩ := sec _ h
    obtain ⟨w, hw, hw'⟩ := surface_section_cycle p hd A _ s hs
    have hv := cycle_sum_nonnegative ((intersectionOnCycles A D).comp (cycleClass 1))
      hgen w (fun y ↦ (hw' y).1)
    change 0 ≤ intersectionOnCycles A D (cycleClass 1 w) at hv
    rw [← hw] at hv
    have hle : 0 ≤ B D (K - n • D) := by rw [hB]; exact hv
    rw [map_sub, map_nsmul, nsmul_eq_mul] at hle
    exact hneg.not_ge hle
  have hr := rr A (n • D) K ⟨eK⟩
  rw [← hB, map_nsmul, AddMonoidHom.nsmul_apply, map_sub, map_nsmul,
    nsmul_eq_mul, nsmul_eq_mul] at hr
  have hu := duality_euler_bound ProjectiveDual.traceDuality p hp hd (n • D) K eK
  rw [hz] at hu
  have h0 : Module.finrank k (HSheaf p (associatedModule (n • D)) 0) ≠ 0 := by
    intro hzero
    rw [hzero] at hu
    unfold χ at hg
    omega
  obtain ⟨s, hs⟩ := sec _ h0
  obtain ⟨I, E, he, heq⟩ := effectiveOfSection _ s hs
  refine ⟨n, hn, I, E, ?_, he, heq⟩
  by_contra! hempty
  have he0 := zeroOfEmpty he
  have hzero : B D (n • D) = B D 0 := by rw [hB, hB, ← heq, he0]
  rw [map_nsmul, nsmul_eq_mul, map_zero] at hzero
  exact (mul_pos (show (0 : ℤ) < n by omega) hDD).ne' hzero

end GeoVolumeTwo.SurfaceEffective
