import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothEmbeddingAdjunction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PlaneGenusFromTwistSequence
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjHomogeneousQuotients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PlaneGenusFromTwistSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PlaneHypersurfaceTwistSequence
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.SurfaceAdjunction

open Specs.SchemeFoundations.SurfaceAdjunction
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.TopExteriorPullback (topExteriorPullback pullbackLocalFrame)
open SchemeFoundations.SmoothEmbeddingAdjunction (smooth_differentials_finite_locally_free)

private theorem pureDimension_of_integral {X : Scheme.{u}} [IsIntegral X] {d : ℕ}
    (h : topologicalKrullDim X = d) : PureDimension X d := by
  intro T hT
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hT
  subst T
  exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _
    |>.trans h

/-- Relative differentials on a smooth projective integral scheme have the
rank given by its dimension. -/
theorem smoothProjectiveDifferentialsRank {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    (hp : ClassicallyProjective p) {d : ℕ} (hd : topologicalKrullDim X = d) :
    IsLocallyFreeOfRank (relativeDifferentials p) d := by
  obtain ⟨n, j, hj, rfl⟩ := hp
  letI := hj
  obtain ⟨q⟩ := SchemeFoundations.SmoothEmbeddingAdjunction.shortExactConormalSequence k n j
  let A := ShortComplex.mk q.inclusion q.projection q.zero
  have hX := pureDimension_of_integral hd
  have hd' := (SchemeFoundations.SmoothEmbeddingAdjunction.regularEmbedding k n d j hX).1
  have hA : IsLocallyFreeOfRank A.X₁ (n - d) :=
    SchemeFoundations.SmoothEmbeddingAdjunction.conormalRank k n d j hX
  have hB : IsLocallyFreeOfRank A.X₂ ((n - d) + d) := by
    rw [Nat.sub_add_cancel hd']
    intro x
    obtain ⟨U, hx, ⟨b⟩⟩ := SchemeFoundations.TopExteriorPullback.projectiveDifferentialsRank k n (j x)
    obtain ⟨b', _⟩ := pullbackLocalFrame j b
    exact ⟨j ⁻¹ᵁ U, hx, ⟨b'⟩⟩
  exact SchemeFoundations.DeterminantExactSequence.quotientRank A q.exact (n - d) d hA hB
    (smooth_differentials_finite_locally_free _)

open private conormalDifferential_app_injective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothEmbeddingAdjunction

/-- The conormal sequence of a closed immersion of smooth schemes over a
field is short exact, with the maps induced by the universal differentials. -/
theorem smoothConormalSequence {k : Type u} [Field k] {C X : Scheme.{u}}
    (i : C ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (.of k))
    [Smooth p] [Smooth (i ≫ p)] : Nonempty (ConormalSequence i p) := by
  apply SchemeFoundations.SmoothEmbeddingAdjunction.shortExactConormal_of_affine_injective
  intro U
  exact conormalDifferential_app_injective i p U ⟨⊤, isAffineOpen_top _⟩ le_top

/-- Taking determinants in the smooth conormal sequence in ranks one and
two gives the adjunction isomorphism with the dual conormal factor. -/
theorem conormalAdjunction {k : Type u} [Field k] {C X : Scheme.{u}}
    (i : C ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (.of k))
    [Smooth p] [Smooth (i ≫ p)] (hΩ : IsLocallyFreeOfRank (relativeDifferentials p) 2)
    (hI : IsLocallyFreeOfRank (conormal i) 1) :
    Nonempty (relativeDifferentialForms (i ≫ p) 1 ≅
      tensor ((Scheme.Modules.pullback i).obj (relativeDifferentialForms p 2))
        (dual (conormal i))) := by
  obtain ⟨q⟩ := smoothConormalSequence i p
  let A := ShortComplex.mk q.inclusion q.projection q.zero
  have hB : IsLocallyFreeOfRank A.X₂ (1 + 1) := by
    intro x
    obtain ⟨U, hx, ⟨b⟩⟩ := hΩ (i x)
    obtain ⟨b', _⟩ := pullbackLocalFrame i b
    exact ⟨i ⁻¹ᵁ U, hx, ⟨b'⟩⟩
  have hC := SchemeFoundations.DeterminantExactSequence.quotientRank A q.exact 1 1 hI hB
    (smooth_differentials_finite_locally_free (i ≫ p))
  obtain ⟨D⟩ := SchemeFoundations.DeterminantExactSequence.determinantCancelShortExact
    A q.exact 1 1 hI hB hC
  obtain ⟨e, _⟩ := topExteriorPullback i (relativeDifferentials p) 2 hΩ
  exact ⟨(SchemeFoundations.LineBundles.tensorIso e
      (SchemeFoundations.exteriorPowerOneIso (dual (conormal i))).symm ≪≫
    D.iso).symm⟩

section EffectiveCartier

open SchemeFoundations.DivisorSpecs
open Specs.SchemeFoundations.SurfaceDivisorIntersection (RepresentsEffective)

variable {C X : Scheme.{u}} [IsIntegral X] (i : C ⟶ X) [IsClosedImmersion i]

open private equationOfSection fractional_stalk_of_representative fieldValue_injective
  fieldValue_res section_of_local_fields from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

private theorem neg_hasEquation {D : CartierDiv X} {U : X.Opens} {a : X.functionFieldˣ}
    (h : HasEquation D U a) : HasEquation (-D) U a⁻¹ := by
  intro x
  change (D.toMul.val ⟨x.1, trivial⟩)⁻¹ = equationClass x.1 a⁻¹
  rw [h x, map_inv]

private theorem germ_mem_cartierIdeal {U V : X.affineOpens} (x : X) (hx : x ∈ U.1)
    (hx' : x ∈ V.1) (a : Γ(X, U.1)) (hU : i.ker.ideal U = Ideal.span {a})
    (r : Γ(X, V.1)) (hr : r ∈ i.ker.ideal V) :
    X.presheaf.germ V.1 x hx' r ∈ Ideal.span {X.presheaf.germ U.1 x hx a} := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hWx, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (U.1 ⊓ V.1 : X.Opens) from ⟨hx, hx'⟩) (U.1 ⊓ V.1).isOpen
  let j : W ⟶ U.1 := homOfLE (hWV.trans inf_le_left)
  let l : W ⟶ V.1 := homOfLE (hWV.trans inf_le_right)
  let A : X.affineOpens := ⟨W, hW⟩
  have h₁ := i.ker.map_ideal' (U := A) (V := U) j.op
  have h₂ := i.ker.map_ideal' (U := A) (V := V) l.op
  rw [hU, Ideal.map_span, Set.image_singleton] at h₁
  have hr' := Ideal.mem_map_of_mem (X.presheaf.map l.op).hom hr
  rw [h₂, ← h₁] at hr'
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hr'
  rw [← X.presheaf.germ_res_apply l x hWx r, ← X.presheaf.germ_res_apply j x hWx a]
  exact Ideal.mem_span_singleton'.mpr
    ⟨X.presheaf.germ W x hWx b, by rw [← map_mul, hb]⟩

private theorem fieldSection_mem_negCartier {D : CartierDiv X}
    {hI : IsEffectiveCartier i.ker} (hD : RepresentsEffective ⟨i.ker, hI⟩ D)
    {V : X.Opens} (r : RingHom.ker (i.app V).hom) (x : V) :
    InFractionalStalk (-D) x.1 (sectionInField x r.1) := by
  obtain ⟨U, hx, a, ha, hU⟩ := hI x.1
  letI : Nonempty U.1 := ⟨⟨x.1, hx⟩⟩
  let f := equationOfSection U.1 a (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have hf : HasEquation D U.1 f := hD U a ha hU
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open x.2 V.isOpen
  let l : W ⟶ V := homOfLE hWV
  have hrW : X.presheaf.map l.op r.1 ∈ i.ker.ideal ⟨W, hW⟩ := by
    rw [i.ker_apply]
    change i.app W (X.presheaf.map l.op r.1) = 0
    exact (ConcreteCategory.congr_hom (i.c.naturality l.op) r.1).trans (by
      change C.presheaf.map _ (i.app V r.1) = 0
      rw [show i.app V r.1 = 0 from r.2, map_zero])
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
    (germ_mem_cartierIdeal i x.1 hx hxW a hU _ hrW)
  have hb' : sectionInField x r.1 =
      (↑f : X.functionField) * algebraMap (X.presheaf.stalk x.1) X.functionField b := by
    refine (fieldValue_res l (⟨x.1, hxW⟩ : W) r.1).symm.trans ?_
    change algebraMap (X.presheaf.stalk x.1) X.functionField
      (X.presheaf.germ W x.1 hxW (X.presheaf.map l.op r.1)) = _
    rw [← hb, map_mul, X.algebraMap_germ_eq_germToFunctionField hx]
    exact mul_comm _ _
  rw [hb']
  simpa only [inv_inv] using fractional_stalk_of_representative (-D) x.1 f⁻¹
    ((neg_hasEquation hf) ⟨x.1, hx⟩).symm b

set_option backward.isDefEq.respectTransparency false in
/-- The ideal section gives a fractional section of the negative divisor by
taking its generic value. -/
private def idealToFractional {D : CartierDiv X} {hI : IsEffectiveCartier i.ker}
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D) :
    (kernelPower i 1).toPresheafOfModules ⟶ fractionalPresheaf (-D) where
  app U :=
    let N := (fractionalPresheaf (-D)).obj U
    let I := (kernelPower i 1).toPresheafOfModules.obj U
    ModuleCat.ofHom (X := I) (Y := N)
    { toFun := fun r =>
        let r' : RingHom.ker (i.app U.unop).hom := ⟨r.1, by
          have hr : r.1 ∈ RingHom.ker (i.app U.unop).hom ^ 1 := r.2
          rwa [pow_one] at hr⟩
        ⟨⟨fun x ↦ sectionInField x r'.1,
          IsLocallyConstant.of_constant _ (fun x y ↦ sectionInField_eq x y r'.1)⟩,
          fieldSection_mem_negCartier i hD r'⟩
      map_add' := fun r s ↦ Subtype.ext (Subtype.ext (funext fun x ↦ map_add (sectionInField x) _ _))
      map_smul' := fun a r ↦ Subtype.ext (Subtype.ext (funext fun x ↦ map_mul (sectionInField x) _ _)) }
  naturality {U V} l := by
    ext r
    apply Subtype.ext
    apply Subtype.ext
    exact funext fun x ↦ fieldValue_res l.unop x r.1

private theorem exists_section_of_fractionalIdeal {D : CartierDiv X} {hI : IsEffectiveCartier i.ker}
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D) (V : X.Opens)
    (s : FractionalSection (-D) V) :
    ∃ r : RingHom.ker (i.app V).hom, ∀ x : V, sectionInField x r.1 = fractionalValue s x := by
  have loc (x : V) : ∃ (U : X.affineOpens) (hx : x.1 ∈ U.1) (a : Γ(X, U.1))
      (b : X.presheaf.stalk x.1), a ∈ i.ker.ideal U ∧
        fractionalValue s x = algebraMap (X.presheaf.stalk x.1) X.functionField
          (X.presheaf.germ U.1 x.1 hx a * b) := by
    obtain ⟨U, hx, a, ha, hU⟩ := hI x.1
    letI : Nonempty U.1 := ⟨⟨x.1, hx⟩⟩
    let f := equationOfSection U.1 a (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    have hf : HasEquation D U.1 f := hD U a ha hU
    obtain ⟨b, hb⟩ := s.2 x f⁻¹ ((neg_hasEquation hf) ⟨x.1, hx⟩).symm
    refine ⟨U, hx, a, b, hU.symm ▸ Ideal.subset_span (Set.mem_singleton a), ?_⟩
    change fractionalValue s x = (↑f⁻¹⁻¹ : X.functionField) * _ at hb
    rw [inv_inv] at hb
    rw [map_mul, X.algebraMap_germ_eq_germToFunctionField hx]
    exact hb
  obtain ⟨r, hr⟩ := section_of_local_fields (fun x ↦ fractionalValue s x) s.1.2 (fun x ↦ by
    obtain ⟨U, hx, a, b, _, hb⟩ := loc x
    exact ⟨X.presheaf.germ U.1 x.1 hx a * b, hb.symm⟩)
  refine ⟨⟨r, ?_⟩, hr⟩
  change i.app V r = 0
  apply TopCat.Presheaf.section_ext C.sheaf
  intro z hz
  obtain ⟨U, hx, a, b, ha, hb⟩ := loc ⟨i z, hz⟩
  have hG : X.presheaf.germ V (i z) hz r =
      X.presheaf.germ U.1 (i z) hx a * b :=
    IsFractionRing.injective _ _ ((hr ⟨i z, hz⟩).trans hb)
  change C.presheaf.germ (i ⁻¹ᵁ V) z hz (i.app V r) =
    C.presheaf.germ (i ⁻¹ᵁ V) z hz 0
  rw [← i.germ_stalkMap_apply V z hz, hG, map_mul, i.germ_stalkMap_apply U.1 z hx]
  have ha' : i.app U.1 a = 0 := by
    rwa [i.ker_apply U] at ha
  rw [ha', map_zero, zero_mul, map_zero]

private def idealFractionalIso {D : CartierDiv X} {hI : IsEffectiveCartier i.ker}
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D) :
    (kernelPower i 1).toPresheafOfModules ≅ fractionalPresheaf (-D) := by
  let φ := idealToFractional i hD
  have hi (V : X.Opensᵒᵖ) : IsIso (φ.app V) := by
    apply (ConcreteCategory.isIso_iff_bijective (φ.app V)).mpr
    constructor
    · intro r s hrs
      apply Subtype.ext
      by_cases h : Nonempty V.unop
      · let x := h.some
        exact fieldValue_injective x (congrArg (fun t ↦ fractionalValue t x) hrs)
      · have hV : V.unop = ⊥ :=
          SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp (fun h' ↦ h h'.to_subtype))
        have hsub : Subsingleton Γ(X, V.unop) :=
          CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hV)
        exact @Subsingleton.elim Γ(X, V.unop) hsub r.1 s.1
    · intro s
      obtain ⟨r, hr⟩ := exists_section_of_fractionalIdeal i hD V.unop s
      let t : (kernelPower i 1).toPresheafOfModules.obj V :=
        ⟨r.1, by change r.1 ∈ RingHom.ker (i.app V.unop).hom ^ 1; rw [pow_one]; exact r.2⟩
      exact ⟨t, Subtype.ext (Subtype.ext (funext hr))⟩
  exact PresheafOfModules.isoMk (fun V ↦ @asIso _ _ _ _ (φ.app V) (hi V))
    (fun {_ _} f ↦ φ.naturality f)

private def kernelSquareInclusion :
    (kernelPower i 2).toPresheafOfModules ⟶ (kernelPower i 1).toPresheafOfModules :=
  PresheafOfModules.Submodule.homOfLE
    (fun U => by
      change RingHom.ker (i.app U.unop).hom ^ 2 ≤ RingHom.ker (i.app U.unop).hom ^ 1
      exact (Ideal.pow_le_self (I := RingHom.ker (i.app U.unop).hom)
        (n := 2) (by decide)).trans_eq (pow_one _).symm)

private lemma kernelSquareInclusion_map :
    ((sheafifyModules X) ⋙ Scheme.Modules.pullback i).map (kernelSquareInclusion i) = 0 := by
  let S := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let P := Scheme.Modules.pullbackPushforwardAdjunction i
  let a := S.comp P
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_unit, a.homEquiv_unit]
  refine (a.unit.naturality (kernelSquareInclusion i)).symm.trans ?_
  apply PresheafOfModules.hom_ext
  intro U
  ext r
  let J := RingHom.ker (i.app U.unop).hom
  have hr : (r.1 : Γ(X, U.unop)) ∈ J * J := by
    have hr' : (r.1 : Γ(X, U.unop)) ∈ J ^ 2 := r.2
    rwa [pow_two] at hr'
  let η := (a.unit.app (kernelPower i 1).toPresheafOfModules).app U
  let incl (t : Γ(X, U.unop)) (ht : t ∈ J * J) :
      (kernelPower i 1).toPresheafOfModules.obj U :=
    ⟨t, by
      change t ∈ J ^ 1
      rw [pow_one]
      exact Ideal.mul_le_left ht⟩
  have van (t : Γ(X, U.unop)) (ht : t ∈ J * J) : η (incl t ht) = 0 := by
    induction ht using Submodule.mul_induction_on' with
    | mem_mul_mem b hb c hc =>
        let c' : (kernelPower i 1).toPresheafOfModules.obj U :=
          ⟨c, by change c ∈ J ^ 1; rwa [pow_one]⟩
        change η ((show X.ringCatSheaf.obj.obj U from b) • c') = 0
        rw [map_smul]
        let M := (Scheme.Modules.pullback i).obj
          ((sheafifyModules X).obj (kernelPower i 1).toPresheafOfModules)
        let v : Γ(M, i ⁻¹ᵁ U.unop) := η c'
        change (i.app U.unop b) • v = (0 : Γ(M, i ⁻¹ᵁ U.unop))
        rw [show i.app U.unop b = 0 from hb, zero_smul]
    | add b hb c hc ihb ihc =>
        change η (incl b hb + incl c hc) = 0
        rw [map_add, ihb, ihc, add_zero]
  exact van _ hr

/-- The conormal sheaf of an effective Cartier immersion is the pullback of
the negative divisor sheaf. Pullback annihilates the image of the square. -/
theorem effectiveConormal {D : CartierDiv X} {hI : IsEffectiveCartier i.ker}
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D) :
    Nonempty (conormal i ≅ (Scheme.Modules.pullback i).obj (associatedModule (-D))) := by
  let G := (sheafifyModules X) ⋙ Scheme.Modules.pullback i
  letI : G.IsLeftAdjoint :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction i)).isLeftAdjoint
  let b := kernelSquareInclusion i
  let e := PreservesCokernel.iso G b
  let f : G.obj (kernelPower i 1).toPresheafOfModules ≅ cokernel (G.map b) :=
    @asIso _ _ _ _ (cokernel.π (G.map b)) (cokernel.π_of_zero (kernelSquareInclusion_map i))
  exact ⟨e ≪≫ f.symm ≪≫ G.mapIso (idealFractionalIso i hD)⟩

open private frameOfTrivialization from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

private theorem line_isLocallyFreeOfRankOne {Y : Scheme.{u}} {M : Y.Modules}
    (h : IsLineBundle M) : IsLocallyFreeOfRank M 1 := by
  intro y
  obtain ⟨U, hy, ⟨e⟩⟩ := h y
  let I := ULift.{u} (Fin 1)
  let V := unit U.toScheme
  letI : Unique I := ⟨⟨⟨0⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let f : I → U.toScheme.Modules := fun _ ↦ V
  let t : (∐ f) ≅ V := (colimit.isColimit (Discrete.functor f)).coconePointUniqueUpToIso
    (colimitCoconeOfUnique f).isColimit
  let q : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) I := e ≪≫ t.symm
  exact ⟨U, hy, ⟨frameOfTrivialization q⟩⟩

open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem lineBundle_of_relativeFrame {Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens}
    (b : LocalFrame M U 1) : Nonempty (M.restrict U.ι ≅ unit U.toScheme) := by
  let t : Section M U := b.basis (Over.mk (𝟙 U)) 0
  have ht : IsIso (sectionMap t) := (isIso_sectionMap_iff t).mpr (fun W hW ↦ by
    let j : Over.mk (homOfLE hW : W ⟶ U) ⟶ Over.mk (𝟙 U) :=
      Over.homMk (homOfLE hW) (by simp)
    let c := b.basis (Over.mk (homOfLE hW : W ⟶ U))
    change Function.Bijective (fun r : Γ(Y, W) ↦ r •
      (show Section M W from M.val.map j.left.op t))
    rw [show (M.val.map j.left.op t : Section M W) = c 0 from b.map_basis j 0]
    let e : Γ(Y, W) ≃ (Fin 1 → Γ(Y, W)) :=
      ⟨fun r _ ↦ r, fun f ↦ f 0, fun _ ↦ rfl,
        fun f ↦ funext fun j ↦ congrArg f (Subsingleton.elim 0 j)⟩
    have he (r : Γ(Y, W)) : c.equivFun.symm (e r) = r • (show Section M W from c 0) := by
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_one]
      rfl
    have he' : (fun r : Γ(Y, W) ↦ r • (show Section M W from c 0)) =
        (e.trans c.equivFun.symm.toEquiv : Γ(Y, W) → Section M W) :=
      funext fun r ↦ (he r).symm
    rw [he']
    exact (e.trans c.equivFun.symm.toEquiv).bijective)
  exact ⟨(@asIso _ _ _ _ (sectionMap t) ht).symm⟩

open SchemeFoundations.LineBundles
  (pullbackIsLineBundle linePullbackTensor tensorIso tensorUnitLeft tensorUnitRight
    tensorAssociator tensorSymmetry pullbackUnitIso dualEvaluation)

private theorem conormalDualIso {D : CartierDiv X} {hI : IsEffectiveCartier i.ker}
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D) :
    IsLineBundle (conormal i) ∧
      Nonempty (dual (conormal i) ≅ (Scheme.Modules.pullback i).obj (associatedModule D)) := by
  obtain ⟨e⟩ := effectiveConormal i hD
  let A := (Scheme.Modules.pullback i).obj (associatedModule D)
  let B := conormal i
  have hD' := SchemeFoundations.CartierAndWeilDivisors.associatedLine X D
  have hnD := SchemeFoundations.CartierAndWeilDivisors.associatedLine X (-D)
  have hB : IsLineBundle B := by
    intro x
    obtain ⟨U, hx, ⟨t⟩⟩ := pullbackIsLineBundle i _ hnD x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ t⟩⟩
  obtain ⟨m, _⟩ := SchemeFoundations.CartierAndWeilDivisors.associatedTensor X (-D) D
  obtain ⟨z⟩ := SchemeFoundations.CartierPicard.principalIso (X := X) 1
  have hz : (principalCartierHom X (Additive.ofMul (1 : X.functionFieldˣ))) = 0 :=
    (principalCartierHom X).map_zero
  rw [hz] at z
  let m' := m ≪≫ eqToIso (congrArg associatedModule (neg_add_cancel D)) ≪≫ z.symm
  obtain ⟨p⟩ := linePullbackTensor i _ _ hnD hD'
  let c : tensor B A ≅ unit C :=
    tensorIso e (Iso.refl A) ≪≫ p.symm ≪≫
      (Scheme.Modules.pullback i).mapIso m' ≪≫ pullbackUnitIso i
  obtain ⟨ev, _, he⟩ := dualEvaluation C B hB
  let e' : tensor (dual B) B ≅ unit C := @asIso _ _ _ _ ev he
  exact ⟨hB, ⟨(tensorUnitRight (dual B)).symm ≪≫
    tensorIso (Iso.refl (dual B)) c.symm ≪≫
    (tensorAssociator (dual B) B A).symm ≪≫
    tensorIso e' (Iso.refl A) ≪≫ tensorUnitLeft A⟩⟩

/-- Adjunction for the effective Cartier curve, with its actual local
equations specifying the divisor. -/
theorem adjunction_conditional : AdjunctionStatement.{u} := by
  intro k _ _ X _ p _ hp hd C i _ _ _ _ hI
  obtain ⟨E, hE⟩ := SchemeFoundations.CartierAndWeilDivisors.effectiveToCartier X
  let D := E ⟨i.ker, hI⟩
  have hD : RepresentsEffective ⟨i.ker, hI⟩ D := hE ⟨i.ker, hI⟩
  obtain ⟨hB, ⟨e⟩⟩ := conormalDualIso i hD
  have hΩ := smoothProjectiveDifferentialsRank p hp hd
  obtain ⟨a⟩ := conormalAdjunction i p hΩ (line_isLocallyFreeOfRankOne hB)
  have hΩ' : IsLineBundle (relativeDifferentialForms p 2) := by
    intro x
    obtain ⟨U, hx, ⟨b⟩⟩ :=
      SchemeFoundations.exteriorPower_isLocallyFreeOfRank_one hΩ x
    exact ⟨U, hx, lineBundle_of_relativeFrame b⟩
  obtain ⟨t⟩ := linePullbackTensor i _ _ hΩ'
    (SchemeFoundations.CartierAndWeilDivisors.associatedLine X D)
  exact ⟨D, hD, ⟨a ≪≫ tensorIso (Iso.refl _) e ≪≫ t.symm⟩⟩

end EffectiveCartier

section Plane

open Specs.SchemeFoundations.PlaneGenusFromTwistSequence (PlaneGenusStatement)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence
  (TwistSequenceStatement ImmersionOverBaseStatement immersion)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model)
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientMapValue)
open Specs.SchemeFoundations.CurveRiemannRoch (genus)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Apply the plane twist calculation to the closed immersion cut out by the given equation. -/
theorem planeCurveGenus_conditional
    (hTwist : TwistSequenceStatement.{u}) (hOver : ImmersionOverBaseStatement.{u})
    (hGenus : PlaneGenusStatement.{u}) : PlaneCurveGenusStatement.{u} := by
  intro k _ _ d F hF _ _ _
  obtain ⟨M⟩ := SchemeFoundations.ProjectiveTwistCohomology.projectiveComparison (.of k) 2
  let I := planeIdeal F
  have hI : I.toIdeal = Ideal.span {F.val} := rfl
  let : IsClosedImmersion (quotientMapValue I) :=
    SchemeFoundations.ProjHomogeneousQuotients.closedImmersion I
  let : IsClosedImmersion (immersion I M) := by
    unfold immersion
    infer_instance
  obtain ⟨f, w, hExact, _⟩ := hTwist F hF I hI M
  have hStructure : immersion I M ≫ (Model M.p).hom = planeCurveMap F := hOver I M
  calc
    genus (planeCurveMap F) = genus (immersion I M ≫ (Model M.p).hom) :=
      congrArg (fun p => genus p) hStructure.symm
    _ = _ := hGenus k d M (immersion I M) f w hExact

end Plane

end SchemeFoundations.SurfaceAdjunction

universe v8_closure_0aa2fae70c8140e0_u0
theorem _root_.«SchemeFoundations».«SurfaceAdjunction».«adjunction» : _root_.«Specs».«SchemeFoundations».«SurfaceAdjunction».«AdjunctionStatement».{v8_closure_0aa2fae70c8140e0_u0} :=
  @_root_.«SchemeFoundations».«SurfaceAdjunction».«adjunction_conditional».{v8_closure_0aa2fae70c8140e0_u0}
theorem _root_.«SchemeFoundations».«SurfaceAdjunction».«planeCurveGenus» : _root_.«Specs».«SchemeFoundations».«SurfaceAdjunction».«PlaneCurveGenusStatement».{v8_closure_0aa2fae70c8140e0_u0} :=
  @_root_.«SchemeFoundations».«SurfaceAdjunction».«planeCurveGenus_conditional».{v8_closure_0aa2fae70c8140e0_u0} (@_root_.«SchemeFoundations».«PlaneHypersurfaceTwistSequence».«twistSequence».{v8_closure_0aa2fae70c8140e0_u0}) (@_root_.«SchemeFoundations».«PlaneHypersurfaceTwistSequence».«immersion_over_base».{v8_closure_0aa2fae70c8140e0_u0}) (@_root_.«SchemeFoundations».«PlaneGenusFromTwistSequence».«planeGenus».{v8_closure_0aa2fae70c8140e0_u0})
