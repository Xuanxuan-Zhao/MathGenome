import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierLineOfHyperplaneSection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeProj Specs.SchemeFoundations.ProjTwistingLine

open private frameStalkEquiv germ_restrict germ_smul isIso_sectionMap_iff
  isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private fractional_stalk_of_representative pullback_frame pullbackSection_res
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

namespace SchemeFoundations.CartierLineOfHyperplaneSection

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Y : Scheme.{u}} [IsIntegral Y] {L : Y.Modules}

private lemma generic_mem {W : Y.Opens} (x : W) : genericPoint Y ∈ W :=
  ((genericPoint_spec Y).mem_open_set_iff W.isOpen).mpr ⟨x.1, Set.mem_univ _, x.2⟩

private abbrev GenericFunctional (L : Y.Modules) :=
  ModuleStalk L (genericPoint Y) →ₗ[Y.functionField] Y.functionField

/-- Evaluate a section at the generic stalk and apply the functional normalized
on the common section. A point of the open witnesses that it contains the generic point. -/
private def genericValue (e : GenericFunctional L) {W : Y.Opens}
    (m : Section L W) (x : W) : Y.functionField :=
  e (germ (genericPoint Y) (generic_mem x) m)

private lemma genericValue_restrict (e : GenericFunctional L) {V W : Y.Opens}
    (h : V ≤ W) (m : Section L W) (x : V) :
    genericValue e (restrictModule h m) x = genericValue e m ⟨x.1, h x.2⟩ :=
  congrArg e (germ_restrict m (homOfLE h) (genericPoint Y) (generic_mem x))

private lemma genericValue_smul (e : GenericFunctional L) {W : Y.Opens}
    (r : Γ(Y, W)) (m : Section L W) (x : W) :
    genericValue e (r • m) x = sectionInField x r * genericValue e m x := by
  let : Nonempty W := ⟨x⟩
  unfold genericValue
  rw [germ_smul, map_smul]
  change Y.germToFunctionField W r * _ = sectionInField x r * _
  exact congrArg (fun a : Y.functionField ↦ a * e (germ (genericPoint Y) (generic_mem x) m))
    (Y.algebraMap_germ_eq_germToFunctionField x.2 r).symm

/-- A local frame in which the common section has the specified Cartier equation. -/
private structure SectionChart (σ : Section L ⊤) (D : CartierDiv Y) where
  U : Y.Opens
  inhabited : Nonempty U
  frame : Section L U
  isFrame : IsIso (sectionMap frame)
  equation : Γ(Y, U)
  agrees : restrictModule le_top σ = equation • frame
  nonzero : letI := inhabited
            Y.germToFunctionField U equation ≠ 0
  hasEquation : letI := inhabited
                HasEquation D U (Units.mk0 (Y.germToFunctionField U equation) nonzero)

private def SectionChart.fieldEquation {σ : Section L ⊤} {D : CartierDiv Y}
    (c : SectionChart σ D) : Y.functionFieldˣ :=
  letI := c.inhabited
  Units.mk0 (Y.germToFunctionField c.U c.equation) c.nonzero

private lemma SectionChart.fieldEquation_eq {σ : Section L ⊤} {D : CartierDiv Y}
    (c : SectionChart σ D) (x : c.U) :
    (c.fieldEquation : Y.functionField) = sectionInField x c.equation := by
  let := c.inhabited
  exact (Y.algebraMap_germ_eq_germToFunctionField x.2 c.equation).symm

private lemma exists_normalizedFunctional {σ : Section L ⊤} {D : CartierDiv Y}
    (c : SectionChart σ D) :
    ∃ e : GenericFunctional L, genericValue e σ ⟨genericPoint Y, trivial⟩ = 1 := by
  let x := c.inhabited.some
  let E := frameStalkEquiv c.frame c.isFrame (genericPoint Y) (generic_mem x)
  let e : GenericFunctional L := (↑c.fieldEquation⁻¹ : Y.functionField) • E.symm.toLinearMap
  refine ⟨e, ?_⟩
  have hFrame : E 1 = germ (genericPoint Y) (generic_mem x) c.frame := by
    exact one_smul Y.functionField (germ (genericPoint Y) (generic_mem x) c.frame)
  have he : genericValue e c.frame x = (↑c.fieldEquation⁻¹ : Y.functionField) := by
    change (↑c.fieldEquation⁻¹ : Y.functionField) * E.symm
      (germ (genericPoint Y) (generic_mem x) c.frame) = _
    rw [← hFrame, E.symm_apply_apply, mul_one]
  calc
    genericValue e σ ⟨genericPoint Y, trivial⟩ =
        genericValue e (restrictModule le_top σ) x :=
      (genericValue_restrict e le_top σ x).symm
    _ = 1 := by
      rw [c.agrees, genericValue_smul, he, ← c.fieldEquation_eq, Units.mul_inv]

private lemma SectionChart.frame_value {σ : Section L ⊤} {D : CartierDiv Y}
    (c : SectionChart σ D) (e : GenericFunctional L)
    (he : genericValue e σ ⟨genericPoint Y, trivial⟩ = 1) (x : c.U) :
    genericValue e c.frame x = (↑c.fieldEquation⁻¹ : Y.functionField) := by
  have h : (c.fieldEquation : Y.functionField) * genericValue e c.frame x = 1 := by
    rw [c.fieldEquation_eq x, ← genericValue_smul, ← c.agrees, genericValue_restrict]
    exact he
  apply mul_left_cancel₀ c.fieldEquation.ne_zero
  rw [h, Units.mul_inv]

/-- The generic value is locally a regular coefficient divided by the Cartier
equation, so it lies in the prescribed fractional submodule at each stalk. -/
private def fractionalSectionOfGenericValue {σ : Section L ⊤} {D : CartierDiv Y}
    (cover : ∀ x : Y, ∃ c : SectionChart σ D, x ∈ c.U)
    (e : GenericFunctional L) (he : genericValue e σ ⟨genericPoint Y, trivial⟩ = 1)
    {W : Y.Opens} (m : Section L W) : FractionalSection D W := by
  refine ⟨⟨genericValue e m, IsLocallyConstant.of_constant _ (fun _ _ ↦ rfl)⟩, ?_⟩
  intro x
  obtain ⟨c, hx⟩ := cover x.1
  let z : (W ⊓ c.U : Y.Opens) := ⟨x.1, x.2, hx⟩
  obtain ⟨r, hr⟩ := ((isIso_sectionMap_iff c.frame).mp c.isFrame _ inf_le_right).surjective
    (restrictModule inf_le_left m)
  change r • restrictModule inf_le_right c.frame = restrictModule inf_le_left m at hr
  change InFractionalStalk D x.1 (genericValue e m x)
  have hval : genericValue e m x = (↑c.fieldEquation⁻¹ : Y.functionField) * sectionInField z r := by
    calc
      genericValue e m x = genericValue e (restrictModule inf_le_left m) z :=
        (genericValue_restrict e inf_le_left m z).symm
      _ = _ := by
        rw [← hr, genericValue_smul, genericValue_restrict, c.frame_value e he, mul_comm]
  rw [hval]
  exact fractional_stalk_of_representative D x.1 c.fieldEquation
    (c.hasEquation ⟨x.1, hx⟩).symm (Y.presheaf.germ _ x.1 z.2 r)

private def toFractionalPresheaf {σ : Section L ⊤} {D : CartierDiv Y}
    (cover : ∀ x : Y, ∃ c : SectionChart σ D, x ∈ c.U)
    (e : GenericFunctional L) (he : genericValue e σ ⟨genericPoint Y, trivial⟩ = 1) :
    L.val ⟶ fractionalPresheaf D where
  app W := ModuleCat.ofHom
    { toFun := fun m ↦ fractionalSectionOfGenericValue cover e he m
      map_add' := fun m n ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
        change genericValue e (m + n) x = genericValue e m x + genericValue e n x
        unfold genericValue germ
        rw [map_add, map_add]))
      map_smul' := fun r m ↦ Subtype.ext (Subtype.ext (funext fun x ↦
        genericValue_smul e r m x)) }
  naturality {V W} h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact Subtype.ext (Subtype.ext (funext fun x ↦ genericValue_restrict e h.unop.le m x))

private theorem associatedModuleIso {σ : Section L ⊤} {D : CartierDiv Y}
    (cover : ∀ x : Y, ∃ c : SectionChart σ D, x ∈ c.U) :
    Nonempty (associatedModule D ≅ L) := by
  classical
  obtain ⟨c, -⟩ := cover (genericPoint Y)
  obtain ⟨e, he⟩ := exists_normalizedFunctional c
  let φ : L ⟶ associatedModule D :=
    ⟨toFractionalPresheaf cover e he ≫ toAssociatedModule D⟩
  have hφ : IsIso φ := by
    apply isIso_of_locally_app
    intro x
    obtain ⟨c, hx⟩ := cover x
    obtain ⟨q, hq, hqFrame⟩ := CartierAndWeilDivisors.fractionalFrame Y D c.U
      c.fieldEquation c.hasEquation
    let t : Section (associatedModule D) c.U := (toAssociatedModule D).app (op c.U) q
    have hφt : φ.app c.U c.frame = t := by
      apply congrArg ((toAssociatedModule D).app (op c.U))
      exact Subtype.ext (Subtype.ext (funext fun z ↦ (c.frame_value e he z).trans (hq z).symm))
    refine ⟨c.U, hx, fun W hW ↦ ?_⟩
    let p := restrictModule hW c.frame
    let qW := restrictModule hW t
    have hbp : Function.Bijective (fun r : Γ(Y, W) ↦ r • p) :=
      (isIso_sectionMap_iff c.frame).mp c.isFrame W hW
    have hbq : Function.Bijective (fun r : Γ(Y, W) ↦ r • qW) :=
      (isIso_sectionMap_iff t).mp hqFrame W hW
    have hφp : φ.app W p = qW :=
      (PresheafOfModules.naturality_apply φ.val (homOfLE hW).op c.frame).trans
        (congrArg (restrictModule hW) hφt)
    apply (ConcreteCategory.isIso_iff_bijective (φ.app W)).mpr
    apply (hbp.of_comp_iff _).mp
    exact (congrArg Function.Bijective (funext fun r ↦
      (φ.app_smul r p).trans (congrArg (fun z ↦ r • z) hφp))).mpr hbq
  exact ⟨(@asIso _ _ _ _ φ hφ).symm⟩

omit [IsIntegral Y] in
private lemma restrictModule_trans {M : Y.Modules} {A V W : Y.Opens}
    (hA : A ≤ V) (hV : V ≤ W) (m : Section M W) :
    restrictModule hA (restrictModule hV m) = restrictModule (hA.trans hV) m :=
  LineBundles.restrictSection_comp (homOfLE hA) (homOfLE hV) m

omit [IsIntegral Y] in
private lemma pullbackSection_smul {Z : Scheme.{u}} (i : Y ⟶ Z) {M : Z.Modules}
    {V : Z.Opens} (r : Γ(Z, V)) (m : Section M V) :
    LineBundles.pullbackSection i (r • m) = i.app V r • LineBundles.pullbackSection i m :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app_smul r m

omit [IsIntegral Y] in
private theorem pulledBack_frame {Z : Scheme.{u}} (i : Y ⟶ Z) {M : Z.Modules}
    {V : Z.Opens} (m : Section M V) (hm : IsIso (sectionMap m))
    {W : Y.Opens} (hW : W ≤ i ⁻¹ᵁ V) :
    IsIso (sectionMap (restrictModule hW (LineBundles.pullbackSection i m))) := by
  apply (isIso_sectionMap_iff _).mpr
  intro A hA
  change Function.Bijective (fun r : Γ(Y, A) ↦
    r • restrictModule hA (restrictModule hW (LineBundles.pullbackSection i m)))
  simp only [restrictModule_trans]
  exact (isIso_sectionMap_iff _).mp (pullback_frame i m hm) A (hA.trans hW)

omit [IsIntegral Y] in
private theorem pulledBack_coefficient {Z : Scheme.{u}} (i : Y ⟶ Z) {M : Z.Modules}
    {V O : Z.Opens} (h : V ≤ O) (m : Section M O) (t : Section M V)
    (r : Γ(Z, V)) (eq : restrictModule h m = r • t)
    (htop : (⊤ : Y.Opens) ≤ i ⁻¹ᵁ O) {W : Y.Opens} (hW : W ≤ i ⁻¹ᵁ V) :
    restrictModule le_top (restrictModule htop (LineBundles.pullbackSection i m)) =
      i.appLE V W hW r • restrictModule hW (LineBundles.pullbackSection i t) := by
  have hp : restrictModule (i.preimage_mono h) (LineBundles.pullbackSection i m) =
      i.app V r • LineBundles.pullbackSection i t :=
    (pullbackSection_res i (homOfLE h) m).symm.trans
      ((congrArg (LineBundles.pullbackSection i) eq).trans (pullbackSection_smul i r t))
  rw [restrictModule_trans, ← restrictModule_trans hW (i.preimage_mono h), hp]
  exact ((Scheme.Modules.pullback i).obj M).map_smul (homOfLE hW) (i.app V r) _

open Specs.SchemeFoundations.CartierLineOfHyperplaneSection (CartierLineStatement)

/-- The local coefficients of a degree-one section give the effective Cartier
equations, and division by that section identifies the associated line. -/
theorem cartierLine : CartierLineStatement.{u, v} := by
  intro S B G U hU d g J b hb Y _ i I hI
  classical
  let V := fun j : J ↦ standardOpen G U (b j)
  let a := fun (j : J) (W : Y.affineOpens) (h : W.1 ≤ i ⁻¹ᵁ V j) ↦
    i.appLE (V j) W.1 h (chartRatio G U (b j) g)
  have cover (x : Y) : ∃ (j : J) (W : Y.affineOpens), x ∈ W.1 ∧ W.1 ≤ i ⁻¹ᵁ V j := by
    have hx : i x ∈ ⨆ j, V j := hb.symm ▸ (show i x ∈ (⊤ : (X B).Opens) from trivial)
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hj (i ⁻¹ᵁ V j).isOpen
    exact ⟨j, ⟨W, hW⟩, hxW, hsub⟩
  have regular (j : J) (W : Y.affineOpens) [Nonempty W.1] (h : W.1 ≤ i ⁻¹ᵁ V j) :
      a j W h ∈ nonZeroDivisors Γ(Y, W.1) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (hI j W h).2
  have hEff : IsEffectiveCartier I := by
    intro x
    obtain ⟨j, W, hx, hW⟩ := cover x
    let : Nonempty W.1 := ⟨⟨x, hx⟩⟩
    exact ⟨W, hx, a j W hW, regular j W hW, (hI j W hW).1⟩
  obtain ⟨toD, hD⟩ := CartierAndWeilDivisors.effectiveToCartier Y
  let D := toD ⟨I, hEff⟩
  have hEq (j : J) (W : Y.affineOpens) [Nonempty W.1] (hW : W.1 ≤ i ⁻¹ᵁ V j) :
      ∃ ha : Y.germToFunctionField W.1 (a j W hW) ≠ 0,
        HasEquation D W.1 (Units.mk0 (Y.germToFunctionField W.1 (a j W hW)) ha) :=
    ⟨_, hD ⟨I, hEff⟩ W (a j W hW) (regular j W hW) (hI j W hW).1⟩
  refine ⟨hEff, D, hEq, ?_⟩
  have htop : (⊤ : Y.Opens) ≤ i ⁻¹ᵁ pullbackOpen B U := by rw [hU, i.preimage_top]
  let σ := restrictModule htop (LineBundles.pullbackSection i (d.sections U g))
  apply associatedModuleIso (σ := σ)
  intro x
  obtain ⟨j, W, hx, hW⟩ := cover x
  let : Nonempty W.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨ha, heq⟩ := hEq j W hW
  let h := standardOpen_le G U (b j)
  let t := restrictModule h (d.sections U (b j))
  exact ⟨⟨W.1, inferInstance, restrictModule hW (LineBundles.pullbackSection i t),
    pulledBack_frame i t (d.isFrame U (b j)) hW, a j W hW,
    pulledBack_coefficient i h (d.sections U g) t (chartRatio G U (b j) g)
      (d.value U (b j) g) htop hW, ha, heq⟩, hx⟩

end

end SchemeFoundations.CartierLineOfHyperplaneSection
