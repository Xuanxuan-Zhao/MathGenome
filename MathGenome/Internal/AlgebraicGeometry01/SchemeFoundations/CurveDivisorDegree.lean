import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CurveDivisorDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Opposite
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open scoped AlgebraicGeometry
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve)
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.CurveDivisorDegree

universe u

namespace SchemeFoundations.CurveDivisorDegree

noncomputable section

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private baseCohomologyIsCohomological from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
open private coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage

def degree : degreeType.{u} := degreeValue

def eulerCharacteristic : eulerCharacteristicType.{u} := eulerCharacteristicValue

theorem weightedSum : weightedSumType.{u} := by
  intro k _ X D
  refine ⟨D.val.finite_support, finsum_congr fun x ↦ ?_⟩
  let := residueAlgebra X x
  change X.structureMap.residueDegree x • D.val x =
    D.val x * (Module.finrank k (X.scheme.residueField x) : ℤ)
  rw [X.structureMap.residueDegree_eq_finrank, nsmul_eq_mul, mul_comm]

private lemma specMap_residueAlgebra {k : Type u} [Field k] (X : NormalProperCurve k)
    (x : X.scheme) :
    letI := residueAlgebra X x
    Spec.map (CommRingCat.ofHom (algebraMap k (X.scheme.residueField x))) =
      X.scheme.fromSpecResidueField x ≫ X.structureMap := by
  let := residueAlgebra X x
  let p := X.structureMap
  let y := p x
  have hy : Spec.map (Scheme.Spec.residueFieldIsoOfField y).inv =
      (Spec (CommRingCat.of k)).fromSpecResidueField y := by
    rw [Scheme.Spec.residueFieldIsoOfField_eq, Iso.trans_inv, Spec.map_comp,
      ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    rfl
  have h : CommRingCat.ofHom (algebraMap k (X.scheme.residueField x)) =
      (Scheme.Spec.residueFieldIsoOfField y).inv ≫ p.residueFieldMap x :=
    (p.residueFieldIsoOfField_inv_residueFieldMap x).symm
  rw [h, Spec.map_comp, hy, p.SpecMap_residueFieldMap_fromSpecResidueField]

theorem residueFieldFinite : residueFieldFiniteType.{u} := by
  intro k _ X x hx
  let := residueAlgebra X x
  let : LocallyOfFiniteType X.structureMap := X.isCurve.2.1
  let : IsClosedImmersion (X.scheme.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have hf : IsFinite (X.scheme.fromSpecResidueField x ≫ X.structureMap) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  exact (IsFinite.SpecMap_iff _).mp ((specMap_residueAlgebra X x).symm ▸ hf)

theorem finiteCohomology : finiteCohomologyType.{u} := by
  intro k _ X M hM
  refine ⟨fun q ↦ (ProperCohomologyFiniteness.affineFiniteness X.structureMap M hM q).1, ?_⟩
  let 𝒰 := X.scheme.affineCover.finiteSubcover
  let n := Fintype.card 𝒰.I₀
  let e : Fin n ≃ 𝒰.I₀ := (Fintype.equivFin 𝒰.I₀).symm
  let U (i : ULift.{u} (Fin n)) : X.scheme.Opens := (𝒰.f (e i.down)).opensRange
  have hcover : (⨆ i, U i) = ⊤ := by
    rw [← 𝒰.iSup_opensRange]
    apply le_antisymm
    · exact iSup_le (fun i ↦ le_iSup (fun j ↦ (𝒰.f j).opensRange) (e i.down))
    · refine iSup_le (fun j ↦ ?_)
      have hj : U (ULift.up (e.symm j)) = (𝒰.f j).opensRange :=
        congrArg (fun a ↦ (𝒰.f a).opensRange) (e.apply_symm_apply j)
      exact hj ▸ le_iSup U (ULift.up (e.symm j))
  obtain ⟨cmp, -, -⟩ := AffineCoverCohomology.separatedCoverComparison X.structureMap U hcover
    (fun i ↦ isAffineOpen_opensRange (𝒰.f (e i.down)))
  refine ⟨n, fun q hq ↦ ?_⟩
  let C := (Specs.SchemeFoundations.AffineCoverCohomology.orderedCechValue X.structureMap U).obj M
  have hcard : Fintype.card (ULift.{u} (Fin n)) ≤ q := by simpa using hq
  have hz : IsZero (C.X q) :=
    LinearAlgebraicGroups.OrderedCechComparison.isZero_sheafCech_X_of_card_le
      (X := Over.mk X.structureMap) U M q hcard
  exact ((C.sc q).isZero_homology_of_isZero_X₂ hz).of_iso
    (cmp M (coherent_isQuasicoherent hM) q)

private theorem eulerIso {k : Type u} [Field k] (X : NormalProperCurve k)
    {M N : X.scheme.Modules} (e : M ≅ N) :
    eulerCharacteristic X M = eulerCharacteristic X N := by
  apply finsum_congr
  intro q
  rw [((Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue
    X.structureMap ⊤ q).mapIso e).toLinearEquiv.finrank_eq]

private lemma finrankZero {k : Type u} [Field k] {M : ModuleCat.{u} k}
    (hM : IsZero M) : Module.finrank k M = 0 := by
  let := ModuleCat.isZero_iff_subsingleton.mp hM
  exact Module.finrank_eq_zero_of_subsingleton k M

private lemma eulerOfBound {k : Type u} [Field k] (X : NormalProperCurve k)
    (M : X.scheme.Modules) (n : ℕ) (hn : ∀ q ≥ n, IsZero (H X M q)) :
    eulerCharacteristic X M =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * (Module.finrank k (H X M q) : ℤ) := by
  apply finsum_eq_finsetSum_of_support_subset
  intro q hq
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hqn
  apply hq
  change (-1 : ℤ) ^ q * (Module.finrank k (H X M q) : ℤ) = 0
  rw [finrankZero (hn q hqn)]
  simp

private lemma rankExact {k : Type u} [Field k] {A B C : ModuleCat.{u} k}
    [Module.Finite k B] {a : A ⟶ B} {b : B ⟶ C} (h : ExactPair a b) :
    (Module.finrank k B : ℤ) =
      (Module.finrank k (LinearMap.range a.hom) : ℤ) +
        (Module.finrank k (LinearMap.range b.hom) : ℤ) := by
  exact_mod_cast (by
    rw [h.exact.moduleCat_range_eq_ker, add_comm]
    exact b.hom.finrank_range_add_finrank_ker.symm : _)

private lemma rankMono {k : Type u} [Field k] {A B : ModuleCat.{u} k} (f : A ⟶ B)
    [Mono f] : Module.finrank k (LinearMap.range f.hom) = Module.finrank k A :=
  (LinearEquiv.ofInjective f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)).finrank_eq.symm

set_option maxRecDepth 2000 in
theorem eulerCharacteristic_add_of_shortExact {k : Type u} [Field k]
    (X : NormalProperCurve k) (S : ShortComplex X.scheme.Modules) (hS : S.ShortExact)
    (hA : Specs.SchemeFoundations.CoherentModules.IsCoherent S.X₁)
    (hB : Specs.SchemeFoundations.CoherentModules.IsCoherent S.X₂)
    (hC : Specs.SchemeFoundations.CoherentModules.IsCoherent S.X₃) :
    eulerCharacteristic X S.X₂ = eulerCharacteristic X S.X₁ + eulerCharacteristic X S.X₃ := by
  obtain ⟨hAfin, nA, hAn⟩ := finiteCohomology X S.X₁ hA
  obtain ⟨hBfin, nB, hBn⟩ := finiteCohomology X S.X₂ hB
  obtain ⟨hCfin, nC, hCn⟩ := finiteCohomology X S.X₃ hC
  let T := DerivedSchemeSections.baseCohomologySystem X.structureMap ⊤
  have hT : IsCohomological T := baseCohomologyIsCohomological X.structureMap
  let d : ℕ → ℤ
    | 0 => 0
    | q + 1 => Module.finrank k (LinearMap.range (T.δ hS q).hom)
  let rank (M : X.scheme.Modules) (q : ℕ) : ℤ := Module.finrank k (H X M q)
  have hterm (q : ℕ) :
      rank S.X₂ q - rank S.X₁ q - rank S.X₃ q = - (d q + d (q + 1)) := by
    let a := (T.value q).map S.f
    let b := (T.value q).map S.g
    let r (V W : ModuleCat.{u} k) (f : V ⟶ W) : ℤ := Module.finrank k (LinearMap.range f.hom)
    let : Module.Finite k ((T.value q).obj S.X₂) := hBfin q
    let : Module.Finite k ((T.value q).obj S.X₃) := hCfin q
    have h₂ : rank S.X₂ q = r _ _ a + r _ _ b := rankExact (hT.exact₂ hS q)
    have h₃ : rank S.X₃ q = r _ _ b + d (q + 1) := rankExact (hT.exact₃ hS q)
    have h₁ : rank S.X₁ q = d q + r _ _ a := by
      subst a
      cases q with
      | zero =>
        let := hT.mono_zero hS
        simp only [d, zero_add, r, rankMono]
        rfl
      | succ q =>
        let : Module.Finite k ((T.value (q + 1)).obj S.X₁) := hAfin (q + 1)
        exact rankExact (hT.exact₁ hS q)
    omega
  have hsum (n : ℕ) :
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q *
        (rank S.X₂ q - rank S.X₁ q - rank S.X₃ q) = (-1 : ℤ) ^ n * d n := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hterm, pow_succ]
      ring
  let n := max nA (max nB nC) + 1
  have ha (q : ℕ) (hq : n ≤ q) : IsZero (H X S.X₁ q) := hAn q (by dsimp [n] at hq; omega)
  have hb (q : ℕ) (hq : n ≤ q) : IsZero (H X S.X₂ q) := hBn q (by dsimp [n] at hq; omega)
  have hc (q : ℕ) (hq : n ≤ q) : IsZero (H X S.X₃ q) := hCn q (by dsimp [n] at hq; omega)
  have hd : d n = 0 := by
    let j := max nA (max nB nC)
    let b := T.δ hS j
    let : Subsingleton ((T.value (j + 1)).obj S.X₁) :=
      ModuleCat.isZero_iff_subsingleton.mp (ha n le_rfl)
    have hz := Module.finrank_eq_zero_of_subsingleton k (LinearMap.range b.hom)
    exact Int.ofNat_eq_zero.mpr hz
  have hs := hsum n
  simp only [hd, mul_zero, mul_sub, Finset.sum_sub_distrib] at hs
  rw [eulerOfBound X _ n hb, eulerOfBound X _ n ha, eulerOfBound X _ n hc]
  change (∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * rank S.X₂ q) =
    (∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * rank S.X₁ q) +
    (∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * rank S.X₃ q)
  omega


section Points

local instance (Y : Scheme.{u}) : PartialOrder Y := specializationOrder Y

private lemma coheight_genericPoint {Y : Scheme.{u}} [IsIntegral Y] :
    coheight (genericPoint Y) = 0 := by
  apply coheight_eq_zero.mpr
  intro y _
  exact genericPoint_specializes y

private lemma coheight_eq_one_of_ne_generic {k : Type u} [Field k] (X : NormalProperCurve k)
    {x : X.scheme} (hx : x ≠ genericPoint X.scheme) : coheight x = 1 := by
  have hle : coheight x ≤ 1 := by
    have hb : (↑(coheight x) : WithBot ℕ∞) ≤ ↑(1 : ℕ∞) := by
      apply (coheight_le_krullDim x).trans
      rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.scheme))]
      exact X.isCurve.2.2.2.le
    exact WithBot.coe_le_coe.mp hb
  have hpos : 0 < coheight x := coheight_pos.mpr (fun h ↦
    hx (le_antisymm (genericPoint_specializes x) (h (genericPoint_specializes x))))
  exact le_antisymm hle (Order.one_le_iff_pos.mpr hpos)

private lemma closed_of_coheight_one {k : Type u} [Field k] (X : NormalProperCurve k)
    {x : X.scheme} (hx : coheight x = 1) : IsClosed ({x} : Set X.scheme) := by
  apply IntegralCurves.isClosed_singleton_of_ne_genericPoint X.isCurve.2.2.2
  intro e
  rw [e, coheight_genericPoint] at hx
  exact zero_ne_one hx

private lemma locallyFactorial {k : Type u} [Field k] (X : NormalProperCurve k) :
    CartierWeilSpecs.LocallyFactorial X.scheme := by
  intro x
  by_cases h : x = genericPoint X.scheme
  · subst x
    change UniqueFactorizationMonoid X.scheme.functionField
    infer_instance
  · let := CartierWeilComparison.stalk_isDVR X.normal (coheight_eq_one_of_ne_generic X h)
    infer_instance

open Classical in
private def pointDivisor (Y : Scheme.{u}) (x : Y) (hx : coheight x = 1) : WeilDiv Y :=
  ⟨Function.locallyFinsuppWithin.single x 1, AlgebraicCycle.isWeilDivisor_single hx 1⟩

open Classical in
private lemma point_coefficient {Y : Scheme.{u}} (x y : Y) (hx : coheight x = 1) :
    weilCoefficient (pointDivisor Y x hx) y = if y = x then 1 else 0 := by
  classical
  simp [pointDivisor, weilCoefficient, eq_comm]

private lemma point_degree {k : Type u} [Field k] (X : NormalProperCurve k)
    (x : X.scheme) (hx : coheight x = 1) :
    degree X (pointDivisor X.scheme x hx) = X.structureMap.residueDegree x := by
  classical
  change AlgebraicCycle.degree X.structureMap (Function.locallyFinsuppWithin.single x 1) = _
  simp [AlgebraicCycle.degree_single]

end Points

open private exists_stalkUnit_of_ord_zero equationClass_eq_of_ord_eq
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open private fractional_stalk_of_representative fractionalFrameSection
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private fractionalModel fractionalModelIso fractionalValue_smul fractionalValue_res
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard

section FractionalQuotient

variable {k : Type u} [Field k] (X : NormalProperCurve k)

private lemma fractional_away {C E : CartierDiv X.scheme} {x : X.scheme} (hx : coheight x = 1)
    (hCE : CartierWeilComparison.toWeil X.scheme E =
      CartierWeilComparison.toWeil X.scheme C + pointDivisor X.scheme x hx)
    {y : X.scheme} (hy : y ≠ x) (a : X.scheme.functionField) :
    InFractionalStalk C y a ↔ InFractionalStalk E y a := by
  obtain ⟨U, hyU, f, hf⟩ := CartierAndWeilDivisors.exists_equation C y
  obtain ⟨V, hyV, g, hg⟩ := CartierAndWeilDivisors.exists_equation E y
  let W : X.scheme.Opens :=
    U ⊓ V ⊓ ⟨({x}ᶜ : Set X.scheme), (closed_of_coheight_one X hx).isOpen_compl⟩
  have hyW : y ∈ W := ⟨⟨hyU, hyV⟩, hy⟩
  have hh : equationClass y f = equationClass y g := by
    apply equationClass_eq_of_ord_eq X.normal hyW
    intro z
    rw [← CartierWeilComparison.toWeil_equation hf ⟨z.1, z.2.1.1⟩,
      ← CartierWeilComparison.toWeil_equation hg ⟨z.1, z.2.1.2⟩, hCE]
    change weilCoefficient _ z.1 = weilCoefficient _ z.1 + weilCoefficient _ z.1
    rw [point_coefficient, ite_eq_right (show z.1 ≠ x from z.2.2), add_zero]
  unfold InFractionalStalk
  rw [hf ⟨y, hyU⟩, hg ⟨y, hyV⟩, hh]

private lemma exists_parameter_ratio {C E : CartierDiv X.scheme} {x : X.scheme}
    (hx : coheight x = 1)
    (hCE : CartierWeilComparison.toWeil X.scheme E =
      CartierWeilComparison.toWeil X.scheme C + pointDivisor X.scheme x hx)
    {U V : X.scheme.Opens} (hxU : x ∈ U) (hxV : x ∈ V)
    {f g : X.scheme.functionFieldˣ} (hf : HasEquation C U f) (hg : HasEquation E V g) :
    ∃ t : X.scheme.presheaf.stalk x,
      algebraMap (X.scheme.presheaf.stalk x) X.scheme.functionField t = (g / f).val ∧
      IsLocalRing.maximalIdeal (X.scheme.presheaf.stalk x) = Ideal.span {t} := by
  let R := X.scheme.presheaf.stalk x
  let K := X.scheme.functionField
  let := CartierWeilComparison.stalk_isDVR X.normal hx
  have hord : Scheme.ord (g / f).val x = 1 := by
    have h := Scheme.ord_mul (x := x) (g / f).ne_zero f.ne_zero
    rw [← Units.val_mul, div_mul_cancel, ← CartierWeilComparison.toWeil_equation hf ⟨x, hxU⟩,
      ← CartierWeilComparison.toWeil_equation hg ⟨x, hxV⟩, hCE] at h
    change weilCoefficient _ x + weilCoefficient _ x = _ + weilCoefficient _ x at h
    rw [point_coefficient, ite_eq_left rfl] at h
    omega
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible R
  let a : Kˣ := Units.mk0 (algebraMap R K s) (fun e ↦ hs.ne_zero
    (IsFractionRing.injective R K (e.trans (map_zero _).symm)))
  have ha : Scheme.ord a.val x = 1 := by
    rw [Scheme.ord_eq_iff hx a.ne_zero]
    exact Ring.ordFrac_irreducible hs
  have hzero : Scheme.ord (g / f / a).val x = 0 := by
    have h := Scheme.ord_mul (x := x) (g / f / a).ne_zero a.ne_zero
    rw [← Units.val_mul, div_mul_cancel, hord, ha] at h
    omega
  obtain ⟨v, hv⟩ := exists_stalkUnit_of_ord_zero X.normal hx hzero
  refine ⟨(v : R) * s, ?_, ?_⟩
  · rw [map_mul, hv, show algebraMap R K s = a.val from rfl, ← Units.val_mul, div_mul_cancel]
  · apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
    exact (irreducible_isUnit_mul v.isUnit).mpr hs

end FractionalQuotient


section PointModule

variable {Y : Scheme.{u}}

private abbrev PointSections (x : Y) (U : Y.Opens) :=
  (y : U) → PLift (y.1 = x) → Y.residueField x

private def pointScalars (x : Y) (U : Y.Opens) : Γ(Y, U) →+* PointSections x U where
  toFun r y h := (Y.residue x) (Y.presheaf.germ U x (h.down ▸ y.2) r)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' r s := by ext; simp
  map_mul' r s := by ext; simp

private abbrev pointPresheaf (x : Y) : PresheafOfModulesOfCommRing Y.presheaf := by
  let A : Y.carrier.Presheaf AddCommGrpCat.{u} :=
    { obj := fun U ↦ AddCommGrpCat.of (PointSections x U.unop)
      map := fun i ↦ AddCommGrpCat.ofHom
        { toFun := fun a y h ↦ a (i.unop y) h
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl } }
  letI : ∀ U, Module (Y.ringCatSheaf.obj.obj U) (A.obj U) :=
    fun U ↦ Module.compHom _ (pointScalars x U.unop)
  refine PresheafOfModules.ofPresheaf (R := Y.ringCatSheaf.obj) A ?_
  intro U V i r a
  funext y h
  have hx := h.down
  subst x
  change Y.residue y.1 (Y.presheaf.germ U.unop y.1 (i.unop.le y.2) r) * a (i.unop y) ⟨rfl⟩ =
    Y.residue y.1 (Y.presheaf.germ V.unop y.1 y.2 (Y.presheaf.map i r)) * a (i.unop y) ⟨rfl⟩
  have e := Y.presheaf.germ_res_apply i.unop y.1 y.2 (show Γ(Y, U.unop) from r)
  exact congrArg (fun z : Y.presheaf.stalk y.1 ↦ Y.residue y.1 z * a (i.unop y) ⟨rfl⟩) e.symm

private abbrev pointModule (x : Y) : Y.Modules where
  val := pointPresheaf x
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat) _).mpr
    exact TopCat.Presheaf.toTypes_isSheaf Y.carrier (fun y ↦ PLift (y = x) → Y.residueField x)

private lemma pointModule_flasque (x : Y) :
    AdvancedHomologicalAlgebra.SheafTheory.IsFlasque Y.ringCatSheaf (pointModule x) := by
  classical
  intro V U h a
  change PointSections x V at a
  refine ⟨(fun y e ↦ if hy : x ∈ V then a ⟨x, hy⟩ ⟨rfl⟩ else 0 : PointSections x U), ?_⟩
  change (fun (y : V) (e : PLift (y.1 = x)) ↦ if hy : x ∈ V then a ⟨x, hy⟩ ⟨rfl⟩ else 0) = a
  funext y hy
  have hx := hy.down
  subst x
  exact dite_eq_left y.2

private lemma pointModule_finrank_zero {k : Type u} [Field k] (X : NormalProperCurve k)
    (x : X.scheme) :
    letI := residueAlgebra X x
    Module.finrank k (H X (pointModule x) 0) = Module.finrank k (X.scheme.residueField x) := by
  let := residueAlgebra X x
  obtain ⟨e, -⟩ := SchemeFoundations.DerivedSchemeSections.degreeZero.1
    (⊤ : X.scheme.Opens)
  let kScalar := SchemeFoundations.DerivedSchemeSections.baseScalars X.structureMap
    (⊤ : X.scheme.Opens)
  let F := kScalar.obj ((SchemeFoundations.DerivedSchemeSections.sections
    (⊤ : X.scheme.Opens)).obj (pointModule x))
  let a : F ≃ₗ[k] X.scheme.residueField x :=
    { toFun := fun r ↦ (show PointSections x ⊤ from r) ⟨x, trivial⟩ ⟨rfl⟩
      invFun := fun r ↦ (fun _ _ ↦ r : PointSections x ⊤)
      left_inv := fun r ↦ by
        change (fun _ _ ↦ (show PointSections x ⊤ from r) ⟨x, trivial⟩ ⟨rfl⟩ : PointSections x ⊤) = r
        funext y h
        have hx := h.down
        subst x
        rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        change (X.scheme.Γevaluation x)
          (((Scheme.ΓSpecIso (.of k)).inv ≫ X.structureMap.appLE ⊤ ⊤ le_top) r) *
            (show PointSections x ⊤ from m) ⟨x, trivial⟩ ⟨rfl⟩ =
          (X.scheme.Γevaluation x) (((Scheme.ΓSpecIso (.of k)).inv ≫ X.structureMap.appTop) r) *
            (show PointSections x ⊤ from m) ⟨x, trivial⟩ ⟨rfl⟩
        have hh : X.structureMap.appLE ⊤ (⊤ : X.scheme.Opens) le_top = X.structureMap.appTop := by
          change X.structureMap.appTop ≫ X.scheme.presheaf.map ((𝟙 (⊤ : X.scheme.Opens)).op) =
            X.structureMap.appTop
          simp
        rw [hh] }
  exact ((kScalar.mapIso (e.app (pointModule x))).toLinearEquiv.trans a).finrank_eq

private lemma pointModule_higher_zero {k : Type u} [Field k] (X : NormalProperCurve k)
    (x : X.scheme) (n : ℕ) : IsZero (H X (pointModule x) (n + 1)) := by
  have hz := SchemeFoundations.DerivedSchemeSections.flasqueAcyclic (pointModule x)
    (pointModule_flasque x) ⊤ n
  have h := ModuleCat.isZero_iff_subsingleton.mp hz
  exact ModuleCat.isZero_iff_subsingleton.mpr (show Subsingleton (H X (pointModule x) (n + 1)) from h)

private lemma pointModule_euler {k : Type u} [Field k] (X : NormalProperCurve k)
    (x : X.scheme) : eulerCharacteristic X (pointModule x) = X.structureMap.residueDegree x := by
  let := residueAlgebra X x
  rw [eulerOfBound X _ 1 (fun q hq ↦ by
    cases q with
    | zero => omega
    | succ q => exact pointModule_higher_zero X x q)]
  simp [pointModule_finrank_zero X x, X.structureMap.residueDegree_eq_finrank]

end PointModule


section PointModification

variable {Y : Scheme.{u}} [IsIntegral Y]
variable {C E : CartierDiv Y} {x : Y} {g : Y.functionFieldˣ}

private def coordinate (hg : equationClass x g = E.toMul.val ⟨x, trivial⟩)
    (a : Y.functionField) (ha : InFractionalStalk E x a) : Y.presheaf.stalk x :=
  (ha g hg).choose

private lemma coordinate_spec (hg : equationClass x g = E.toMul.val ⟨x, trivial⟩)
    (a : Y.functionField) (ha : InFractionalStalk E x a) :
    a = (↑g⁻¹ : Y.functionField) * algebraMap (Y.presheaf.stalk x) Y.functionField
      (coordinate hg a ha) :=
  (ha g hg).choose_spec

private lemma coordinate_eq (hg : equationClass x g = E.toMul.val ⟨x, trivial⟩)
    (a : Y.functionField) (ha : InFractionalStalk E x a) (r : Y.presheaf.stalk x)
    (hr : a = (↑g⁻¹ : Y.functionField) * algebraMap (Y.presheaf.stalk x) Y.functionField r) :
    coordinate hg a ha = r := by
  apply IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField
  apply mul_right_injective₀ g⁻¹.ne_zero
  exact (coordinate_spec hg a ha).symm.trans hr

private def residueOfFraction (hg : equationClass x g = E.toMul.val ⟨x, trivial⟩)
    (a : Y.functionField) (ha : InFractionalStalk E x a) : Y.residueField x :=
  Y.residue x (coordinate hg a ha)

private def residueOfSection {U : Y.Opens}
    (hg : equationClass x g = E.toMul.val ⟨x, trivial⟩)
    (s : FractionalSection E U) (hx : x ∈ U) : Y.residueField x :=
  residueOfFraction hg (fractionalValue s ⟨x, hx⟩) (s.prop ⟨x, hx⟩)

set_option backward.isDefEq.respectTransparency false in
private def modificationQuotient
    (hg : equationClass x g = E.toMul.val ⟨x, trivial⟩) :
    fractionalModel E ⟶ pointModule x := by
  refine ⟨{ app := ?_, naturality := ?_ }⟩
  · intro U
    letI : Module ((Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj U) (PointSections x U.unop) :=
      Module.compHom _ (pointScalars x U.unop)
    refine ModuleCat.ofHom (Y := PointSections x U.unop)
      { toFun := fun s ↦ (fun y h ↦ residueOfSection hg s (h.down ▸ y.2) : PointSections x U.unop)
        map_add' := ?_
        map_smul' := ?_ }
    · intro a b
      funext y h
      have hx : x ∈ U.unop := h.down ▸ y.2
      change residueOfSection hg (a + b) hx = residueOfSection hg a hx + residueOfSection hg b hx
      dsimp [residueOfSection, residueOfFraction]
      rw [← map_add]
      congr 1
      apply coordinate_eq
      change fractionalValue a ⟨x, hx⟩ + fractionalValue b ⟨x, hx⟩ = _
      rw [map_add, mul_add]
      exact congrArg₂ (· + ·) (coordinate_spec hg _ _) (coordinate_spec hg _ _)
    · intro r s
      funext y h
      have hx : x ∈ U.unop := h.down ▸ y.2
      change residueOfSection hg (r • s) hx =
        Y.residue x (Y.presheaf.germ U.unop x hx r) * residueOfSection hg s hx
      dsimp [residueOfSection, residueOfFraction]
      rw [← map_mul]
      congr 1
      apply coordinate_eq
      calc
        fractionalValue (r • s) ⟨x, hx⟩ =
            sectionInField ⟨x, hx⟩ r *
              ((↑g⁻¹ : Y.functionField) * algebraMap _ _ (coordinate hg _ (s.prop ⟨x, hx⟩))) :=
          (fractionalValue_smul r s _).trans (congrArg (sectionInField ⟨x, hx⟩ r * ·)
            (coordinate_spec hg _ _))
        _ = _ := by
          change _ = (↑g⁻¹ : Y.functionField) * algebraMap (Y.presheaf.stalk x) Y.functionField
            (Y.presheaf.germ U.unop x hx r * coordinate hg _ (s.prop ⟨x, hx⟩))
          rw [map_mul]
          unfold sectionInField
          rw [RingHom.comp_apply]
          ring
  · intro U V i
    ext s
    rfl

private lemma stab_at_point {f : Y.functionFieldˣ}
    (hf : equationClass x f = C.toMul.val ⟨x, trivial⟩)
    (hg : equationClass x g = E.toMul.val ⟨x, trivial⟩)
    (t : Y.presheaf.stalk x)
    (hmap : algebraMap (Y.presheaf.stalk x) Y.functionField t = (g / f).val)
    (hspan : IsLocalRing.maximalIdeal (Y.presheaf.stalk x) = Ideal.span {t})
    (a : Y.functionField) (ha : InFractionalStalk E x a) :
    InFractionalStalk C x a ↔ residueOfFraction hg a ha = 0 := by
  have hmul (b : Y.presheaf.stalk x) :
      (↑g⁻¹ : Y.functionField) * algebraMap (Y.presheaf.stalk x) Y.functionField (t * b) =
      (↑f⁻¹ : Y.functionField) * algebraMap (Y.presheaf.stalk x) Y.functionField b := by
    rw [map_mul, hmap, ← mul_assoc, ← Units.val_mul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  change InFractionalStalk C x a ↔ IsLocalRing.residue _ (coordinate hg a ha) = 0
  rw [IsLocalRing.residue_eq_zero_iff, hspan, Ideal.mem_span_singleton]
  constructor
  · intro ha'
    obtain ⟨b, hb⟩ := ha' f hf
    exact ⟨b, coordinate_eq hg a ha (t * b) (hb.trans (hmul b).symm)⟩
  · rintro ⟨b, hb⟩
    exact (coordinate_spec hg a ha).trans (hb ▸ hmul b) ▸
      fractional_stalk_of_representative C x f hf b

private lemma inclusion_at_point {f : Y.functionFieldˣ}
    (hf : equationClass x f = C.toMul.val ⟨x, trivial⟩)
    (hg : equationClass x g = E.toMul.val ⟨x, trivial⟩)
    (t : Y.presheaf.stalk x)
    (hmap : algebraMap (Y.presheaf.stalk x) Y.functionField t = (g / f).val)
    (a : Y.functionField) (ha : InFractionalStalk C x a) : InFractionalStalk E x a := by
  obtain ⟨b, hb⟩ := ha f hf
  have hb' : a = (↑g⁻¹ : Y.functionField) *
      algebraMap (Y.presheaf.stalk x) Y.functionField (t * b) := by
    rw [map_mul, hmap, ← mul_assoc, ← Units.val_mul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hb
  rw [hb']
  exact fractional_stalk_of_representative E x g hg (t * b)

private def modificationInclusion
    (h : ∀ y a, InFractionalStalk C y a → InFractionalStalk E y a) :
    fractionalModel C ⟶ fractionalModel E :=
  ⟨{ app := fun _ ↦ ModuleCat.ofHom
      { toFun := fun s ↦ ⟨s.val, fun y ↦ h y.1 _ (s.property y)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
     naturality := fun _ ↦ rfl }⟩

private lemma modificationInclusion_mono
    (h : ∀ y a, InFractionalStalk C y a → InFractionalStalk E y a) :
    Mono (modificationInclusion h) := by
  constructor
  intro M a b hab
  ext U s
  apply Subtype.ext
  have e := congrArg (fun f : M ⟶ fractionalModel E ↦ f.val.app (op U) s) hab
  change (a.val.app (op U) s).val = (b.val.app (op U) s).val
  exact congrArg (fun z : FractionalSection E U ↦ z.val) e

private lemma modificationQuotient_epi (V : Y.Opens) (hxV : x ∈ V)
    (hgV : HasEquation E V g) (hclosed : IsClosed ({x} : Set Y)) :
    Epi (modificationQuotient (hgV ⟨x, hxV⟩).symm) := by
  let hg := (hgV ⟨x, hxV⟩).symm
  let F := SheafOfModules.toSheaf.{u} Y.ringCatSheaf
  let φ := F.map (modificationQuotient hg)
  have hφ : Epi φ := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi φ).mp
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U s y hy
    change PointSections x U at s
    by_cases h : y = x
    · subst y
      obtain ⟨t, ht⟩ := Y.residue_surjective x (s ⟨x, hy⟩ ⟨rfl⟩)
      obtain ⟨W, hW, hxW, b, hb⟩ := Y.presheaf.exists_le_germ_eq t
        (show x ∈ V ⊓ U from ⟨hxV, hy⟩)
      have hWV : W ≤ V := hW.trans inf_le_left
      have hWU : W ≤ U := hW.trans inf_le_right
      let gW : HasEquation E W g := fun z ↦ hgV ⟨z.1, hWV z.2⟩
      let m := b • fractionalFrameSection E W g gW
      refine ⟨W, hWU, ⟨m, ?_⟩, hxW⟩
      change (fun (z : W) (e : PLift (z.1 = x)) ↦ residueOfSection hg m (e.down ▸ z.2)) =
        fun z e ↦ s ⟨z.1, hWU z.2⟩ e
      funext z e
      have he := e.down
      have hcoord : coordinate hg (fractionalValue m ⟨x, hxW⟩) (m.prop ⟨x, hxW⟩) = t := by
        apply coordinate_eq
        rw [fractionalValue_smul]
        change sectionInField ⟨x, hxW⟩ b * (↑g⁻¹ : Y.functionField) = _
        rw [sectionInField, RingHom.comp_apply, hb, mul_comm]
      change Y.residue x (coordinate hg (fractionalValue m ⟨x, hxW⟩) (m.prop ⟨x, hxW⟩)) = _
      rw [hcoord, ht]
      obtain ⟨z, hz⟩ := z
      dsimp at he
      subst z
      rfl
    · let W : Y.Opens := U ⊓ ⟨({x}ᶜ : Set Y), hclosed.isOpen_compl⟩
      refine ⟨W, inf_le_left, ⟨0, ?_⟩, ⟨hy, h⟩⟩
      let hsub : Subsingleton (PointSections x W) := ⟨fun a b ↦
        funext (fun z ↦ funext (fun e ↦ False.elim ((show z.1 ≠ x from z.2.2) e.down)))⟩
      exact @Subsingleton.elim (PointSections x W) hsub _ _
  constructor
  intro M a b hab
  apply F.map_injective
  apply (cancel_epi φ).mp
  change F.map (modificationQuotient hg) ≫ F.map a =
    F.map (modificationQuotient hg) ≫ F.map b
  exact (F.map_comp (modificationQuotient hg) a).symm.trans
    ((F.congr_map hab).trans (F.map_comp (modificationQuotient hg) b))

end PointModification

section ShortExact

variable {Y : Scheme.{u}} [IsIntegral Y] {C E : CartierDiv Y} {x : Y}

set_option backward.isDefEq.respectTransparency false in
private theorem fractionalModification
    (V : Y.Opens) (hxV : x ∈ V) (g : Y.functionFieldˣ) (hgV : HasEquation E V g)
    (hclosed : IsClosed ({x} : Set Y))
    (hAway : ∀ y ≠ x, ∀ a, InFractionalStalk C y a ↔ InFractionalStalk E y a)
    (hAt : ∀ a, InFractionalStalk C x a → InFractionalStalk E x a)
    (hAtZero : ∀ a (ha : InFractionalStalk E x a),
      InFractionalStalk C x a ↔ residueOfFraction (hgV ⟨x, hxV⟩).symm a ha = 0) :
    ∃ S : ShortComplex Y.Modules,
      S.X₁ = fractionalModel C ∧ S.X₂ = fractionalModel E ∧ S.X₃ = pointModule x ∧ S.ShortExact := by
  let hg := (hgV ⟨x, hxV⟩).symm
  let hCE (y : Y) (a : Y.functionField) (ha : InFractionalStalk C y a) :
      InFractionalStalk E y a := by
    by_cases h : y = x
    · subst y
      exact hAt a ha
    · exact (hAway y h a).mp ha
  let i := modificationInclusion hCE
  let p := modificationQuotient hg
  have hzero : i ≫ p = 0 := by
    ext U s
    change (fun (y : U) (h : PLift (y.1 = x)) ↦
      residueOfSection hg (i.val.app (op U) s) (h.down ▸ y.2)) = 0
    funext y h
    change residueOfSection hg (i.val.app (op U) s) (h.down ▸ y.2) = 0
    exact (hAtZero _ _).mp (s.property ⟨x, h.down ▸ y.2⟩)
  have : Mono i := modificationInclusion_mono hCE
  have : Epi p := modificationQuotient_epi V hxV hgV hclosed
  let S := ShortComplex.mk i p hzero
  refine ⟨S, rfl, rfl, rfl, ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel ?_) inferInstance
    inferInstance⟩
  apply KernelFork.IsLimit.ofι'
  intro A f hf
  change f ≫ p = 0 at hf
  have hfac (U : Y.Opens) (s : A.val.obj (op U)) (y : U) :
      InFractionalStalk C y.1 (fractionalValue (f.val.app (op U) s) y) := by
    let a := f.val.app (op U) s
    by_cases hy : y.1 = x
    · obtain ⟨y, hyU⟩ := y
      dsimp at hy
      subst y
      apply (hAtZero _ (a.prop ⟨x, hyU⟩)).mpr
      exact congrArg (fun j : A ⟶ pointModule x ↦
        (show PointSections x U from j.val.app (op U) s) ⟨x, hyU⟩ ⟨rfl⟩) hf
    · exact (hAway y.1 hy _).mpr (a.prop y)
  let lift : A ⟶ fractionalModel C :=
    ⟨{ app := fun U ↦ ModuleCat.ofHom
        { toFun := fun s ↦ ⟨(f.val.app U s).val, fun y ↦ hfac U.unop s y⟩
          map_add' := fun a b ↦ by
            apply Subtype.ext
            change (f.val.app U (a + b)).val = (f.val.app U a + f.val.app U b).val
            rw [map_add]
          map_smul' := fun r a ↦ by
            apply Subtype.ext
            change (f.val.app U (r • a)).val = (r • f.val.app U a).val
            rw [map_smul] }
       naturality := fun {U V} j ↦ by
         ext a
         apply Subtype.ext
         have e := congrArg (fun q ↦ q a) (f.val.naturality j)
         change (f.val.app V (A.val.map j a)).val =
           ((fractionalPresheaf E).map j (f.val.app U a)).val
         exact congrArg Subtype.val e }⟩
  exact ⟨lift, by ext U a; rfl⟩

end ShortExact


section Assembly

variable {k : Type u} [Field k] (X : NormalProperCurve k)

private abbrev toWeil := CartierWeilComparison.toWeil X.scheme

private lemma isWeilImage_toWeil (C : CartierDiv X.scheme) :
    IsWeilImage X C (toWeil X C) :=
  fun _ _ h ↦ CartierWeilComparison.toWeil_equation h

private lemma eq_toWeil {C : CartierDiv X.scheme} {D : WeilDiv X.scheme}
    (h : IsWeilImage X C D) : D = toWeil X C := by
  apply Subtype.ext
  ext x
  change weilCoefficient D x = weilCoefficient (toWeil X C) x
  obtain ⟨U, hx, f, hf⟩ := CartierAndWeilDivisors.exists_equation C x
  exact (h U f hf ⟨x, hx⟩).trans (CartierWeilComparison.toWeil_equation hf ⟨x, hx⟩).symm

private def cartierWeilEquiv : CartierDiv X.scheme ≃+ WeilDiv X.scheme :=
  AddEquiv.ofBijective (toWeil X)
    ⟨CartierWeilComparison.toWeil_injective X.normal,
      CartierWeilComparison.toWeil_surjective X.normal (locallyFactorial X)⟩

private lemma zero_associated_isUnit : Nonempty (associatedModule (0 : CartierDiv X.scheme) ≅
    unit X.scheme) := by
  obtain ⟨e⟩ := CartierPicard.principalIso (X := X.scheme) 1
  have h : principalCartierHom X.scheme (Additive.ofMul 1) = 0 :=
    map_zero (principalCartierHom X.scheme)
  rw [h] at e
  exact ⟨e.symm⟩

private theorem eulerFormula_of_point_step
    (step : ∀ (C E : CartierDiv X.scheme) (x : X.scheme) (hx : coheight x = 1),
      toWeil X E = toWeil X C + pointDivisor X.scheme x hx →
      eulerCharacteristic X (associatedModule E) =
        eulerCharacteristic X (associatedModule C) + X.structureMap.residueDegree x) :
    ∀ (C : CartierDiv X.scheme), degree X (toWeil X C) =
      eulerCharacteristic X (associatedModule C) - eulerCharacteristic X (unit X.scheme) := by
  classical
  let w := cartierWeilEquiv X
  let f (D : WeilDiv X.scheme) := eulerCharacteristic X (associatedModule (w.symm D)) - degree X D
  let G : AddSubgroup (WeilDiv X.scheme) :=
    { carrier := {E | ∀ D, f (D + E) = f D}
      zero_mem' := by simp
      add_mem' := by
        intro E E' h h' D
        rw [← add_assoc, h' (D + E), h D]
      neg_mem' := by
        intro E h D
        simpa [sub_eq_add_neg] using (h (D - E)).symm }
  have hpoint (x : X.scheme) (hx : coheight x = 1) : pointDivisor X.scheme x hx ∈ G := by
    intro D
    have e := step (w.symm D) (w.symm (D + pointDivisor X.scheme x hx)) x hx (by
      change w (w.symm _) = w (w.symm _) + _
      simp)
    dsimp [f]
    rw [e, map_add, point_degree]
    ring
  have hall (D : WeilDiv X.scheme) : D ∈ G := by
    let h := D.val.finite_support
    let P (x : X.scheme) (hx : x ∈ h.toFinset) : WeilDiv X.scheme :=
      pointDivisor X.scheme x (D.property (h.mem_toFinset.mp hx))
    have hsum (s : Finset X.scheme) (hs : s ⊆ h.toFinset) :
        ∃ E ∈ G, ∀ x, weilCoefficient E x = if x ∈ s then weilCoefficient D x else 0 := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, G.zero_mem, by simp [weilCoefficient]⟩
      | @insert y s hy ih =>
        obtain ⟨E, hE, he⟩ := ih (fun x hx ↦ hs (Finset.mem_insert_of_mem hx))
        let hy' := hs (Finset.mem_insert_self y s)
        refine ⟨weilCoefficient D y • P y hy' + E,
          G.add_mem (G.zsmul_mem (hpoint y _) _) hE, fun x ↦ ?_⟩
        change weilCoefficient D y * weilCoefficient (P y hy') x + weilCoefficient E x = _
        rw [he, point_coefficient]
        by_cases hxy : x = y
        · subst x; simp [hy]
        · simp [hxy]
    obtain ⟨E, hE, he⟩ := hsum h.toFinset (fun _ hz ↦ hz)
    have heq : E = D := by
      apply Subtype.ext
      ext x
      change weilCoefficient E x = weilCoefficient D x
      rw [he]
      split
      · rfl
      · rename_i hn
        exact (show weilCoefficient D x = 0 from by
          by_contra hne
          exact hn (h.mem_toFinset.mpr hne)).symm
    exact heq ▸ hE
  intro C
  have hf := hall (toWeil X C)
  have he := hf 0
  have hc : w.symm (toWeil X C) = C := w.symm_apply_apply C
  obtain ⟨ez⟩ := zero_associated_isUnit X
  have hz := eulerIso X ez
  have hh : eulerCharacteristic X (associatedModule C) - degree X (toWeil X C) =
      eulerCharacteristic X (unit X.scheme) := by
    change f (0 + toWeil X C) = f 0 at he
    simpa only [zero_add, f, hc, map_zero, sub_zero, hz] using he
  omega

end Assembly

private theorem euler_add_point {k : Type u} [Field k] (X : NormalProperCurve k)
    (C E : CartierDiv X.scheme) (x : X.scheme) (hx : coheight x = 1)
    (hCE : toWeil X E = toWeil X C + pointDivisor X.scheme x hx) :
    eulerCharacteristic X (associatedModule E) =
      eulerCharacteristic X (associatedModule C) + X.structureMap.residueDegree x := by
  obtain ⟨U, hxU, f, hf⟩ := CartierAndWeilDivisors.exists_equation C x
  obtain ⟨V, hxV, g, hg⟩ := CartierAndWeilDivisors.exists_equation E x
  obtain ⟨t, ht, hspan⟩ := exists_parameter_ratio X hx hCE hxU hxV hf hg
  have hf' := (hf ⟨x, hxU⟩).symm
  have hg' := (hg ⟨x, hxV⟩).symm
  obtain ⟨S, h₁, h₂, h₃, hS⟩ := fractionalModification V hxV g hg
    (closed_of_coheight_one X hx) (fun y hy a ↦ fractional_away X hx hCE hy a)
    (fun a ha ↦ inclusion_at_point hf' hg' t ht a ha)
    (fun a ha ↦ stab_at_point hf' hg' t ht hspan a ha)
  let e₁ := eqToIso h₁ ≪≫ fractionalModelIso C
  let e₂ := eqToIso h₂ ≪≫ fractionalModelIso E
  have c₁ := coherent_of_iso CoherentModules.coherent_iff_finite_affine_sections e₁.symm
    (FiniteTwistPresentations.lineBundle_coherent _ (CartierAndWeilDivisors.associatedLine _ C))
  have c₂ := coherent_of_iso CoherentModules.coherent_iff_finite_affine_sections e₂.symm
    (FiniteTwistPresentations.lineBundle_coherent _ (CartierAndWeilDivisors.associatedLine _ E))
  have c₃ := coherent_of_iso CoherentModules.coherent_iff_finite_affine_sections
    ((cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.gIsCokernel)
    (CoherentModules.coherent_kernel_cokernel S.f c₁ c₂).2
  have h := eulerCharacteristic_add_of_shortExact X S hS c₁ c₂ c₃
  rwa [eulerIso X e₁, eulerIso X e₂, h₃, pointModule_euler X x] at h

theorem eulerFormula : eulerFormulaType.{u} := by
  intro k _ X
  refine ⟨?_, ?_⟩
  · intro D
    let C := (cartierWeilEquiv X).symm D
    have h : toWeil X C = D := (cartierWeilEquiv X).apply_symm_apply D
    exact ⟨C, (congrArg (IsWeilImage X C) h).mp (isWeilImage_toWeil X C)⟩
  · intro C D h
    rw [eq_toWeil X h]
    exact eulerFormula_of_point_step X (euler_add_point X) C

theorem principalDegreeZero : principalDegreeZeroType.{u} := by
  intro k _ X D hD
  obtain ⟨f, hf⟩ := hD
  let C := principalCartierHom X.scheme (Additive.ofMul f)
  have h : IsWeilImage X C D := by
    have he : D = toWeil X C := by
      apply Subtype.ext
      ext x
      rw [show D.val x = weilCoefficient D x from rfl, hf]
      exact (CartierWeilComparison.toWeil_equation
        (show HasEquation C ⊤ f from fun _ ↦ rfl) ⟨x, trivial⟩).symm
    exact he ▸ isWeilImage_toWeil X C
  obtain ⟨e⟩ := CartierPicard.principalIso f
  rw [(eulerFormula X).2 C D h]
  have e' : associatedModule C ≅ unit X.scheme := e.symm
  change eulerCharacteristic X (associatedModule C) - eulerCharacteristic X (unit X.scheme) = 0
  rw [eulerIso X e', sub_self]

theorem picardDegree : picardDegreeType.{u} := by
  intro k _ X
  obtain ⟨w', hw', -, -, -, G, h1, hmul, c, hc, -, -⟩ :=
    CartierWeilComparison.comparison X.scheme X.normal
  have hw (C : CartierDiv X.scheme) : w' C = toWeil X C := eq_toWeil X (hw' C)
  let : CommGroup (Pic X.scheme) := G
  let w := toWeil X
  let d : WeilClassGroup X.scheme →+ ℤ :=
    QuotientAddGroup.lift (PrincipalWeil X.scheme) (degree X)
      (fun D hD ↦ principalDegreeZero X D hD)
  refine ⟨G, h1, hmul, d.comp c, ?_, ?_⟩
  · intro L
    obtain ⟨C, ⟨e⟩⟩ := CartierPicard.representsLineBundles X.scheme L
    have hl := CartierAndWeilDivisors.associatedLine X.scheme C
    have hL : picClass L = picClass ⟨associatedModule C, hl⟩ :=
      Quotient.sound ⟨e.symm⟩
    change d (c (Additive.ofMul (picClass L))) = _
    rw [hL, hc C hl, hw]
    change degree X _ =
      eulerCharacteristic X L.val - eulerCharacteristic X (unit X.scheme)
    rw [← eulerIso X e]
    exact (eulerFormula X).2 C (w C) (isWeilImage_toWeil X C)
  · intro C D hL h
    change d (c (Additive.ofMul (picClass ⟨associatedModule C, hL⟩))) = _
    rw [hc C hL, hw, eq_toWeil X h]
    rfl

end

end SchemeFoundations.CurveDivisorDegree
