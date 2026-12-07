import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffinePointBlowupExceptionalLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupAlongSmoothCenter
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Batteries.Tactic.OpenPrivate

/-! The projective line and negative exceptional twist for a smooth point blowup. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.AffinePointBlowupExceptionalLine
open Specs.SchemeFoundations.SmoothSurfaceComponents (pointIdeal)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
  (E e π Z i p exceptionalIdeal idealModule)
open Specs.SchemeFoundations.RelativeProjectiveSpace (PolynomialPieces projectiveSpace)
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra SectionMap relativeProj)
open Specs.SchemeFoundations.ProjTwistingLine (GeneratedInDegreeOne twisting)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (IsLocallyFreeOfRank)
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal)
open Specs.SchemeFoundations.ExceptionalConormalSymmetricModel (IsSymmetricModel sectionLinearMap)
open SchemeFoundations.LineBundleSpecs (dual unit)
open Specs.SchemeFoundations.ProjAffineBaseChange (scalarToZero)

namespace SchemeFoundations.AffinePointBlowupExceptionalLine

universe u

private theorem closed_of_open_point {X : Scheme.{u}} {U : X.Opens} (q : U.toScheme)
    (hq : IsClosed ({U.ι q} : Set X)) : IsClosed ({q} : Set U.toScheme) := by
  have h := hq.preimage U.ι.continuous
  have heq : U.ι ⁻¹' ({U.ι q} : Set X) = {q} := by
    ext z
    exact U.ι.isOpenEmbedding.injective.eq_iff
  rwa [heq] at h

theorem affineNeighbourhoodCoheight : AffineNeighbourhoodCoheightStatement.{u} := by
  intro X x U hxU hx
  exact ⟨closed_of_open_point ⟨x, hxU⟩ hx,
    (coheight_eq_of_isOpenImmersion (x := (⟨x, hxU⟩ : U.1.toScheme)) U.1.ι).symm⟩

open private affine_dimensions dimension_eq from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
open SchemeFoundations.Specs.IntegralSchemeDimension (residueFieldAlgebra)

private theorem closedPoint_trdeg {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (q : X) (hq : IsClosed ({q} : Set X)) :
    letI := residueFieldAlgebra f q
    Algebra.trdeg k (X.residueField q) = 0 := by
  letI := residueFieldAlgebra f q
  let r := residueFieldIsoBase f q hq
  have h := congrArg (fun g : Spec (X.residueField q) ⟶ Spec (.of k) =>
    (Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso (X.residueField q)).hom)
    (SpecMap_residueFieldIsoBase_inv f q hq)
  have heq : r.inv = (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation q := by
    have h' : (Scheme.ΓSpecIso (.of k)).inv ≫
        (Spec.map r.inv).appTop ≫ (Scheme.ΓSpecIso (X.residueField q)).hom =
        (Scheme.ΓSpecIso (.of k)).inv ≫ (X.fromSpecResidueField q ≫ f).appTop ≫
          (Scheme.ΓSpecIso (X.residueField q)).hom := h
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc] at h'
    rw [h', Scheme.Hom.comp_appTop, Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop,
      Scheme.fromSpecStalk_appTop]
    simp [Category.assoc, Scheme.ΓSpecIso_naturality] <;> rfl
  have hAlg : Function.Surjective (algebraMap k (X.residueField q)) := by
    change Function.Surjective ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation q)
    rw [← heq]
    exact (ConcreteCategory.bijective_of_isIso r.inv).2
  letI : Algebra.IsIntegral k (X.residueField q) := Algebra.isIntegral_of_surjective hAlg
  exact trdeg_eq_zero

theorem closedPointCoheight : ClosedPointCoheightStatement.{u} := by
  intro k _ _ X s _ hX x hx
  obtain ⟨U, hU, hpart, hs, _⟩ := SmoothSurfaceComponents.smoothComponents s hX
  have hxU : x ∈ ⨆ C, U C := hpart.cover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨C, hxC⟩ := Opens.mem_iSup.mp hxU
  let q : (U C).toScheme := ⟨x, hxC⟩
  let f := (U C).ι ≫ s
  letI : IsIntegral (U C).toScheme := hpart.integral C
  letI : Smooth f := hs C
  have hq : IsClosed ({q} : Set (U C).toScheme) := closed_of_open_point q hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hqV, _⟩ :=
    (U C).toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ q) isOpen_univ
  obtain ⟨d, h, r, _, hd, hh, hr, hsum⟩ := affine_dimensions f hV ⟨q, hqV⟩
  have hd' : topologicalKrullDim (U C).toScheme = (d : ℕ∞) := by
    rw [dimension_eq f, hd, Cardinal.toENat_nat, WithBot.coe_natCast]
  have hdim : topologicalKrullDim (U C).toScheme = 2 := by
    change topologicalKrullDim ↥(U C) = 2
    exact (congrArg (fun W : Set X => topologicalKrullDim ↥W) (hU C)).trans (hX C)
  have hd₂ : d = 2 := ENat.natCast_inj.mp (WithBot.coe_injective (hd'.symm.trans hdim))
  have hr₀ : r = 0 := by exact_mod_cast hr.symm.trans (closedPoint_trdeg f q hq)
  have hh₂ : h = 2 := by simpa [hr₀, hd₂] using hsum
  rw [hh₂, ringKrullDim_stalk_eq_coheight] at hh
  exact (coheight_eq_of_isOpenImmersion (x := q) (U C).ι).trans
    (WithBot.coe_injective (by simpa using hh))

private theorem pointCenter_isIso {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (x : X) (hx : IsClosed ({x} : Set X)) : IsIso (i (pointIdeal x) ≫ s) := by
  let f := X.fromSpecResidueField x
  letI : IsClosedImmersion f := isClosed_singleton_iff_isClosedImmersion.mp hx
  have h : f.toImage ≫ (i (pointIdeal x) ≫ s) = Spec.map (residueFieldIsoBase s x hx).inv := by
    rw [SpecMap_residueFieldIsoBase_inv, ← Category.assoc, f.toImage_imageι]
  exact IsIso.of_isIso_fac_left h

private theorem pointCenter_apply {X : Scheme.{u}} (x : X) (hx : IsClosed ({x} : Set X))
    (z : Z (pointIdeal x)) : i (pointIdeal x) z = x := by
  have h : i (pointIdeal x) z ∈ ((pointIdeal x).support : Set X) :=
    (pointIdeal x).range_subschemeι ▸ Set.mem_range_self z
  change i (pointIdeal x) z ∈ (((X.fromSpecResidueField x).ker).support : Set X) at h
  rwa [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField,
    hx.closure_eq, Set.mem_singleton_iff] at h

section PolynomialComparison

open Specs.SchemeFoundations.RelativeProj.QCGradedAlgebra

private theorem ring_subsingleton_bot {S : Scheme.{u}} (A : QCGradedAlgebra S) :
    Subsingleton (A.ring ⊥) :=
  subsingleton_of_zero_eq_one (by
    simpa only [map_zero, map_one] using congrArg (A.scalar.app (op ⊥))
      (Subsingleton.elim (0 : Γ(S, ⊥)) 1))

private theorem graded_eval {R B : Type u} [CommRing R] [CommRing B]
    {P : Type u} [SetLike P B] [AddSubgroupClass P B]
    (G : ℕ → P) [GradedRing G] (c : R →+* B) (v : Fin 2 → B)
    (hc : ∀ a, c a ∈ G 0) (hv : ∀ j, v j ∈ G 1)
    {d : ℕ} {x : MvPolynomial (Fin 2) R} (hx : x.IsHomogeneous d) :
    MvPolynomial.eval₂Hom c v x ∈ G d := by
  classical
  rw [← x.support_sum_monomial_coeff, map_sum]
  apply sum_mem
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C]
  have hdegree : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hx (MvPolynomial.mem_support_iff.mp hm)
  have hprod : (∏ j ∈ m.support, v j ^ m j) ∈ G m.degree := by
    simpa only [Finsupp.degree_apply, nsmul_eq_mul, Nat.cast_id, mul_one] using
      SetLike.prod_pow_mem_graded G (fun _ : Fin 2 => 1) v
        (F := m.support) m (fun j _ => hv j)
  rw [hdegree] at hprod
  simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.eval₂Hom_X']
  simpa only [zero_add] using SetLike.mul_mem_graded (hc (x.coeff m)) hprod

private def polynomialComparison {S T : Scheme.{u}} (f : T ⟶ S)
    (D : PolynomialPieces S 1) (A : QCGradedAlgebra T)
    (v : Fin 2 → A.grading (f ⁻¹ᵁ ⊤) 1) : SectionMap f D.algebra A where
  app U :=
    { __ := MvPolynomial.eval₂Hom
        ((A.scalar.app (op (f ⁻¹ᵁ U))).hom.comp (f.app U).hom)
        (fun j => A.res (f.preimage_mono (show U ≤ ⊤ from le_top)) (v j))
      map_mem := by
        intro d x hx
        exact graded_eval _ _ _
          (fun r => (scalarToZero (A.grading (f ⁻¹ᵁ U)) (f.app U r)).2)
          (fun j => (A.res _).map_mem (v j).2) hx }
  scalar U a := MvPolynomial.eval₂Hom_C _ _ _
  naturality {U V} h := by
    apply GradedRingHom.ext
    intro x
    apply DFunLike.congr_fun
      (f := (A.res (f.preimage_mono h)).toRingHom.comp (MvPolynomial.eval₂Hom
        ((A.scalar.app (op (f ⁻¹ᵁ U))).hom.comp (f.app U).hom)
        (fun j => A.res (f.preimage_mono (show U ≤ ⊤ from le_top)) (v j))))
      (g := (MvPolynomial.eval₂Hom
        ((A.scalar.app (op (f ⁻¹ᵁ V))).hom.comp (f.app V).hom)
        (fun j => A.res (f.preimage_mono (show V ≤ ⊤ from le_top)) (v j))).comp
        (MvPolynomial.map (S.presheaf.map (homOfLE h).op).hom)) ?_ x
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      have ha := congrArg (fun m : Γ(T, f ⁻¹ᵁ U) ⟶ A.ring (f ⁻¹ᵁ V) => m (f.app U r))
        (A.scalar.naturality (homOfLE (f.preimage_mono h)).op).symm
      have hf := congrArg (fun m : Γ(S, U) ⟶ Γ(T, f ⁻¹ᵁ V) => m r)
        (f.naturality (homOfLE h).op).symm
      exact ha.trans (congrArg (A.scalar.app (op (f ⁻¹ᵁ V))) hf)
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
        GradedRingHom.coe_toRingHom]
      change A.sections.map (homOfLE (f.preimage_mono h)).op
        (A.sections.map (homOfLE (f.preimage_mono (show U ≤ ⊤ from le_top))).op (v j)) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl

private theorem generatedByVariables {S : Scheme.{u}} (D : PolynomialPieces S 1) :
    GeneratedInDegreeOne D.algebra := by
  intro U
  apply top_unique
  suffices h : ∀ x : D.algebra.ring U.1, x ∈ Algebra.adjoin (D.algebra.grading U.1 0)
      (Set.range (fun a : D.algebra.grading U.1 1 => (a : D.algebra.ring U.1))) by
    exact fun x _ => h x
  intro x
  induction x using MvPolynomial.induction_on with
  | C r =>
    exact Subalgebra.algebraMap_mem _ (scalarToZero (D.algebra.grading U.1) r)
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  | mul_X x j hx =>
    exact Subalgebra.mul_mem _ hx (Algebra.subset_adjoin
      ⟨⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X _ _⟩, rfl⟩)

private theorem gradedComponent_bijective {S T : Scheme.{u}} {f : T ⟶ S}
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T} (a : SectionMap f B C)
    (U : S.Opens) (ha : Function.Bijective (a.app U)) (n : ℕ) :
    Function.Bijective ((a.app U).gradedAddHom n) := by
  constructor
  · intro x y h
    exact Subtype.ext (ha.1 (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx⟩ := ha.2 y.val
    refine ⟨DirectSum.decompose (B.grading U) x n, Subtype.ext ?_⟩
    change a.app U (DirectSum.decompose (B.grading U) x n) = y.val
    rw [GradedRingHom.map_directSumDecompose, hx,
      DirectSum.decompose_of_mem _ y.property, DirectSum.of_eq_same]

private def gradedSectionHom {S T : Scheme.{u}} {f : T ⟶ S}
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}
    (a : SectionMap f B C) (n : ℕ) (U : S.Opens) :
    Γ(B.degree n, U) →+ Γ(C.degree n, f ⁻¹ᵁ U) :=
  ((C.degreeSections (f ⁻¹ᵁ U) n).symm.toAddEquiv.toAddMonoidHom.comp
    ((a.app U).gradedAddHom n)).comp (B.degreeSections U n).toAddEquiv.toAddMonoidHom

private theorem gradedSectionHom_apply {S T : Scheme.{u}} {f : T ⟶ S}
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}
    (a : SectionMap f B C) (n : ℕ) (U : S.Opens) (x : Γ(B.degree n, U)) :
    (C.degreeSections (f ⁻¹ᵁ U) n (gradedSectionHom a n U x) : C.ring (f ⁻¹ᵁ U)) =
      a.app U (B.degreeSections U n x) := by
  change ((C.degreeSections _ n) ((C.degreeSections _ n).symm
    ((a.app U).gradedAddHom n (B.degreeSections U n x))) : C.ring (f ⁻¹ᵁ U)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def gradedSectionMorphism {S T : Scheme.{u}} {f : T ⟶ S}
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}
    (a : SectionMap f B C) (n : ℕ) :
    B.degree n ⟶ (Scheme.Modules.pushforward f).obj (C.degree n) := by
  refine ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (gradedSectionHom a n U.unop)
      naturality := ?_ } ?_⟩
  · intro U V g
    ext x
    let h : V.unop ≤ U.unop := g.unop.le
    change gradedSectionHom a n V.unop ((B.degree n).presheaf.map (homOfLE h).op x) =
      (C.degree n).presheaf.map (homOfLE (f.preimage_mono h)).op (gradedSectionHom a n U.unop x)
    apply (C.degreeSections _ n).injective
    apply Subtype.ext
    rw [C.degreeSections_res, gradedSectionHom_apply, gradedSectionHom_apply]
    change a.app V.unop (B.degreeSections V.unop n
      ((B.degree n).presheaf.map (homOfLE h).op x) : B.ring V.unop) =
      C.res (f.preimage_mono h) (a.app U.unop (B.degreeSections U.unop n x))
    rw [B.degreeSections_res]
    exact (GradedRingHom.congr_fun (a.naturality h) _).symm
  · intro U
    obtain ⟨U, rfl⟩ := Opposite.op_surjective U
    intro (r : Γ(S, U)) (x : Γ(B.degree n, U))
    change gradedSectionHom a n U (r • x) = f.app U r • gradedSectionHom a n U x
    apply (C.degreeSections _ n).injective
    apply Subtype.ext
    rw [gradedSectionHom_apply]
    simp only [map_smul, Submodule.coe_smul, gradedSectionHom_apply]
    change a.app U ((B.scalar.app (op U) r) * (B.degreeSections U n x).val) =
      C.scalar.app (op (f ⁻¹ᵁ U)) (f.app U r) * a.app U (B.degreeSections U n x)
    rw [map_mul, a.scalar]

private theorem pushforward_equivalence {S T : Scheme.{u}} (f : T ⟶ S) [IsIso f] :
    (Scheme.Modules.pushforward f).IsEquivalence := by
  let F := Scheme.Modules.pushforward f
  let G := Scheme.Modules.pushforward (inv f)
  let e : T.Modules ≌ S.Modules :=
    CategoryTheory.Equivalence.mk F G
      ((Scheme.Modules.pushforwardComp f (inv f) ≪≫
        Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id f) ≪≫
        Scheme.Modules.pushforwardId T).symm)
      (Scheme.Modules.pushforwardComp (inv f) f ≪≫
        Scheme.Modules.pushforwardCongr (IsIso.inv_hom_id f) ≪≫
        Scheme.Modules.pushforwardId S)
  exact e.isEquivalence_functor

private theorem degreewise_of_bijective {S T : Scheme.{u}} {f : T ⟶ S} [IsIso f]
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T} (a : SectionMap f B C)
    (ha : ∀ U, Function.Bijective (a.app U)) : a.IsDegreewisePullback := by
  intro n
  let m := gradedSectionMorphism a n
  haveI : IsIso m := Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U => by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (C.degreeSections (f ⁻¹ᵁ U) n).symm.bijective.comp
      ((gradedComponent_bijective a U (ha U) n).comp (B.degreeSections U n).bijective)
  letI := pushforward_equivalence f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let t := (adj.homEquiv _ _).symm m
  haveI : IsIso t := by
    dsimp only [t]
    rw [adj.homEquiv_counit]
    infer_instance
  refine ⟨asIso t, fun U x => ?_⟩
  change (C.degreeSections (f ⁻¹ᵁ U) n ((adj.homEquiv _ _ ((adj.homEquiv _ _).symm m)).app U x) :
    C.ring (f ⁻¹ᵁ U)) = _
  rw [Equiv.apply_symm_apply]
  exact gradedSectionHom_apply a n U x

end PolynomialComparison

open Specs.SchemeFoundations.RelativeProj.QCGradedAlgebra

private theorem symmetricPolynomialComparison {k : Type u} [Field k]
    {X : Scheme.{u}} {I : X.IdealSheafData} (f : Z I ⟶ Spec (.of k)) [IsIso f]
    (D : PolynomialPieces (Spec (.of k)) 1) (A : QCGradedAlgebra (Z I))
    (b : conormal (i I) ≅ A.degree 1) (hRank : IsLocallyFreeOfRank (conormal (i I)) 2)
    (hSym : IsSymmetricModel I A b) :
    ∃ a : SectionMap f D.algebra A, a.IsDegreewisePullback ∧ a.IsAffineTensor := by
  letI : IsAffine (Z I) := IsAffine.of_isIso f
  letI : Subsingleton (Z I) := f.homeomorph.subsingleton
  let z := f.homeomorph.symm (IsLocalRing.closedPoint k)
  obtain ⟨U, hz, ⟨frame⟩⟩ := hRank z
  have hU : U = ⊤ := by
    apply top_unique
    intro z' _
    exact (Subsingleton.elim z z') ▸ hz
  subst U
  let K := Γ(Z I, ⊤)
  let l : Γ(conormal (i I), ⊤) →ₗ[K] A.grading ⊤ 1 :=
    (A.degreeSections ⊤ 1).toLinearMap.comp (sectionLinearMap b.hom ⊤)
  let m := (A.grading ⊤ 1).subtype.comp l
  have hm : IsSymmetricAlgebra m := hSym ⟨⊤, isAffineOpen_top _⟩
  let basis : Module.Basis (Fin 2) K Γ(conormal (i I), ⊤) :=
    frame.basis (Over.mk (𝟙 (⊤ : (Z I).Opens)))
  let v : Fin 2 → A.grading (f ⁻¹ᵁ ⊤) 1 := fun j => l (basis j)
  let a := polynomialComparison f D A v
  have hBij : ∀ U, Function.Bijective (a.app U) := by
    intro U
    letI : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs
      (Subsingleton (PrimeSpectrum k))
    rcases Opens.eq_bot_or_top U with h | h
    · subst U
      letI := ring_subsingleton_bot D.algebra
      letI : Subsingleton (A.ring (f ⁻¹ᵁ ⊥)) := ring_subsingleton_bot A
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    · subst U
      let c : Γ(Spec (CommRingCat.of k), ⊤) ≃+* K :=
        (asIso (f.app ⊤)).commRingCatIsoToRingEquiv
      let σ := (SymmetricAlgebra.equivMvPolynomial basis).symm.trans hm.equiv
      let φ := (MvPolynomial.mapEquiv (Fin 2) c).trans σ.toRingEquiv
      change Function.Bijective ((a.app ⊤).toRingHom)
      suffices heq : (a.app ⊤).toRingHom = φ.toRingHom by
        rw [heq]
        exact φ.bijective
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [a, polynomialComparison, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        change algebraMap K (A.ring ⊤) (c r) =
          σ (MvPolynomial.map c.toRingHom (MvPolynomial.C r))
        rw [MvPolynomial.map_C]
        exact (σ.commutes (c r)).symm
      · intro j
        simp only [a, polynomialComparison, MvPolynomial.eval₂Hom_X']
        change A.sections.map (𝟙 (op (⊤ : (Z I).Opens))) (l (basis j)).val =
          σ (MvPolynomial.map c.toRingHom (MvPolynomial.X j))
        have hId := congrArg (fun g : A.ring ⊤ ⟶ A.ring ⊤ => g ((l (basis j)).val))
          (A.sections.map_id (op (⊤ : (Z I).Opens)))
        rw [hId, MvPolynomial.map_X]
        simp [σ, m]
  have ha := degreewise_of_bijective a hBij
  exact ⟨a, ha, RelativeProj.isAffineTensor_of_isDegreewisePullback a ha⟩

open private projectiveSpace_eq from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private pullbackDualLine from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterExceptionalDivisor

set_option backward.isDefEq.respectTransparency false in
theorem exceptionalLine : ExceptionalLineStatement.{u} := by
  intro k _ _ X _ s _ x hx hcodim
  let I := pointIdeal x
  let S := Spec (.of k)
  let f := i I ≫ s
  letI : IsIso f := pointCenter_isIso s x hx
  letI : Smooth f := inferInstance
  letI : IsSeparated s := IsSeparated.of_isAffineHom s
  have hc : Specs.SchemeFoundations.SmoothDimensionStrata.ConstantCodimension (i I) 2 := by
    intro C z hz
    change @Order.coheight X (specializationOrder X).toPreorder (i I z) = 2
    rw [pointCenter_apply x hx z, hcodim]
  obtain ⟨hRank, M, A, a, b, hM, ha, ht, hgen, hSym, hA, G, T, F, hF, δ, η,
      hη, hδ, ⟨negative⟩, _, _⟩ :=
    BlowupAlongSmoothCenter.exceptionalProjectiveBundle s I 2 (by decide) hc
  let d := RelativeProjectiveSpace.polynomialPieces S 1
  let D := Classical.choice d
  refine ⟨D, projectiveSpace_eq d, ?_⟩
  obtain ⟨c, hdeg, htensor⟩ := symmetricPolynomialComparison f D A b hRank hSym
  have hD := generatedByVariables D
  obtain ⟨_, GP, GA, hGP, hGA, j, hj, _, hTwist⟩ :=
    ProjTwistingLine.baseChange f D.algebra A c hdeg htensor hD
  obtain ⟨hL, GP', hGP', ⟨DP⟩⟩ := ProjTwistingLine.construction S D.algebra hD
  obtain ⟨_, GA', hGA', ⟨DA⟩⟩ := ProjTwistingLine.construction (Z I) A hA
  have hP : GP' = GP := Option.some.inj (hGP'.symm.trans hGP)
  have hG : GA' = GA := Option.some.inj (hGA'.symm.trans hGA)
  subst GP'
  subst GA'
  obtain ⟨twist, _, _⟩ := hTwist DP DA
  letI : IsIso j := hj.isIso_fst_of_isIso
  let F' := F ≪≫ asIso j
  refine ⟨F', ?_, ?_⟩
  · have hw : p I ≫ i I = e I ≫ π I :=
      (exceptionalIdeal I).subschemeMap_subschemeι I (π I) (I.le_map_comap (π I))
    change (F.hom ≫ j) ≫ (relativeProj S D.algebra).hom = e I ≫ π I ≫ s
    rw [Category.assoc, hj.w, ← Category.assoc, hF]
    change p I ≫ i I ≫ s = e I ≫ π I ≫ s
    rw [← Category.assoc (p I), hw, Category.assoc]
  · obtain ⟨dualPull⟩ := pullbackDualLine j (twisting S D.algebra) hL
    let twistDual : dual ((Scheme.Modules.pullback j).obj (twisting S D.algebra)) ≅
        dual (twisting (Z I) A) :=
      LineBundles.internalHomIso twist (Iso.refl (unit _))
    exact ⟨negative ≪≫ (Scheme.Modules.pullback F.hom).mapIso (twistDual.symm ≪≫ dualPull.symm) ≪≫
      (Scheme.Modules.pullbackComp F.hom j).app (dual (twisting S D.algebra))⟩

end SchemeFoundations.AffinePointBlowupExceptionalLine
