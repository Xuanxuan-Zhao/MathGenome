import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA11
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPerfectCohomologyModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Gorenstein.CanonicalUniqueness
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA10
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ContractedInjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RationalSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CanonicalCM
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Regrings
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CanonicalImprovement
import Mathlib.RingTheory.FractionalIdeal.Operations

/-!
# Canonical improvement of a rational surface

The local construction principalizes a canonical ideal. At a singular point on
a later model the initial ideal generates the new canonical module after scalar
extension. Thus the surjection descends to the free rank-one strict transform.

The global construction concatenates the finitely many local sequences and
uses the persistence of rationality supplied by the maximal model theorem.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open scoped AlgebraicGeometry TensorProduct nonZeroDivisors
open Specs.GeoVolumeTwo.CanonicalImprovement
open AdvCommAlg.Gorenstein.CanonicalQuotient (omega)
open Specs.SchemeFoundations.BlowupOfIdeal
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace GeoVolumeTwo.CanonicalImprovement

/-- Embed via localization at the zero prime, then clear a common denominator. -/
theorem canonicalIdeal :
    Specs.GeoVolumeTwo.CanonicalImprovement.canonicalIdeal.{u} := by
  intro S A _ _ _ _ _ _ _ hs hcm n d hn hd
  obtain ⟨_,_,⟨hf,hc,_⟩,_⟩ := CanonicalCM.properties S A hs hcm n d hn hd
  obtain ⟨ht,⟨e⟩⟩ := CanonicalCM.domain S A hs hcm n d hn hd
  let W := omega S A n d
  let P := (⊥ : Ideal A).primeCompl
  let K := Localization.AtPrime (⊥ : Ideal A)
  let f := LocalizedModule.mkLinearMap P W
  have hi : Function.Injective f := by
    apply (IsLocalizedModule.injective_iff_isRegular P f).mpr
    intro c x y h
    apply sub_eq_zero.mp
    apply ht c.val c.property
    rw [smul_sub]
    exact sub_eq_zero.mpr h
  let g : W →ₗ[A] K := (e.restrictScalars A).toLinearMap.comp f
  have hg : Function.Injective g := e.injective.comp hi
  let J : FractionalIdeal P K := ⟨g.range, FractionalIdeal.isFractional_of_fg (Submodule.fg_range g)⟩
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr
    (IsLocalization.injective K (Ideal.primeCompl_le_nonZeroDivisors (⊥ : Ideal A)))
  let l : W ≃ₗ[A] J.num := (LinearEquiv.ofInjective g hg).trans J.equivNumOfIsLocalization
  refine ⟨J.num, ?_, ⟨l⟩⟩
  have : Nontrivial W := hc.2.1
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  intro he
  apply hx
  apply l.injective
  rw [map_zero]
  exact Subtype.ext (show (l x).val ∈ (⊥ : Ideal A) from le_of_eq he (l x).property)

/-- The multiplication map has image the extended ideal. For any nonzero
member a of I, multiplying a tensor by a is the same as tensoring its
image with a. This gives a single annihilator for the kernel. -/
lemma transformIdeal {A B : Type u} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] (hi : Function.Injective (algebraMap A B)) (I : Ideal A) (hn : I ≠ ⊥) :
    let M := B ⊗[A] I
    Nonempty ((M ⧸ Submodule.torsion B M) ≃ₗ[B] I.map (algebraMap A B)) := by
  let f := LinearMap.liftBaseChange B ((Algebra.linearMap A B).comp I.subtype)
  have eval (b : B) (x : I) : f (b ⊗ₜ[A] x) = b * algebraMap A B x.val := rfl
  have hr : f.range = I.map (algebraMap A B) := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      induction y using TensorProduct.inductionOn with
      | tmul b x => rw [eval]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ x.property)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      exact ⟨1 ⊗ₜ[A] (⟨x,hx⟩ : I), by rw [eval,one_mul]⟩
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let c : I := ⟨a,ha⟩
  have kill (x : B ⊗[A] I) : algebraMap A B a • x = f x ⊗ₜ[A] c := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add,hx,hy,map_add,TensorProduct.add_tmul]
    | tmul b y =>
      rw [eval, TensorProduct.smul_tmul', smul_eq_mul, mul_comm b,
        ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
      congr 1
      exact Subtype.ext (mul_comm a y.val)
  have hk : f.ker = Submodule.torsion B (B ⊗[A] I) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_torsion_iff]
    constructor
    · intro h
      refine ⟨⟨_,mem_nonZeroDivisors_of_ne_zero (show algebraMap A B a ≠ 0 from
        fun he => hne (hi (he.trans (map_zero _).symm)))⟩,?_⟩
      change algebraMap A B a • x = 0
      rw [kill,h,TensorProduct.zero_tmul]
    · rintro ⟨s,hs⟩
      have h : s.val • f x = 0 := by rw [← map_smul,show s.val • x = 0 from hs,map_zero]
      exact (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero s.property)
  dsimp only
  rw [← hk, ← hr]
  exact ⟨f.quotKerEquivRange⟩

lemma appTopInj {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsDominant f] : Function.Injective f.appTop := by
  have he : f (genericPoint X) = genericPoint Y := by
    apply ((genericPoint_spec Y).eq _).symm
    simpa only [Set.image_univ, f.denseRange.closure_eq] using
      (genericPoint_spec X).image f.continuous
  let i := Y.presheaf.stalkCongr (.of_eq he.symm)
  have hi : Function.Injective (i.hom ≫ f.stalkMap (genericPoint X)).hom :=
    (show Y.functionField →+* X.functionField from
      (i.hom ≫ f.stalkMap (genericPoint X)).hom).injective
  have hj : Function.Injective (f.stalkMap (genericPoint X)) := by
    intro a b h
    obtain ⟨x,rfl⟩ := (ConcreteCategory.bijective_of_isIso i.hom).2 a
    obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso i.hom).2 b
    exact congrArg _ (hi h)
  intro a b h
  apply germ_injective_of_isIntegral Y (f (genericPoint X)) (show _ ∈ (⊤ : Y.Opens) from trivial)
  apply hj
  change (Y.presheaf.germ ⊤ _ trivial ≫ f.stalkMap (genericPoint X)) a =
    (Y.presheaf.germ ⊤ _ trivial ≫ f.stalkMap (genericPoint X)) b
  rw [Scheme.Hom.germ_stalkMap]
  exact congrArg (X.presheaf.germ ⊤ (genericPoint X) trivial) h

lemma principalStalk
    {A : CommRingCat.{u}} (I : Ideal A) {T : Scheme.{u}} (b : T ⟶ Spec A)
    (h : Dominates b (idealBlowup (A := A) I).hom) (t : T) :
    ∃ a : T.presheaf.stalk t,
      I.map ((Scheme.ΓSpecIso A).inv ≫ b.appTop ≫ T.presheaf.germ ⊤ t trivial).hom =
        Ideal.span {a} := by
  obtain ⟨q,rfl⟩ := h
  let J := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)
  let p := (blowup (Spec A) J).hom
  let Y := (blowup (Spec A) J).left
  obtain ⟨U,hu,a,_,ha⟩ := Blowup.exceptional.1 _ J (q t)
  rw [Blowup.charts.2.2.2.1 _ _ ⟨⊤,isAffineOpen_top _⟩ U (show U.val ≤ ⊤ from le_top)] at ha
  have he : J.ideal ⟨⊤,isAffineOpen_top _⟩ = I.map (Scheme.ΓSpecIso A).inv.hom :=
    Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _
  rw [he] at ha
  let r := Y.presheaf.germ U.val (q t) hu ≫ q.stalkMap t
  refine ⟨r a,?_⟩
  have hh := congrArg (Ideal.map r.hom) ha
  rw [Ideal.map_span,Set.image_singleton,Ideal.map_map,Ideal.map_map] at hh
  have eg : Y.presheaf.germ ⊤ (q t) trivial ≫ q.stalkMap t = q.appTop ≫ T.presheaf.germ ⊤ t trivial := q.germ_stalkMap ⊤ t trivial
  rw [Scheme.Hom.comp_appTop,Category.assoc,← eg]
  have eq := Y.presheaf.germ_res U.val.leTop (q t) hu
  change I.map ((Scheme.ΓSpecIso A).inv ≫ p.appTop ≫
    Y.presheaf.germ ⊤ (q t) trivial ≫ q.stalkMap t).hom = _
  rw [← eq,Category.assoc]
  exact hh

theorem strictTransform :
    Specs.GeoVolumeTwo.CanonicalImprovement.strictTransform.{u} := by
  intro A _ I hn T _ b _ h t B M
  let := ((Scheme.ΓSpecIso A).inv ≫ b.appTop ≫ T.presheaf.germ ⊤ t trivial).hom.toAlgebra
  have hi : Function.Injective (algebraMap A B) :=
    (germ_injective_of_isIntegral T t (show t ∈ (⊤ : T.Opens) from trivial)).comp
      ((appTopInj b).comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).1)
  refine ⟨transformIdeal hi I hn,?_⟩
  obtain ⟨a,ha⟩ := principalStalk I b h t
  change I.map (algebraMap A B) = Ideal.span {a} at ha
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  have ne := Ideal.map_ne_bot_of_ne_bot (S := B) hn
  rw [ha] at ne ⊢
  exact ⟨(LinearEquiv.toSpanNonzeroSingleton B B a (by rintro rfl; simp at ne)).symm⟩

open Specs.SchemeFoundations.NormalSchemes (isNormal)
open CommutativeAlgebraNotes.Excellence
open private finiteClosed orderDim from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private isClosed_singleton_of_coheight_two from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

variable {Z : Scheme.{u}} [IsIntegral Z] [IsNoetherian Z]

omit [IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z] in
lemma singularClosed (ps : SurfacePresentation Z) : IsClosed (singular Z) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨_,⟨U,hU,rfl⟩,hxu,_⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨_,R,hR,a,ha⟩ := SurfaceModels.chart ps hU
  have he : Excellent Γ(Z,U) := by
    cases hR with
    | field k => exact Regrings.excellentFieldAlgebra k _
    | series k =>
      have : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
      have := CommutativeAlgebraNotes.CompleteRegularPowerSeries.isAdicComplete (D := k) 2
      exact Regrings.excellentCompleteAlgebra (MvPowerSeries (Fin 2) k) _
  have : IsNoetherianRing R := by cases hR <;> infer_instance
  have := Algebra.EssFiniteType.isNoetherianRing R Γ(Z,U)
  let j := hU.fromSpec
  have hr (p : Spec Γ(Z,U)) : j p ∈ (singular Z)ᶜ ↔ p ∈ regularLocus Γ(Z,U) := by
    let e := (asIso (j.stalkMap p) ≪≫ Spec.stalkIso Γ(Z,U) p).commRingCatIsoToRingEquiv
    change (¬ ¬ IsRegularLocalRing _) ↔ IsRegularLocalRing (Localization.AtPrime p.asIdeal)
    rw [not_not]
    constructor
    · intro h; exact IsRegularLocalRing.of_ringEquiv e
    · intro h; exact IsRegularLocalRing.of_ringEquiv e.symm
  refine ⟨j '' regularLocus Γ(Z,U), ?_, j.isOpenMap _ (Regrings.excellentConsequences _ he).2.1, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (hr p).mpr hp
  · obtain ⟨p,rfl⟩ := show x ∈ Set.range j by rw [show Set.range j = _ from hU.range_fromSpec]; exact hxu
    exact ⟨p,(hr p).mp hx,rfl⟩

lemma singularDim (hn : isNormal Z) (hd : schemeDimension Z = 2) (z : Z)
    (hz : z ∈ singular Z) : Order.coheight z = 2 := by
  have hle := Order.coheight_le_krullDim z
  rw [orderDim hd] at hle
  obtain ⟨n, he, hn2⟩ := ENat.le_natCast_iff.mp
    (WithBot.coe_le_coe.mp hle : Order.coheight z ≤ (2 : ℕ))
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · have htop : (⊤ : Z) ≤ z := (Order.coheight_eq_zero.mp he) le_top
    have eq := ((Scheme.le_iff_specializes.mp htop).antisymm (genericPoint_specializes z)).eq
    apply False.elim ∘ hz
    rw [eq]
    exact inferInstanceAs (IsRegularLocalRing Z.functionField)
  · have hdim : ringKrullDim (Z.presheaf.stalk z) = 1 := by
      rw [ringKrullDim_stalk_eq_coheight, he]; rfl
    exact (hz ((RegDepth.dimensionOne _ hdim).1.mp (hn z).2)).elim
  · exact he

lemma singularFinite (hn : isNormal Z) (hd : schemeDimension Z = 2) (ps : SurfacePresentation Z) :
    (singular Z).Finite ∧ IsClosed (singular Z) ∧ ∀ z ∈ singular Z, IsClosed ({z} : Set Z) := by
  have hc := singularClosed ps
  have hx (z : Z) (hz : z ∈ singular Z) :=
    isClosed_singleton_of_coheight_two z hd (singularDim hn hd z hz)
  exact ⟨finiteClosed hc hx,hc,hx⟩

open private blowupIntegral_of_generic from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
open private proper from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelVanishing
open RationalSections
omit [IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z] in
lemma idealModification {A : CommRingCat.{u}} [IsDomain A] [IsNoetherianRing A]
    (I : Ideal A) (hi : I ≠ ⊥) : IsModification (idealBlowup (A := A) I).hom := by
  let J := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom)
  let B := blowup (Spec A) J
  have ho : genericPoint (Spec A) ∉ J.support := by
    change genericPoint (Spec A) ∉ (J.support : Set (Spec A))
    unfold J
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus,
      ← Ideal.coe_comap, Ideal.comap_map_of_bijective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv),genericPoint_eq_bot_of_affine]
    exact fun h => hi (le_bot_iff.mp h)
  have := reducedBlowup J
  have hB : IsIntegral B.left := (blowupIntegral_of_generic (I := J) ho).1
  have := Blowup.universal.2.1 _ J
  exact ⟨inferInstance,hB,proper (projectiveBlowup J),birationalRestrict B.hom J.support.compl ho⟩

open CategoryTheory.Limits
open AdvCommAlg.Gorenstein
open Specs.GeoVolumeTwo.MaximalModel (RationalModel)

def GoodAt (X : Scheme.{u}) (z : X) : Prop :=
  ∃ _ : IsNoetherianRing (X.presheaf.stalk z), LocalGorenstein (X.presheaf.stalk z)

def LocalImprovement (A : CommRingCat.{u}) [IsDomain A] [IsLocalRing A] : Prop :=
  ∃ (T : Scheme.{u}) (b : T ⟶ Spec A) (n : ℕ),
    PointSequence (Spec A) {closedPoint A} true T b n ∧ ∀ t : T, GoodAt T t

/-- The local model at z has been realized as a pullback of the global one. -/
def Realized {W : Scheme.{u}} (g : W ⟶ Z) (z : Z) : Prop :=
  ∃ (T : Scheme.{u}) (b : T ⟶ Spec (Z.presheaf.stalk z)) (j : T ⟶ W),
    IsPullback j b g (Z.fromSpecStalk z) ∧ ∀ t : T, GoodAt T t

open private off chainNormal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps
open private fromSpecStalk_flat isIso_stalkMap_of_flat_preimmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization

omit [IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z] in
lemma Realized.good {W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W] (g : W ⟶ Z)
    (w : W) (hc : IsClosed ({g w} : Set Z)) (h : Realized g (g w)) : GoodAt W w := by
  obtain ⟨T,b,j,sq,good⟩ := h
  obtain ⟨t,ht,_⟩ := (GlobalSteps.fibre (g w) hc sq).2.1 w rfl
  have : Flat j := MorphismProperty.of_isPullback sq.flip (fromSpecStalk_flat Z (g w))
  have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have := isIso_stalkMap_of_flat_preimmersion j t
  obtain ⟨_,hg⟩ := good t
  rw [← ht]
  exact ⟨inferInstance,(localGorenstein_ringEquiv
    (asIso (j.stalkMap t)).commRingCatIsoToRingEquiv).mpr hg⟩

omit [IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z] in
lemma regularOff {W : Scheme.{u}} (g : W ⟶ Z) (U : Z.Opens) [IsIso (g ∣_ U)]
    (w : W) (hw : g w ∈ U) (hr : IsRegularLocalRing (Z.presheaf.stalk (g w))) : GoodAt W w := by
  let x : g ⁻¹ᵁ U := ⟨w,hw⟩
  have h : IsOpenImmersion ((g ⁻¹ᵁ U).ι ≫ g) := by rw [← morphismRestrict_ι]; infer_instance
  have hi : IsIso (((g ⁻¹ᵁ U).ι ≫ g).stalkMap x) := inferInstance
  rw [Scheme.Hom.stalkMap_comp,isIso_comp_right_iff] at hi
  have : IsIso (g.stalkMap w) := hi
  have := IsRegularLocalRing.of_ringEquiv (asIso (g.stalkMap w)).commRingCatIsoToRingEquiv
  exact ⟨inferInstance,regularLocal_gorenstein _⟩

omit [AlgebraicGeometry.IsNoetherian Z] in
lemma assemble (hn : isNormal Z) (S : Set Z) (hc : ∀ z ∈ S, IsClosed ({z} : Set Z))
    (hl : ∀ z ∈ S, LocalImprovement (Z.presheaf.stalk z))
    {D : Set Z} (hd : D.Finite) (sub : D ⊆ S) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Z) (n : ℕ) (C : Set Z),
      PointChain Z S true W g n C ∧ C ⊆ D ∧ IsClosed C ∧ ∀ z ∈ D, Realized g z := by
  induction D,hd using Set.Finite.induction_on with
  | empty =>
    exact ⟨Z,𝟙 _,0,∅,.nil _,Set.Subset.rfl,isClosed_empty,fun _ h => h.elim⟩
  | @insert z D hz hd ih =>
    obtain ⟨Y,f,m,C,c,hcD,hC,old⟩ := ih ((Set.subset_insert _ _).trans sub)
    have hzS := sub (Set.mem_insert z D)
    obtain ⟨T,b,n,sq,good⟩ := hl z hzS
    obtain ⟨W,g,E,d,_,he,cl,⟨j,hj⟩,rest⟩ :=
      GlobalSteps.concatenate hn z (hc z hzS) hzS c hC (fun h => hz (hcD h)) sq
    refine ⟨W,g,m+n,E,d,he.trans (Set.insert_subset_insert hcD),cl,?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact ⟨T,b,j,hj,good⟩
    obtain ⟨T',a,i,hi,good'⟩ := old w hw
    obtain ⟨k,hk⟩ := rest w (by rintro rfl; contradiction) a i hi
    exact ⟨T',a,k,hk,good'⟩

open ContractedInjection
open private genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private map_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

lemma supportedModification (models : HasFiniteSurfaceModels Z) {S : Set Z} (avoid : genericPoint Z ∉ S)
    {W : Scheme.{u}} {g : W ⟶ Z} {b n C}
    (c : PointChain Z S b W g n C) (hb : b = true) : IsModification g := by
  induction c with
  | nil => exact ⟨inferInstance,inferInstance,inferInstance,.refl _⟩
  | ordinary => contradiction
  | @normalized Y f n C prev p hc hp hi ih =>
    have hf := ih rfl
    have := hf.2.1
    have := hf.2.2.1
    have := noeth f
    have := (genericIso f hf.2.2.2).1
    have ne : genericPoint Y ≠ p := by
      rintro rfl
      rw [map_genericPoint f] at hp
      exact avoid hp
    have hm := comp (blow p hc ne) hf
    have := (models _ _ hm).2
    exact comp (ContractedInjection.norm _).1 hm
  | @transport b Y f n C prev W e ih =>
    have hf := ih hb
    have := hf.2.1
    have := IsIntegral.of_isIso e.inv
    exact comp (viaOpen e.hom (𝟙 W)) hf

def ImproveLocal : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → ¬ IsRegularLocalRing A → SurfacePresentation (Spec A) →
    NormalModificationVanishing (Spec A) → LocalImprovement A

theorem improvementOfLocal (hl : ImproveLocal.{u}) :
    Specs.GeoVolumeTwo.CanonicalImprovement.improvement.{u} := by
  intro X _ _ hn hd ps k persist
  obtain ⟨fin,cl,hc⟩ := singularFinite hn hd ps
  have rat : RationalModel X := persist (S := ∅) ⟨_,.nil true⟩
  have loc (z : X) (hz : z ∈ singular X) : LocalImprovement (X.presheaf.stalk z) := by
    have := k z (hc z hz)
    have := (hn z).2
    have d : ringDimension (X.presheaf.stalk z) = 2 := by
      rw [ringDimension,ringKrullDim_stalk_eq_coheight,singularDim hn hd z hz]
      rfl
    exact hl _ d hz (SurfaceModels.localRing X ps z).1 (rat.2 z (hc z hz) d).2.2.2.2
  obtain ⟨W,g,n,C,c,sub,_,real⟩ := assemble hn _ hc loc fin Set.Subset.rfl
  have modif := supportedModification (SurfaceModels.models X ps) (S := singular X)
    (fun h => h (inferInstanceAs (IsRegularLocalRing X.functionField))) c rfl
  have := modif.2.2.1
  have := noeth g
  have iso (U : X.Opens) (h : Disjoint (U : Set X) (singular X)) :=
    off hn c U (h.mono_right sub)
  refine ⟨fin,cl,hc,W,g,n,⟨C,c⟩,⟨modif,(chainNormal hn c rfl).2⟩,iso,persist ⟨C,c⟩,?_⟩
  intro w
  by_cases h : g w ∈ singular X
  · exact Realized.good g w (hc _ h) (real _ h)
  · let U : X.Opens := ⟨_,cl.isOpen_compl⟩
    have := iso U disjoint_compl_left
    exact regularOff g U w h (not_not.mp h)

open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)

theorem dominate : Specs.GeoVolumeTwo.CanonicalImprovement.dominate.{u} := by
  intro A _ _ _ _ hd ps I hi
  let B := idealBlowup (A := A) I
  have hb := idealModification (A := A) I hi
  have : IsIntegral B.left := hb.2.1
  have hn : isNormal (Spec A) := by
    intro x
    have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal)
      x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors
    exact ⟨inferInstance,IsIntegrallyClosed.of_equiv
      (Spec.stalkIso A x).commRingCatIsoToRingEquiv.symm⟩
  have d : schemeDimension (Spec A) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hd
  have ms := SurfaceModels.models _ ps
  obtain ⟨T,b,n,seq,dom⟩ := SURA10.domination B.hom hb hn d ms
  have := (ms _ _ hb).2
  let q := fromNormalization B.left ≫ B.hom
  have hq : IsModification q := comp (ContractedInjection.norm B.left).1 hb
  have sub : Set.MapsTo (𝟙 (Spec A) : Spec A ⟶ Spec A) (isomorphismLocusValue q)ᶜ
      {closedPoint A} := by
    intro x hx
    exact ((specializes_closedPoint x).mem_closed
      ((ExceptionalSet.exceptional q hq hn d).2.1 x hx).1 (Set.mem_singleton _)
        : closedPoint A = x).symm
  have sq : PointSequence (Spec A) {closedPoint A} true T b n := by
    simpa using SURA10.extendSequence (n := 0) ⟨_,.nil true⟩ sub seq
  have avoid : genericPoint (Spec A) ∉ ({closedPoint A} : Set (Spec A)) := by
    rw [← centerSupport A]
    exact genericOutside A hd
  exact ⟨hb,T,b,n,sq,⟨supportedModification ms avoid sq.choose_spec rfl,
    (chainNormal hn sq.choose_spec rfl).2⟩,dom⟩

open private pointIdeal_fromSpecStalk isIso_stalkMap_of_restrict pointIdeal_support
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private exists_basicOpen_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus
open private blowup_isIso_of_cartier from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)

omit [IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z] in
lemma localSquare (z : Z) (hc : IsClosed ({z} : Set Z)) :
    ∃ i, IsPullback i (blowup (Spec (Z.presheaf.stalk z)) (center (Z.presheaf.stalk z))).hom
      (pointBlowup Z z).hom (Z.fromSpecStalk z) := by
  have := fromSpecStalk_flat Z z
  obtain ⟨_,_,_,_,_,_,_,g,h,_⟩ := Blowup.baseChange.1 (pointIdeal Z z) (Z.fromSpecStalk z)
  have p : ∃ i, IsPullback i
      (blowup _ (imageIdeal (pointIdeal Z z) (Z.fromSpecStalk z))).hom
      (pointBlowup Z z).hom (Z.fromSpecStalk z) := ⟨g,h.2⟩
  rw [pointIdeal_fromSpecStalk hc] at p
  exact p

open AdvCommAlg.CohenMacaulay (regularLocal_localization_atPrime)

lemma regularCenter (A : CommRingCat.{u}) [IsRegularLocalRing A] [IsDomain A]
    (hd : ringDimension A = 1 ∨ ringDimension A = 2) :
    ∀ y : (blowup (Spec A) (center A)).left,
      IsRegularLocalRing ((blowup (Spec A) (center A)).left.presheaf.stalk y) := by
  rcases hd with h | h
  · have := (RegDepth.dimensionOne A h).2.mp inferInstance
    obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal (maximalIdeal A)
    have ne : a ≠ 0 := by
      rintro rfl
      have h0 : maximalIdeal A = ⊥ := by simpa using ha
      exact (by decide : (0 : WithBot ℕ∞) ≠ 1)
        ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h0)).symm.trans h)
    have hi : IsIso (blowup (Spec A) (center A)).hom := by
      apply blowup_isIso_of_cartier
      intro x
      refine ⟨⟨⊤,isAffineOpen_top _⟩,trivial,(Scheme.ΓSpecIso A).inv a,?_,?_⟩
      · apply mem_nonZeroDivisors_of_ne_zero
        intro he
        exact ne ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).1
          (he.trans (map_zero (Scheme.ΓSpecIso A).inv.hom).symm))
      · have eq : (center A).ideal ⟨⊤,isAffineOpen_top _⟩ =
            (maximalIdeal A).map (Scheme.ΓSpecIso A).inv.hom :=
          Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _
        change maximalIdeal A = Ideal.span {a} at ha
        rw [eq,ha,Ideal.map_span,Set.image_singleton]
    intro y
    let p := (blowup (Spec A) (center A)).hom
    have : IsRegularLocalRing (Localization.AtPrime (p y).asIdeal) :=
      regularLocal_localization_atPrime A _
    exact IsRegularLocalRing.of_ringEquiv
      (((asIso (p.stalkMap y)).symm ≪≫ Spec.stalkIso A (p y)).symm.commRingCatIsoToRingEquiv)
  · exact (SchemeFoundations.BlowingUpRegularSurfacePoints.localSurface A h).2.2.1

omit [AlgebraicGeometry.IsNoetherian Z] in
lemma regularBlow (hd : schemeDimension Z = 2) (z : Z) (hc : IsClosed ({z} : Set Z))
    (y : (pointBlowup Z z).left)
    (hr : IsRegularLocalRing (Z.presheaf.stalk ((pointBlowup Z z).hom y))) :
    IsRegularLocalRing ((pointBlowup Z z).left.presheaf.stalk y) := by
  by_cases hy : (pointBlowup Z z).hom y = z
  · rw [hy] at hr
    obtain ⟨j,sq⟩ := localSquare z hc
    obtain ⟨t,rfl,_⟩ := (GlobalSteps.fibre z hc sq).2.1 y hy
    have : Flat j := MorphismProperty.of_isPullback sq.flip (fromSpecStalk_flat Z z)
    have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
    have := isIso_stalkMap_of_flat_preimmersion j t
    have d : ringDimension (Z.presheaf.stalk z) = 1 ∨ ringDimension (Z.presheaf.stalk z) = 2 := by
      rw [ringDimension, ringKrullDim_stalk_eq_coheight]
      have le := Order.coheight_le_krullDim z
      rw [orderDim hd] at le
      obtain ⟨n,he,hn⟩ := ENat.le_natCast_iff.mp
        (WithBot.coe_le_coe.mp le : Order.coheight z ≤ (2 : ℕ))
      have hne : n ≠ 0 := by
        rintro rfl
        have ht : (⊤ : Z) ≤ z := (Order.coheight_eq_zero.mp he) le_top
        have eq := ((Scheme.le_iff_specializes.mp ht).antisymm (genericPoint_specializes z)).eq
        have all (x : Z) : x = z := (genericPoint_specializes x).mem_closed hc eq.symm
        have : Subsingleton Z := ⟨fun x y => (all x).trans (all y).symm⟩
        have h : Order.krullDim Z ≤ 0 := Order.krullDim_nonpos_of_subsingleton
        rw [orderDim hd] at h
        exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 0) h
      rw [he]
      obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    have := regularCenter _ d t
    exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap t)).symm.commRingCatIsoToRingEquiv
  · let U := (pointIdeal Z z).support.compl
    have : IsIso ((pointBlowup Z z).hom ∣_ U) := Blowup.universal.2.1 _ _
    have hm : (pointBlowup Z z).hom y ∈ U := by
      change _ ∉ ((pointIdeal Z z).support : Set Z)
      rw [pointIdeal_support hc]
      exact hy
    have := isIso_stalkMap_of_restrict (pointBlowup Z z).hom U y hm
    exact IsRegularLocalRing.of_ringEquiv
      (asIso ((pointBlowup Z z).hom.stalkMap y)).commRingCatIsoToRingEquiv

lemma regularNormalization [IsFinite (fromNormalization Z)] (y : normalization Z)
    (hr : IsRegularLocalRing (Z.presheaf.stalk (fromNormalization Z y))) :
    IsRegularLocalRing ((normalization Z).presheaf.stalk y) := by
  let x := fromNormalization Z y
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h := RegDepth.normal_of_regular (Z.presheaf.stalk x)
    (fun p => regularLocal_localization_atPrime _ p.asIdeal)
  obtain ⟨s,hs,hi⟩ := exists_basicOpen_isIso hU hx
    ⟨inferInstance,(RegDepth.normal_iff_integrallyClosed _).mp h⟩
  have := isIso_stalkMap_of_restrict (fromNormalization Z) _ y hs
  exact IsRegularLocalRing.of_ringEquiv (asIso ((fromNormalization Z).stalkMap y)).commRingCatIsoToRingEquiv

/-- A surjective map to a nonzero torsion-free module descends to
the strict transform. When that transform is a line the map is invertible. -/
lemma freeOfSurjection {B M N : Type u} [CommRing B] [IsDomain B]
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] [Nontrivial N]
    (tf : ∀ b : B, b ≠ 0 → ∀ y : N, b • y = 0 → y = 0)
    (l : (M ⧸ Submodule.torsion B M) ≃ₗ[B] B)
    (f : M →ₗ[B] N) (hf : Function.Surjective f) : Nonempty (N ≃ₗ[B] B) := by
  let T := Submodule.torsion B M
  have h : T ≤ f.ker := by
    intro x hx
    obtain ⟨s,hs⟩ := (Submodule.mem_torsion_iff x).mp hx
    apply tf s.val (nonZeroDivisors.ne_zero s.property)
    rw [← map_smul,show s.val • x = 0 from hs,map_zero]
  let g := T.liftQ f h
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨T.mkQ x,rfl⟩
  let p : B →ₗ[B] N := g.comp l.symm.toLinearMap
  have onto : Function.Surjective p := sur.comp l.symm.surjective
  have inj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro b hb
    by_contra ne
    obtain ⟨y,hy⟩ := exists_ne (0 : N)
    obtain ⟨a,rfl⟩ := onto y
    exact hy (tf b ne _ (by rw [← map_smul,smul_eq_mul,mul_comm,← smul_eq_mul, map_smul,hb,smul_zero]))
  exact ⟨(LinearEquiv.ofBijective p ⟨inj,onto⟩).symm⟩

/-- The image of the semilinear map spans over the target ring. This is
surjectivity after extension of scalars, and composes without choosing
associativity isomorphisms for iterated tensor products. -/
def Generated {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} (f : M →ₛₗ[σ] N) : Prop :=
  Submodule.span S (Set.range f) = ⊤

local instance compTriple {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (σ : R →+* S) (τ : S →+* T) : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩

lemma Generated.comp {R S T M N P : Type u} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module T P]
    {σ : R →+* S} {τ : S →+* T} {f : M →ₛₗ[σ] N} {g : N →ₛₗ[τ] P}
    (hg : Generated g) (hf : Generated f) : Generated (g.comp f : M →ₛₗ[τ.comp σ] P) := by
  let Q := Submodule.span T (Set.range (g.comp f : M →ₛₗ[τ.comp σ] P))
  have h : (⊤ : Submodule S N) ≤ Q.comap g := by
    rw [← show Submodule.span S (Set.range f) = ⊤ from hf]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨x,rfl⟩
  apply top_unique
  rw [← show Submodule.span T (Set.range g) = ⊤ from hg]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact h (Submodule.mem_top (x := y))

lemma Generated.surjective {A B M N : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module A N]
    [IsScalarTower A B N] (f : M →ₗ[A] N)
    (h : Submodule.span B (Set.range f) = ⊤) :
    Function.Surjective (LinearMap.liftBaseChange B f) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact ⟨1 ⊗ₜ[A] x, by rw [LinearMap.liftBaseChange_tmul,one_smul]⟩

abbrev atPoint {A : CommRingCat.{u}} {T : Scheme.{u}} (b : T ⟶ Spec A) (t : T) :=
  ((Scheme.ΓSpecIso A).inv ≫ b.appTop ≫ T.presheaf.germ ⊤ t trivial).hom

def CanonicalImage {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] (I : Ideal A) (σ : A →+* B) : Prop :=
  ∃ (N : ModuleCat.{u} B) (_ : Module.Finite B N),
    AdvCommAlg.Gorenstein.Specs.IsCanonicalModuleValue B N ∧
    (∀ b : B, b ≠ 0 → ∀ y : N, b • y = 0 → y = 0) ∧
    ∃ f : I →ₛₗ[σ] N, Generated f

lemma finishAt {A : CommRingCat.{u}} [IsDomain A] (I : Ideal A) (hi : I ≠ ⊥)
    {T : Scheme.{u}} [IsIntegral T] [AlgebraicGeometry.IsNoetherian T]
    (b : T ⟶ Spec A) [IsDominant b] (dom : Dominates b (idealBlowup (A := A) I).hom)
    (t : T) (gen : CanonicalImage I (atPoint b t)) : GoodAt T t := by
  let B := T.presheaf.stalk t
  let := (atPoint b t).toAlgebra
  obtain ⟨⟨q⟩,⟨e⟩⟩ := strictTransform A I hi T b dom t
  obtain ⟨N,fin,can,tf,f,hf⟩ := gen
  have : Nontrivial N := can.2.1
  let := Module.compHom N (atPoint b t)
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g : I →ₗ[A] N := { f.toAddMonoidHom with map_smul' := fun r x => f.map_smulₛₗ r x }
  have hg : Submodule.span B (Set.range g) = ⊤ := hf
  exact ⟨inferInstance,(canonical_gorenstein_iff B N can).mpr
    (freeOfSurjection tf (q.trans e) _ (Generated.surjective g hg))⟩

/-- Propagation of generators along any normalized sequence over the closed point. -/
def Propagation : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → ¬ IsRegularLocalRing A → SurfacePresentation (Spec A) →
    NormalModificationVanishing (Spec A) →
    ∀ (S : CommRingCat.{u}) [IsRegularLocalRing S] [Algebra S A],
    Function.Surjective (algebraMap S A) → ∀ d : ℕ, ringKrullDim S = (d : WithBot ℕ∞) →
    ∀ (I : Ideal A), (omega S A d 2 ≃ₗ[A] I) →
    ∀ (T : Scheme.{u}) [IsIntegral T] [AlgebraicGeometry.IsNoetherian T]
      (b : T ⟶ Spec A) (n : ℕ), PointSequence (Spec A) {closedPoint A} true T b n →
      ∀ t ∈ singular T, CanonicalImage I (atPoint b t)

theorem localOfPropagation (a11 : Specs.GeoVolumeTwo.SURA11.result.{u})
    (propagate : Propagation.{u}) : ImproveLocal.{u} := by
  intro A _ _ _ _ _ hd sing ps rat
  obtain ⟨_,_,_,_,S,reg,alg,sur,d,_,_,_,_,_,dim,_⟩ := a11 A hd sing ps rat
  obtain ⟨I,hi,⟨e⟩⟩ := canonicalIdeal S A sur (RegDepth.localCM A hd.le) d 2 dim hd
  obtain ⟨_,T,b,n,seq,hb,dom⟩ := dominate A hd ps I hi
  have := hb.1.2.1
  have := hb.1.2.2.1
  have := noeth b
  have := (genericIso b hb.1.2.2.2).1
  refine ⟨T,b,n,seq,?_⟩
  intro t
  by_cases hr : IsRegularLocalRing (T.presheaf.stalk t)
  · exact ⟨inferInstance,regularLocal_gorenstein _⟩
  exact finishAt I hi b dom t (propagate A hd sing ps rat S sur d dim I e T b n seq t hr)

end GeoVolumeTwo.CanonicalImprovement
end

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct nonZeroDivisors
open Specs.GeoVolumeTwo.CanonicalImprovement
open AdvCommAlg.Gorenstein.CanonicalQuotient (omega)
open Specs.SchemeFoundations.BlowupOfIdeal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace GeoVolumeTwo.CanonicalImprovement
open SchemeFoundations.LineBundleSpecs (StalkRing ModuleStalk)
open private moduleStalk moduleStalkAdjunction from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
open private stalkModelIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPerfectCohomologyModel
open SchemeFoundations.CartierRestrictionStalks
open SchemeFoundations.CartierRestrictionStalkSpecs
open AdvCommAlg.Gorenstein

lemma epiStalk {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) [Epi f] (x : X) :
    ∃ g : ModuleStalk M x →ₗ[StalkRing x] ModuleStalk N x, Function.Surjective g := by
  have : (moduleStalk x).IsLeftAdjoint := (moduleStalkAdjunction x).isLeftAdjoint
  let g := (stalkModelIso x M).hom ≫ (moduleStalk x).map f ≫ (stalkModelIso x N).inv
  exact ⟨g.hom,(ModuleCat.epi_iff_surjective g).mp inferInstance⟩

abbrev germRing (A : CommRingCat.{u}) (p : Spec A) :=
  ((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.germ ⊤ p trivial).hom

def germSections {A : CommRingCat.{u}} (M : ModuleCat.{u} A) (p : Spec A) :
    M →ₛₗ[germRing A p] ModuleStalk (tilde M) p where
  toFun v := (tilde M).presheaf.germ ⊤ p trivial ((tilde.isoTop M).hom v)
  map_add' := by intro a b; simp
  map_smul' := by
    intro a v
    rw [map_smul]
    let m : Γ(tilde M,⊤) := (tilde.isoTop M).hom v
    change (tilde M).presheaf.germ ⊤ p trivial (a • m) = _
    rw [Scheme.Modules.smul_Spec_def]
    rw [show (Opens.leTop (⊤ : (Spec A).Opens)).op = 𝟙 _ from rfl,(Spec A).presheaf.map_id]
    exact PresheafOfModules.germ_smul (tilde M).val p ⊤ trivial ((Scheme.ΓSpecIso A).inv a) m

lemma germGenerates {A : CommRingCat.{u}} (M : ModuleCat.{u} A) (p : Spec A) :
    Generated (germSections M p) := by
  let X := Spec A
  let U : X.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let x : U.val := ⟨p,trivial⟩
  let := X.presheaf.algebra_section_stalk x
  let := Module.compHom (ModuleStalk (tilde M) p) (algebraMap Γ(X,U.val) (StalkRing p))
  have := affineStalkModule (tilde M) U x
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨⟨v,s⟩,hs⟩ := IsLocalizedModule.surj (U.property.primeIdealOf x).asIdeal.primeCompl
    (affineStalkGerm (tilde M) U.val x) y
  have := U.property.isLocalization_stalk x
  have unit : IsUnit (algebraMap Γ(X,U.val) (StalkRing p) s.val) :=
    IsLocalization.map_units _ s
  obtain ⟨a,ha⟩ := (ConcreteCategory.bijective_of_isIso (tilde.isoTop M).hom).2 v
  let Q := Submodule.span (StalkRing p) (Set.range (germSections M p))
  have h : algebraMap Γ(X,U.val) (StalkRing p) s.val • y ∈ Q := by
    apply Submodule.subset_span
    refine ⟨a,?_⟩
    change (tilde M).presheaf.germ ⊤ p trivial ((tilde.isoTop M).hom a) = _
    rw [ha]
    exact hs.symm
  exact (Q.smul_mem_iff_of_isUnit unit).mp h

lemma genPull {X Y : Scheme.{u}} (b : X ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent]
    (N : X.Modules) (f : (Scheme.Modules.pullback b).obj M ⟶ N) [Epi f] (x : X) :
    ∃ g : ModuleStalk M (b x) →ₛₗ[(b.stalkMap x).hom] ModuleStalk N x, Generated g := by
  let := (b.stalkMap x).hom.toAlgebra
  obtain ⟨e⟩ := pullbackStalkTensor b M x
  obtain ⟨v,hv⟩ := epiStalk f x
  let K := StalkRing (b x)
  let B := StalkRing x
  let L := ModuleStalk M (b x)
  let q : (B ⊗[K] L) →ₗ[B] ModuleStalk N x := v.comp e.symm.toLinearMap
  let g : L →ₛₗ[(b.stalkMap x).hom] ModuleStalk N x :=
    { toFun := fun m => q (1 ⊗ₜ[K] m)
      map_add' := by intro a c; rw [TensorProduct.tmul_add,map_add]
      map_smul' := by
        intro a m
        rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]
        change q ((algebraMap K B a) ⊗ₜ[K] m) = algebraMap K B a • q (1 ⊗ₜ[K] m)
        rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one] }
  refine ⟨g,top_unique ?_⟩
  intro y hy
  clear hy
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from hv.comp e.symm.surjective) y
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    have eq : q (a ⊗ₜ[K] c) = a • g c := by
      change _ = a • q (1 ⊗ₜ[K] c)
      rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c,rfl⟩)
  | add z w hz hw => rw [map_add]; exact add_mem hz hw

attribute [local instance] compTriple

/-- Pass from the epimorphism on the pullback of an associated sheaf to
generators over the actual ring map from the affine base to the stalk. -/
lemma genAffine {A : CommRingCat.{u}} {X : Scheme.{u}} (b : X ⟶ Spec A)
    (M : ModuleCat.{u} A) (N : X.Modules)
    (f : (Scheme.Modules.pullback b).obj (tilde M) ⟶ N) [Epi f] (x : X) :
    ∃ g : M →ₛₗ[atPoint b x] ModuleStalk N x, Generated g := by
  obtain ⟨g,hg⟩ := genPull b (tilde M) N f x
  have he : atPoint b x = (b.stalkMap x).hom.comp (germRing A (b x)) := by
    unfold atPoint germRing
    rw [← CommRingCat.hom_comp,Category.assoc,Scheme.Hom.germ_stalkMap]
    rfl
  rw [he]
  exact ⟨_,Generated.comp hg (germGenerates M (b x))⟩

open AdvCommAlg.Gorenstein.ConcentratedChangeOfRings
open CategoryTheory.Abelian
open AdvCommAlg.Depth.Iterate (extIsoCongr extIsoCongr_naturality_source)

/-- Transport the canonical module through a ring isomorphism using the
first-argument action on Ext. -/
lemma omegaChange {S R T : Type u} [CommRing S] [CommRing R] [CommRing T]
    [Algebra S R] (e : R ≃+* T) (d n : ℕ) :
    letI := (e.toRingHom.comp (algebraMap S R)).toAlgebra
    ∃ f : omega S R d n →ₛₗ[e.toRingHom] omega S T d n, Function.Bijective f := by
  let := (e.toRingHom.comp (algebraMap S R)).toAlgebra
  let F := ModuleCat.restrictScalars (algebraMap S R)
  let G := ModuleCat.restrictScalars (algebraMap S T)
  let a : F.obj (ModuleCat.of R R) ≃ₗ[S] G.obj (ModuleCat.of T T) :=
    { __ := e.toAddEquiv
      map_smul' := fun s x => map_mul e (algebraMap S R s) x }
  let i := a.toModuleIso
  let j := Iso.refl (ModuleCat.of S S)
  let b := extIsoCongr (R := S) i j (d-n)
  refine ⟨{ toFun := b, map_add' := b.map_add, map_smul' := ?_ },b.bijective⟩
  intro r v
  let g := r • 𝟙 (ModuleCat.of R R)
  let h := e r • 𝟙 (ModuleCat.of T T)
  have he : F.map g ≫ i.hom = i.hom ≫ G.map h := by
    ext x
    exact map_mul e r x
  exact extIsoCongr_naturality_source (R := S) i i j _ _ he (d-n) v

open ContractedInjection
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open RationalSections

variable {A R T : CommRingCat.{u}}
/-- Induction data at a singular descendant. Retain the regular local
presentation to compare canonical modules after a change of stalk. -/
def State (I : Ideal A) (σ : A →+* R) : Prop :=
  NormalModificationVanishing (Spec R) ∧
  ∃ (S : CommRingCat.{u}) (_ : IsRegularLocalRing S) (_ : Algebra S R),
    Function.Surjective (algebraMap S R) ∧
    ∃ d : ℕ, ringKrullDim S = (d : WithBot ℕ∞) ∧
    ∃ f : I →ₛₗ[σ] omega S R d 2, Generated f

lemma genOnto {R S M N : Type u} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] {σ : R →+* S}
    (f : M →ₛₗ[σ] N) (h : Function.Surjective f) : Generated f := by
  unfold Generated
  rw [Set.range_eq_univ.mpr h,Submodule.span_univ]

lemma State.transfer {I : Ideal A} {σ : A →+* R} (s : State (A := A) (R := R) I σ)
    (e : R ≅ T) {τ : A →+* T} (h : e.hom.hom.comp σ = τ) :
    State (A := A) (R := T) I τ := by
  obtain ⟨rat,S,reg,alg,sur,d,hd,f,hf⟩ := s
  subst τ
  let E := e.commRingCatIsoToRingEquiv
  let := (E.toRingHom.comp (algebraMap S R)).toAlgebra
  obtain ⟨g,hg⟩ := omegaChange (S := S) E d 2
  refine ⟨?_,S,reg,this,E.surjective.comp sur,d,hd,_,Generated.comp (genOnto g hg.2) hf⟩
  intro Y p hp
  have : IsIntegral (Spec T) := hp.1.1
  let q := Spec.map e.hom
  have : IsIntegral (Spec R) := IsIntegral.of_isIso q
  exact rat Y (p ≫ q) ⟨comp hp.1 (viaOpen q (𝟙 _)),hp.2⟩

lemma State.image [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] [IsIntegrallyClosed R]
    {I : Ideal A} {σ : A →+* R} (s : State (A := A) (R := R) I σ)
    (h : ringDimension R = 2) : CanonicalImage I σ := by
  obtain ⟨_,S,reg,alg,sur,d,hd,f,hf⟩ := s
  have cm := RegDepth.localCM R h.le
  obtain ⟨fin,hc,_⟩ := (CanonicalCM.properties S R sur cm d 2 hd h).2.2.1
  exact ⟨_,fin,hc,(CanonicalCM.domain S R sur cm d 2 hd h).1,f,hf⟩

lemma atPoint_comp {X Y : Scheme.{u}} (b : Y ⟶ Spec A) (q : X ⟶ Y) (x : X) :
    (q.stalkMap x).hom.comp (atPoint b (q x)) = atPoint (q ≫ b) x := by
  unfold atPoint
  rw [← CommRingCat.hom_comp,Category.assoc,Category.assoc,
    Scheme.Hom.germ_stalkMap,Scheme.Hom.comp_appTop,Category.assoc]
  rfl

lemma atPoint_local {X Y : Scheme.{u}} (b : Y ⟶ Spec A) (y : Y)
    (q : X ⟶ Spec (Y.presheaf.stalk y)) (x : X) :
    (atPoint q x).comp (atPoint b y) = atPoint (q ≫ Y.fromSpecStalk y ≫ b) x := by
  unfold atPoint
  rw [← CommRingCat.hom_comp,Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,Scheme.fromSpecStalk_appTop]
  simp only [Category.assoc]
  change _ = ((Scheme.ΓSpecIso A).inv ≫ b.appTop ≫ Y.presheaf.germ ⊤ y trivial ≫
    (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv ≫
    (Spec (Y.presheaf.stalk y)).presheaf.map (𝟙 _) ≫ q.appTop ≫ X.presheaf.germ ⊤ x trivial).hom
  rw [(Spec (Y.presheaf.stalk y)).presheaf.map_id,Category.id_comp]

lemma normalSpec (A : CommRingCat.{u}) [IsDomain A] [IsIntegrallyClosed A] : isNormal (Spec A) := by
  intro x
  have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal)
    x.asIdeal.primeCompl x.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨inferInstance,IsIntegrallyClosed.of_equiv
    (Spec.stalkIso A x).commRingCatIsoToRingEquiv.symm⟩

lemma closedHeight (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] (hd : ringDimension A = 2) :
    @Order.coheight (Spec A) _ (closedPoint A) = 2 := by
  have h := (stalkClosedPointIso A).commRingCatIsoToRingEquiv.ringKrullDim.trans hd
  rw [ringKrullDim_stalk_eq_coheight] at h
  exact WithBot.coe_eq_coe.mp h

open private residueFieldMap_finite_of_closedPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup

lemma closedField [IsLocalRing A] [IsAlgClosed (ResidueField A)] {X : Scheme.{u}}
    (b : X ⟶ Spec A) [IsProper b] (x : X) (hx : IsClosed ({x} : Set X)) :
    IsAlgClosed (ResidueField (X.presheaf.stalk x)) := by
  have hc : IsClosed ({b x} : Set (Spec A)) := by simpa using b.isClosedMap _ hx
  have h : b x = closedPoint A := ((specializes_closedPoint (b x)).mem_closed hc rfl).symm
  have : IsAlgClosed ((Spec A).residueField (b x)) := by
    rw [h]
    exact IsAlgClosed.of_ringEquiv _ _ (ResidueField.mapEquiv
      (stalkClosedPointIso A).symm.commRingCatIsoToRingEquiv)
  have hf := residueFieldMap_finite_of_closedPoint b x hx
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective (b.residueFieldMap x).hom
    (IsAlgClosed.ringHom_bijective_of_isIntegral _ hf.to_isIntegral))

lemma initState [IsLocalRing A] {I : Ideal A} (rat : NormalModificationVanishing (Spec A))
    (S : CommRingCat.{u}) [IsRegularLocalRing S] [Algebra S A] (sur : Function.Surjective (algebraMap S A))
    (d : ℕ) (hd : ringKrullDim S = (d : WithBot ℕ∞)) (e : omega S A d 2 ≃ₗ[A] I) :
    State (A := A) (R := (Spec A).presheaf.stalk (closedPoint A))
      I (atPoint (𝟙 (Spec A)) (closedPoint A)) := by
  have s : State (A := A) (R := A) I (RingHom.id A) :=
    ⟨rat,S,inferInstance,inferInstance,sur,d,hd,e.symm.toLinearMap,genOnto _ e.symm.surjective⟩
  apply s.transfer (stalkClosedPointIso A).symm
  unfold atPoint
  rw [Scheme.Hom.id_appTop,Category.id_comp,← ΓSpecIso_hom_stalkClosedPointIso_inv,
      Iso.inv_hom_id_assoc]
  rfl

lemma stateComp {X Y : Scheme.{u}} {I : Ideal A} (b : Y ⟶ Spec A) (q : X ⟶ Y)
    (x : X) [IsIso (q.stalkMap x)] (s : State (A := A) (R := Y.presheaf.stalk (q x)) I (atPoint b (q x))) :
    State (A := A) (R := X.presheaf.stalk x) I (atPoint (q ≫ b) x) :=
  s.transfer (asIso (q.stalkMap x)) (atPoint_comp b q x)

lemma descendLocal {X Y Z : Scheme.{u}} {I : Ideal A} (b : Y ⟶ Spec A) (z : Y)
    (p : X ⟶ Y) (q : Z ⟶ Spec (Y.presheaf.stalk z)) (j : Z ⟶ X)
    (sq : IsPullback j q p (Y.fromSpecStalk z)) (t : Z) [IsIso (j.stalkMap t)]
    (s : State (A := A) (R := Z.presheaf.stalk t) I ((atPoint q t).comp (atPoint b z))) :
    State (A := A) (R := X.presheaf.stalk (j t)) I (atPoint (p ≫ b) (j t)) := by
  rw [atPoint_local, ← Category.assoc,← sq.w,Category.assoc,← atPoint_comp] at s
  apply s.transfer (asIso (j.stalkMap t)).symm
  rw [← RingHom.comp_assoc,← CommRingCat.hom_comp]
  simp

lemma genPost {R S M N P : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    {σ : R →+* S} {f : M →ₛₗ[σ] N} (h : Generated f) (e : N ≃ₗ[S] P) :
    ∃ g : M →ₛₗ[σ] P, Generated g := by
  let g : M →ₛₗ[σ] P := { toFun := fun m => e (f m), map_add' := by simp, map_smul' := by simp }
  refine ⟨g,top_unique ?_⟩
  let Q := Submodule.span S (Set.range g)
  have hh : (⊤ : Submodule S N) ≤ Q.comap e.toLinearMap := by
    rw [← show Submodule.span S (Set.range f) = ⊤ from h]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact Submodule.subset_span ⟨m,rfl⟩
  intro p _
  obtain ⟨n,rfl⟩ := e.surjective p
  exact hh (Submodule.mem_top (x := n))

open ExceptionalDual (B)
/-- Apply SUR-A11 over the local center. Compare both choices of canonical
module by uniqueness before composing the maps on generators. -/
lemma localAdvance (a11 : Specs.GeoVolumeTwo.SURA11.result.{u})
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsAlgClosed (ResidueField R)] (ps : SurfacePresentation (Spec R))
    (hd : ringDimension R = 2) (sing : ¬ IsRegularLocalRing R)
    {I : Ideal A} {σ : A →+* R} (s : State (A := A) (R := R) I σ)
    (x : (B R).left) (hx : (B R).hom x = closedPoint R)
    (hs : x ∈ singular (B R).left) :
    ((B R).left.IsNormalAt x) ∧
    State (A := A) (R := (B R).left.presheaf.stalk x) I ((atPoint (B R).hom x).comp σ) := by
  obtain ⟨hb,rat,_,_,S,hS,a,sur,d,n,M,i,W,D,dim,_,_,cw,_,ev,_⟩ := a11 R hd sing ps s.1
  have := hb.1.2.1
  have := hb.1.2.2.1
  have := noeth (B R).hom
  have dimB := ValuationDrop.dimModel _ hb.1 (SurfaceModels.models _ ps)
    (closedPoint R) (closedHeight R hd)
  have cl := (singularFinite hb.2 dimB (SurfaceModels.modification _ hb.1 ps).1).2.2 x hs
  have dx : ringDimension ((B R).left.presheaf.stalk x) = 2 := by
    rw [ringDimension,ringKrullDim_stalk_eq_coheight,singularDim hb.2 dimB x hs]
    rfl
  have ci := cw.1
  obtain ⟨reg,dimx,noethX,fin,can⟩ := cw.2.2.2 x
  let U := StalkRing (i x)
  let V := StalkRing x
  let c := n+d-2
  let := (i.stalkMap x).hom.toAlgebra
  have hu : Function.Surjective (algebraMap U V) := i.stalkMap_surjective x
  have du : ringKrullDim U = (↑(2+c) : WithBot ℕ∞) := by
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact dimx.trans (congrArg (fun a : WithBot ℕ∞ => a + c) dx)
  have hv : ringKrullDim V = (↑(2 : ℕ) : WithBot ℕ∞) := dx
  obtain ⟨hf,hcan,_⟩ := (CanonicalCM.properties U V hu can.1 (2+c) 2 du hv).2.2.1
  obtain ⟨e⟩ := canonical_unique V (ModuleStalk W x) (omega U V (2+c) 2) can hcan
  refine ⟨hb.2 x,rat x hx cl,U,reg,this,hu,2+c,du,?_⟩
  obtain ⟨_,S',_,_,sur',d',dim',f,hf'⟩ := s
  obtain ⟨e'⟩ := (CanonicalCM.properties S' R sur' (RegDepth.localCM R hd.le)
    d' 2 dim' hd).2.2.2.2.2 S sur d dim
  obtain ⟨g,hg⟩ := genPost hf' e'
  obtain ⟨iso,epi⟩ := ev
  obtain ⟨j,hj⟩ := @genAffine _ _ (B R).hom (omega S R d 2) W
    (((Scheme.Modules.pullbackPushforwardAdjunction (B R).hom).homEquiv _ W).symm iso.hom) epi x
  exact genPost (Generated.comp hj hg) e

open private fromSpecStalk_flat isIso_stalkMap_of_flat_preimmersion
  isIso_stalkMap_of_restrict pointIdeal_support
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private exists_basicOpen_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open Specs.SchemeFoundations.IntegralSchemeNormalization

/-- Over the center, localize the blowup square. Away from it use the
isomorphism on stalks. Regular ancestors cannot give singular successors. -/
lemma blowState (a11 : Specs.GeoVolumeTwo.SURA11.result.{u})
    [IsLocalRing A] [IsAlgClosed (ResidueField A)] {Y : Scheme.{u}} [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian Y] (b : Y ⟶ Spec A) [IsProper b]
    (hn : isNormal Y) (hd : schemeDimension Y = 2) (ps : SurfacePresentation Y)
    {I : Ideal A}
    (ih : ∀ y ∈ singular Y, State (A := A) (R := Y.presheaf.stalk y) I (atPoint b y))
    (z : Y) (hc : IsClosed ({z} : Set Y))
    [IsIntegral (pointBlowup Y z).left] (x : (pointBlowup Y z).left) (hs : x ∈ singular (pointBlowup Y z).left) :
    (pointBlowup Y z).left.IsNormalAt x ∧
    State (A := A) (R := (pointBlowup Y z).left.presheaf.stalk x)
      I (atPoint ((pointBlowup Y z).hom ≫ b) x) := by
  let p := (pointBlowup Y z).hom
  have h : p x ∈ singular Y := fun hr => hs (regularBlow hd z hc x hr)
  by_cases hx : p x = z
  · rw [hx] at h
    obtain ⟨j,sq⟩ := localSquare z hc
    obtain ⟨t,rfl,ht⟩ := Scheme.exists_preimage_of_isPullback sq x
      (closedPoint (Y.presheaf.stalk z)) (hx.trans Scheme.fromSpecStalk_closedPoint.symm)
    have : Flat j := MorphismProperty.of_isPullback sq.flip (fromSpecStalk_flat Y z)
    have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
    have := isIso_stalkMap_of_flat_preimmersion j t
    let e := (asIso (j.stalkMap t)).symm.commRingCatIsoToRingEquiv
    have ht' : t ∈ singular (B (Y.presheaf.stalk z)).left := by
      intro r
      exact hs (IsRegularLocalRing.of_ringEquiv e)
    have := (hn z).2
    have := closedField b z hc
    have d : ringDimension (Y.presheaf.stalk z) = 2 := by
      rw [ringDimension,ringKrullDim_stalk_eq_coheight,singularDim hn hd z h]
      rfl
    obtain ⟨⟨dom,ic⟩,s⟩ := localAdvance a11 (SurfaceModels.localRing Y ps z).1 d h (ih z h) t ht ht'
    exact ⟨⟨inferInstance,IsIntegrallyClosed.of_equiv e⟩,descendLocal b z p _ j sq t s⟩
  · let U := (pointIdeal Y z).support.compl
    have : IsIso (p ∣_ U) := Blowup.universal.2.1 _ _
    have hm : p x ∈ U := by
      change p x ∉ ((pointIdeal Y z).support : Set Y)
      rw [pointIdeal_support hc]
      exact hx
    have := isIso_stalkMap_of_restrict p U x hm
    let e := (asIso (p.stalkMap x)).commRingCatIsoToRingEquiv
    have := (hn (p x)).2
    exact ⟨⟨inferInstance,IsIntegrallyClosed.of_equiv e⟩,stateComp b p x (ih _ h)⟩

/-- The blowup is normal at every singular image by the preceding step,
so finite normalization induces an isomorphism there. -/
lemma normState {Y : Scheme.{u}} [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]
    [IsFinite (fromNormalization Y)] (b : Y ⟶ Spec A) {I : Ideal A}
    (ih : ∀ y ∈ singular Y, Y.IsNormalAt y ∧
      State (A := A) (R := Y.presheaf.stalk y) I (atPoint b y))
    (x : normalization Y) (hs : x ∈ singular (normalization Y)) :
    State (A := A) (R := (normalization Y).presheaf.stalk x)
      I (atPoint (fromNormalization Y ≫ b) x) := by
  let y := fromNormalization Y x
  obtain ⟨hn,s⟩ := ih y (fun hr => hs (regularNormalization x hr))
  obtain ⟨_,⟨U,hU,rfl⟩,hy,_⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  obtain ⟨a,ha,hi⟩ := exists_basicOpen_isIso hU hy hn
  have := isIso_stalkMap_of_restrict (fromNormalization Y) _ x ha
  exact stateComp b _ x s

open private chainNormal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps
open private genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private map_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

lemma propagateChain (a11 : Specs.GeoVolumeTwo.SURA11.result.{u})
    [IsNoetherianRing A] [IsLocalRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsAlgClosed (ResidueField A)] (hd : ringDimension A = 2)
    (ps : SurfacePresentation (Spec A)) {I : Ideal A}
    (base : State (A := A) (R := (Spec A).presheaf.stalk (closedPoint A)) I
      (atPoint (𝟙 (Spec A)) (closedPoint A)))
    {Y : Scheme.{u}} {b : Y ⟶ Spec A} {n C flag}
    (chain : PointChain (Spec A) {closedPoint A} flag Y b n C) (hflag : flag = true) :
    ∀ y ∈ singular Y, State (A := A) (R := Y.presheaf.stalk y) I (atPoint b y) := by
  have ms := SurfaceModels.models _ ps
  have hn := normalSpec A
  have hc := closedHeight A hd
  have avoid : genericPoint (Spec A) ∉ ({closedPoint A} : Set (Spec A)) := by
    rw [← centerSupport A]
    exact genericOutside A hd
  induction chain with
  | nil =>
    intro y hy
    have d : schemeDimension (Spec A) = 2 :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hd
    have cl := (singularFinite hn d ps).2.2 y hy
    have h : closedPoint A = y := (specializes_closedPoint y).mem_closed cl rfl
    subst y
    exact base
  | ordinary => contradiction
  | @transport flag Y b n C prev W e ih =>
    intro w hw
    have h : e.hom w ∈ singular Y := by
      intro reg
      exact hw (IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap w)).commRingCatIsoToRingEquiv)
    exact stateComp b e.hom w (ih hflag _ h)
  | @normalized Y b n C prev z cl hz hint ih =>
    have hb := supportedModification ms avoid prev rfl
    have := hb.2.1
    have := hb.2.2.1
    have := noeth b
    have := (genericIso b hb.2.2.2).1
    have ne : genericPoint Y ≠ z := by
      rintro rfl
      rw [map_genericPoint b] at hz
      exact avoid hz
    have hp := blow z cl ne
    have := hp.2.2.1
    have := noeth (pointBlowup Y z).hom
    have := (ms _ _ (comp hp hb)).2
    have dy := ValuationDrop.dimModel b hb ms (closedPoint A) hc
    have ny := (chainNormal hn prev rfl).2
    exact normState _ (blowState a11 b ny dy (SurfaceModels.modification _ hb ps).1
      (ih rfl) z cl)

theorem propagation (a11 : Specs.GeoVolumeTwo.SURA11.result.{u}) : Propagation.{u} := by
  intro A _ _ _ _ _ hd _ ps rat S _ _ sur d dim I e T _ _ b n seq t ht
  have base := initState (A := A) rat S sur d dim e
  have st := propagateChain a11 hd ps base seq.choose_spec rfl t ht
  have avoid : genericPoint (Spec A) ∉ ({closedPoint A} : Set (Spec A)) := by
    rw [← centerSupport A]
    exact genericOutside A hd
  have ms := SurfaceModels.models _ ps
  have hb := supportedModification ms avoid seq.choose_spec rfl
  have dt := ValuationDrop.dimModel b hb ms (closedPoint A) (closedHeight A hd)
  have hn := (chainNormal (normalSpec A) seq.choose_spec rfl).2
  have := (hn t).2
  apply st.image
  rw [ringDimension,ringKrullDim_stalk_eq_coheight,singularDim hn dt t ht]
  rfl

theorem improvement : Specs.GeoVolumeTwo.CanonicalImprovement.improvement.{u} :=
  improvementOfLocal (localOfPropagation SURA11.result (propagation SURA11.result))

end GeoVolumeTwo.CanonicalImprovement
end
