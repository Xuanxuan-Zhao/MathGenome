import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLocSys
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Data.Nat.Factorization.Induction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCurveStrata
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBasis
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStalk

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open scoped ZeroObject
universe u
noncomputable section
namespace GeoVolumeTwo.EtaCurveStrata
set_option maxHeartbeats 1000000
variable {X : Scheme.{u}} {F G : AbSheaf X}

theorem directedImages (F : AbSheaf X) : DirectedOn (· ≤ ·) (cyclicImages F) := by
  rintro _ ⟨A,hA,a,rfl⟩ _ ⟨B,hB,b,rfl⟩
  refine ⟨_, ⟨_, .add hA hB, coprod.desc a b, rfl⟩, ?_, ?_⟩
  · simpa using imageSubobject_comp_le (coprod.inl : A ⟶ A ⨿ B) (coprod.desc a b)
  · simpa using imageSubobject_comp_le (coprod.inr : B ⟶ A ⨿ B) (coprod.desc a b)

theorem onKernel (f g : F ⟶ G)
    (h : ∀ S ∈ cyclicImages F, S.arrow ≫ f = S.arrow ≫ g)
    (n : ℕ) (hn : 0 < n) :
    kernel.ι (n • 𝟙 F) ≫ f = kernel.ι (n • 𝟙 F) ≫ g := by
  apply EtaBasis.generatorsAb
  intro U a
  let V := (Scheme.AffineEtale.Spec X).obj U
  have ha : (n • 𝟙 (freeAb V)) ≫ (a ≫ kernel.ι (n • 𝟙 F)) = 0 := by
    have he := kernel.condition (n • 𝟙 F)
    rw [Preadditive.comp_nsmul, Category.comp_id] at he
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul, he, comp_zero]
  let b : cyclicAb V n ⟶ F := cokernel.desc _ _ ha
  have hb := h (imageSubobject b) ⟨_, .single U n hn, b, rfl⟩
  have hc := congrArg (fun t => factorThruImageSubobject b ≫ t) hb
  change factorThruImageSubobject b ≫ _ = factorThruImageSubobject b ≫ _ at hc
  rw [← Category.assoc, ← Category.assoc, imageSubobject_arrow_comp] at hc
  have e : cokernel.π (n • 𝟙 (freeAb V)) ≫ b = a ≫ kernel.ι (n • 𝟙 F) := cokernel.π_desc _ _ ha
  rw [← Category.assoc, ← Category.assoc, ← e, Category.assoc, Category.assoc]
  exact congrArg (fun t => cokernel.π (n • 𝟙 (freeAb V)) ≫ t) hc

theorem onStalk (ht : torsionAb F) (f g : F ⟶ G)
    (h : ∀ S ∈ cyclicImages F, S.arrow ≫ f = S.arrow ≫ g)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω) :
    (stalkAb s).map f = (stalkAb s).map g := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨n,hn,hx⟩ := ht Ω s x
  have he := ((ShortComplex.kernelSequence_exact (n • 𝟙 F)).map (stalkAb s))
  have : (stalkAb s).Additive := (stalkAb s).additive_of_preserves_binary_products
  have hk : x ∈ ((stalkAb s).map (n • 𝟙 F)).hom.ker := by
    rw [Functor.map_nsmul, (stalkAb s).map_id]
    change n • x = 0
    exact hx
  obtain ⟨y,hy⟩ := ShortComplex.ab_exact_iff_ker_le_range.mp he hk
  change (stalkAb s).map (kernel.ι (n • 𝟙 F)) y = x at hy
  rw [← hy]
  have hp := congrArg (stalkAb s).map (onKernel f g h n hn)
  rw [Functor.map_comp, Functor.map_comp] at hp
  exact ConcreteCategory.congr_hom hp y

theorem filteredUnion : Specs.GeoVolumeTwo.EtaCurveStrata.filteredUnion.{u} := by
  intro k _ _ X p _ hd F ht
  refine ⟨⟨_, _, .empty, 0, rfl⟩, directedImages F, ?_⟩
  intro G f g h
  have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms (AddCommGrpCat.{u})
  apply hc.jointlyFaithful.map_injective
  rintro ⟨_, ⟨i⟩⟩
  exact onStalk ht f g h _ _

lemma kill_comp {n : ℕ} (h : n • 𝟙 F = 0) (a : F ⟶ G) : n • a = 0 := by
  rw [← Category.id_comp a, ← Preadditive.nsmul_comp, h, zero_comp]

theorem boundedSum (h : CyclicSum X F) : boundedAb F := by
  induction h with
  | empty => exact ⟨1, Nat.one_pos, (isZero_zero _).eq_of_src _ _⟩
  | single U n hn =>
    refine ⟨n, hn, ?_⟩
    unfold cyclicAb
    apply (cancel_epi (cokernel.π _)).mp
    rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero]
    have e := cokernel.condition (n • 𝟙 (freeAb ((Scheme.AffineEtale.Spec X).obj U)))
    rwa [Preadditive.nsmul_comp, Category.id_comp] at e
  | add _ _ ha hb =>
    obtain ⟨m,hm,ea⟩ := ha
    obtain ⟨n,hn,eb⟩ := hb
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    apply coprod.hom_ext
    · rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, Nat.mul_comm, mul_smul,
        kill_comp ea, smul_zero]
    · rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, mul_smul, kill_comp eb, smul_zero]

theorem boundedImage (h : CyclicSum X F) (f : F ⟶ G) :
    boundedAb (imageSubobject f : AbSheaf X) := by
  obtain ⟨n,hn,e⟩ := boundedSum h
  refine ⟨n,hn,(cancel_epi (factorThruImageSubobject f)).mp ?_⟩
  rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, kill_comp e]

/-- Both the kernel of multiplication by a prime and its image embed into the
original sheaf. Thus it suffices to handle prime-torsion subobjects. -/
theorem primeInduction (F : AbSheaf X) (hb : boundedAb F)
    (P : AbSheaf X → Prop)
    (ext : ∀ S : ShortComplex (AbSheaf X), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (base : ∀ (A : AbSheaf X) (i : A ⟶ F) [Mono i] (l : ℕ),
      l.Prime → l • 𝟙 A = 0 → P A) : P F := by
  obtain ⟨n,hn,he⟩ := hb
  suffices ∀ (m : ℕ), 0 < m → ∀ (A : AbSheaf X) (i : A ⟶ F) [Mono i],
      m • 𝟙 A = 0 → P A from this n hn F (𝟙 F) he
  apply induction_on_primes
  · intro h
    exact (lt_irrefl _ h).elim
  · intro _ A i hi e
    rw [one_smul] at e
    exact base A i 2 Nat.prime_two (by rw [e, smul_zero])
  intro l m hl ih h A i hi e
  let a := l • 𝟙 A
  let q := factorThruImage a
  have fac : q ≫ image.ι a = l • 𝟙 A := image.fac a
  have hk : l • 𝟙 (kernel q) = 0 := by
    apply (cancel_mono (kernel.ι q)).mp
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp]
    have w : kernel.ι q ≫ (l • 𝟙 A) = 0 := by
      rw [← fac, ← Category.assoc, kernel.condition, zero_comp]
    rwa [Preadditive.comp_nsmul, Category.comp_id] at w
  have hj : m • 𝟙 (image a) = 0 := by
    apply (cancel_epi q).mp
    apply (cancel_mono (image.ι a)).mp
    rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp,
      fac, comp_zero, zero_comp, ← mul_smul, Nat.mul_comm, e]
  refine ext (ShortComplex.kernelSequence q) ?_ (@base (kernel q) (kernel.ι q ≫ i) (mono_comp _ _) l hl hk)
    (@ih (Nat.pos_of_mul_pos_left h) (image a) (image.ι a ≫ i) (mono_comp _ _) hj)
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact q)
    (inferInstanceAs (Mono (kernel.ι q))) (inferInstanceAs (Epi q))

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω)
theorem finiteGeometricFiber (V : X.Etale) [QuasiCompact V.hom] :
    Finite ((Scheme.pointSmallEtale s).fiber.obj V) := by
  let p := pullback.snd V.hom s
  classical
  have : Etale p := by unfold p; infer_instance
  have : QuasiCompact p := by unfold p; infer_instance
  have : LocallyQuasiFinite p := by
    constructor
    intro U hU V hV e
    have he := p.etale_appLE hU hV e
    algebraize [(p.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  have : Finite ↥(pullback V.hom s : Scheme.{u}) :=
    Set.finite_univ_iff.mp ((p.finite_preimage_singleton default).subset
      fun z _ => Subsingleton.elim (p z) default)
  let lift (t : (Scheme.pointSmallEtale s).fiber.obj V) :=
    pullback.lift t.left (𝟙 _) (show t.left ≫ V.hom = 𝟙 _ ≫ s from
      (Over.w t).trans (Category.id_comp _).symm)
  have w (t) : lift t ≫ p = 𝟙 _ := pullback.lift_snd ..
  have ho (t) : IsOpenImmersion (lift t) := by
    have : Etale (lift t ≫ p) := by rw [w]; infer_instance
    have := Etale.of_comp (lift t) p
    have : Mono (lift t) := mono_of_mono_fac (w t)
    exact IsOpenImmersion.of_flat_of_mono _
  refine Finite.of_injective (fun t => Set.range (lift t)) ?_
  intro t u h
  have e := IsOpenImmersion.isoOfRangeEq_hom_fac (lift t) (lift u) h
  have r := congrArg (· ≫ p) e
  rw [Category.assoc, w, w, Category.comp_id] at r
  rw [r, Category.id_comp] at e
  apply Over.OverMorphism.ext
  have a (z) : lift z ≫ pullback.fst V.hom s = z.left := pullback.lift_fst ..
  exact (a t).symm.trans ((congrArg (· ≫ pullback.fst V.hom s) e.symm).trans (a u))

lemma boundedStalk (hb : boundedAb F) : IsAddTorsion ((stalkAb s).obj F) := by
  obtain ⟨n,hn,he⟩ := hb
  have : (stalkAb s).Additive := (stalkAb s).additive_of_preserves_binary_products
  have h := congrArg (stalkAb s).map he
  rw [Functor.map_nsmul, (stalkAb s).map_id, Functor.map_zero] at h
  intro x
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,ConcreteCategory.congr_hom h x⟩

theorem finiteSumStalk [QuasiSeparatedSpace X] (h : CyclicSum X F) :
    Finite ((stalkAb s).obj F) := by
  induction h with
  | empty =>
    have : Subsingleton ((stalkAb s).obj 0) :=
      AddCommGrpCat.isZero_iff_subsingleton.mp ((stalkAb s).map_isZero (isZero_zero _))
    infer_instance
  | single U n hn =>
    let V := (Scheme.AffineEtale.Spec X).obj U
    have : IsAffine V.left := by change IsAffine (Spec U.left.unop); infer_instance
    have : CompactSpace V.left := inferInstance
    have : QuasiCompact V.hom := quasiCompact_of_compactSpace (X := V.left) (Y := X) V.hom
    have := finiteGeometricFiber s V
    obtain ⟨e⟩ := EtaStalk.freeAbFiber X Ω s V
    let q := e.inv ≫ (stalkAb s).map (cokernel.π (n • 𝟙 (freeAb V)))
    have : Epi q := epi_comp _ _
    have fg : AddGroup.FG ((stalkAb s).obj (cyclicAb V n)) := by
      have : AddGroup.FG ((AddCommGrpCat.free).obj ((Scheme.pointSmallEtale s).fiber.obj V)) := by
        change AddGroup.FG (FreeAbelianGroup _)
        infer_instance
      exact AddGroup.fg_of_surjective (f := q.hom) ((AddCommGrpCat.epi_iff_surjective q).mp ‹_›)
    exact AddCommGroup.finite_of_fg_isAddTorsion _ (boundedStalk s (boundedSum (.single U n hn)))
  | @add A B _ _ ha hb =>
    let e := (PreservesColimitPair.iso (stalkAb s) A B).symm ≪≫
      (biprod.isoCoprod _ _).symm ≪≫ AddCommGrpCat.biprodIsoProd _ _
    exact Finite.of_injective e.hom ((AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance)

lemma finiteStalkSubobject (i : F ⟶ G) [Mono i] (h : Finite ((stalkAb s).obj G)) :
    Finite ((stalkAb s).obj F) :=
  Finite.of_injective ((stalkAb s).map i)
    ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)

lemma finiteStalkQuotient (q : F ⟶ G) [Epi q] (h : Finite ((stalkAb s).obj F)) :
    Finite ((stalkAb s).obj G) :=
  Finite.of_surjective ((stalkAb s).map q)
    ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance)

theorem finiteStalks [QuasiSeparatedSpace X] (h : CyclicSum X F) (f : F ⟶ G) :
    Finite ((stalkAb s).obj (kernel f)) ∧
    Finite ((stalkAb s).obj (imageSubobject f : AbSheaf X)) :=
  ⟨finiteStalkSubobject s (kernel.ι f) (finiteSumStalk s h),
    finiteStalkQuotient s (factorThruImageSubobject f) (finiteSumStalk s h)⟩

section Open
variable {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
abbrev inclusion (F : AbSheaf X) :=
  (EtaImages.shriekAdj AddCommGrpCat j).counit.app F

lemma outside (L : AbSheaf U) (h : IsEmpty (Lifts j s)) :
    IsZero ((stalkAb s).obj ((shriek AddCommGrpCat j).obj L)) := by
  let e := EtaImages.shriekFiber AddCommGrpCat j s
  have hz : IsZero (∐ fun t : Lifts j s => stalkAb t.val) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro t
    exact (h.false t).elim
  exact (hz.of_iso e).obj L

lemma finiteIso {A B : AddCommGrpCat.{u}} (e : A ≅ B) (f : A ⟶ B)
    [Epi f] (hf : Finite B) : IsIso f := by
  have he : Function.Surjective (e.inv ≫ f) :=
    (AddCommGrpCat.epi_iff_surjective _).mp (epi_comp _ _)
  have : Mono (e.inv ≫ f) :=
    (AddCommGrpCat.mono_iff_injective _).mpr (Finite.injective_iff_surjective.mpr he)
  have : Mono f := by
    have := mono_comp e.hom (e.inv ≫ f)
    simpa using this
  exact isIso_of_mono_of_epi f

lemma inside (F : AbSheaf X) (t : Point U Ω)
    (h : Finite ((stalkAb (t ≫ j)).obj F)) :
    IsIso ((stalkAb (t ≫ j)).map (inclusion j F)) := by
  let : Unique (Lifts j (t ≫ j)) :=
    ⟨⟨⟨t,rfl⟩⟩, fun x => Subtype.ext ((cancel_mono j).mp x.property)⟩
  let e := (EtaImages.shriekFiber AddCommGrpCat j (t ≫ j)) ≪≫
    coproductUniqueIso (fun a : Lifts j (t ≫ j) => stalkAb a.val)
  let d := EtaImages.inverseFiber AddCommGrpCat j t
  let a := EtaImages.shriekAdj AddCommGrpCat j
  have ep : Epi ((inverseImage AddCommGrpCat j).map (inclusion j F)) :=
    epi_of_epi_fac (a.right_triangle_components F)
  have ep' : Epi ((stalkAb (t ≫ j)).map (inclusion j F)) := by
    rw [← NatIso.naturality_1 d]
    have he : Epi ((stalkAb t).map ((inverseImage AddCommGrpCat.{u} j).map (inclusion j F))) := inferInstance
    have he' : Epi ((EtaImages.inverseImage AddCommGrpCat.{u} j ⋙ (Scheme.pointSmallEtale t).sheafFiber).map (inclusion j F)) := he
    exact epi_comp _ _
  exact finiteIso ((e.app _) ≪≫ d.app F) _ h

def FiniteStalks (F : AbSheaf X) : Prop :=
  ∀ (K : Type u) [Field K] [IsSepClosed K] (t : Point X K), Finite ((stalkAb t).obj F)

lemma insideRange (hF : FiniteStalks F) (h : Set.range s ⊆ Set.range j) :
    IsIso ((stalkAb s).map (inclusion j F)) := by
  generalize he : s = z at *
  rw [← IsOpenImmersion.lift_fac j z h]
  exact inside j F _ (hF _ _)

lemma inclusionMonoStalk (hF : FiniteStalks F) :
    Mono ((stalkAb s).map (inclusion j F)) := by
  by_cases h : Set.range s ⊆ Set.range j
  · have := insideRange s j hF h
    infer_instance
  have he : IsEmpty (Lifts j s) := ⟨fun t => h (by
    rw [← t.property]
    exact fun _ ⟨x,hx⟩ => ⟨t.val x,hx⟩)⟩
  exact ⟨fun _ _ _ => (outside s j _ he).eq_of_tgt _ _⟩

lemma inclusionMono (hF : FiniteStalks F) : Mono (inclusion j F) := by
  have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms (AddCommGrpCat.{u})
  refine (hc.jointlyFaithful.jointlyReflectMonomorphisms.mono_iff _).mpr ?_
  rintro ⟨_, ⟨i⟩⟩
  exact inclusionMonoStalk _ j hF

lemma quotientVanishes (hF : FiniteStalks F) (h : Set.range s ⊆ Set.range j) :
    IsZero ((stalkAb s).obj (cokernel (inclusion j F))) := by
  have := insideRange s j hF h
  apply IsZero.of_epi_eq_zero ((stalkAb s).map (cokernel.π (inclusion j F)))
  apply (cancel_epi ((stalkAb s).map (inclusion j F))).mp
  rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]

lemma quotientSupport (hF : FiniteStalks F) (hc : (Set.range j)ᶜ.Finite) :
    finitePointSupport (cokernel (inclusion j F)) := by
  refine ⟨_,hc,j.isOpenMap.isOpen_range.isClosed_compl,?_⟩
  intro K _ _ t
  refine ⟨finiteStalkQuotient t (cokernel.π _) (hF K t), fun h =>
    quotientVanishes t j hF ?_⟩
  exact fun _ hx => by_contra fun hn => Set.disjoint_left.mp h hx hn

lemma disjointRestriction {V : Scheme.{u}} (i : V ⟶ X)
    (h : Disjoint (Set.range i) (Set.range j)) (F : AbSheaf X) :
    IsIso ((inverseImage AddCommGrpCat i).map (cokernel.π (inclusion j F))) := by
  apply (EtaStalk.isoAb _ _).mpr
  intro K _ _ t
  have hem : IsEmpty (Lifts j (t ≫ i)) := by
    refine ⟨fun a => Set.disjoint_left.mp h ⟨t default,rfl⟩ ⟨a.val default,?_⟩⟩
    exact congrArg (fun f : Spec (.of K) ⟶ X => f default) a.property
  let H := stalkAb (t ≫ i)
  have he := (ShortComplex.cokernelSequence_exact (inclusion j F)).map H
  have hm : Mono (H.map (cokernel.π (inclusion j F))) :=
    he.mono_g ((outside (t ≫ i) j _ hem).eq_of_src _ _)
  have : IsIso (H.map (cokernel.π (inclusion j F))) := isIso_of_mono_of_epi _
  let d := EtaImages.inverseFiber AddCommGrpCat i t
  rw [show (stalkAb t).map ((inverseImage AddCommGrpCat i).map (cokernel.π (inclusion j F))) =
    d.hom.app _ ≫ H.map (cokernel.π (inclusion j F)) ≫ d.inv.app _ from
      (NatIso.naturality_1 d.symm _).symm]
  infer_instance

lemma flcIso (e : F ≅ G) (h : finiteLocallyConstantAb F) : finiteLocallyConstantAb G := by
  intro x
  obtain ⟨V,y,w,A,ha,⟨d⟩⟩ := h x
  exact ⟨V,y,w,A,ha,⟨Functor.isoWhiskerLeft (Over.forget V).op
    ((sheafToPresheaf _ _).mapIso e.symm) ≪≫ d⟩⟩

omit [IsOpenImmersion j] in
lemma primeRestriction {l : ℕ} (he : l • 𝟙 F = 0) :
    l • 𝟙 ((inverseImage AddCommGrpCat j).obj F) = 0 := by
  let H := inverseImage AddCommGrpCat.{u} j
  have : PreservesFiniteLimits H := (EtaImages.groups.1.2.1 j).1
  have : H.Additive := H.additive_of_preserves_binary_products
  have h := congrArg H.map he
  rwa [Functor.map_nsmul, H.map_id, Functor.map_zero] at h
end Open

variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k))

/-- Remove disjoint smooth opens successively, keeping track of the support of
the current quotient. The finite exceptional set need not be disjoint from them. -/
theorem piecesOfOpens {ι : Type*} (U : ι → Scheme.{u}) (j : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] [∀ i, ConnectedSpace (U i)]
    (dim : ∀ i, topologicalKrullDim (U i) = 1)
    (sm : ∀ i, Smooth (j i ≫ p))
    (dis : Pairwise fun i r => Disjoint (Set.range (j i)) (Set.range (j r)))
    (Z : Set X) (hz : Z.Finite) (hc : IsClosed Z)
    (l : ℕ) (hl : l.Prime) (I : Finset ι)
    (hF : FiniteStalks F) (he : l • 𝟙 F = 0)
    (lc : ∀ i ∈ I, finiteLocallyConstantAb ((inverseImage AddCommGrpCat (j i)).obj F))
    (supp : ∀ (K : Type u) [Field K] [IsSepClosed K] (t : Point X K),
      Disjoint (Set.range t) Z → (∀ i ∈ I, ¬ Set.range t ⊆ Set.range (j i)) →
        IsZero ((stalkAb t).obj F)) : CurvePieces p F := by
  classical
  induction I using Finset.induction_on generalizing F with
  | empty =>
    exact .points ⟨Z,hz,hc,fun K _ _ t => ⟨hF K t, fun h => supp K t h (by simp)⟩⟩
  | @insert i I hi ih =>
    let a := inclusion (j i) F
    have ha : Mono a := inclusionMono (j i) hF
    refine CurvePieces.extension.{u} (p := p) (ShortComplex.cokernelSequence a)
      (ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact a) ha
        (inferInstanceAs (Epi (cokernel.π a))))
      (CurvePieces.curve.{u} (p := p) (U i) (j i) (dim i) (sm i) _ (lc i (Finset.mem_insert_self ..))
        l hl (primeRestriction (j i) he) (Iso.refl _)) ?_
    apply ih (F := cokernel a)
    · intro K _ _ t
      exact finiteStalkQuotient t (cokernel.π a) (hF K t)
    · apply (cancel_epi (cokernel.π a)).mp
      rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, kill_comp he]
    · intro r hr
      have hri : r ≠ i := fun e => hi (e ▸ hr)
      have := disjointRestriction (j i) (j r) (dis hri) F
      exact flcIso (asIso ((inverseImage AddCommGrpCat (j r)).map (cokernel.π a)))
        (lc r (Finset.mem_insert_of_mem hr))
    · intro K _ _ t ht hn
      by_cases h : Set.range t ⊆ Set.range (j i)
      · exact quotientVanishes t (j i) hF h
      apply IsZero.of_epi ((stalkAb t).map (cokernel.π a))
      apply supp K t ht
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact h
      · exact hn _ hr

def constantStalk (A : AddCommGrpCat.{u}) :
    (stalkAb s).obj ((constantAb X).obj A) ≅ A := by
  let Φ := Scheme.pointSmallEtale s
  let i := (EtaStalk.fiberAb.{u,u} X Ω s).1.some
  refine i.app ((Functor.const X.Etaleᵒᵖ).obj A) ≪≫ ?_
  exact IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit _) (isColimitConstCocone Φ.fiber.Elementsᵒᵖ A)

def onSlice (V : X.Etale) (e : (Over.forget V).op ⋙ F.obj ≅ (Over.forget V).op ⋙ G.obj) :
    (inverseImage AddCommGrpCat V.hom).obj F ≅ (inverseImage AddCommGrpCat V.hom).obj G := by
  let D := EtaLocSys.toSlice V
  let c := EtaImages.sliceIso AddCommGrpCat EtaImages.continuity.2 V.hom
  let r₀ : (restrict AddCommGrpCat EtaImages.continuity.2 V.hom).obj F ≅
      (restrict AddCommGrpCat EtaImages.continuity.2 V.hom).obj G := by
    apply (fullyFaithfulSheafToPresheaf _ _).preimageIso
    exact Functor.isoWhiskerLeft D.op e
  let r : (inverseImage AddCommGrpCat V.hom).obj F ≅
      (inverseImage AddCommGrpCat V.hom).obj G :=
    c.app F ≪≫ r₀ ≪≫ (c.app G).symm
  exact r

lemma finiteLocallyConstantStalk (h : finiteLocallyConstantAb F) : FiniteStalks F := by
  intro K _ _ t
  obtain ⟨V,y,w,A,ha,⟨e⟩⟩ := h (t default)
  obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom t y w
  let r := onSlice (F := F) (G := (constantAb X).obj A) V e
  let d := EtaImages.inverseFiber AddCommGrpCat V.hom l
  let i := (d.app F).symm ≪≫ (stalkAb l).mapIso r ≪≫ d.app _ ≪≫ constantStalk (l ≫ V.hom) A
  rw [← hl]
  exact Finite.of_injective i.hom ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)

lemma immersionLift {Y : Scheme.{u}} (i : Y ⟶ X) [IsImmersion i]
    (h : s default ∈ Set.range i) : ∃ t : Point Y Ω, t ≫ i = s := by
  let a := pullback.snd i s
  have : Surjective a := by
    obtain ⟨y,hy⟩ := h
    obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback y default hy
    exact ⟨fun x => ⟨z,Subsingleton.elim _ _⟩⟩
  have : IsClosedImmersion a := IsClosedImmersion.of_isPreimmersion a
    (by rw [Set.range_eq_univ.mpr a.surjective]; exact isClosed_univ)
  have := isIso_of_isClosedImmersion_of_surjective a
  refine ⟨inv a ≫ pullback.fst i s,?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, IsIso.inv_hom_id a, Category.id_comp]

theorem constructibleStalks (h : constructibleAb F) : FiniteStalks F := by
  intro K _ _ t
  obtain ⟨n,T,i,hi,_,cov,hc⟩ := h
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (cov.ge (Set.mem_univ (t default)))
  obtain ⟨l,hl⟩ := immersionLift t (i r) hr
  rw [← hl]
  let d := (EtaImages.inverseFiber AddCommGrpCat (i r) l).app F
  have : Finite (((EtaImages.inverseImage AddCommGrpCat.{u} (i r) ⋙ (Scheme.pointSmallEtale l).sheafFiber).obj F)) := finiteLocallyConstantStalk (hc r) K l
  exact Finite.of_injective d.inv ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)

open TopologicalSpace

lemma finiteExceptional [NoetherianSpace X] (hd : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hc : IsClosed Z)
    (h : ∀ C ∈ irreducibleComponents X, C.Infinite → ¬ C ⊆ Z) : Z.Finite := by
  obtain ⟨S,hS,hcS,hiS,e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  rw [e]
  apply hS.sUnion
  intro T ht
  obtain ⟨C,hC,hTC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible T (hiS T ht)
  by_cases hfin : C.Finite
  · exact hfin.subset hTC
  let A : IrreducibleCloseds X := ⟨T,hiS T ht,hcS T ht⟩
  let B : IrreducibleCloseds X := ⟨C,hC.1,isClosed_of_mem_irreducibleComponents _ hC⟩
  have hab : A < B := lt_of_le_not_ge hTC fun w => h C hC hfin ((show C ⊆ T from w).trans (by
    rw [e]; exact Set.subset_sUnion_of_mem ht))
  have hb : Order.height B ≤ 1 := WithBot.coe_le_coe.mp ((Order.height_le_krullDim B).trans hd)
  have ha : Order.height A = 0 := by
    have hh := (Order.height_add_one_le hab).trans hb
    exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rw [zero_add]; exact hh)) zero_le
  have eq (x : X) (hx : x ∈ T) : closure {x} = T := by
    let D : IrreducibleCloseds X := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
    have hD : D ≤ A := closure_minimal (Set.singleton_subset_iff.mpr hx) (hcS T ht)
    exact Set.Subset.antisymm hD ((Order.height_eq_zero.mp ha) hD)
  exact Set.Subsingleton.finite fun x hx y hy =>
    (inseparable_iff_closure_eq.mpr ((eq x hx).trans (eq y hy).symm)).eq

lemma dimOpen [IsNoetherian X] [JacobsonSpace X] (hd : topologicalKrullDim X ≤ 1)
    (V : X.Opens) (hi : (closure (V : Set X)).Infinite) :
    topologicalKrullDim V = 1 := by
  have hle := (topologicalKrullDim_subspace_le X V).trans hd
  refine le_antisymm hle (le_of_not_gt fun h => hi ?_)
  have h0 : topologicalKrullDim V ≤ 0 := by
    generalize topologicalKrullDim V = n at h ⊢
    cases n with
    | bot => exact bot_le
    | coe n =>
      have hn : n < 1 := WithBot.coe_lt_coe.mp h
      exact WithBot.coe_le_coe.mpr (by simpa using hn)
  have : IsLocallyArtinian V.toScheme := .of_topologicalKrullDim_le_zero h0
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (V : Set X))
  have : IsArtinianScheme V.toScheme := IsArtinianScheme.mk
  have hf : (V : Set X).Finite := Set.finite_coe_iff.mp (inferInstanceAs (Finite V.toScheme))
  rw [← JacobsonSpace.closure_inter_closedPoints_eq_closure V.isOpen.isLocallyClosed]
  have hs := hf.inter_of_left (closedPoints X)
  have hc : IsClosed ((V : Set X) ∩ closedPoints X) := by
    have h := hs.isClosed_biUnion (fun x hx => (show IsClosed ({x} : Set X) from hx.2))
    rwa [Set.biUnion_of_singleton] at h
  rwa [hc.closure_eq]

def GenericFLC (F : AbSheaf X) : Prop :=
  ∀ W : X.Opens, (W : Set X).Nonempty →
    ∃ V : X.Opens, V ≤ W ∧ (V : Set X).Nonempty ∧
      finiteLocallyConstantAb ((inverseImage AddCommGrpCat V.ι).obj F)

abbrev BigComponents (X : Scheme.{u}) := {C : Set X // C ∈ irreducibleComponents X ∧ C.Infinite}

theorem chooseCurveOpen [PerfectField k] [AlgebraicGeometry.IsReduced X] [IsNoetherian X]
    [LocallyOfFinitePresentation p] (h : GenericFLC F) (C : BigComponents X) :
    ∃ V : X.Opens, closure (V : Set X) = C.val ∧ Smooth (V.ι ≫ p) ∧
      finiteLocallyConstantAb ((inverseImage AddCommGrpCat V.ι).obj F) ∧
      ∀ D : BigComponents X, D ≠ C → Disjoint (V : Set X) D.val := by
  let B : X.Opens := ⟨(⋃₀ (irreducibleComponents X \ {C.val}))ᶜ, by
    rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hw => isClosed_of_mem_irreducibleComponents W hw.1⟩
  have hb : closure (B : Set X) = C.val :=
    closure_sUnion_irreducibleComponents_sdiff_singleton
      NoetherianSpace.finite_irreducibleComponents _ C.property.1
  have ne : (B : Set X).Nonempty :=
    closure_nonempty_iff.mp (hb.symm ▸ C.property.1.1.1)
  obtain ⟨V,hV,hne,hl⟩ := h (B ⊓ p.smoothLocus)
    (p.dense_smoothLocus_of_perfectField.inter_open_nonempty _ B.isOpen ne)
  have sub : (V : Set X) ⊆ C.val :=
    (show (V : Set X) ⊆ B from hV.trans inf_le_left).trans (hb ▸ subset_closure)
  refine ⟨V,Set.Subset.antisymm (closure_minimal sub
    (isClosed_of_mem_irreducibleComponents _ C.property.1)) ?_,?_,hl,?_⟩
  · have hh := subset_closure_inter_of_isPreirreducible_of_isOpen
      C.property.1.1.2 V.isOpen (hne.mono fun _ hx => ⟨sub hx,hx⟩)
    exact hh.trans (closure_mono Set.inter_subset_right)
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => (hV x.property).2
  · intro D hD
    apply Set.disjoint_left.mpr
    intro x hx hd
    exact (hV hx).1 (Set.mem_sUnion.mpr ⟨D.val,⟨D.property.1,fun e => hD (Subtype.ext e)⟩,hd⟩)

theorem primePieces [PerfectField k] [AlgebraicGeometry.IsReduced X] [IsNoetherian X]
    [LocallyOfFinitePresentation p] (hd : topologicalKrullDim X ≤ 1)
    (h : GenericFLC F) (hf : FiniteStalks F) (l : ℕ) (hl : l.Prime)
    (he : l • 𝟙 F = 0) : CurvePieces p F := by
  classical
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have : Finite (BigComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.subset (fun _ h => h.1)
  let _ := Fintype.ofFinite (BigComponents X)
  choose V hv hs hc hw using chooseCurveOpen p h
  have hir (C : BigComponents X) : IrreducibleSpace (V C).toScheme :=
    isIrreducible_iff_irreducibleSpace.mp
      (isIrreducible_iff_closure.mp (by rw [hv]; exact C.property.1.1))
  let Z := (⋃ C, (V C : Set X))ᶜ
  have hz : IsClosed Z := (isOpen_iUnion (fun C => (V C).isOpen)).isClosed_compl
  have fin : Z.Finite := by
    apply finiteExceptional hd hz
    intro C hC hin hsub
    let D : BigComponents X := ⟨C,hC,hin⟩
    obtain ⟨x,hx⟩ := (show (V D : Set X).Nonempty from
      closure_nonempty_iff.mp (by rw [hv]; exact D.property.1.1.1))
    have hxC : x ∈ D.val := by rw [← hv]; exact subset_closure hx
    exact hsub hxC (Set.mem_iUnion.mpr ⟨D,hx⟩)
  refine piecesOfOpens p (fun C => (V C).toScheme) (fun C => (V C).ι)
    (fun C => dimOpen hd _ (by rw [hv]; exact C.property.2)) hs ?_
    Z fin hz l hl Finset.univ hf he (fun i _ => hc i) ?_
  · intro C D hne
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact (hw C D hne.symm).mono_right (by rw [← hv]; exact subset_closure)
  · intro K _ _ t ht hn
    exfalso
    have hx : t default ∉ Z := fun e => Set.disjoint_left.mp ht ⟨_,rfl⟩ e
    obtain ⟨C,hC⟩ := Set.mem_iUnion.mp (not_not.mp hx)
    apply hn C (Finset.mem_univ _)
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    rwa [Subsingleton.elim y default]

lemma pullFiniteStalks {Y : Scheme.{u}} (i : Y ⟶ X) (h : FiniteStalks F) :
    FiniteStalks ((inverseImage AddCommGrpCat i).obj F) := by
  intro K _ _ t
  let d := (EtaImages.inverseFiber AddCommGrpCat i t).app F
  have := h K (t ≫ i)
  exact Finite.of_injective d.hom ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)

theorem piecesOfGenericSubobjects [IsAlgClosed k] [IsProper p]
    (hd : topologicalKrullDim X ≤ 1) (hc : constructibleAb F) (hb : boundedAb F)
    {Y : Scheme.{u}} [AlgebraicGeometry.IsReduced Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (hg : ∀ (A : AbSheaf Y) (a : A ⟶ (inverseImage AddCommGrpCat i).obj F) [Mono a],
      GenericFLC A) :
    CurvePieces (i ≫ p) ((inverseImage AddCommGrpCat i).obj F) := by
  have hy : AlgebraicGeometry.IsNoetherian Y := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (i ≫ p) }
  obtain ⟨n,hn,he⟩ := hb
  refine primeInduction _ ⟨n,hn,primeRestriction i he⟩ _ (fun S => .extension S) ?_
  intro A a ha l hl e
  refine primePieces (i ≫ p) (i.isEmbedding.isInducing.topologicalKrullDim_le.trans hd)
    (hg A a) ?_ l hl e
  intro K _ _ t
  exact finiteStalkSubobject t a (pullFiniteStalks i (constructibleStalks hc) K t)

section ConstantKernel
open Opposite
variable {A : AddCommGrpCat.{u}}

abbrev constUnit (X : Scheme.{u}) (A : AddCommGrpCat.{u}) :=
  toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)

abbrev germs (A : AddCommGrpCat.{u}) (V : X.Etale) (v : (Scheme.pointSmallEtale s).fiber.obj V) :
    A ⟶ (stalkAb s).obj ((constantAb X).obj A) :=
  (constUnit X A).app (op V) ≫ (Scheme.pointSmallEtale s).toPresheafFiber V v _

lemma germsIso (V : X.Etale) (v : (Scheme.pointSmallEtale s).fiber.obj V) :
    IsIso (germs s A V v) := by
  let Φ := Scheme.pointSmallEtale s
  let P := (Functor.const X.Etaleᵒᵖ).obj A
  have h : IsIso (Φ.toPresheafFiber V v P) := by
    let d := (isColimitConstCocone Φ.fiber.Elementsᵒᵖ A).coconePointUniqueUpToIso
      (Φ.isColimitPresheafFiberCocone P)
    have e : 𝟙 A ≫ d.hom = Φ.toPresheafFiber V v P :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitConstCocone Φ.fiber.Elementsᵒᵖ A)
        (Φ.isColimitPresheafFiberCocone P) (op (Φ.fiber.elementsMk V v))
    rw [← e]
    rw [Category.id_comp]; exact d.isIso_hom
  unfold germs
  rw [← Φ.toPresheafFiber_naturality]
  infer_instance

def killed (f : (constantAb X).obj A ⟶ G) (V : X.Etale) : AddSubgroup A :=
  ((constUnit X A).app (op V) ≫ f.hom.app (op V)).hom.ker

lemma killedMono (f : (constantAb X).obj A ⟶ G) {V W : X.Etale} (g : W ⟶ V) :
    killed f V ≤ killed f W := by
  intro x hx
  let u := constUnit X A ≫ f.hom
  change u.app (op V) x = 0 at hx
  change u.app (op W) x = 0
  have e := ConcreteCategory.congr_hom (u.naturality g.op) x
  change u.app (op W) x = G.obj.map g.op (u.app (op V) x) at e
  rw [e,hx,map_zero]

lemma maximalKilled [Finite A] [Nonempty X] (f : (constantAb X).obj A ⟶ G) :
    ∃ V : X.Etale, Nonempty V.left ∧
      ∀ (W : X.Etale) (_ : W ⟶ V), Nonempty W.left → killed f W ≤ killed f V := by
  let T : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)
  let S := {H : Set A | ∃ V : X.Etale, Nonempty V.left ∧ (killed f V : Set A) = H}
  obtain ⟨_,⟨V,hV,rfl⟩,hm⟩ := S.toFinite.exists_maximal
    ⟨_,T,inferInstanceAs (Nonempty X),rfl⟩
  exact ⟨V,hV,fun W g hw => hm ⟨W,hw,rfl⟩ (killedMono f g)⟩

lemma killedAt (f : (constantAb X).obj A ⟶ G) (V : X.Etale)
    (hm : ∀ (W : X.Etale) (_ : W ⟶ V), Nonempty W.left → killed f W ≤ killed f V)
    (v : (Scheme.pointSmallEtale s).fiber.obj V) (x : A) :
    (stalkAb s).map f (germs s A V v x) = 0 ↔ x ∈ killed f V := by
  let Φ := Scheme.pointSmallEtale s
  let y := (constUnit X A).app (op V) x
  have e := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality f.hom V v) y
  change (stalkAb s).map f (germs s A V v x) =
    Φ.toPresheafFiber V v G.obj (f.hom.app (op V) y) at e
  rw [e]
  constructor
  · intro h
    have h' : Φ.toPresheafFiber V v G.obj (f.hom.app (op V) y) =
        Φ.toPresheafFiber V v G.obj 0 := h.trans (map_zero _).symm
    obtain ⟨W,g,w,_,hw⟩ := (Φ.toPresheafFiber_eq_iff' V v _ _).mp h'
    apply hm W g ⟨w.left (default : Spec (.of Ω))⟩
    have hnat := ConcreteCategory.congr_hom ((constUnit X A ≫ f.hom).naturality g.op) x
    change f.hom.app (op W) ((constUnit X A).app (op W) x) =
      G.obj.map g.op (f.hom.app (op V) y) at hnat
    exact hnat.trans (hw.trans (map_zero _))
  · intro h
    change f.hom.app (op V) y = 0 at h
    rw [h,map_zero]

lemma germsNatural {B : AddCommGrpCat.{u}} (g : B ⟶ A)
    (V : X.Etale) (v : (Scheme.pointSmallEtale s).fiber.obj V) :
    germs s B V v ≫ (stalkAb s).map ((constantAb X).map g) = g ≫ germs s A V v := by
  let Φ := Scheme.pointSmallEtale s
  unfold germs
  erw [Category.assoc, Φ.toPresheafFiber_naturality ((constantAb X).map g).hom]
  have e := NatTrans.congr_app (toSheafify_naturality X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).map g)) (op V)
  change g ≫ (constUnit X A).app (op V) =
    (constUnit X B).app (op V) ≫ ((constantAb X).map g).hom.app (op V) at e
  rw [← Category.assoc, ← e, Category.assoc]
  rfl

def killedIncl (f : (constantAb X).obj A ⟶ G) (V : X.Etale) :
    AddCommGrpCat.of (killed f V) ⟶ A := AddCommGrpCat.ofHom (killed f V).subtype

abbrev localFun (V : X.Etale) : AbSheaf X ⥤ AbSheaf V.left :=
  inverseImage AddCommGrpCat.{u} V.hom

lemma transportedKernelRange (f : (constantAb X).obj A ⟶ G) (V : X.Etale)
    (hm : ∀ (W : X.Etale) (_ : W ⟶ V), Nonempty W.left → killed f W ≤ killed f V)
    (v : (Scheme.pointSmallEtale s).fiber.obj V)
    {T : AbSheaf X ⥤ AddCommGrpCat.{u}} (d : T ≅ stalkAb s) :
    (T.map ((constantAb X).map (killedIncl f V))).hom.range = (T.map f).hom.ker := by
  let B := AddCommGrpCat.of (killed f V)
  let i : B ⟶ A := killedIncl f V
  let a := (constantAb X).map i
  have ha := germsNatural s i V v
  have hb := germsIso (A := B) s V v
  have hc := germsIso (A := A) s V v
  let b := asIso (germs s B V v) ≪≫ (d.app ((constantAb X).obj B)).symm
  let c := asIso (germs s A V v) ≪≫ (d.app ((constantAb X).obj A)).symm
  have w : b.hom ≫ T.map a = i ≫ c.hom := by
    change (germs s B V v ≫ d.inv.app _) ≫ _ = i ≫ germs s A V v ≫ d.inv.app _
    rw [Category.assoc,← d.inv.naturality a,← Category.assoc,ha,Category.assoc]
  have w' : c.hom ≫ T.map f ≫ d.hom.app G =
      germs s A V v ≫ (stalkAb s).map f := by
    change (germs s A V v ≫ d.inv.app _) ≫ _ = _
    rw [Category.assoc, NatIso.naturality_1 d]
  ext x
  obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso c.hom).2 x
  have hy : c.hom y ∈ (T.map f).hom.ker ↔ y ∈ killed f V := by
    rw [← killedAt s f V hm v]
    change T.map f (c.hom y) = 0 ↔ _
    rw [← (ConcreteCategory.bijective_of_isIso (d.hom.app G)).1.eq_iff,map_zero]
    exact iff_of_eq (congrArg (· = 0) (ConcreteCategory.congr_hom w' y))
  rw [hy]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨r,rfl⟩ := (ConcreteCategory.bijective_of_isIso b.hom).2 u
    have eq : i r = y := (ConcreteCategory.bijective_of_isIso c.hom).1
      ((ConcreteCategory.congr_hom w r).symm.trans hu)
    rw [← eq]
    exact r.property
  · intro h
    let r : B := ⟨y,h⟩
    refine ⟨b.hom r,?_⟩
    exact ConcreteCategory.congr_hom w r

lemma localExact (f : (constantAb X).obj A ⟶ G) (V : X.Etale)
    (hm : ∀ (W : X.Etale) (_ : W ⟶ V), Nonempty W.left → killed f W ≤ killed f V) :
    let a := (localFun V).map ((constantAb X).map (killedIncl f V))
    let b := (localFun V).map f
    ∃ w : a ≫ b = 0, (ShortComplex.mk a b w).Exact := by
  intro a b
  have e (K : Type u) [Field K] [IsSepClosed K] (t : Point V.left K) :
      ((stalkAb t).map a).hom.range = ((stalkAb t).map b).hom.ker :=
    transportedKernelRange (t ≫ V.hom) f V hm (Over.homMk t rfl)
      (EtaImages.inverseFiber AddCommGrpCat V.hom t)
  have w : a ≫ b = 0 := by
    have help (K : Type u) [Field K] [IsSepClosed K] (t : Point V.left K) :
        (stalkAb t).map (a ≫ b) = (stalkAb t).map 0 := by
      rw [Functor.map_comp,Functor.map_zero]
      apply AddCommGrpCat.ext
      intro x
      exact (show (stalkAb t).map a x ∈ ((stalkAb t).map b).hom.ker from
        (e K t).le ⟨x,rfl⟩)
    have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' V.left).jointlyReflectIsomorphisms (AddCommGrpCat.{u})
    apply hc.jointlyFaithful.map_injective
    rintro ⟨_,⟨t⟩⟩
    exact help _ _
  refine ⟨w,(EtaStalk.exactAb _ _).mpr ?_⟩
  intro K _ _ t
  exact ShortComplex.ab_exact_iff_range_eq_ker.mpr (e K t)

def baseConstant {Y : Scheme.{u}} (i : Y ⟶ X) :
    constantAb X ⋙ inverseImage AddCommGrpCat.{u} i ≅ constantAb Y := by
  let t := MorphismProperty.Over.mkIdTerminal (@Etale.{u}) X
  have : PreservesFiniteLimits (change i) := inferInstanceAs
    (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale) ⊤ i))
  exact ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat t).comp
    (EtaImages.adjoints AddCommGrpCat EtaImages.continuity.1 i)).leftAdjointUniq
      (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat (IsTerminal.isTerminalObj (change i) _ t))

def FiniteConstant (F : AbSheaf X) : Prop :=
  ∃ A : AddCommGrpCat.{u}, Finite A ∧ Nonempty (F ≅ (constantAb X).obj A)

lemma localConstantKernel [Finite A] [Nonempty X] (f : (constantAb X).obj A ⟶ G) :
    ∃ V : X.Etale, Nonempty V.left ∧ FiniteConstant ((localFun V).obj (kernel f)) := by
  obtain ⟨V,hV,hm⟩ := maximalKilled f
  obtain ⟨w,he⟩ := localExact f V hm
  let b := killedIncl f V
  have : Mono b := (AddCommGrpCat.mono_iff_injective b).mpr Subtype.val_injective
  have : PreservesFiniteLimits (localFun V) := (EtaImages.groups.1.2.1 V.hom).1
  have : Mono ((constantAb X).map b) := by
    change Mono ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat).map ((Functor.const X.Etaleᵒᵖ).map b))
    infer_instance
  have : Mono ((localFun V).map ((constantAb X).map b)) := inferInstance
  refine ⟨V,hV,AddCommGrpCat.of (killed f V),inferInstance,⟨?_⟩⟩
  exact (PreservesKernel.iso (localFun V) f) ≪≫
    (kernelIsKernel _).conePointUniqueUpToIso he.fIsKernel ≪≫ (baseConstant V.hom).app _
end ConstantKernel

lemma FiniteConstant.iso (h : FiniteConstant F) (e : G ≅ F) : FiniteConstant G := by
  obtain ⟨A,ha,⟨a⟩⟩ := h
  exact ⟨A,ha,⟨e ≪≫ a⟩⟩

lemma FiniteConstant.pull {Y : Scheme.{u}} (i : Y ⟶ X) (h : FiniteConstant F) :
    FiniteConstant ((inverseImage AddCommGrpCat i).obj F) := by
  obtain ⟨A,ha,⟨a⟩⟩ := h
  exact ⟨A,ha,⟨(inverseImage AddCommGrpCat i).mapIso a ≪≫ (baseConstant i).app A⟩⟩

lemma constantSubobject [Nonempty X] (a : F ⟶ G) [Mono a] (h : FiniteConstant G) :
    ∃ V : X.Etale, Nonempty V.left ∧ FiniteConstant ((localFun V).obj F) := by
  obtain ⟨A,ha,⟨e⟩⟩ := h
  let b := a ≫ e.hom
  have : Mono b := mono_comp _ _
  obtain ⟨V,hV,hc⟩ := localConstantKernel (cokernel.π b)
  let i : F ≅ kernel (cokernel.π b) :=
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel b)).conePointUniqueUpToIso
      (limit.isLimit _)
  exact ⟨V,hV,hc.iso ((localFun V).mapIso i)⟩

lemma meetsStratum {ι : Type*} (S : ι → Set X) (h : ∀ i, IsLocallyClosed (S i))
    (I : Finset ι) (W : X.Opens) (hn : (W : Set X).Nonempty)
    (cov : ∀ x ∈ W, ∃ i ∈ I, x ∈ S i) :
    ∃ (i : ι) (V : X.Opens), V ≤ W ∧ (V : Set X).Nonempty ∧ (V : Set X) ⊆ S i := by
  classical
  induction I using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨x,hx⟩ := hn
    simpa using cov x hx
  | @insert i I _ ih =>
    obtain ⟨U,Z,ho,hz,he⟩ := h i
    by_cases sub : (W : Set X) ⊆ Z
    · by_cases ne : ((W : Set X) ∩ U).Nonempty
      · exact ⟨i,⟨_,W.isOpen.inter ho⟩,Set.inter_subset_left,ne,by
          rw [he]; exact fun x hx => ⟨hx.2,sub hx.1⟩⟩
      apply ih W hn
      intro x hx
      obtain ⟨r,hr,hs⟩ := cov x hx
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ne ⟨x,hx,(he ▸ hs : x ∈ U ∩ Z).1⟩).elim
      exact ⟨r,hr,hs⟩
    · let V : X.Opens := ⟨_,W.isOpen.inter hz.isOpen_compl⟩
      obtain ⟨x,hx,hz'⟩ := Set.not_subset.mp sub
      obtain ⟨r,T,ht,hne,hs⟩ := ih V ⟨x,hx,hz'⟩ (by
        intro y hy
        obtain ⟨r,hr,hs⟩ := cov y hy.1
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact (hy.2 (he ▸ hs : y ∈ U ∩ Z).2).elim
        exact ⟨r,hr,hs⟩)
      exact ⟨r,T,ht.trans (show V ≤ W from Set.inter_subset_left),hne,hs⟩

def pullComp {Y Z : Scheme.{u}} (i : Z ⟶ Y) (j : Y ⟶ X)
    (q : Z ⟶ X) (w : q = i ≫ j) (F : AbSheaf X) :
    (inverseImage AddCommGrpCat q).obj F ≅
      (inverseImage AddCommGrpCat i).obj ((inverseImage AddCommGrpCat j).obj F) :=
  (inverseComp (c := EtaImages.continuity.1) (EtaImages.adjoints AddCommGrpCat.{u} EtaImages.continuity.1) i j q w).app F

def offSlice (V : X.Etale) (e : (localFun V).obj F ≅ (localFun V).obj G) :
    (Over.forget V).op ⋙ F.obj ≅ (Over.forget V).op ⋙ G.obj := by
  let c := EtaImages.sliceIso AddCommGrpCat EtaImages.continuity.2 V.hom
  let d := (sheafToPresheaf _ _).mapIso ((c.app F).symm ≪≫ e ≪≫ c.app G)
  let D := EtaLocSys.fromSlice V
  let a := EtaLocSys.sliceComparison V
  exact Functor.isoWhiskerRight (NatIso.op a) F.obj ≪≫ Functor.isoWhiskerLeft D.op d ≪≫
    Functor.isoWhiskerRight (NatIso.op a).symm G.obj

lemma flcOfCover {Y : Scheme.{u}} (i : Y ⟶ X) [Etale i] [Surjective i]
    (h : FiniteConstant ((inverseImage AddCommGrpCat i).obj F)) : finiteLocallyConstantAb F := by
  obtain ⟨A,ha,⟨e⟩⟩ := h
  intro x
  obtain ⟨y,hy⟩ := i.surjective x
  let V : X.Etale := MorphismProperty.Over.mk ⊤ i (by infer_instance)
  exact ⟨V,y,hy,A,ha,⟨offSlice (F := F) (G := (constantAb X).obj A) V
    (e ≪≫ ((baseConstant i).app A).symm)⟩⟩

lemma flcOnRange {Y : Scheme.{u}} (i : Y ⟶ X) [Etale i]
    (h : FiniteConstant ((inverseImage AddCommGrpCat i).obj F)) :
    finiteLocallyConstantAb ((inverseImage AddCommGrpCat
      (show X.Opens from ⟨Set.range i,i.isOpenMap.isOpen_range⟩).ι).obj F) := by
  let V : X.Opens := ⟨Set.range i,i.isOpenMap.isOpen_range⟩
  have hs : Set.range i ⊆ Set.range V.ι := by rw [V.range_ι]; exact le_rfl
  let a := IsOpenImmersion.lift V.ι i hs
  have w : a ≫ V.ι = i := IsOpenImmersion.lift_fac ..
  have : Etale (a ≫ V.ι) := by rw [w]; infer_instance
  have := Etale.of_comp a V.ι
  have : Surjective a := by
    constructor
    intro x
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y,V.ι.isOpenEmbedding.injective ((congrArg (fun f : Y ⟶ X => f y) w).trans hy)⟩
  exact flcOfCover a (h.iso (pullComp a V.ι i w.symm F).symm)

lemma liftReduced {Y Z : Scheme.{u}} [AlgebraicGeometry.IsReduced Z]
    (i : Y ⟶ X) [IsImmersion i] (f : Z ⟶ X) (h : Set.range f ⊆ Set.range i) :
    ∃ g : Z ⟶ Y, g ≫ i = f := by
  let a := pullback.snd i f
  have : Surjective a := by
    constructor
    intro z
    obtain ⟨y,hy⟩ := h ⟨z,rfl⟩
    obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
    exact ⟨w,hw⟩
  have : IsClosedImmersion a := IsClosedImmersion.of_isPreimmersion a
    (by rw [Set.range_eq_univ.mpr a.surjective]; exact isClosed_univ)
  have := isIso_of_isClosedImmersion_of_surjective a
  refine ⟨inv a ≫ pullback.fst i f,?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, IsIso.inv_hom_id a, Category.id_comp]

lemma localTrivialisation (h : finiteLocallyConstantAb F) {Y : Scheme.{u}}
    (i : Y ⟶ X) [Nonempty Y] :
    ∃ V : Y.Etale, Nonempty V.left ∧
      FiniteConstant ((localFun V).obj ((inverseImage AddCommGrpCat i).obj F)) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨U,x,hx,A,ha,⟨e⟩⟩ := h (i y)
  obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback x y hx
  let V := (change i).obj U
  have hu : FiniteConstant ((localFun U).obj F) :=
    ⟨A,ha,⟨onSlice (F := F) (G := (constantAb X).obj A) U e ≪≫ (baseConstant U.hom).app A⟩⟩
  refine ⟨V,⟨z⟩,(hu.pull (pullback.fst U.hom i)).iso ?_⟩
  exact (pullComp V.hom i _ rfl F).symm ≪≫
    pullComp (pullback.fst U.hom i) U.hom _ pullback.condition.symm F

lemma genericSubobject [AlgebraicGeometry.IsReduced X] {Y : Scheme.{u}} (i : X ⟶ Y)
    {H : AbSheaf Y} (hc : constructibleAb H)
    (a : F ⟶ (inverseImage AddCommGrpCat i).obj H) [Mono a] : GenericFLC F := by
  intro W hw
  obtain ⟨n,T,j,hj,_,cov,hl⟩ := hc
  obtain ⟨r,U,hu,hne,hs⟩ := meetsStratum (X := X) (fun r => i ⁻¹' Set.range (j r))
    (fun r => (j r).isLocallyClosed_range.preimage i.continuous) Finset.univ W hw (by
      intro x _
      obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (cov.ge (Set.mem_univ (i x)))
      exact ⟨r,Finset.mem_univ _,hr⟩)
  obtain ⟨g,hg⟩ := liftReduced (j r) (U.ι ≫ i) (by rintro _ ⟨x,rfl⟩; exact hs x.property)
  have : Nonempty U.toScheme := hne.to_subtype
  obtain ⟨V,hV,hf⟩ := localTrivialisation (hl r) g
  let e := (pullComp U.ι i _ rfl H).symm ≪≫ pullComp g (j r) _ hg.symm H
  let q := V.hom ≫ U.ι
  have hq : FiniteConstant ((inverseImage AddCommGrpCat q).obj
      ((inverseImage AddCommGrpCat i).obj H)) :=
    hf.iso (pullComp V.hom U.ι q rfl _ ≪≫ (localFun V).mapIso e)
  have : PreservesFiniteLimits (inverseImage AddCommGrpCat.{u} q) := (EtaImages.groups.1.2.1 q).1
  have : Nonempty ↥((𝟭 Scheme).obj V.left) := hV
  obtain ⟨D,hd,hc⟩ := constantSubobject ((inverseImage AddCommGrpCat q).map a) hq
  let b := D.hom ≫ q
  have hb := hc.iso (pullComp D.hom q b rfl F)
  have : Nonempty ↥((𝟭 Scheme).obj D.left) := hd
  refine ⟨⟨_,b.isOpenMap.isOpen_range⟩,?_,Set.range_nonempty b,flcOnRange b hb⟩
  rintro _ ⟨x,rfl⟩
  exact hu (V.hom (D.hom x)).property

theorem reduction : Specs.GeoVolumeTwo.EtaCurveStrata.reduction.{u} := by
  intro k _ _ X p _ hd F hc hb Y _ i _ _
  exact piecesOfGenericSubobjects p hd hc hb i fun _ a _ => genericSubobject i hc a

lemma constantQuotient [Nonempty X] (a : F ⟶ G) [Epi a] (h : FiniteConstant F) :
    ∃ V : X.Etale, Nonempty V.left ∧ FiniteConstant ((localFun V).obj G) := by
  obtain ⟨A,ha,⟨e⟩⟩ := h
  let f := e.inv ≫ a
  have : Epi f := epi_comp _ _
  obtain ⟨V,hV,hm⟩ := maximalKilled f
  obtain ⟨w,he⟩ := localExact f V hm
  let L := localFun V
  have : PreservesFiniteColimits L := (EtaImages.groups.1.2.1 V.hom).2.1
  have : Epi (L.map f) := inferInstance
  let b := killedIncl f V
  let T := constantAb X ⋙ L
  let d : L.obj G ≅ cokernel (T.map b) :=
    he.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)
  let t := MorphismProperty.Over.mkIdTerminal (@Etale.{u}) X
  have : (constantAb X).IsLeftAdjoint :=
    (constantSheafAdj X.smallEtaleTopology AddCommGrpCat t).isLeftAdjoint
  have : PreservesFiniteColimits T := by unfold T; infer_instance
  have : Finite ↥(cokernel b) := Finite.of_surjective (cokernel.π b)
    ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance)
  exact ⟨V,hV,cokernel b,this,⟨d ≪≫ (PreservesCokernel.iso T b).symm ≪≫
    (baseConstant V.hom).app _⟩⟩

def LocallySplit (F : AbSheaf X) : Prop :=
  ∀ (Y : Scheme.{u}) [Nonempty Y] [IsLocallyNoetherian Y] (i : Y ⟶ X),
    ∃ (D : Scheme.{u}) (_ : Nonempty D) (q : D ⟶ Y) (_ : Etale q),
      FiniteConstant ((inverseImage AddCommGrpCat (q ≫ i)).obj F)

lemma splitSubobject (h : LocallySplit G) (a : F ⟶ G) [Mono a] : LocallySplit F := by
  intro Y _ _ i
  obtain ⟨D,hd,q,hq,h⟩ := h Y i
  have : PreservesFiniteLimits (inverseImage AddCommGrpCat.{u} (q ≫ i)) :=
    (EtaImages.groups.1.2.1 _).1
  obtain ⟨V,hV,hc⟩ := constantSubobject ((inverseImage AddCommGrpCat (q ≫ i)).map a) h
  exact ⟨V.left,hV,V.hom ≫ q,inferInstance,hc.iso
    (pullComp V.hom (q ≫ i) _ (Category.assoc ..) F)⟩

lemma splitQuotient (h : LocallySplit F) (a : F ⟶ G) [Epi a] : LocallySplit G := by
  intro Y _ _ i
  obtain ⟨D,hd,q,hq,h⟩ := h Y i
  have : PreservesFiniteColimits (inverseImage AddCommGrpCat.{u} (q ≫ i)) :=
    (EtaImages.groups.1.2.1 _).2.1
  obtain ⟨V,hV,hc⟩ := constantQuotient ((inverseImage AddCommGrpCat (q ≫ i)).map a) h
  exact ⟨V.left,hV,V.hom ≫ q,inferInstance,hc.iso
    (pullComp V.hom (q ≫ i) _ (Category.assoc ..) G)⟩

def PartitionOn (F : AbSheaf X) (Z : Set X) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (i : ∀ j, T j ⟶ X),
    (∀ j, IsImmersion (i j)) ∧ Pairwise (fun j k => Disjoint (Set.range (i j)) (Set.range (i k))) ∧
    (⋃ j, Set.range (i j)) = Z ∧ ∀ j, finiteLocallyConstantAb ((inverseImage AddCommGrpCat (i j)).obj F)

lemma addPiece {Z : Set X} (h : PartitionOn F Z) {U : Scheme.{u}}
    (j : U ⟶ X) [IsImmersion j] (dis : Disjoint (Set.range j) Z)
    (hc : finiteLocallyConstantAb ((inverseImage AddCommGrpCat j).obj F)) :
    PartitionOn F (Set.range j ∪ Z) := by
  obtain ⟨n,T,i,hi,hp,rfl,hl⟩ := h
  let T' : Fin (n+1) → Scheme.{u} := Fin.cons U T
  let i' : ∀ r, T' r ⟶ X := Fin.cases j i
  refine ⟨_,T',i',?_,?_,?_,?_⟩
  · intro r
    cases r using Fin.cases
    · exact inferInstanceAs (IsImmersion j)
    · exact hi _
  · intro r t hne
    cases r using Fin.cases <;> cases t using Fin.cases
    · exact (hne rfl).elim
    · exact dis.mono_right (Set.subset_iUnion (fun r => Set.range (i r)) _)
    · exact dis.symm.mono_left (Set.subset_iUnion (fun r => Set.range (i r)) _)
    · exact hp (fun e => hne (congrArg Fin.succ e))
  · rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
    rfl
  · intro r
    cases r using Fin.cases
    · exact hc
    · exact hl _

lemma partition [AlgebraicGeometry.IsNoetherian X] (h : LocallySplit F) (Z : Closeds X) :
    PartitionOn F Z := by
  classical
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    let i := I.subschemeι
    have e : Set.range i = (Z : Set X) := by
      rw [show i = I.subschemeι from rfl, I.range_subschemeι]
      exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
    cases isEmpty_or_nonempty I.subscheme with
    | inl hz =>
      refine ⟨0,Fin.elim0,fun k => Fin.elim0 k,fun k => Fin.elim0 k,
        fun k => Fin.elim0 k,?_,fun k => Fin.elim0 k⟩
      rw [← e,Set.range_eq_empty]
      simp
    | inr hn =>
      have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
      obtain ⟨D,hd,q,hq,hc⟩ := h _ i
      let W : I.subscheme.Opens := ⟨Set.range q,q.isOpenMap.isOpen_range⟩
      let R : Closeds X := ⟨i '' (W : Set I.subscheme)ᶜ,
        i.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl⟩
      have lt : R < Z := by
        refine lt_of_le_not_ge (show (R : Set X) ⊆ Z from e ▸ Set.image_subset_range _ _) ?_
        intro he
        obtain ⟨x⟩ := hd
        have hx : i (q x) ∈ (Z : Set X) := e ▸ Set.mem_range_self _
        obtain ⟨y,hy,eq⟩ := he hx
        exact hy (show y ∈ Set.range q from ⟨x,(i.isClosedEmbedding.injective eq).symm⟩)
      have hw : finiteLocallyConstantAb ((inverseImage AddCommGrpCat (W.ι ≫ i)).obj F) :=
        flcIso (pullComp W.ι i _ rfl F).symm
          (flcOnRange q (hc.iso (pullComp q i _ rfl F).symm))
      have ew : Set.range (W.ι ≫ i) = i '' (W : Set I.subscheme) := by
        change Set.range (i ∘ W.ι) = _
        rw [Set.range_comp,W.range_ι]
      have ed : Disjoint (Set.range (W.ι ≫ i)) (R : Set X) := by
        rw [ew]
        exact Set.disjoint_image_of_injective i.isClosedEmbedding.injective disjoint_compl_right
      have eu : Set.range (W.ι ≫ i) ∪ (R : Set X) = Z := by
        rw [ew,← e]
        exact (Set.image_union i _ _).symm.trans (by rw [Set.union_compl_self,Set.image_univ])
      rw [← eu]
      exact addPiece (ih R lt) _ ed hw

open Opposite Functor

def freeAbBase {Y : Scheme.{u}} (i : Y ⟶ X) (V : X.Etale) :
    (inverseImage AddCommGrpCat i).obj (freeAb V) ≅ freeAb ((change i).obj V) := by
  let d := EtaImages.adjoints AddCommGrpCat.{u} EtaImages.continuity.1 i
  let e := d.compCoyonedaIso.app (op (freeAb V))
  let b := (EtaBasis.evaluationAb X V).some
  let c := (EtaBasis.evaluationAb Y ((change i).obj V)).some
  let k : coyoneda.obj (op ((inverseImage AddCommGrpCat i).obj (freeAb V))) ≅
      coyoneda.obj (op (freeAb ((change i).obj V))) :=
    e ≪≫ isoWhiskerLeft (direct AddCommGrpCat EtaImages.continuity.1 i) b ≪≫ c.symm
  exact (coyoneda.preimageIso k).unop.symm

lemma freePreserves (X : Scheme.{u}) :
    X.smallEtaleTopology.PreservesSheafification (AddCommGrpCat.free.{u}) := by
  constructor
  intro P Q f hf
  let hc := Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X
  apply (hc.W_iff (whiskerRight f AddCommGrpCat.free)).mpr
  intro Φ
  have := (hc.W_iff f).mp hf Φ
  let e := Φ.obj.presheafFiberCompIso AddCommGrpCat.free.{u}
  erw [← NatIso.naturality_1 e.symm f, Functor.comp_map]
  infer_instance

def freeConstant {V : X.Etale} {A : Type u}
    (e : (presheafToSheaf X.smallEtaleTopology (Type u)).obj (yoneda.obj V) ≅
      (constantSet X).obj A) :
    freeAb V ≅ (constantAb X).obj (AddCommGrpCat.free.obj A) := by
  have := freePreserves X
  let d := presheafToSheafCompComposeAndSheafifyIso X.smallEtaleTopology AddCommGrpCat.free
  exact (d.app (yoneda.obj V)).symm ≪≫
    (Sheaf.composeAndSheafify X.smallEtaleTopology AddCommGrpCat.free).mapIso e ≪≫
    d.app ((Functor.const _).obj A) ≪≫ (presheafToSheaf X.smallEtaleTopology AddCommGrpCat).mapIso
      (Functor.constComp X.Etaleᵒᵖ A AddCommGrpCat.free)

lemma constantLeft (X : Scheme.{u}) : (constantAb X).IsLeftAdjoint :=
  (constantSheafAdj X.smallEtaleTopology AddCommGrpCat
    (MorphismProperty.Over.mkIdTerminal (@Etale.{u}) X)).isLeftAdjoint

lemma cyclicConstant {Y : Scheme.{u}} (f : Y ⟶ X) (V : X.Etale)
    {A : Type u} [Finite A]
    (e : (presheafToSheaf Y.smallEtaleTopology (Type u)).obj (yoneda.obj ((change f).obj V)) ≅
      (constantSet Y).obj A) (n : ℕ) (hn : 0 < n) :
    FiniteConstant ((inverseImage AddCommGrpCat f).obj (cyclicAb V n)) := by
  let L := inverseImage AddCommGrpCat.{u} f
  let C := constantAb Y
  have : PreservesFiniteColimits L := (EtaImages.groups.1.2.1 f).2.1
  have : PreservesFiniteLimits L := (EtaImages.groups.1.2.1 f).1
  have : L.Additive := L.additive_of_preserves_binary_products
  have : C.IsLeftAdjoint := constantLeft Y
  have : C.Additive := by
    unfold C constantAb constantSheaf
    infer_instance
  let B := AddCommGrpCat.free.obj A
  let a := n • 𝟙 B
  have : AddGroup.FG B := inferInstanceAs (AddGroup.FG (FreeAbelianGroup A))
  have : AddGroup.FG ↥(cokernel a) :=
    AddGroup.fg_of_surjective (f := (cokernel.π a).hom)
      ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance)
  have hf : Finite ↥(cokernel a) := by
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro x
    obtain ⟨y,rfl⟩ := (AddCommGrpCat.epi_iff_surjective (cokernel.π a)).mp inferInstance x
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨n,hn,?_⟩
    rw [← _root_.map_nsmul]
    exact ConcreteCategory.congr_hom (cokernel.condition a) y
  let d : L.obj (freeAb V) ≅ C.obj B := freeAbBase f V ≪≫ freeConstant e
  refine ⟨cokernel a,hf,⟨PreservesCokernel.iso L (n • 𝟙 (freeAb V)) ≪≫
    cokernel.mapIso _ (C.map a) d d ?_ ≪≫ (PreservesCokernel.iso C a).symm⟩⟩
  unfold a
  rw [L.map_nsmul,C.map_nsmul,L.map_id,C.map_id,Preadditive.nsmul_comp,Preadditive.comp_nsmul,
    Category.id_comp,Category.comp_id]

lemma constantCoprod (h : FiniteConstant F) (g : FiniteConstant G) :
    FiniteConstant (F ⨿ G) := by
  have := constantLeft X
  obtain ⟨A,ha,⟨e⟩⟩ := h
  obtain ⟨B,hb,⟨d⟩⟩ := g
  let a := (biprod.isoCoprod A B).symm ≪≫ AddCommGrpCat.biprodIsoProd A B
  exact ⟨AddCommGrpCat.of (A × B),inferInstance,⟨coprod.mapIso e d ≪≫
    PreservesColimitPair.iso (constantAb X) A B ≪≫ (constantAb X).mapIso a⟩⟩

lemma splitZero : LocallySplit (0 : AbSheaf X) := by
  intro Y _ _ i
  have := constantLeft Y
  let L := inverseImage AddCommGrpCat.{u} (𝟙 Y ≫ i)
  have : PreservesFiniteColimits L := (EtaImages.groups.1.2.1 _).2.1
  have : Subsingleton ↥(0 : AddCommGrpCat.{u}) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (isZero_zero _)
  exact ⟨Y,inferInstance,𝟙 Y,inferInstance,0,inferInstance,
    ⟨(L.map_isZero (isZero_zero _)).iso ((constantAb Y).map_isZero (isZero_zero _))⟩⟩

lemma splitCoprod (h : LocallySplit F) (g : LocallySplit G) : LocallySplit (F ⨿ G) := by
  intro Y _ _ i
  obtain ⟨D,hd,q,hq,hf⟩ := h Y i
  have := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨E,he,r,hr,hg⟩ := g D (q ≫ i)
  refine ⟨E,he,r ≫ q,inferInstance,?_⟩
  rw [Category.assoc]
  let L := inverseImage AddCommGrpCat.{u} (r ≫ q ≫ i)
  have : PreservesFiniteColimits L := (EtaImages.groups.1.2.1 _).2.1
  exact (constantCoprod ((hf.pull r).iso (pullComp r (q ≫ i) _ rfl F)) hg).iso
    (PreservesColimitPair.iso L F G).symm

section Splitting
open TopologicalSpace

lemma genericWindow [Nonempty X] [IsLocallyNoetherian X] :
    ∃ (B : X.Opens) (x : X), x ∈ B ∧ ∀ y ∈ B, x ⤳ y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let U := X.affineCover.X (X.affineCover.idx x)
  let j := X.affineCover.f (X.affineCover.idx x)
  let u : U := (X.affineCover.covers x).choose
  have : AlgebraicGeometry.IsNoetherian U := by
    have := LocallyOfFiniteType.isLocallyNoetherian j
    exact ⟨⟩
  let C := irreducibleComponent u
  have hc : C ∈ irreducibleComponents U := irreducibleComponent_mem_irreducibleComponents u
  let O := (⋃₀ (irreducibleComponents U \ {C}))ᶜ
  have hO : IsOpen O := by
    unfold O
    rw [Set.sUnion_eq_biUnion,isOpen_compl_iff]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hw => isClosed_of_mem_irreducibleComponents W hw.1
  have he : closure O = C := closure_sUnion_irreducibleComponents_sdiff_singleton
    NoetherianSpace.finite_irreducibleComponents _ hc
  have hg := hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hc)
  have hsub : O ⊆ C := he ▸ subset_closure
  obtain ⟨z,hz⟩ := closure_nonempty_iff.mp (show (closure O).Nonempty by rw [he]; exact hc.1.1)
  refine ⟨⟨_,j.isOpenMap _ hO⟩, j hc.1.genericPoint,
    ⟨_,(hg.specializes (hsub hz)).mem_open hO hz,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (hg.specializes (hsub hy)).map j.continuous

abbrev FiberIndex (s : Point X Ω) (V : X.Etale) := (Scheme.pointSmallEtale s).fiber.obj V

lemma pointedFamily (V : X.Etale) [Finite (FiberIndex s V)] (B : X.Opens)
    (hb : s default ∈ B) :
    ∃ (U : X.Etale) (t : Point U.left Ω), t ≫ U.hom = s ∧ Set.range U.hom ⊆ (B : Set X) ∧
      ∃ g : FiberIndex s V → (U ⟶ V), ∀ a, t ≫ (g a).left = a.left := by
  classical
  let Φ := Scheme.pointSmallEtale s
  let T := Scheme.Etale.mk B.ι
  obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed B.ι s ⟨_,hb⟩ rfl
  let b := Φ.fiber.elementsMk T (Over.homMk l hl)
  let obj := fun a : FiberIndex s V => Φ.fiber.elementsMk V a
  let S := insert b (Set.finite_range obj).toFinset
  let w := IsCofiltered.inf S ∅
  let h := IsCofiltered.infTo S ∅ (Finset.mem_insert_self b _)
  let f (a) : w ⟶ obj a := IsCofiltered.infTo S ∅
    (Finset.mem_insert_of_mem ((Set.finite_range obj).mem_toFinset.mpr ⟨_,rfl⟩))
  refine ⟨w.obj,w.val.left,Over.w w.val,?_,fun a => (f a).1,
    fun a => congrArg (fun z => z.left) (f a).map_val⟩
  rw [← MorphismProperty.Over.w h.1]
  rintro _ ⟨x,rfl⟩
  exact (h.1.left x).property

lemma separateSections {D Y : Scheme.{u}} (p : Y ⟶ D) [Etale p] [IsSeparated p]
    {A : Type u} [Finite A] (r : A → (D ⟶ Y)) (w : ∀ a, r a ≫ p = 𝟙 _)
    (x : D) (h : Function.Injective (fun a => r a x)) :
    ∃ W : D.Opens, x ∈ W ∧ ∀ y ∈ W, Function.Injective (fun a => r a y) := by
  have cl (a) : IsClosed (Set.range (r a)) := by
    have : IsClosedImmersion (r a ≫ p) := by rw [w]; infer_instance
    have := IsClosedImmersion.of_comp (r a) p
    exact (r a).isClosedEmbedding.isClosed_range
  let T (a b : A) := {y : D | r a y = r b y}
  have ht (a b) : IsClosed (T a b) := by
    have e : T a b = r a ⁻¹' Set.range (r b) := by
      ext y
      change r a y = r b y ↔ ∃ z, r b z = r a y
      refine ⟨fun k => ⟨_,k.symm⟩,?_⟩
      rintro ⟨z,k⟩
      have k' := congrArg p k
      rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,w,w] at k'
      change z = y at k'
      exact k' ▸ k.symm
    rw [e]
    exact (cl b).preimage (r a).continuous
  let B := {q : A × A // q.1 ≠ q.2}
  refine ⟨⟨(⋃ q : B, T q.val.1 q.val.2)ᶜ,
    (isClosed_iUnion_of_finite (fun q => ht _ _)).isOpen_compl⟩,?_,?_⟩
  · intro hx
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hx
    exact q.property (h hq)
  · intro y hy a b k
    exact by_contra fun n => hy (Set.mem_iUnion.mpr ⟨⟨(a,b),n⟩,k⟩)

lemma allSheets {D : Scheme.{u}} (V : X.Etale) [IsSeparated V.hom]
    (q : D ⟶ X) [Etale q] (hg : ∀ z : D, s default ⤳ q z)
    (r : FiberIndex s V → (D ⟶ pullback V.hom q))
    (w : ∀ a, r a ≫ pullback.snd V.hom q = 𝟙 _)
    (inj : ∀ z : D, Function.Injective (fun a => r a z)) [Finite (FiberIndex s V)] :
    ⋃ a, Set.range (r a) = Set.univ := by
  let p := pullback.snd V.hom q
  let b := pullback.fst V.hom q
  have cl (a) : IsClosed (Set.range (r a)) := by
    have : IsClosedImmersion (r a ≫ p) := by rw [show r a ≫ p = 𝟙 _ from w a]; infer_instance
    have := IsClosedImmersion.of_comp (r a) p
    exact (r a).isClosedEmbedding.isClosed_range
  let O := (⋃ a, Set.range (r a))ᶜ
  have ho : IsOpen O := (isClosed_iUnion_of_finite cl).isOpen_compl
  apply Set.eq_univ_of_forall
  intro y
  by_contra hy
  have hs := (hg (p y)).mem_open ((p ≫ q).isOpenMap _ ho) ⟨y,hy,rfl⟩
  obtain ⟨z,hz,ez⟩ := hs
  obtain ⟨l,hl,el⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (p ≫ q) s z ez
  let t := l ≫ p
  let σ (a : FiberIndex s V) : FiberIndex s V :=
    Over.homMk (t ≫ r a ≫ b) (by
      change t ≫ r a ≫ b ≫ V.hom = s
      rw [show b ≫ V.hom = p ≫ q from pullback.condition,← Category.assoc (r a),
        show r a ≫ p = 𝟙 _ from w a,Category.id_comp]
      exact (Category.assoc ..).trans hl)
  have hinj : Function.Injective σ := by
    intro a c h
    have e : t ≫ r a = t ≫ r c := by
      apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc]
        exact congrArg (fun g => g.left) h
      · rw [Category.assoc t,Category.assoc t,w,w]
    exact inj (t default) (congrArg (fun g : Spec (.of Ω) ⟶ pullback V.hom q => g default) e)
  let a : FiberIndex s V := Over.homMk (l ≫ b)
    (by change (l ≫ b) ≫ V.hom = s; rw [Category.assoc,show b ≫ V.hom = p ≫ q from pullback.condition]; exact hl)
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective hinj a
  have eq : t ≫ r c = l := by
    apply pullback.hom_ext
    · rw [Category.assoc]; exact congrArg (fun g => g.left) hc
    · rw [Category.assoc,w,Category.comp_id]
  exact hz (Set.mem_iUnion.mpr ⟨c,t default,by rw [← Scheme.Hom.comp_apply,eq,el]⟩)

lemma splitNear (V : X.Etale) [IsSeparated V.hom] [QuasiCompact V.hom]
    (B : X.Opens) (hb : s default ∈ B) (gen : ∀ y ∈ B, s default ⤳ y) :
    ∃ (D : Scheme.{u}) (_ : Nonempty D) (q : D ⟶ X) (_ : Etale q),
      Nonempty ((presheafToSheaf D.smallEtaleTopology (Type u)).obj
        (yoneda.obj ((change q).obj V)) ≅ (constantSet D).obj (FiberIndex s V)) := by
  have : Finite (FiberIndex s V) := finiteGeometricFiber s V
  obtain ⟨U,t,ht,hu,g,hg⟩ := pointedFamily s V B hb
  let p := pullback.snd V.hom U.hom
  let b := pullback.fst V.hom U.hom
  let r (a : FiberIndex s V) := pullback.lift (g a).left (𝟙 U.left)
    ((MorphismProperty.Over.w (g a)).trans (Category.id_comp _).symm)
  have wr (a) : r a ≫ p = 𝟙 _ := pullback.lift_snd ..
  have er (a) : r a ≫ b = (g a).left := pullback.lift_fst ..
  have inj : Function.Injective (fun a => r a (t default)) := by
    intro a c he
    have eq := EtaLocSys.sectionThrough p (r c) (wr c) (t ≫ r a) (by
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z default]
      exact ⟨_,he.symm⟩)
    rw [← Category.assoc,Category.assoc t,wr,Category.comp_id] at eq
    apply Over.OverMorphism.ext
    calc
      a.left = (t ≫ r a) ≫ b := by rw [Category.assoc,er,hg]
      _ = (t ≫ r c) ≫ b := by rw [eq]
      _ = c.left := by rw [Category.assoc,er,hg]
  obtain ⟨W,hw,hsep⟩ := separateSections p r wr (t default) inj
  let q := W.ι ≫ U.hom
  let r' (a : FiberIndex s V) := pullback.lift (W.ι ≫ (g a).left) (𝟙 W.toScheme)
    (show (W.ι ≫ (g a).left) ≫ V.hom = 𝟙 _ ≫ q by
      rw [Category.assoc,MorphismProperty.Over.w,Category.id_comp])
  have wr' (a) : r' a ≫ pullback.snd V.hom q = 𝟙 _ := pullback.lift_snd ..
  let k := pullback.lift (pullback.fst V.hom q) (pullback.snd V.hom q ≫ W.ι)
    (f := V.hom) (g := U.hom) (by rw [Category.assoc]; exact pullback.condition)
  have wk (a) : r' a ≫ k = W.ι ≫ r a := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, er]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, wr', Category.id_comp,
        Category.assoc, wr]
      exact (Category.comp_id W.ι).symm
  have sep (z : W.toScheme) : Function.Injective (fun a => r' a z) := by
    intro a c e
    apply hsep _ z.property
    have eq := congrArg k e
    change k (r' a z) = k (r' c z) at eq
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, wk, wk] at eq
    exact eq
  have cov := allSheets s V q (fun z => gen _ (hu ⟨W.ι z,rfl⟩)) r' wr' sep
  have := EtaLocSys.subcanonical W.toScheme
  let d : (constantSet W.toScheme).obj (FiberIndex s V) ≅
      W.toScheme.smallEtaleTopology.yoneda.obj ((change q).obj V) :=
    EtaLocSys.splitConstant (MorphismProperty.Over.mkIdTerminal @Etale W.toScheme)
      (fun a => MorphismProperty.Over.homMk (r' a) (wr' a)) cov (by
        intro a c z y he
        change r' a z = r' c y at he
        have hz := congrArg (pullback.snd V.hom q) he
        rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,wr',wr'] at hz
        change z = y at hz
        subst y
        exact sep _ he)
  refine ⟨W.toScheme,⟨⟨_,hw⟩⟩,q,inferInstance,⟨?_⟩⟩
  exact asIso ((sheafificationAdjunction W.toScheme.smallEtaleTopology (Type u)).counit.app
    (W.toScheme.smallEtaleTopology.yoneda.obj ((change q).obj V))) ≪≫ d.symm

end Splitting

def cyclicAbBase {Y : Scheme.{u}} (f : Y ⟶ X) (V : X.Etale) (n : ℕ) :
    (inverseImage AddCommGrpCat f).obj (cyclicAb V n) ≅ cyclicAb ((change f).obj V) n := by
  let L := inverseImage AddCommGrpCat.{u} f
  have : PreservesFiniteColimits L := (EtaImages.groups.1.2.1 f).2.1
  have : PreservesFiniteLimits L := (EtaImages.groups.1.2.1 f).1
  have : L.Additive := L.additive_of_preserves_binary_products
  let e := freeAbBase f V
  refine PreservesCokernel.iso L (n • 𝟙 (freeAb V)) ≪≫
    cokernel.mapIso _ (n • 𝟙 (freeAb ((change f).obj V))) e e ?_
  rw [L.map_nsmul,L.map_id,Preadditive.nsmul_comp,Preadditive.comp_nsmul,
    Category.id_comp,Category.comp_id]

lemma splitCyclic (V : X.Etale) [IsSeparated V.hom] [QuasiCompact V.hom]
    (n : ℕ) (hn : 0 < n) : LocallySplit (cyclicAb V n) := by
  intro Y _ _ i
  let W := (change i).obj V
  have : IsSeparated W.hom := inferInstanceAs (IsSeparated (pullback.snd V.hom i))
  have : QuasiCompact W.hom := inferInstanceAs (QuasiCompact (pullback.snd V.hom i))
  obtain ⟨B,x,hx,hg⟩ := genericWindow (X := Y)
  let K := SeparableClosure (Y.residueField x)
  let s : Point Y K := (Scheme.SpecToEquivOfField K Y).symm
    ⟨x,CommRingCat.ofHom (algebraMap (Y.residueField x) K)⟩
  have es : s default = x := by simp [s]
  have : Finite (FiberIndex s W) := finiteGeometricFiber s W
  obtain ⟨D,hd,q,hq,⟨e⟩⟩ := splitNear s W B (es.symm ▸ hx) (by rw [es]; exact hg)
  refine ⟨D,hd,q,hq,(cyclicConstant q W e n hn).iso ?_⟩
  exact pullComp q i _ rfl _ ≪≫ (inverseImage AddCommGrpCat q).mapIso (cyclicAbBase i V n)

theorem splitSum [QuasiSeparatedSpace X] (h : CyclicSum X F) : LocallySplit F := by
  induction h with
  | empty => exact splitZero
  | single U n hn =>
    let V := (Scheme.AffineEtale.Spec X).obj U
    have : IsAffine V.left := by change IsAffine (Spec U.left.unop); infer_instance
    have : CompactSpace V.left := inferInstance
    have : QuasiCompact V.hom := quasiCompact_of_compactSpace (X := V.left) (Y := X) V.hom
    have : IsSeparated V.hom := by
      change IsSeparated (show V.left ⟶ X from V.hom)
      infer_instance
    exact splitCyclic V n hn
  | add _ _ h g => exact splitCoprod h g

theorem strata : Specs.GeoVolumeTwo.EtaCurveStrata.strata.{u} := by
  intro k _ _ X p _ hd F A h f
  have : AlgebraicGeometry.IsNoetherian X := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  have hs := splitSum h
  exact ⟨partition hs ⊤,partition (splitSubobject hs (kernel.ι f)) ⊤,
    partition (splitQuotient hs (factorThruImageSubobject f)) ⊤,boundedImage h f⟩

end GeoVolumeTwo.EtaCurveStrata
