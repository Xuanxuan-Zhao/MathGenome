import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SupportPair
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SheafMicro
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u v
namespace JointExpansions.AN19
open SheafSpec PairSpec
local instance vecFilteredPair : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))
variable {X Y : TopCat.{u}}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Presheaf in
lemma injectiveRestriction (I : VectorSheaf X) [hI : Injective I] {U V : Opens X}
    (i : V ⟶ U) : Epi (I.obj.map i.op) := by
  have : Injective I.obj := (sheafificationAdjunction _ _).map_injective I hI
  let M := I.obj.obj (op V)
  let a : freeYoneda V M ⟶ freeYoneda U M :=
    { app := fun W => Sigma.map' ((yoneda.map i).app W) (fun _ => 𝟙 M)
      naturality := by intro A B j; apply Sigma.hom_ext; intro t; simp [freeYoneda] }
  have : Mono a := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
    intro W
    by_cases h : Nonempty (W.unop ⟶ V)
    · let b : (freeYoneda U M).obj W ⟶ (freeYoneda V M).obj W :=
        Sigma.desc (fun _ => Sigma.ι (fun _ : W.unop ⟶ V => M) h.some)
      refine mono_of_mono_fac (f := b) (h := 𝟙 _) ?_
      show a.app W ≫ b = 𝟙 _
      apply Sigma.hom_ext
      intro t
      simp [a,b, Subsingleton.elim h.some t, freeYoneda]
    · constructor
      intro Z g k e
      have z : 𝟙 ((freeYoneda V M).obj W) = 0 := by
        apply Sigma.hom_ext
        exact fun t => (h ⟨t⟩).elim
      simpa only [Category.comp_id] using (show g ≫ 𝟙 _ = k ≫ 𝟙 _ by rw [z]; simp)
  obtain ⟨g,hg⟩ := Injective.factors (freeYonedaHomEquiv.symm (𝟙 M) :
    freeYoneda V M ⟶ I.obj) a
  have eq : freeYonedaHomEquiv g ≫ I.obj.map i.op = 𝟙 M := by
    have hh := congrArg freeYonedaHomEquiv hg
    rw [Equiv.apply_symm_apply] at hh
    rw [← hh]
    simp [freeYonedaHomEquiv, a, ← g.naturality, freeYoneda]
  exact epi_of_epi_fac eq

private lemma seqOfExact {S : ShortComplex (CochainComplex Vec.{u} ℤ)}
    (h : S.ShortExact) : sequence S :=
  ⟨h, fun q => ⟨h.homology_exact₃ q _ rfl, h.homology_exact₁ q _ rfl, h.homology_exact₂ q⟩⟩

private lemma pairExact (D : Opens X) (I : VectorCochains X) [∀ n, Injective (I.X n)]
    (F : ((Opens X)ᵒᵖ ⥤ Vec.{u}) ⥤ Vec.{u}) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    sequence ((pair D I).map (F.mapHomologicalComplex _)) := by
  apply seqOfExact
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let r := MicroSpec.restriction D (I.X n).obj
  have : Epi r := by
    refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ ?_
    intro U
    exact injectiveRestriction (I.X n) (homOfLE inf_le_left)
  have h : (ShortComplex.mk (kernel.ι r) r (kernel.condition r)).ShortExact :=
    { exact := ShortComplex.exact_kernel r }
  exact h.map_of_exact F

theorem pairSequences : PairSpec.pairSequences.{u} := by
  intro X D I hi
  refine ⟨fun U => pairExact D I ((evaluation _ Vec.{u}).obj (op U)), fun x => ?_⟩
  let : AB5OfSize.{u,u} Vec.{u} := ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u})⟩
  unfold TopCat.Presheaf.stalkFunctor
  refine @pairExact _ D I hi _ ?_ ?_ ?_
  · infer_instance
  · infer_instance

open DerivedCategory in
private lemma compareInjectives {C : Type*} [Category* C] [Abelian C]
    {K I J : CochainComplex C ℤ} [I.IsKInjective] [J.IsKInjective]
    (a : K ⟶ I) (b : K ⟶ J) [QuasiIso a] [QuasiIso b]
    (F : C ⥤ Vec.{u}) [F.Additive] (q : ℤ) :
    Nonempty (((F.mapHomologicalComplex _).obj I).homology q ≅
      ((F.mapHomologicalComplex _).obj J).homology q) := by
  let := HasDerivedCategory.standard C
  let P := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e : Qh.obj (P.obj I) ≅ Qh.obj (P.obj J) :=
    (quotientCompQhIso C).app I ≪≫ (asIso (Q.map a)).symm ≪≫
      asIso (Q.map b) ≪≫ (quotientCompQhIso C).symm.app J
  obtain ⟨f,hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (P.obj I) J).surjective e.hom
  obtain ⟨g,hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (P.obj J) I).surjective e.inv
  let t : P.obj I ≅ P.obj J :=
    ⟨f,g, (CochainComplex.IsKInjective.Qh_map_bijective (P.obj I) I).injective
      (by rw [Functor.map_comp, hf, hg, Iso.hom_inv_id, Qh.map_id]),
      (CochainComplex.IsKInjective.Qh_map_bijective (P.obj J) J).injective
      (by rw [Functor.map_comp, hg, hf, Iso.inv_hom_id, Qh.map_id])⟩
  let d := F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)
  let h := HomotopyCategory.homologyFunctorFactors Vec.{u} (ComplexShape.up ℤ) q
  exact ⟨h.symm.app _ ≪≫ (HomotopyCategory.homologyFunctor _ _ q).mapIso
    (d.symm.app I ≪≫ (F.mapHomotopyCategory _).mapIso t ≪≫ d.app J) ≪≫ h.app _⟩

local instance supportedAdd (D : Opens X) : (MicroSpec.supported D).Additive where
  map_add {A B} f g := by
    apply (cancel_mono (kernel.ι (MicroSpec.restriction D B))).mp
    simp [MicroSpec.supported, Preadditive.add_comp, Preadditive.comp_add]

local instance stalkAdd (x : X) : (TopCat.Presheaf.stalkFunctor Vec.{u} x).Additive where
  map_add {A B} f g := by
    apply TopCat.Presheaf.stalk_hom_ext A
    intro U h
    simp [Preadditive.comp_add]

local instance supportAdd (D : Opens X) (x : X) : (MicroSpec.supportedStalk D x).Additive := by
  unfold MicroSpec.supportedStalk
  constructor
  intro A B f g
  change (TopCat.Presheaf.stalkFunctor _ x).map ((MicroSpec.supported D).map (f.hom + g.hom)) = _
  rw [Functor.map_add, Functor.map_add]
  rfl

lemma localShift [EnoughInjectives (VectorSheaf X)]
    (K : VectorCochains X) (b n c : ℤ) [K.IsStrictlyGE b] [(K⟦n⟧).IsStrictlyGE c]
    (Z : Set X) (x : X) (q : ℤ) :
    Nonempty (MicroSpec.localCohomology (K⟦n⟧) c Z x q ≅
      MicroSpec.localCohomology K b Z x (n+q)) := by
  obtain ⟨a,ha,ia,ba⟩ := resolution_spec K b
  obtain ⟨d,hd,id,bd⟩ := resolution_spec (K⟦n⟧) c
  have := CochainComplex.isKInjective_of_injective (MicroSpec.resolution.{u} K b) b
  have := CochainComplex.isKInjective_of_injective (MicroSpec.resolution.{u} (K⟦n⟧) c) c
  let F := MicroSpec.supportedStalk (⟨interior Zᶜ, isOpen_interior⟩ : Opens X) x
  obtain ⟨e⟩ := compareInjectives d ((shiftFunctor _ n).map a) F q
  let T := F.mapHomologicalComplex (ComplexShape.up ℤ)
  exact ⟨e ≪≫ HomologicalComplex.homologyMapIso ((T.commShiftIso n).app _) q ≪≫
    (CochainComplex.ShiftSequence.shiftIso _ n q _ rfl).app _⟩

theorem shiftSupport : PairSpec.shiftSupport.{u,v} := by
  intro X _ E _ _ _ _ K b n c _ _
  have h (Z : Set X) (x : X) :
      (∀ q, IsZero (MicroSpec.localCohomology (K⟦n⟧) c Z x q)) ↔
      ∀ q, IsZero (MicroSpec.localCohomology K b Z x q) := by
    constructor
    · intro H q
      obtain ⟨e⟩ := localShift K b n c Z x (q-n)
      rw [show n+(q-n) = q by omega] at e
      exact (H _).of_iso e.symm
    · intro H q
      exact (H _).of_iso (localShift K b n c Z x q).some
  simp only [MicroSpec.microsupport, h]

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms in
private lemma pullExact (i : Y ⟶ X) (A : Type*) [Category.{u} A]
    {FA : A → A → Type*} {CA : A → Type u} [∀ a b, FunLike (FA a b) (CA a) (CA b)]
    [ConcreteCategory A FA] [HasColimits A] [HasLimits A] [PreservesLimits (forget A)]
    [PreservesFilteredColimits (forget A)] [(forget A).ReflectsIsomorphisms] :
    PreservesFiniteLimits (TopCat.Sheaf.pullback A i) := by
  unfold TopCat.Sheaf.pullback
  apply CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits

lemma closedEpi (i : Y ⟶ X) (hi : Topology.IsClosedEmbedding i)
    {F G : VectorSheaf Y} (f : F ⟶ G) [Epi f] : Epi ((direct i).map f) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t x hx
  by_cases h : x ∈ Set.range i
  · obtain ⟨y,rfl⟩ := h
    have loc := (TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance
    obtain ⟨V,hV,⟨s,hs⟩,hy⟩ := (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp loc
      ((Opens.map i).obj U) t y hx
    obtain ⟨W,hW,e⟩ := hi.isInducing.isOpen_iff.mp V.isOpen
    let A : Opens X := ⟨W,hW⟩ ⊓ U
    have le : (Opens.map i).obj A ≤ V := by
      intro z hz
      change z ∈ (V : Set Y)
      rw [← e]
      exact hz.1
    let j := (homOfLE le).op
    refine ⟨A,inf_le_right,⟨F.obj.map j s,?_⟩, ?_⟩
    · change f.hom.app _ (F.obj.map j s) = G.obj.map ((Opens.map i).map (homOfLE (show A ≤ U from inf_le_right))).op t
      rw [← ModuleCat.comp_apply, f.hom.naturality, ModuleCat.comp_apply, hs]
      change G.obj.map j (G.obj.map (homOfLE hV).op t) = _
      rw [← G.obj.map_comp_apply]
      congr 2
    · exact ⟨show y ∈ i ⁻¹' W by rw [e]; exact hy, hx⟩
  · let A : Opens X := ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩ ⊓ U
    have e : (Opens.map i).obj A = ⊥ := le_bot_iff.mp fun y hy => (hy.1 ⟨y,rfl⟩).elim
    refine ⟨A, inf_le_right, ⟨0, ?_⟩, h, hx⟩
    exact (ModuleCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty G e).isZero).elim _ _

local instance directAdd (i : Y ⟶ X) : (direct i).Additive where
  map_add := by intros; rfl

lemma directExact (i : Y ⟶ X) (hi : Topology.IsClosedEmbedding i) :
    PreservesFiniteLimits (direct i) ∧ PreservesFiniteColimits (direct i) ∧
    (direct i).PreservesInjectiveObjects := by
  have hl : PreservesFiniteLimits (direct i) := by
    let := (TopCat.Sheaf.pullbackPushforwardAdjunction Vec.{u} i).isRightAdjoint
    exact inferInstanceAs (PreservesFiniteLimits (TopCat.Sheaf.pushforward Vec.{u} i))
  refine ⟨hl, ?_, ?_⟩
  · have iff := (Functor.exact_tfae (direct i)).out 1 4
    refine (iff.mp ?_).2
    intro S h
    have := h.mono_f
    have := h.epi_g
    exact { exact := h.exact.map_of_mono_of_preservesKernel (direct i) h.mono_f inferInstance
            mono_f := inferInstanceAs (Mono ((direct i).map S.f))
            epi_g := closedEpi i hi S.g }
  · have := pullExact i Vec.{u}
    exact ⟨fun h => (TopCat.Sheaf.pullbackPushforwardAdjunction Vec.{u} i).map_injective _ h⟩

abbrev preDirect (i : Y ⟶ X) := (Functor.whiskeringLeft _ _ Vec.{u}).obj (Opens.map i).op

def onSupports (i : Y ⟶ X) (D : Opens X) :
    preDirect i ⋙ MicroSpec.supported D ≅
      MicroSpec.supported ((Opens.map i).obj D) ⋙ preDirect i := by
  let E := (Opens.map i).obj D
  let G := preDirect i
  letI : G.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : PreservesFiniteLimits G := ⟨fun _ => inferInstance⟩
  refine NatIso.ofComponents (fun A =>
    (PreservesKernel.iso G (MicroSpec.restriction E A)).symm) ?_
  intro A B f
  exact kernel_map_comp_preserves_kernel_iso_inv G (MicroSpec.restriction E A)
    (MicroSpec.restriction E B) f (Functor.whiskerLeft (MicroSpec.cut E).op f)
      (by apply NatTrans.ext; funext U; exact f.naturality _)

def onStalks (i : Y ⟶ X) (hi : Topology.IsClosedEmbedding i) (y : Y) :
    preDirect i ⋙ TopCat.Presheaf.stalkFunctor Vec.{u} (i y) ≅
      TopCat.Presheaf.stalkFunctor Vec.{u} y := by
  letI (F : Y.Presheaf Vec.{u}) : IsIso (TopCat.Presheaf.stalkPushforward Vec.{u} i F y) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _ hi.isInducing F y
  refine NatIso.ofComponents (fun F => asIso (TopCat.Presheaf.stalkPushforward Vec.{u} i F y)) ?_
  intro A B f
  apply TopCat.Presheaf.stalk_hom_ext ((TopCat.Presheaf.pushforward _ i).obj A)
  intro U hu
  dsimp
  simp only [TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    TopCat.Presheaf.stalkPushforward_germ_assoc,
    TopCat.Presheaf.stalkFunctor_map_germ]
  exact congrArg (fun t => f.app (op ((Opens.map i).obj U)) ≫ t)
    (TopCat.Presheaf.stalkPushforward_germ Vec.{u} i B U y hu)

def directStalkIso (i : Y ⟶ X) (hi : Topology.IsClosedEmbedding i) (y : Y) (D : Opens X) :
    direct i ⋙ MicroSpec.supportedStalk D (i y) ≅
      MicroSpec.supportedStalk ((Opens.map i).obj D) y :=
  Functor.isoWhiskerLeft (sheafToPresheaf _ _) (
    Functor.isoWhiskerRight (onSupports i D) (TopCat.Presheaf.stalkFunctor Vec.{u} (i y)) ≪≫
    Functor.isoWhiskerLeft (MicroSpec.supported ((Opens.map i).obj D)) (onStalks i hi y))

lemma directBound (i : Y ⟶ X) (K : VectorCochains Y) (b : ℤ) [h : K.IsStrictlyGE b] :
    CochainComplex.IsStrictlyGE (((direct i).mapHomologicalComplex (.up ℤ)).obj K) b := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro n hn
  exact (direct i).map_isZero ((K.isStrictlyGE_iff b).mp h n hn)

theorem closedSupport : PairSpec.closedSupport.{u} := by
  intro X Y _ _ i hi
  obtain ⟨hl,hc,hj⟩ := directExact i hi
  refine ⟨hl,hc,hj,?_⟩
  intro K b hb L
  refine ⟨directBound i K b, ?_⟩
  have hL : L.IsStrictlyGE b := directBound i K b
  intro Z hZ y q
  let D : Opens X := ⟨interior Zᶜ, isOpen_interior⟩
  have eq : (Opens.map i).obj D =
      (⟨interior (i ⁻¹' Z)ᶜ, isOpen_interior⟩ : Opens Y) := by
    apply SetLike.coe_injective
    change i ⁻¹' (interior Zᶜ) = interior (i ⁻¹' Z)ᶜ
    rw [hZ.isOpen_compl.interior_eq, (hZ.preimage i.hom.continuous).isOpen_compl.interior_eq]
    rfl
  obtain ⟨a,ha,ia,ba⟩ := resolution_spec K b
  obtain ⟨d,hd,id,bd⟩ := resolution_spec L b
  let T := (direct i).mapHomologicalComplex (ComplexShape.up ℤ)
  let I : VectorCochains X := T.obj (MicroSpec.resolution.{u} K b)
  have ib : I.IsStrictlyGE b := directBound i _ b
  have ii : ∀ n, Injective (I.X n) := fun n => (direct i).injective_obj_of_injective (ia n)
  have := CochainComplex.isKInjective_of_injective I b
  have := CochainComplex.isKInjective_of_injective (MicroSpec.resolution.{u} L b) b
  have hh : QuasiIso (T.map a) := by unfold T; infer_instance
  obtain ⟨e⟩ := compareInjectives d (T.map a) (MicroSpec.supportedStalk D (i y)) q
  have hz : (MicroSpec.supportedStalk D (i y)).PreservesZeroMorphisms := inferInstance
  have hz2 : (MicroSpec.supportedStalk (⟨interior (i ⁻¹' Z)ᶜ, isOpen_interior⟩ : Opens Y) y).PreservesZeroMorphisms := inferInstance
  let s := directStalkIso i hi y D
  rw [eq] at s
  exact ⟨e ≪≫ HomologicalComplex.homologyMapIso
    ((Functor.mapHomologicalComplexCompIso s (.up ℤ)).app _) q⟩

end JointExpansions.AN19
