import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.CompactFormsCone
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.ConeKernel

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.FormsAtInfinity
/-! The colimit comparison for relative form cones. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open SmoothManifolds
open Specs.Top03.DeRham

universe u

namespace Top03.DeRham

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

def relativeFormsConeLimit_conditional : FormsType.{u} :=
  relativeFormsConeLimitValue

private theorem restrict_nested (S : Manifold n M) (U V : Opens M) (h : V ≤ U) :
    restrictFormsValue S U ≫ restrictBetweenValue S U V h = restrictFormsValue S V := by
  let f := P202.DeRhamComparison.openInclusionMap U V h
  let hf := P202.DeRhamComparison.openInclusionMap_smooth S U V h
  let hg := P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U
  let hh := P202.DeRhamComparison.openSubmanifold_inclusion_smooth S V
  change extendCochain.map (moduleCochainMap (pullbackChainValue (openManifold S U) S
      Subtype.val hg)) ≫
    extendCochain.map (moduleCochainMap (pullbackChainValue (openManifold S V)
      (openManifold S U) f hf)) = extendCochain.map
        (moduleCochainMap (pullbackChainValue (openManifold S V) S Subtype.val hh))
  rw [← Functor.map_comp]
  apply congrArg extendCochain.map
  ext q x
  apply Subtype.ext
  exact (FormPullbackResults.pullback_comp (openManifold S V) (openManifold S U) S
    f Subtype.val hf hg (differential _ _ f hf) (differential _ _ Subtype.val hg)
    (differential (openManifold S V) S Subtype.val hh)
    (differential_spec _ _ f hf) (differential_spec _ _ Subtype.val hg)
    (differential_spec (openManifold S V) S Subtype.val hh) q x.val).symm

private theorem transition_germ (S : Manifold n M) (K L : Compacts M) (h : K ≤ L) :
    formsOutsideCompactMapValue S K L h ≫ formsAtInfinityOfValue S L =
      formsAtInfinityOfValue S K := by
  classical
  ext q x
  change (Module.DirectLimit.of ℝ (Compacts M)
    (fun J => (formsOutsideCompactValue S J).X q) (compactTransition S q) L)
      (compactTransition S q K L h x) =
    Module.DirectLimit.of ℝ (Compacts M)
      (fun J => (formsOutsideCompactValue S J).X q) (compactTransition S q) K x
  exact Module.DirectLimit.of_f

private abbrev evalAt (q : ℤ) :=
  eval (ModuleCat.{u} ℝ) (ComplexShape.up ℤ) q

private theorem degreeCocone_w (S : Manifold n M) (laws : RelativeFormsConeLaws S)
    (q : ℤ) (t : Cocone (relativeFormsConeDiagram S laws ⋙ evalAt q))
    (K L : Compacts M) (h : K ≤ L) (x : (relativeFormsConeStage S K).X q) :
    t.ι.app L (x.1, (formsOutsideCompactMapValue S K L h).f (q + (-1)) x.2) =
      t.ι.app K x :=
  congrArg (fun m => (m : (relativeFormsConeStage S K).X q ⟶ t.pt) x)
    (t.w (homOfLE h))

private def degreeSecond (S : Manifold n M) (laws : RelativeFormsConeLaws S)
    (q : ℤ) (t : Cocone (relativeFormsConeDiagram S laws ⋙ evalAt q)) (K : Compacts M) :
    (formsOutsideCompactValue S K).X (q + (-1)) →ₗ[ℝ] t.pt := by
  let f : (relativeFormsConeStage S K).X q ⟶ t.pt := t.ι.app K
  change (formsValue (openManifold S (compactComplementValue S K))).X (q + (-1)) →ₗ[ℝ] t.pt
  exact f.hom.comp (LinearMap.inr ℝ _ _)

private theorem degreeSecond_w (S : Manifold n M) (laws : RelativeFormsConeLaws S)
    (q : ℤ) (t : Cocone (relativeFormsConeDiagram S laws ⋙ evalAt q))
    (K L : Compacts M) (h : K ≤ L) (b : (formsOutsideCompactValue S K).X (q + (-1))) :
    degreeSecond S laws q t L (compactTransition S (q + (-1)) K L h b) =
      degreeSecond S laws q t K b :=
  degreeCocone_w S laws q t K L h (0, b)

private def degreeDesc (S : Manifold n M) (laws : RelativeFormsConeLaws S)
    (q : ℤ) (t : Cocone (relativeFormsConeDiagram S laws ⋙ evalAt q)) :
    (relativeFormsConeLimitValue S).X q ⟶ t.pt := by
  classical
  let s := q + (-1)
  let lift := Module.DirectLimit.lift ℝ (Compacts M)
    (fun K => (formsOutsideCompactValue S K).X s) (compactTransition S s)
    (degreeSecond S laws q t) (degreeSecond_w S laws q t)
  exact ModuleCat.ofHom
    (((t.ι.app ⊥).hom.comp (LinearMap.inl ℝ _ _)).coprod lift)

private theorem degreeDesc_fac (S : Manifold n M) (laws : RelativeFormsConeLaws S)
    (q : ℤ) (t : Cocone (relativeFormsConeDiagram S laws ⋙ evalAt q)) (K : Compacts M)
    (x : (relativeFormsConeStage S K).X q) :
    degreeDesc S laws q t ((relativeFormsConeStageMap S laws K).f q x) =
      t.ι.app K x := by
  classical
  rcases x with ⟨a, b⟩
  have ha := degreeCocone_w S laws q t ⊥ K bot_le (a, 0)
  change t.ι.app K (a, (formsOutsideCompactMapValue S ⊥ K bot_le).f (q + (-1)) 0) =
    t.ι.app ⊥ (a, 0) at ha
  rw [map_zero] at ha
  let t₀ : (relativeFormsConeStage S ⊥).X q ⟶ t.pt := t.ι.app ⊥
  let tK : (relativeFormsConeStage S K).X q ⟶ t.pt := t.ι.app K
  change tK (a, 0) = t₀ (a, 0) at ha
  change t₀ (a, 0) + Module.DirectLimit.lift ℝ (Compacts M)
    (fun J => (formsOutsideCompactValue S J).X (q + (-1))) (compactTransition S (q + (-1)))
    (degreeSecond S laws q t) (degreeSecond_w S laws q t)
    (Module.DirectLimit.of ℝ (Compacts M) _ _ K b) = _
  calc
    _ = tK (a, 0) + tK (0, b) :=
      congrArg₂ (· + ·) ha.symm
        (Module.DirectLimit.lift_of (degreeSecond S laws q t) (degreeSecond_w S laws q t)
          (i := K) b)
    _ = tK ((a, 0) + (0, b)) := (tK.hom.map_add (a, 0) (0, b)).symm
    _ = tK (a, b) :=
      congrArg (fun x : (relativeFormsConeStage S K).X q => tK x)
        (Prod.ext (add_zero a) (zero_add b))

private def degreeIsColimit (hrep : FormsAtInfinityRepresentative.{u})
    (S : Manifold n M) (laws : RelativeFormsConeLaws S) (q : ℤ) :
    IsColimit ((evalAt q).mapCocone (relativeFormsConeCocone S laws)) where
  desc := degreeDesc S laws q
  fac t K := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact degreeDesc_fac S laws q t K
  uniq t m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    obtain ⟨K, c, hc⟩ := hrep S (q + (-1)) b
    have hx : (relativeFormsConeStageMap S laws K).f q (a, c) = (a, b) := by
      change (a, (formsAtInfinityOfValue S K).f (q + (-1)) c) = (a, b)
      rw [hc]
    have h := congrArg (fun f => (f : (relativeFormsConeStage S K).X q ⟶ t.pt) (a, c))
      (hm K)
    change m ((relativeFormsConeStageMap S laws K).f q (a, c)) = t.ι.app K (a, c) at h
    change m (a, b) = degreeDesc S laws q t (a, b)
    rw [← hx, h]
    exact (degreeDesc_fac S laws q t K (a, c)).symm

theorem relativeFormsConeColimit_conditional
    (hsys : FormsOutsideCompactSystem.{u}) (hstage : RestrictAtInfinityStage.{u})
    (hrep : FormsAtInfinityRepresentative.{u}) : RelativeFormsConeColimit.{u} := by
  intro n M _ S
  let laws : RelativeFormsConeLaws S :=
    { restrict_comp := fun K L h => restrict_nested S _ _ (Set.compl_subset_compl.mpr h)
      transition_id := (hsys S).1
      transition_comp := (hsys S).2
      restrict_germ := hstage S
      transition_germ := transition_germ S }
  exact ⟨laws, ⟨isColimitOfEval _ _ (degreeIsColimit hrep S laws)⟩⟩

def compactFormsToCone_conditional : CompactFormsToConeType.{u} :=
  compactFormsToConeValue

theorem compactFormsToConeQuasiIso_conditional
    (hk : RestrictAtInfinityKernel.{u}) (hs : RestrictAtInfinitySurjective.{u}) :
    CompactFormsToConeQuasiIso.{u} := by
  intro n M _ S
  obtain ⟨h, ⟨hlim⟩⟩ := hk S
  refine ⟨h, ?_⟩
  let r := restrictAtInfinityValue S
  let k := compactFormsInclusionValue S
  let e := hlim.conePointUniqueUpToIso (kernelIsKernel r)
  have he : e.hom = kernel.lift r k h := by
    apply (cancel_mono (kernel.ι r)).mp
    rw [kernel.lift_ι]
    exact hlim.conePointUniqueUpToIso_hom_comp (kernelIsKernel r) WalkingParallelPair.zero
  have : IsIso (kernel.lift r k h) := he ▸ inferInstanceAs (IsIso e.hom)
  have : QuasiIso (ConeKernelSpec.kernelToRelativeCone r) :=
    quasiIso_kernelToRelativeCone r (hs S)
  change QuasiIso (kernel.lift r k h ≫ ConeKernelSpec.kernelToRelativeCone r)
  infer_instance

theorem compactFormsToConeApply_conditional : CompactFormsToConeApply.{u} := by
  intro n M _ S h q x
  let r := restrictAtInfinityValue S
  let k := compactFormsInclusionValue S
  have hx := congrArg (fun f => (f : (compactFormsValue S).X q ⟶ (formsValue S).X q) x)
    (congr_hom (kernel.lift_ι r k h) q)
  change (kernel.ι r).f q ((kernel.lift r k h).f q x) = k.f q x at hx
  change ((kernel.ι r).f q ((kernel.lift r k h).f q x), 0) = (k.f q x, 0)
  rw [hx]

private theorem pullback_chain_field {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N) (hf : MapData.IsSmoothMap S T f)
    (q : ℕ) (ω : (calculus T).forms q) :
    ((pullbackChainValue S T f hf).map q ω).val =
      FormPullbackData.pullbackField S T f (differential S T f hf) ω.val := rfl

private theorem pullback_chain_zero {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N) (hf : MapData.IsSmoothMap S T f)
    (q : ℕ) (ω : (calculus T).forms q) (h : ∀ p, ω.val (f p) = 0) :
    (pullbackChainValue S T f hf).map q ω = 0 := by
  apply Subtype.ext
  rw [pullback_chain_field]
  funext p
  simp only [FormPullbackData.pullbackField, h p, map_zero]
  rfl

private theorem restriction_zero_of_support (S : Manifold n M) (U : Opens M) (q : ℕ)
    (a : (formsValue S).X (q : ℤ))
    (h : ∀ p : U, ((formsDegree S q).hom a).val p.val = 0) :
    (restrictFormsValue S U).f (q : ℤ) a = 0 := by
  let T := openManifold S U
  let hf := P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U
  let f := pullbackChainValue T S Subtype.val hf
  have hdegree : (restrictFormsValue S U).f (q : ℤ) =
      (formsDegree S q).hom ≫ ModuleCat.ofHom (f.map q) ≫ (formsDegree T q).inv :=
    extendMap_f (moduleCochainMap f) ComplexShape.embeddingUpNat rfl
  rw [hdegree]
  change (formsDegree T q).inv (f.map q ((formsDegree S q).hom a)) = 0
  have hz : f.map q ((formsDegree S q).hom a) = 0 :=
    pullback_chain_zero T S Subtype.val hf q ((formsDegree S q).hom a) h
  rw [hz, map_zero]

theorem compactFormsToConeRepresentative_conditional : CompactFormsToConeRepresentative.{u} := by
  intro n M _ S laws h K q x
  dsimp only
  intro hs
  constructor
  · apply restriction_zero_of_support
    intro p
    by_contra hp
    exact p.property (hs (subset_closure hp))
  · rw [compactFormsToConeApply_conditional]
    change (_, (formsAtInfinityOfValue S K).f ((q : ℤ) + (-1)) 0) = (_, 0)
    rw [map_zero]
    rfl

end Top03.DeRham

universe v8_closure_a3ddd2a53ba7ebac_u0
def _root_.«Top03».«DeRham».«compactFormsToCone» : _root_.«Specs».«Top03».«DeRham».«CompactFormsToConeType».{v8_closure_a3ddd2a53ba7ebac_u0} :=
  @_root_.«Top03».«DeRham».«compactFormsToCone_conditional».{v8_closure_a3ddd2a53ba7ebac_u0}
theorem _root_.«Top03».«DeRham».«compactFormsToConeApply» : _root_.«Specs».«Top03».«DeRham».«CompactFormsToConeApply».{v8_closure_a3ddd2a53ba7ebac_u0} :=
  @_root_.«Top03».«DeRham».«compactFormsToConeApply_conditional».{v8_closure_a3ddd2a53ba7ebac_u0}
theorem _root_.«Top03».«DeRham».«compactFormsToConeQuasiIso» : _root_.«Specs».«Top03».«DeRham».«CompactFormsToConeQuasiIso».{v8_closure_a3ddd2a53ba7ebac_u0} :=
  @_root_.«Top03».«DeRham».«compactFormsToConeQuasiIso_conditional».{v8_closure_a3ddd2a53ba7ebac_u0} (@_root_.«Top03».«DeRham».«restrictAtInfinity_kernel».{v8_closure_a3ddd2a53ba7ebac_u0}) (@_root_.«Top03».«DeRham».«restrictAtInfinity_surjective».{v8_closure_a3ddd2a53ba7ebac_u0})
theorem _root_.«Top03».«DeRham».«compactFormsToConeRepresentative» : _root_.«Specs».«Top03».«DeRham».«CompactFormsToConeRepresentative».{v8_closure_a3ddd2a53ba7ebac_u0} :=
  @_root_.«Top03».«DeRham».«compactFormsToConeRepresentative_conditional».{v8_closure_a3ddd2a53ba7ebac_u0}
theorem _root_.«Top03».«DeRham».«relativeFormsConeColimit» : _root_.«Specs».«Top03».«DeRham».«RelativeFormsConeColimit».{v8_closure_a3ddd2a53ba7ebac_u0} :=
  @_root_.«Top03».«DeRham».«relativeFormsConeColimit_conditional».{v8_closure_a3ddd2a53ba7ebac_u0} (@_root_.«Top03».«DeRham».«formsOutsideCompact_system».{v8_closure_a3ddd2a53ba7ebac_u0}) (@_root_.«Top03».«DeRham».«restrictAtInfinity_stage».{v8_closure_a3ddd2a53ba7ebac_u0}) (@_root_.«Top03».«DeRham».«formsAtInfinity_representative».{v8_closure_a3ddd2a53ba7ebac_u0})
def _root_.«Top03».«DeRham».«relativeFormsConeLimit» : _root_.«Specs».«Top03».«DeRham».«FormsType».{v8_closure_a3ddd2a53ba7ebac_u0} :=
  @_root_.«Top03».«DeRham».«relativeFormsConeLimit_conditional».{v8_closure_a3ddd2a53ba7ebac_u0}
