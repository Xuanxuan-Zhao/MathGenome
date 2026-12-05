import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.UniversalCoverDeckAction
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalMonodromy
import MathGenome.Internal.AlgebraCore.Specs.P103.Ch01.BalancedTensor

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Top03Specs.UniversalCoverChainModel

open CategoryTheory CategoryTheory.Limits Opposite P202.Cellular P202Specs.Topology
open Top03.UniversalCoverDeckAction Top03.SingularSimplexLifts
open P202Specs.SingularChains (Simplex boundary degreeEmbedding)
open Top03Specs.LocalSingular (generator chainsNat cochainsNat chains cochains
  chainsCoeff cochainsCoeff simplicialCoeff cosimplicialCoeff cochainEmbedding chainDegree cochainDegree)
open scoped Simplicial

universe u v
variable {X : Type u} [TopologicalSpace X] {b : X} {hc : DeckContinuous b}

abbrev V (b : X) (L : Top03Specs.LocalSystem.{u,v} X) :=
  (Top03Specs.LocalMonodromy.evaluate b).obj L

-- The action datum is an explicit parameter of the tensor and Hom below.
abbrev tensorTerm (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} X) (n : ℕ) :=
  letI := A.rightModule n
  P103.BalancedTensor.Tensor (GroupRing b) (CoverChains b n) (V b L)

abbrev homTerm (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} X) (n : ℕ) :=
  letI := A.leftModule n
  CoverChains b n →ₗ[GroupRing b] V b L

def pure (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} X) {n : ℕ}
    (c : CoverChains b n) (a : V b L) : tensorTerm A L n :=
  letI := A.rightModule n
  P103.BalancedTensor.tmul (GroupRing b) c a

def rightBoundary (A : ChainActions b hc) (n : ℕ) :
    letI := A.rightModule (n+1)
    letI := A.rightModule n
    CoverChains b (n+1) →ₗ[(GroupRing b)ᵐᵒᵖ] CoverChains b n :=
  letI := A.rightModule (n+1)
  letI := A.rightModule n
  { toAddHom := (boundary ℤ ℤ (CoverCat b) n).toAddHom
    map_smul' := A.right_boundary n }

def leftBoundary (A : ChainActions b hc) (n : ℕ) :
    letI := A.leftModule (n+1)
    letI := A.leftModule n
    CoverChains b (n+1) →ₗ[GroupRing b] CoverChains b n :=
  letI := A.leftModule (n+1)
  letI := A.leftModule n
  { toAddHom := (boundary ℤ ℤ (CoverCat b) n).toAddHom
    map_smul' := A.left_boundary n }

structure TensorModel (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} X)
    (C : ChainComplex (ModuleCat.{max u v} ℤ) ℕ) where
  degree : ∀ n, C.X n ≅ ModuleCat.of ℤ (tensorTerm A L n)
  differential : ∀ (n : ℕ) (c : CoverChains b (n+1)) (a : V b L),
      (degree n).hom (C.d (n+1) n ((degree (n+1)).inv (pure A L c a))) =
        pure A L (boundary ℤ ℤ (CoverCat b) n c) a

structure HomModel (A : ChainActions b hc) (L : Top03Specs.LocalSystem.{u,v} X)
    (C : CochainComplex (ModuleCat.{max u v} ℤ) ℕ) where
  degree : ∀ n, C.X n ≅ ModuleCat.of ℤ (homTerm A L n)
  differential : ∀ (n : ℕ) (h : homTerm A L n) (c : CoverChains b (n+1)),
      (degree (n+1)).hom (C.d n (n+1) ((degree n).inv h)) c =
        h (boundary ℤ ℤ (CoverCat b) n c)


abbrev chainCoeffNat {L K : Top03Specs.LocalSystem.{u,v} (TopCat.of X)} (η : L ⟶ K) :=
  (AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialCoeff η)

abbrev cochainCoeffNat {L K : Top03Specs.LocalSystem.{u,v} (TopCat.of X)} (η : L ⟶ K) :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map (cosimplicialCoeff η)

/-- Both comparisons use the same deck modules. The formulas hold for every lift. -/
structure Models (b : X) where
  continuousDeck : DeckContinuous b
  actions : ChainActions b continuousDeck
  tensor : Top03Specs.LocalSystem.{u,v} (TopCat.of X) → ChainComplex (ModuleCat.{max u v} ℤ) ℕ
  hom : Top03Specs.LocalSystem.{u,v} (TopCat.of X) → CochainComplex (ModuleCat.{max u v} ℤ) ℕ
  tensorModel : ∀ L, TensorModel actions L (tensor L)
  homModel : ∀ L, HomModel actions L (hom L)
  tensorIso : ∀ L, tensor L ≅ chainsNat L
  homIso : ∀ L, hom L ≅ cochainsNat L
  tensorFormula : ∀ L n (s : Simplex (TopCat.of X) n)
      (t : Lifts (E := CoverCat b) (endpoint b) s) (path : PathClass b (vertex s 0)),
      (pathPoint path).val = vertex t.val 0 → ∀ a : V b L,
      (tensorIso L).hom.f n (((tensorModel L).degree n).inv
        (pure actions L (Finsupp.single t.val 1) a)) =
          generator L s (Top03Specs.LocalSystem.transport L path a)
  homFormula : ∀ L n (s : Simplex (TopCat.of X) n)
      (t : Lifts (E := CoverCat b) (endpoint b) s) (path : PathClass b (vertex s 0)),
      (pathPoint path).val = vertex t.val 0 → ∀ h : homTerm actions L n,
      (homIso L).hom.f n (((homModel L).degree n).inv h) s =
        Top03Specs.LocalSystem.transport L path (h (Finsupp.single t.val 1))
  tensorCoeff : ∀ {L K}, (L ⟶ K) → (tensor L ⟶ tensor K)
  homCoeff : ∀ {L K}, (L ⟶ K) → (hom L ⟶ hom K)
  tensorCoeffFormula : ∀ {L K} (η : L ⟶ K) (n : ℕ) (c : CoverChains b n) (a : V b L),
    ((tensorModel K).degree n).hom
      ((tensorCoeff η).f n (((tensorModel L).degree n).inv (pure actions L c a))) =
        pure actions K c ((Top03Specs.LocalMonodromy.evaluate b).map η a)
  homCoeffFormula : ∀ {L K} (η : L ⟶ K) (n : ℕ) (h : homTerm actions L n) (c : CoverChains b n),
    ((homModel K).degree n).hom ((homCoeff η).f n (((homModel L).degree n).inv h)) c =
      (Top03Specs.LocalMonodromy.evaluate b).map η (h c)
  tensorNatural : ∀ {L K} (η : L ⟶ K),
    tensorCoeff η ≫ (tensorIso K).hom = (tensorIso L).hom ≫ chainCoeffNat η
  homNatural : ∀ {L K} (η : L ⟶ K),
    homCoeff η ≫ (homIso K).hom = (homIso L).hom ≫ cochainCoeffNat η

namespace Models

variable (M : Models.{u,v} b)

/-- Both ordinary models are extended by zero from their nonnegative degrees. -/
def tensorComplex (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :=
  (M.tensor L).extend (degreeEmbedding 0)

def homComplex (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :=
  (M.hom L).extend cochainEmbedding

def chainComparison (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :
    M.tensorComplex L ≅ chains L :=
  ((degreeEmbedding 0).extendFunctor _).mapIso (M.tensorIso L)

def cochainComparison (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :
    M.homComplex L ≅ cochains L :=
  (cochainEmbedding.extendFunctor _).mapIso (M.homIso L)

def tensorDegree (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    (M.tensorComplex L).X (n : ℤ) ≅ ModuleCat.of ℤ (tensorTerm M.actions L n) :=
  (M.tensor L).extendXIso (degreeEmbedding 0) (Int.zero_add (n : ℤ)) ≪≫
    (M.tensorModel L).degree n

def homDegree (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) (n : ℕ) :
    (M.homComplex L).X (n : ℤ) ≅ ModuleCat.of ℤ (homTerm M.actions L n) :=
  (M.hom L).extendXIso cochainEmbedding (i := n) rfl ≪≫ (M.homModel L).degree n

theorem chainComparison_on_lift (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X))
    (n : ℕ) (s : Simplex (TopCat.of X) n) (t : Lifts (E := CoverCat b) (endpoint b) s)
    (path : PathClass b (vertex s 0)) (h : (pathPoint path).val = vertex t.val 0) (a : V b L) :
    (chainDegree L n).hom ((M.chainComparison L).hom.f (n : ℤ)
      ((M.tensorDegree L n).inv (pure M.actions L (Finsupp.single t.val 1) a))) =
        generator L s (Top03Specs.LocalSystem.transport L path a) := by
  change (chainDegree L n).hom
    ((HomologicalComplex.extendMap (M.tensorIso L).hom (degreeEmbedding 0)).f (n : ℤ) _) = _
  rw [HomologicalComplex.extendMap_f (M.tensorIso L).hom (degreeEmbedding 0) (Int.zero_add (n : ℤ))]
  dsimp only [tensorDegree]
  let e := (chainsNat L).extendXIso (degreeEmbedding 0) (Int.zero_add (n : ℤ))
  change e.hom (e.inv
    ((M.tensorIso L).hom.f n (((M.tensor L).extendXIso (degreeEmbedding 0)
      (Int.zero_add (n : ℤ))).hom (((M.tensor L).extendXIso (degreeEmbedding 0)
        (Int.zero_add (n : ℤ))).inv _)))) = _
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact M.tensorFormula L n s t path h a

theorem cochainComparison_on_lift (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X))
    (n : ℕ) (s : Simplex (TopCat.of X) n) (t : Lifts (E := CoverCat b) (endpoint b) s)
    (path : PathClass b (vertex s 0)) (h : (pathPoint path).val = vertex t.val 0)
    (f : homTerm M.actions L n) :
    (cochainDegree L n).hom ((M.cochainComparison L).hom.f (n : ℤ) ((M.homDegree L n).inv f)) s =
      Top03Specs.LocalSystem.transport L path (f (Finsupp.single t.val 1)) := by
  change (cochainDegree L n).hom
    ((HomologicalComplex.extendMap (M.homIso L).hom cochainEmbedding).f (n : ℤ)
      ((M.homDegree L n).inv f)) s = _
  rw [HomologicalComplex.extendMap_f (M.homIso L).hom cochainEmbedding
    (i := n) (i' := (n : ℤ)) rfl]
  dsimp only [homDegree]
  let e := (cochainsNat L).extendXIso cochainEmbedding (i := n) (i' := (n : ℤ)) rfl
  change e.hom (e.inv
    ((M.homIso L).hom.f n (((M.hom L).extendXIso cochainEmbedding (i := n) rfl).hom
      (((M.hom L).extendXIso cochainEmbedding (i := n) rfl).inv _)))) s = _
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact M.homFormula L n s t path h f

theorem zeroTerms (L : Top03Specs.LocalSystem.{u,v} (TopCat.of X)) :
    (∀ n, (M.tensorComplex L).d 0 n = 0) ∧
    (∀ n : ℤ, n < 0 → IsZero ((M.tensorComplex L).X n) ∧ IsZero ((M.homComplex L).X n)) := by
  constructor
  · intro n
    apply HomologicalComplex.extend_d_from_eq_zero (M.tensor L) (degreeEmbedding 0) 0 n 0 rfl
    simp [ComplexShape.down_Rel]
  · intro n hn
    constructor
    · apply HomologicalComplex.isZero_extend_X (M.tensor L) (degreeEmbedding 0)
      intro i h
      change (0 : ℤ) + i = n at h
      omega
    · apply HomologicalComplex.isZero_extend_X (M.hom L) cochainEmbedding
      intro i h
      change (i : ℤ) = n at h
      omega

theorem chainComparison_natural {L K} (η : L ⟶ K) :
    ((degreeEmbedding 0).extendFunctor _).map (M.tensorCoeff η) ≫ (M.chainComparison K).hom =
      (M.chainComparison L).hom ≫ chainsCoeff η := by
  unfold chainComparison chainsCoeff
  let F := (degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)
  exact (F.map_comp _ _).symm.trans
    ((congrArg (fun f => F.map f) (M.tensorNatural η)).trans (F.map_comp _ _))

theorem cochainComparison_natural {L K} (η : L ⟶ K) :
    (cochainEmbedding.extendFunctor _).map (M.homCoeff η) ≫ (M.cochainComparison K).hom =
      (M.cochainComparison L).hom ≫ cochainsCoeff η := by
  unfold cochainComparison cochainsCoeff
  let F := cochainEmbedding.extendFunctor (ModuleCat.{max u v} ℤ)
  exact (F.map_comp _ _).symm.trans
    ((congrArg (fun f => F.map f) (M.homNatural η)).trans (F.map_comp _ _))

end Models

def Comparison : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [PreconnectedSpace X] (b : X),
    Nonempty (Models.{u,v} b)

end Top03Specs.UniversalCoverChainModel
