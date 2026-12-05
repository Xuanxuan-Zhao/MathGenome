import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.HomologyCrossProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.TopologicalKunneth

/-! The relative homological Künneth sequence of TOP-03, Theorem 1.3. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory
open scoped TensorProduct DirectSum
open P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney (Diagonal)
open Top03.Products.Expected (productPairMap)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct)
open P103.Specs.Ch10.Comparison (ProjectiveChoice)
open P103.Specs.Ch11.ExtTorDefinitions
  (TorMaps TorWith torModule scalarMap scalarMap_naturality)
open P103.Specs.Ch11.TorBalance (commRightFunctor)
open P202Specs.TopologicalKunneth (TailDiagonal)

namespace Top03Specs.RelativeHomologyKunneth

universe u v

variable (R : Type u) [CommRing R]

abbrev OpenPair := {P : Pair.{v} // IsOpen P.subspace}

abbrev H (P : Pair.{v}) (n : ℕ) := relativeHomology R R P (n : ℤ)

abbrev hMap {P P' : Pair.{v}} (f : P ⟶ P') (n : ℕ) : H R P n →ₗ[R] H R P' n :=
  ((relativeHomologyFunctor R R (n : ℤ)).map f).hom

abbrev TensorSummand (P Q : Pair.{v}) (i : ℕ × ℕ) := H R P i.1 ⊗[R] H R Q i.2

abbrev TensorSum (P Q : Pair.{v}) (n : ℕ) :=
  ⨁ i : Diagonal n, TensorSummand R P Q i.val

def tensorSumMap {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') (n : ℕ) :
    TensorSum R P Q n →ₗ[R] TensorSum R P' Q' n :=
  DirectSum.lmap fun i : Diagonal n => TensorProduct.map
    (hMap R f i.val.1) (hMap R g i.val.2)

/-- The first Tor variable has the canonical right action of the coefficient ring. -/
abbrev Models := ∀ (P : Pair.{v}) (p : ℕ),
  ProjectiveChoice Rᵐᵒᵖ ((commRightFunctor R).obj (H R P p))

abbrev TorSummand (M : Models R) (P Q : Pair.{v}) (i : ℕ × ℕ) :=
  TorWith (M P i.1).val (H R Q i.2) 1

/-- The coefficient action is the one induced by scalar multiplication in the second Tor input. -/
def TorSum (M : Models R) (_T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : Pair.{v}) (n : ℕ) :=
  ⨁ i : TailDiagonal n, TorSummand R M P Q i.val

instance torSumAddCommGroup (M : Models R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : Pair.{v}) (n : ℕ) : AddCommGroup (TorSum R M T P Q n) := by
  unfold TorSum
  infer_instance

instance torSumModule (M : Models R) (T : TorMaps.{u,max u v,max u v} R 1)
    (P Q : Pair.{v}) (n : ℕ) : Module R (TorSum R M T P Q n) := by
  letI (i : TailDiagonal n) : Module R (TorSummand R M P Q i.val) :=
    torModule T (M P i.val.1) (H R Q i.val.2)
  unfold TorSum
  infer_instance

private theorem torMap_smul (T : TorMaps.{u,max u v,max u v} R 1)
    {A A' : ModuleCat.{max u v} Rᵐᵒᵖ} (P : ProjectiveChoice Rᵐᵒᵖ A)
    (P' : ProjectiveChoice Rᵐᵒᵖ A') {B B' : ModuleCat.{max u v} R}
    (f : A ⟶ A') (g : B ⟶ B') :
    letI := torModule T P B
    letI := torModule T P' B'
    ∀ (r : R) x, T.map P P' f g (r • x) = r • T.map P P' f g x := by
  intro r x
  change T.map P P' f g (T.map P P (𝟙 A) (scalarMap B r) x) =
    T.map P' P' (𝟙 A') (scalarMap B' r) (T.map P P' f g x)
  have h : (T.map P P' f g).comp (T.map P P (𝟙 A) (scalarMap B r)) =
      (T.map P' P' (𝟙 A') (scalarMap B' r)).comp (T.map P P' f g) := by
    rw [← T.comp, ← T.comp]
    simp only [Category.id_comp, Category.comp_id, scalarMap_naturality]
  exact LinearMap.congr_fun h x

/-- The two-variable Tor comparison on the induced homology maps. -/
def torSumMap (M : Models R) (T : TorMaps.{u,max u v,max u v} R 1)
    {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') (n : ℕ) :
    TorSum R M T P Q n →ₗ[R] TorSum R M T P' Q' n := by
  letI (i : TailDiagonal n) : Module R (TorSummand R M P Q i.val) :=
    torModule T (M P i.val.1) (H R Q i.val.2)
  letI (i : TailDiagonal n) : Module R (TorSummand R M P' Q' i.val) :=
    torModule T (M P' i.val.1) (H R Q' i.val.2)
  exact DirectSum.lmap fun i =>
    let fH := (commRightFunctor R).map ((relativeHomologyFunctor R R (i.val.1 : ℤ)).map f)
    let gH := (relativeHomologyFunctor R R (i.val.2 : ℤ)).map g
    let t := T.map (M P i.val.1) (M P' i.val.1) fH gH
    { toFun := t
      map_add' := t.map_add
      map_smul' := torMap_smul R T (M P i.val.1) (M P' i.val.1) fH gH }

/-- A simultaneous choice of arrows, natural for continuous maps of both open pairs. -/
structure NaturalSequence (M : Models R) (T : TorMaps.{u,max u v,max u v} R 1) where
  α : ∀ (P Q : OpenPair.{v}) (n : ℕ), TensorSum R P.val Q.val n →ₗ[R]
    H R (unionPair P.val Q.val) n
  β : ∀ (P Q : OpenPair.{v}) (n : ℕ), H R (unionPair P.val Q.val) n →ₗ[R]
    TorSum R M T P.val Q.val n
  injective_α : ∀ P Q n, Function.Injective (α P Q n)
  exact : ∀ P Q n, Function.Exact (α P Q n) (β P Q n)
  surjective_β : ∀ P Q n, Function.Surjective (β P Q n)
  α_product : ∀ (P Q : OpenPair.{v}) (p q : ℕ),
    (α P Q (p + q)).comp (DirectSum.lof R _ _
      (⟨(p, q), rfl⟩ : Diagonal (p + q))) = homologyCrossProduct R P.val Q.val p q
  naturality_α : ∀ {P P' Q Q' : OpenPair.{v}} (f : P.val ⟶ P'.val) (g : Q.val ⟶ Q'.val)
    (n : ℕ), (hMap R (productPairMap f g).unionMap n).comp (α P Q n) =
      (α P' Q' n).comp (tensorSumMap R f g n)
  naturality_β : ∀ {P P' Q Q' : OpenPair.{v}} (f : P.val ⟶ P'.val) (g : Q.val ⟶ Q'.val)
    (n : ℕ) (x : H R (unionPair P.val Q.val) n),
    torSumMap R M T f g n (β P Q n x) = β P' Q' n (hMap R (productPairMap f g).unionMap n x)
  splits : ∀ (P Q : OpenPair.{v}) (n : ℕ),
    ∃ s : TorSum R M T P.val Q.val n →ₗ[R] H R (unionPair P.val Q.val) n,
      (β P Q n).comp s = LinearMap.id

def relativeHomologyKunneth_type : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R],
    ∃ (M : Models.{u,v} R) (T : TorMaps.{u,max u v,max u v} R 1),
      Nonempty (NaturalSequence R M T) ∧
        ∀ (P Q : OpenPair.{v}), Subsingleton (TorSum R M T P.val Q.val 0)

end Top03Specs.RelativeHomologyKunneth
