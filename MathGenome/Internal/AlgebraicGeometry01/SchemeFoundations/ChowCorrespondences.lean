import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCorrespondences
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GraphPullbackAndChowProjection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SchemeFoundations.ChowCorrespondences

open ChowCycleSpecs
open Specs.ProperPushforwardOnChow (LiftsProperPush)
open _root_.Specs.SchemeFoundations.ChowCorrespondences
open _root_.Specs.SchemeFoundations.GraphPullbackAndChowProjection

noncomputable section

set_option linter.style.haveILetI false

theorem chowOperations_conditional
    (projection : projectionFormulaType.{u})
    (componentwiseProjection : componentwiseProjectionFormulaType.{u}) :
    chowOperationsType.{u} :=
  ⟨ProperPushforwardOnChow.chowPushExists, FlatPullbackOnChow.chowPullback,
    ChowFirstChernAction.chernActionExists, ProperFlatChowBaseChange.chowBaseChange,
    ChowFirstChernAction.properProjection, ChowFirstChernAction.flatCompatibility,
    FlatPullbackOfChowProducts.gradedRingPullback, projection, componentwiseProjection⟩

theorem ambientChowOperations : ambientChowOperationsType.{u} :=
  ⟨GraphPullbackAndChowProjection.ambientProductChowExists,
    GraphPullbackAndChowProjection.ambientProductSndPull,
    GraphPullbackAndChowProjection.graphClassOnBlocks,
    GraphPullbackAndChowProjection.ambientGraphPullbackOnComponents,
    GraphPullbackAndChowProjection.ambientProjectionFormula,
    FlatPullbackOfChowProducts.ambientRingPullback,
    GraphPullbackAndChowProjection.ambientAgreesWithFlat⟩

theorem ambientDiagonalOnBlocks : ambientDiagonalOnBlocksType.{u} := by
  intro k _ X p _ _ ι _ _ E R C D DW hDW i v
  have h := GraphPullbackAndChowProjection.graphClassOnBlocks C D DW hDW
    (𝟙 X) (Category.id_comp p) (fun a => a) (fun a => 𝟙 (E.scheme a))
    (fun a => by simp) (fun a => Category.id_comp (E.inclusion a ≫ p))
    ((E.dim v : ℤ) - 0) i v
  rw [h]
  by_cases e : i = v
  · subst v
    simp only [matrixDiagonalValue, dite_eq_left, cast_eq, diagonalValue, graphClass]
    have transport (c : (r : ℤ) → (D i i).product.chow r) {d e : ℤ} (eq : d = e) :
        c e = cast (congrArg (D i i).product.chow eq) (c d) := by
      subst e
      rfl
    letI := (D i i).product.noetherian
    exact transport (ambientGraphClass (𝟙 (E.scheme i)) (Category.id_comp _)) (sub_zero _).symm
  · simp only [matrixDiagonalValue, dite_eq_right e]
    rfl

theorem correspondenceGrade_conditional : correspondenceGradeType.{u} := by
  intro k _ X Y p q A B D r
  have h := D.dim_eq
  omega

section

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
variable (A : ChowVariety p) (B : ChowVariety q)

private theorem flatChowExists (f : X ⟶ Y) [Flat f] (hf : f ≫ q = p) :
    Nonempty (FlatChow A B f) := by
  letI := A.integral
  letI := B.integral
  letI := A.smooth
  letI := B.smooth
  letI := A.noetherian
  letI := B.noetherian
  obtain ⟨e, hd, he, F, hF, _, _⟩ :=
    FlatPullbackOfChowProducts.gradedRingPullback p q A.projective B.projective f hf
      A.dim B.dim A.dimension B.dimension A.ring B.ring A.isIntersectionRing B.isIntersectionRing
  exact ⟨⟨e, hd, he, F, hF⟩⟩

omit [IsAlgClosed k] in
private theorem properChowExists (f : X ⟶ Y) [IsProper f] :
    Nonempty (ProperChow A B f) := by
  letI : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q B.projective
  letI := A.noetherian
  letI := B.noetherian
  choose F hF using fun r : ℤ => (ProperPushforwardOnChow.chowPushExists q f r).exists
  exact ⟨⟨F, hF⟩⟩

end

theorem tripleChowExists_conditional (products : productChowExistsType.{u}) :
    tripleChowExistsType.{u} := by
  intro k _ _ X Y Z p q s A B C D₁₂ D₂₃ D₁₃
  obtain ⟨D⟩ := products A D₂₃.product
  have over12 : proj12 (p := p) D₂₃ ≫ productMap p q = productMap p (productMap q s) := by
    dsimp [proj12, selectPair, productMap]
    simp
  obtain ⟨P₁₂⟩ := flatChowExists D.product D₁₂.product _ over12
  obtain ⟨P₁₃⟩ := properChowExists D.product D₁₃.product (proj13 D₂₃)
  exact ⟨⟨D, P₁₂, P₁₃⟩⟩

abbrev correspondence_conditional : correspondenceType.{u} := @Correspondence

abbrev matrixCorrespondence_conditional : matrixCorrespondenceType.{u} := @MatrixCorrespondence

def compose_conditional : composeType.{u} := @composeValue

def diagonal_conditional : diagonalType.{u} := diagonalValue

def matrixCompose_conditional : matrixComposeType.{u} := @matrixComposeValue

def matrixDiagonal_conditional : matrixDiagonalType.{u} := @matrixDiagonalValue

theorem componentChowExists_conditional : componentChowExistsType.{u} := by
  intro k _ _ X p _ hp
  obtain ⟨ι, hι, ⟨E⟩⟩ := ChowIntersectionRing.smoothProjectiveComponents p hp
  have h (i : ι) : Nonempty (ChowVariety (E.inclusion i ≫ p)) := by
    letI := E.integral i
    letI := E.smooth i
    obtain ⟨_, R, hR⟩ := ChowIntersectionRing.intersectionRing
      (E.inclusion i ≫ p) (E.projective i) (E.dim i) (E.dimension i)
    exact ⟨⟨E.integral i, E.noetherian i, E.smooth i, E.projective i, E.dim i, E.dimension i, R, hR⟩⟩
  exact ⟨ι, hι, E, ⟨fun i => Classical.choice (h i)⟩⟩

theorem connectedChowExists_conditional : connectedChowExistsType.{u} := by
  intro k _ _ X _ p _ hp
  obtain ⟨ι, _, ⟨E⟩⟩ := ChowIntersectionRing.smoothProjectiveComponents p hp
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hx : x ∈ ⋃ i, Set.range (E.inclusion i) := by rw [E.cover]; trivial
  obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
  letI := E.isOpen i
  letI := E.isClosed i
  have hrange : Set.range (E.inclusion i) = Set.univ :=
    (show IsClopen (Set.range (E.inclusion i)) from
      ⟨(E.inclusion i).isClosedEmbedding.isClosed_range, IsOpenImmersion.isOpen_range _⟩).eq_univ
      ⟨x, hx⟩
  haveI : IsIso (E.inclusion i) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
      ext y
      change y ∈ Set.range (E.inclusion i) ↔ y ∈ Set.univ
      rw [hrange])
  letI := E.integral i
  letI : IsIntegral X := IsIntegral.of_isIso (E.inclusion i)
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  obtain ⟨n, hn, _⟩ := IntegralSchemeDimension.dimension k X p
  obtain ⟨hX, R, hR⟩ := ChowIntersectionRing.intersectionRing p hp n hn
  exact ⟨⟨inferInstance, hX, inferInstance, hp, n, hn, R, hR⟩⟩

private theorem chowCast_add {X : Scheme.{u}} [IsNoetherian X] {n m : ℤ} (h : n = m)
    (a b : Chow X n) :
    cast (congrArg (Chow X) h) (a + b) =
      cast (congrArg (Chow X) h) a + cast (congrArg (Chow X) h) b := by
  subst m
  rfl

private theorem chowCast_zero {X : Scheme.{u}} [IsNoetherian X] {n m : ℤ} (h : n = m) :
    cast (congrArg (Chow X) h) (0 : Chow X n) = 0 := by
  subst m
  rfl


open scoped DirectSum
open _root_.Specs.SchemeFoundations.ChowProjectionForFlatProperMaps (dimensionProduct)

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
variable {A : ChowVariety p} {B : ChowVariety q}

private abbrev TotalChow (A : ChowVariety p) := ⨁ j : ℤ, A.graded j

local instance (A : ChowVariety p) : CommRing (TotalChow A) :=
  letI := A.ring
  DirectSum.commRing _

private def ofDimension (A : ChowVariety p) (r : ℤ) : A.chow r →+ TotalChow A where
  toFun a := DirectSum.of A.graded ((A.dim : ℤ) - r)
    (cast (congrArg A.chow (by omega)) a)
  map_zero' := by simp [chowCast_zero]
  map_add' a b := by simp [chowCast_add]

private theorem ofDimension_injective (A : ChowVariety p) (r : ℤ) :
    Function.Injective (ofDimension A r) := by
  intro a b h
  have aux (n : ℤ) (h : r = n) :
      Function.Injective (cast (congrArg A.chow h)) := by subst n; exact fun _ _ e => e
  apply aux ((A.dim : ℤ) - ((A.dim : ℤ) - r)) (by omega)
  exact DirectSum.of_injective (β := A.graded) _ h

private theorem ofDimension_cast (A : ChowVariety p) {r s : ℤ} (h : r = s) (a : A.chow r) :
    ofDimension A s (cast (congrArg A.chow h) a) = ofDimension A r a := by
  subst s
  rfl

private theorem ofDimension_graded (A : ChowVariety p) (j : ℤ) (a : A.graded j) :
    ofDimension A ((A.dim : ℤ) - j) a = DirectSum.of A.graded j a := by
  have h : (A.dim : ℤ) - ((A.dim : ℤ) - j) = j := by omega
  change DirectSum.of A.graded _ (cast _ a) = _
  have aux {i : ℤ} (hi : i = j) :
      DirectSum.of A.graded i (cast (congrArg A.graded hi.symm) a) =
        DirectSum.of A.graded j a := by
    subst i
    rfl
  exact aux h

private def pushTotal {f : X ⟶ Y} [IsProper f] (P : ProperChow A B f) :
    TotalChow A →+ TotalChow B :=
  DirectSum.toAddMonoid fun j => (ofDimension B _).comp (P.push ((A.dim : ℤ) - j))

private def pullTotal {f : X ⟶ Y} [Flat f] (F : FlatChow A B f) :
    TotalChow B →+ TotalChow A :=
  DirectSum.toAddMonoid fun j => (DirectSum.of A.graded j).comp (F.pull j)

private theorem pushTotal_dimension {f : X ⟶ Y} [IsProper f] (P : ProperChow A B f)
    (r : ℤ) (a : A.chow r) :
    pushTotal P (ofDimension A r a) = ofDimension B r (P.push r a) := by
  change pushTotal P (DirectSum.of A.graded ((A.dim : ℤ) - r) (cast _ a)) = _
  rw [pushTotal, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
  have aux (n : ℤ) (h : r = n) :
      ofDimension B n (P.push n (cast (congrArg A.chow h) a)) =
        ofDimension B r (P.push r a) := by
    subst n
    rfl
  exact aux _ (by omega)

private theorem pullTotal_graded {f : X ⟶ Y} [Flat f] (F : FlatChow A B f)
    (j : ℤ) (b : B.graded j) :
    pullTotal F (DirectSum.of B.graded j b) = DirectSum.of A.graded j (F.pull j b) :=
  DirectSum.toAddMonoid_of _ _ _

private theorem ofDimension_mul (A : ChowVariety p) (r j : ℤ)
    (a : A.chow r) (b : A.graded j) :
    letI := A.noetherian
    ofDimension A (r - j) (dimensionProduct A.ring a b) =
      ofDimension A r a * DirectSum.of A.graded j b := by
  letI := A.ring
  unfold dimensionProduct
  rw [ofDimension_cast, ofDimension_graded]
  change _ = DirectSum.of A.graded _ (cast _ a) * DirectSum.of A.graded j b
  rw [DirectSum.of_mul_of]
  all_goals omega

private theorem composeTotal (D₁₂ : ProductChow A B)
    {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)} {C : ChowVariety s}
    {D₂₃ : ProductChow B C} {D₁₃ : ProductChow A C}
    (D : TripleChow D₁₂ D₂₃ D₁₃) (r l : ℤ)
    (a : Correspondence D₁₂ r) (b : Correspondence D₂₃ l) :
    letI := D.outer.sndFlat
    ofDimension D₁₃.product ((C.dim : ℤ) - (r + l)) (composeValue D r l a b) =
      pushTotal D.push13
        (pullTotal D.pull12 (ofDimension D₁₂.product _ a) *
         pullTotal D.outer.sndPull (ofDimension D₂₃.product _ b)) := by
  letI := D.outer.sndFlat
  unfold composeValue
  dsimp only
  rw [ofDimension_cast, ← pushTotal_dimension, ofDimension_graded]
  simp only [ofDimension, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pullTotal_graded,
    DirectSum.of_mul_of]
  have h := D.outer.dim_eq
  have h' := D₁₂.dim_eq
  omega

theorem composeBilinear_conditional : composeBilinearType.{u} := by
  intro k _ X Y Z p q s A B C D₁₂ D₂₃ D₁₃ D r l
  letI := D.outer.sndFlat
  refine ⟨
    { toFun := fun a =>
        { toFun := composeValue D r l a
          map_zero' := ?_
          map_add' := ?_ }
      map_zero' := ?_
      map_add' := ?_ },
    fun _ _ => rfl⟩
  · apply ofDimension_injective D₁₃.product
    simp [composeTotal]
  · intro x y
    apply ofDimension_injective D₁₃.product
    simp [composeTotal, mul_add]
  · ext b
    apply ofDimension_injective D₁₃.product
    simp [composeTotal]
  · intro a b
    ext c
    apply ofDimension_injective D₁₃.product
    simp [composeTotal, add_mul]

section OperationLaws

open _root_.Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open _root_.Specs.SchemeFoundations.FlatPullbackOfChowProducts (gradedCyclePull)

variable {Z T : Scheme.{u}} {s : Z ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)}
variable {C : ChowVariety s} {E : ChowVariety t}

private theorem cycleClass_cast (A : ChowVariety p) {i j : ℤ} (h : i = j)
    (c : letI := A.noetherian; Cycles X i) :
    letI := A.noetherian
    cycleClass j (cast (congrArg (Cycles X) h) c) =
      cast (congrArg A.chow h) (cycleClass i c) := by
  subst j
  rfl

private theorem pullTotal_cycle {f : X ⟶ Y} [Flat f] (F : FlatChow A B f) (r : ℤ)
    (c : letI := B.noetherian; Cycles Y r) :
    letI := B.noetherian
    letI := A.noetherian
    pullTotal F (ofDimension B r (cycleClass r c)) =
      ofDimension A (r + (F.relDim : ℤ)) (cycleClass _ (flatPull f r F.relDim F.pure c)) := by
  letI := A.noetherian
  letI := B.noetherian
  have aux {j : ℤ} (h : r = (B.dim : ℤ) - j) :
      pullTotal F (ofDimension B r (cycleClass r c)) =
        ofDimension A (r + (F.relDim : ℤ)) (cycleClass _ (flatPull f r F.relDim F.pure c)) := by
    revert c
    generalize hr : (B.dim : ℤ) - j = n at h
    subst r
    intro c
    subst n
    rw [ofDimension_graded, pullTotal_graded, F.lifts]
    unfold gradedCyclePull
    rw [cycleClass_cast (A := A), ← ofDimension_graded (A := A), ofDimension_cast]
    all_goals have hF := F.dim_eq; omega
  exact aux (j := (B.dim : ℤ) - r) (by omega)

private theorem pushTotal_cycle {f : X ⟶ Y} [IsProper f] (P : ProperChow A B f) (r : ℤ)
    (c : letI := A.noetherian; Cycles X r) :
    letI := A.noetherian
    letI := B.noetherian
    pushTotal P (ofDimension A r (cycleClass r c)) =
      ofDimension B r (cycleClass r (properPush f r c)) := by
  rw [pushTotal_dimension]
  exact congrArg (ofDimension B r) (DFunLike.congr_fun (P.lifts r) c)

private theorem pushChow_unique {f : X ⟶ Y} [IsProper f]
    (P Q : ProperChow A B f) (r : ℤ) (a : A.chow r) : P.push r a = Q.push r a := by
  letI := A.noetherian
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  rw [← hc]
  exact (DFunLike.congr_fun (P.lifts r) c).trans (DFunLike.congr_fun (Q.lifts r) c).symm

private theorem pullChow_unique {f : X ⟶ Y} [Flat f]
    (P Q : FlatChow A B f) (j : ℤ) (a : B.graded j) : P.pull j a = Q.pull j a := by
  letI := B.noetherian
  rcases P with ⟨e, he, pe, P, hP⟩
  rcases Q with ⟨d, hd, pd, Q, hQ⟩
  have h : d = e := by omega
  subst d
  obtain ⟨c, hc⟩ :=
    QuotientAddGroup.mk'_surjective (RationalEquivalence Y ((B.dim : ℤ) - j)) a
  change cycleClass _ c = a at hc
  change P j a = Q j a
  rw [← hc, hP, hQ]

private theorem total_ext_dimension (L M : TotalChow A →+ TotalChow B)
    (h : ∀ r (a : A.chow r), L (ofDimension A r a) = M (ofDimension A r a)) : L = M := by
  apply DirectSum.addHom_ext
  intro j a
  rw [← ofDimension_graded]
  exact h _ _

private theorem projFormulaTotal [IsAlgClosed k] (H : projectionFormulaType.{u})
    (Hflat : agreesWithFlatType.{u})
    (D : ProductChow A B) (f : X ⟶ Y) (hf : f ≫ q = p) [IsProper f] [Flat f]
    (P : ProperChow A B f) (F : FlatChow A B f)
    (a : TotalChow A) (b : TotalChow B) :
    pushTotal P (a * pullTotal F b) = pushTotal P a * b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp [add_mul, ha, ha']
  | of i a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp [mul_add, hb, hb']
    | of j b =>
      rw [← ofDimension_graded A i a, pullTotal_graded, ← ofDimension_mul,
        pushTotal_dimension, pushTotal_dimension, ← ofDimension_mul]
      exact congrArg (ofDimension B _) (by
        rw [← Hflat D f hf F]
        exact H D f hf P _ j a b)

private theorem flatTotal_mul_one [IsAlgClosed k]
    (ringPull : _root_.Specs.SchemeFoundations.FlatPullbackOfChowProducts.gradedRingPullbackType.{u})
    {f : X ⟶ Y} [Flat f] (hf : f ≫ q = p) (F : FlatChow A B f) :
    (∀ a b, pullTotal F (a * b) = pullTotal F a * pullTotal F b) ∧ pullTotal F 1 = 1 := by
  letI := A.integral
  letI := B.integral
  letI := A.smooth
  letI := B.smooth
  letI := A.noetherian
  letI := B.noetherian
  letI := A.ring
  letI := B.ring
  obtain ⟨e, hd, he, G, hG, hmul, hone⟩ :=
    ringPull p q A.projective B.projective f hf
      A.dim B.dim A.dimension B.dimension A.ring B.ring A.isIntersectionRing B.isIntersectionRing
  let F' : FlatChow A B f := ⟨e, hd, he, G, hG⟩
  have hEq (j : ℤ) (x : B.graded j) : F.pull j x = G j x := pullChow_unique F F' j x
  refine ⟨fun a b => ?_, ?_⟩
  · induction a using DirectSum.induction_on with
    | zero => simp
    | add a a' ha ha' => simp [add_mul, ha, ha']
    | of i a =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b b' hb hb' => simp [mul_add, hb, hb']
      | of j b => simp only [DirectSum.of_mul_of, pullTotal_graded, hEq, hmul]
  · rw [← DirectSum.of_zero_one B.graded, pullTotal_graded, hEq]
    change DirectSum.of A.graded 0 (G 0 B.ring.one) = 1
    rw [hone, ← DirectSum.of_zero_one A.graded]
    rfl

private theorem pullTotal_comp [IsAlgClosed k]
    (products : productChowExistsType.{u}) (agrees : agreesWithFlatType.{u})
    (comp : compFlatType.{u}) {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ≫ q = p) (hg : g ≫ s = q)
    [Flat f] [Flat g] [Flat (f ≫ g)]
    (F : FlatChow A B f) (G : FlatChow B C g) (J : FlatChow A C (f ≫ g)) :
    (pullTotal F).comp (pullTotal G) = pullTotal J := by
  obtain ⟨D⟩ := products A B
  apply DirectSum.addHom_ext
  intro j b
  simp only [AddMonoidHom.comp_apply, pullTotal_graded]
  congr 1
  rw [← agrees D f hf F]
  exact comp D f g hf hg G J j b

private theorem pushTotal_comp
    (comp : _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.properPushCompType.{u})
    [LocallyOfFiniteType s] [QuasiCompact s] {f : X ⟶ Y} {g : Y ⟶ Z}
    [IsProper f] [IsProper g] [IsProper (f ≫ g)]
    (F : ProperChow A B f) (G : ProperChow B C g) (J : ProperChow A C (f ≫ g)) :
    (pushTotal G).comp (pushTotal F) = pushTotal J := by
  letI := A.noetherian
  letI := B.noetherian
  letI := C.noetherian
  apply total_ext_dimension
  intro r a
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  change cycleClass _ c = a at hc
  simp only [← hc, AddMonoidHom.comp_apply, pushTotal_cycle]
  rw [comp s f g]
  rfl

private theorem pushTotal_id
    (hid : _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.properPushIdType.{u})
    (P : ProperChow A A (𝟙 X)) : pushTotal P = AddMonoidHom.id _ := by
  letI := A.noetherian
  apply total_ext_dimension
  intro r a
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  change cycleClass _ c = a at hc
  rw [← hc, pushTotal_cycle, hid X r]
  rfl

private theorem baseChangeTotal
    (baseChange : _root_.Specs.SchemeFoundations.ProperFlatChowBaseChange.cycleBaseChangeType.{u})
    [LocallyOfFiniteType q] [QuasiCompact q]
    {f : X ⟶ Y} {g : T ⟶ Y} {f' : Z ⟶ T} {g' : Z ⟶ X}
    [IsProper f] [Flat g] [LocallyOfFiniteType g] [QuasiCompact g] [IsProper f'] [Flat g']
    (sq : IsPullback g' f' f g)
    (P : ProperChow A B f) (F : FlatChow E B g)
    (P' : ProperChow C E f') (F' : FlatChow C A g') (shift : F'.relDim = F.relDim) :
    (pullTotal F).comp (pushTotal P) = (pushTotal P').comp (pullTotal F') := by
  letI := A.noetherian
  letI := B.noetherian
  letI := C.noetherian
  letI := E.noetherian
  obtain ⟨h, hc⟩ := baseChange q f g g' f' sq F.relDim F.pure
  apply total_ext_dimension
  intro r a
  obtain ⟨c, hc'⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  change cycleClass _ c = a at hc'
  simp only [← hc', AddMonoidHom.comp_apply, pushTotal_cycle, pullTotal_cycle]
  have aux (e : ℕ) (he : PureRelativeDimension g' e) (heq : e = F.relDim)
      (hh : (flatPull g r F.relDim F.pure).comp (properPush f r) =
          (properPush f' (r + (F.relDim : ℤ))).comp (flatPull g' r F.relDim h)) :
      ofDimension E (r + (F.relDim : ℤ))
          (cycleClass _ (flatPull g r F.relDim F.pure (properPush f r c))) =
        ofDimension E (r + (e : ℤ)) (cycleClass _ (properPush f' _ (flatPull g' r e he c))) := by
    subst e
    exact congrArg (fun x => ofDimension E _ (cycleClass _ x)) (DFunLike.congr_fun hh c)
  exact aux F'.relDim F'.pure shift (hc r)

end OperationLaws

section Paths

variable {Z T : Scheme.{u}} {s : Z ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)}
variable {C : ChowVariety s} {E : ChowVariety t}

private theorem pullTotal_congr {f g : X ⟶ Y} [Flat f] [Flat g] (h : f = g)
    (P : FlatChow A B f) (Q : FlatChow A B g) : pullTotal P = pullTotal Q := by
  subst g
  apply DirectSum.addHom_ext
  intro j a
  simp only [pullTotal_graded, pullChow_unique P Q]

private theorem pushTotal_congr {f g : X ⟶ Y} [IsProper f] [IsProper g] (h : f = g)
    (P : ProperChow A B f) (Q : ProperChow A B g) : pushTotal P = pushTotal Q := by
  subst g
  apply total_ext_dimension
  intro j a
  simp only [pushTotal_dimension, pushChow_unique P Q]

private theorem pullTotal_comp_eq [IsAlgClosed k]
    (products : productChowExistsType.{u}) (agrees : agreesWithFlatType.{u}) (comp : compFlatType.{u})
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ T} {g' : T ⟶ Z}
    (hf : f ≫ q = p) (hg : g ≫ s = q) (hf' : f' ≫ t = p) (hg' : g' ≫ s = t)
    [Flat f] [Flat g] [Flat f'] [Flat g']
    (F : FlatChow A B f) (G : FlatChow B C g)
    (F' : FlatChow A E f') (G' : FlatChow E C g') (h : f ≫ g = f' ≫ g') :
    (pullTotal F).comp (pullTotal G) = (pullTotal F').comp (pullTotal G') := by
  obtain ⟨J⟩ := flatChowExists A C (f ≫ g) (by rw [Category.assoc, hg, hf])
  obtain ⟨J'⟩ := flatChowExists A C (f' ≫ g') (by rw [Category.assoc, hg', hf'])
  rw [pullTotal_comp products agrees comp hf hg F G J,
    pullTotal_comp products agrees comp hf' hg' F' G' J']
  exact pullTotal_congr h J J'

private theorem pushTotal_comp_eq
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ T} {g' : T ⟶ Z}
    [IsProper f] [IsProper g] [IsProper f'] [IsProper g']
    (F : ProperChow A B f) (G : ProperChow B C g)
    (F' : ProperChow A E f') (G' : ProperChow E C g') (h : f ≫ g = f' ≫ g') :
    (pushTotal G).comp (pushTotal F) = (pushTotal G').comp (pushTotal F') := by
  letI : IsProper s := ProjectiveMorphismCalculus.isProper_of_classicallyProjective s C.projective
  obtain ⟨J⟩ := properChowExists A C (f ≫ g)
  obtain ⟨J'⟩ := properChowExists A C (f' ≫ g')
  rw [pushTotal_comp ProperPushforwardOnChow.properPushComp F G J,
    pushTotal_comp ProperPushforwardOnChow.properPushComp F' G' J']
  exact pushTotal_congr h J J'

end Paths


section ProductGeometry

variable {k : Type u} [Field k] {S U V W R : Scheme.{u}}
variable {p : S ⟶ Spec (.of k)} {u₀ : U ⟶ Spec (.of k)}
variable {v₀ : V ⟶ Spec (.of k)} {w₀ : W ⟶ Spec (.of k)} {r₀ : R ⟶ Spec (.of k)}

@[reassoc (attr := simp)]
private theorem selectPair_fst (f : U ⟶ V) (hf : f ≫ v₀ = u₀) :
    selectPair (p := p) f hf ≫ pullback.fst p v₀ = pullback.fst p u₀ := by
  simp [selectPair]

@[reassoc (attr := simp)]
private theorem selectPair_snd (f : U ⟶ V) (hf : f ≫ v₀ = u₀) :
    selectPair (p := p) f hf ≫ pullback.snd p v₀ = pullback.snd p u₀ ≫ f := by
  simp [selectPair]

private theorem selectPair_over (f : U ⟶ V) (hf : f ≫ v₀ = u₀) :
    selectPair (p := p) f hf ≫ productMap p v₀ = productMap p u₀ := by
  simp [productMap]

private instance (f : U ⟶ V) (hf : f ≫ v₀ = u₀) [Flat f] :
    Flat (selectPair (p := p) f hf) :=
  MorphismProperty.of_isPullback (selectPair_isPullback f hf) inferInstance

private instance (f : U ⟶ V) (hf : f ≫ v₀ = u₀) [IsProper f] :
    IsProper (selectPair (p := p) f hf) :=
  MorphismProperty.of_isPullback (selectPair_isPullback f hf) inferInstance

private theorem selectPair_isPullback_of_isPullback
    {a : U ⟶ V} {b : U ⟶ W} {c : V ⟶ R} {d : W ⟶ R}
    (ha : a ≫ v₀ = u₀) (hb : b ≫ w₀ = u₀) (hc : c ≫ r₀ = v₀) (hd : d ≫ r₀ = w₀)
    (sq : IsPullback a b c d) :
    IsPullback (selectPair (p := p) a ha) (selectPair (p := p) b hb)
      (selectPair (p := p) c hc) (selectPair (p := p) d hd) := by
  have H :
      IsPullback
        (selectPair (p := p) a ha ≫ pullback.snd p v₀)
        (selectPair (p := p) b hb) c (selectPair (p := p) d hd ≫ pullback.snd p r₀) := by
    simpa only [selectPair_snd] using
      (selectPair_isPullback (p := p) b hb).paste_horiz sq
  apply H.of_right _ (selectPair_isPullback (p := p) c hc)
  apply pullback.hom_ext
  · simp
  · simp [sq.w]

end ProductGeometry

set_option maxHeartbeats 2000000 in
theorem composeAssociative_conditional
    (products : productChowExistsType.{u}) (agrees : agreesWithFlatType.{u})
    (comp : compFlatType.{u}) (projection : projectionFormulaType.{u}) :
    composeAssociativeType.{u} := by
  intro k _ _ X Y Z T p q s t A B C E D₁₂ D₂₃ D₃₄ D₁₃ D₂₄ D₁₄
    D₁₂₃ D₁₃₄ D₂₃₄ D₁₂₄ r l m a b c
  letI := D₁₂₃.outer.sndFlat
  letI := D₁₃₄.outer.sndFlat
  letI := D₂₃₄.outer.sndFlat
  letI := D₁₂₄.outer.sndFlat
  letI := D₃₄.fstFlat
  letI := D₃₄.sndFlat
  letI := D₂₃.fstFlat
  letI := D₂₄.fstFlat
  letI := D₂₃₄.outer.sndProper
  letI : IsProper (productMap p s) :=
    ProjectiveMorphismCalculus.isProper_of_classicallyProjective _ D₁₃.product.projective
  letI : IsProper (productMap q t) :=
    ProjectiveMorphismCalculus.isProper_of_classicallyProjective _ D₂₄.product.projective
  letI : IsProper (proj12 (p := p) D₃₄) :=
    letI := D₃₄.fstProper
    inferInstance
  letI : Flat (proj13 (p := q) D₃₄) := inferInstance
  obtain ⟨D₄⟩ := products A D₂₃₄.outer.product
  letI := D₄.sndFlat
  let h₂₃ : proj12 (p := q) D₃₄ ≫ productMap q s = _ :=
    selectPair_over _ (fstOver D₃₄)
  let h₂₄ : proj13 (p := q) D₃₄ ≫ productMap q t = _ :=
    selectPair_over _ (sndOver D₃₄)
  let h₃₄ := sndOver D₂₃₄.outer
  let w₁₂₃ := selectPair (p := p) _ h₂₃
  let w₁₂₄ := selectPair (p := p) _ h₂₄
  let w₁₃₄ := selectPair (p := p) _ h₃₄
  let w₂₃₄ := pullback.snd p (productMap q (productMap s t))
  let W := D₄.product
  have h₁₂₃ := selectPair_over (p := p) _ h₂₃
  have h₁₂₄ := selectPair_over (p := p) _ h₂₄
  have h₁₃₄ := selectPair_over (p := p) _ h₃₄
  have h₂₃₄ := sndOver D₄
  have sq₁ : IsPullback w₁₂₃ w₁₃₄ (proj13 (p := p) D₂₃) (proj12 (p := p) D₃₄) :=
    selectPair_isPullback_of_isPullback h₂₃ h₃₄ (sndOver D₂₃) (fstOver D₃₄)
      (selectPair_isPullback (p := q) _ (fstOver D₃₄)).flip
  have sq₂ : IsPullback w₂₃₄ w₁₂₄ (proj13 (p := q) D₃₄)
      (pullback.snd p (productMap q t)) := selectPair_isPullback _ h₂₄
  letI : Flat w₁₂₃ := inferInstance
  letI : Flat w₁₂₄ := inferInstance
  letI : Flat w₁₃₄ := inferInstance
  letI : Flat w₂₃₄ := D₄.sndFlat
  letI : IsProper w₁₂₄ := inferInstance
  letI : IsProper w₁₃₄ := inferInstance
  letI : IsProper (pullback.snd p (productMap q t)) := D₁₂₄.outer.sndProper
  obtain ⟨F₁₂₃⟩ := flatChowExists W D₁₂₃.outer.product w₁₂₃ h₁₂₃
  obtain ⟨F₁₂₄⟩ := flatChowExists W D₁₂₄.outer.product w₁₂₄ h₁₂₄
  obtain ⟨F₁₃₄⟩ := flatChowExists W D₁₃₄.outer.product w₁₃₄ h₁₃₄
  obtain ⟨P₁₂₄⟩ := properChowExists W D₁₂₄.outer.product w₁₂₄
  obtain ⟨P₁₃₄⟩ := properChowExists W D₁₃₄.outer.product w₁₃₄
  obtain ⟨R₁₂₄⟩ := products W D₁₂₄.outer.product
  obtain ⟨R₁₃₄⟩ := products W D₁₃₄.outer.product
  have d₄ := D₄.dim_eq
  have d₁₂₃ := D₁₂₃.outer.dim_eq
  have d₁₂₄ := D₁₂₄.outer.dim_eq
  have d₁₃₄ := D₁₃₄.outer.dim_eq
  have d₂₃₄ := D₂₃₄.outer.dim_eq
  have d₁₃ := D₁₃.dim_eq
  have d₂₃ := D₂₃.dim_eq
  have d₂₄ := D₂₄.dim_eq
  have d₃₄ := D₃₄.dim_eq
  have shift₁ : F₁₂₃.relDim = D₁₃₄.pull12.relDim := by
    have h₁ := F₁₂₃.dim_eq
    have h₂ := D₁₃₄.pull12.dim_eq
    change D₁₂₃.outer.product.dim + _ = D₄.product.dim at h₁
    omega
  have shift₂ : D₄.sndPull.relDim = D₁₂₄.outer.sndPull.relDim := by
    have h₁ := D₄.sndPull.dim_eq
    have h₂ := D₁₂₄.outer.sndPull.dim_eq
    omega
  have bc₁ := baseChangeTotal ProperFlatChowBaseChange.cycleBaseChange sq₁
    D₁₂₃.push13 D₁₃₄.pull12 P₁₃₄ F₁₂₃ shift₁
  have bc₂ := baseChangeTotal ProperFlatChowBaseChange.cycleBaseChange sq₂
    D₂₃₄.push13 D₁₂₄.outer.sndPull P₁₂₄ D₄.sndPull shift₂
  have pf₁ := projFormulaTotal projection agrees R₁₃₄ w₁₃₄ h₁₃₄ P₁₃₄ F₁₃₄
  have pf₂ := projFormulaTotal projection agrees R₁₂₄ w₁₂₄ h₁₂₄ P₁₂₄ F₁₂₄
  have mul₁ := (flatTotal_mul_one FlatPullbackOfChowProducts.gradedRingPullback h₁₂₃ F₁₂₃).1
  have mul₂ := (flatTotal_mul_one FlatPullbackOfChowProducts.gradedRingPullback h₂₃₄
    D₄.sndPull).1
  have path₁ : w₁₂₃ ≫ proj12 (p := p) D₂₃ = w₁₂₄ ≫ proj12 (p := p) D₂₄ := by
    apply pullback.hom_ext <;> simp [w₁₂₃, w₁₂₄, proj12, proj13, Category.assoc]
  have path₂ : w₁₂₃ ≫ pullback.snd p (productMap q s) =
      w₂₃₄ ≫ proj12 (p := q) D₃₄ := selectPair_snd _ h₂₃
  have path₃ : w₁₃₄ ≫ pullback.snd p (productMap s t) =
      w₂₃₄ ≫ pullback.snd q (productMap s t) := selectPair_snd _ h₃₄
  have path₄ : w₁₃₄ ≫ proj13 (p := p) D₃₄ = w₁₂₄ ≫ proj13 (p := p) D₂₄ := by
    apply pullback.hom_ext <;> simp [w₁₃₄, w₁₂₄, proj13, Category.assoc]
  have cp₁ := pullTotal_comp_eq products agrees comp h₁₂₃ (selectPair_over _ (fstOver D₂₃))
    h₁₂₄ (selectPair_over _ (fstOver D₂₄)) F₁₂₃ D₁₂₃.pull12 F₁₂₄ D₁₂₄.pull12 path₁
  have cp₂ := pullTotal_comp_eq products agrees comp h₁₂₃ (sndOver D₁₂₃.outer)
    h₂₃₄ h₂₃ F₁₂₃ D₁₂₃.outer.sndPull D₄.sndPull D₂₃₄.pull12 path₂
  have cp₃ := pullTotal_comp_eq products agrees comp h₁₃₄ (sndOver D₁₃₄.outer)
    h₂₃₄ (sndOver D₂₃₄.outer) F₁₃₄ D₁₃₄.outer.sndPull D₄.sndPull D₂₃₄.outer.sndPull path₃
  have cp₄ := pushTotal_comp_eq P₁₃₄ D₁₃₄.push13 P₁₂₄ D₁₂₄.push13 path₄
  apply ofDimension_injective D₁₄.product
  have transported (i j : ℤ) (h : i = j) (z : Correspondence D₁₄ i) :
      ofDimension D₁₄.product _ (cast (congrArg (Correspondence D₁₄) h) z) =
        ofDimension D₁₄.product _ z := by subst j; rfl
  rw [transported _ _ (add_assoc r l m)]
  simp only [composeTotal]
  rw [show pullTotal D₁₃₄.pull12 (pushTotal D₁₂₃.push13 _) = pushTotal P₁₃₄ (pullTotal F₁₂₃ _) from
      DFunLike.congr_fun bc₁ _,
    show pullTotal D₁₂₄.outer.sndPull (pushTotal D₂₃₄.push13 _) =
      pushTotal P₁₂₄ (pullTotal D₄.sndPull _) from DFunLike.congr_fun bc₂ _]
  rw [← pf₁, mul_comm (pullTotal D₁₂₄.pull12 _) _, ← pf₂, mul₁, mul₂]
  have e₁ := DFunLike.congr_fun cp₁ (ofDimension D₁₂.product _ a)
  have e₂ := DFunLike.congr_fun cp₂ (ofDimension D₂₃.product _ b)
  have e₃ := DFunLike.congr_fun cp₃ (ofDimension D₃₄.product _ c)
  simp only [AddMonoidHom.comp_apply] at e₁ e₂ e₃
  rw [e₁, e₂, e₃]
  rw [show pushTotal D₁₃₄.push13 (pushTotal P₁₃₄ _) =
    pushTotal D₁₂₄.push13 (pushTotal P₁₂₄ _) from DFunLike.congr_fun cp₄ _]
  congr 2
  ac_rfl

section Units

open scoped DirectSum

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X Y Z : Scheme.{u}} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
variable {s : Z ⟶ Spec (.of k)} {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}

omit [IsAlgClosed k] in
private theorem pullTotal_id (F : FlatChow A A (𝟙 X)) : pullTotal F = AddMonoidHom.id _ := by
  letI := A.noetherian
  rcases F with ⟨e, hd, he, F, hF⟩
  have z : e = 0 := by omega
  subst e
  apply total_ext_dimension
  intro r a
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  change _root_.Specs.SchemeFoundations.ChowFirstChernAction.cycleClass _ c = a at hc
  rw [← hc, pullTotal_cycle]
  let h : r + (↑(0 : ℕ) : ℤ) = r := by omega
  let FF : Cycles X r →+ Cycles X r :=
    (AddEquiv.cast (M := Cycles X) h).toAddMonoidHom.comp (flatPull (𝟙 X) r 0 he)
  have hFF : FF = AddMonoidHom.id _ := by
    apply Finsupp.addHom_ext
    intro y n
    change cast (congrArg (Cycles X) h) (flatPull (𝟙 X) r 0 he (Finsupp.single y n)) = _
    unfold flatPull
    rw [Finsupp.liftAddHom_apply_single]
    change cast (congrArg (Cycles X) h)
      (n • closedCycle _ ((reducedClosureIdeal y.1).comap (𝟙 X)).subschemeι) = _
    have hc := congrArg (fun I : X.IdealSheafData => closedCycle (r + (↑(0 : ℕ) : ℤ)) I.subschemeι)
      ((reducedClosureIdeal y.1).comap_id)
    rw [hc]
    have aux (j : ℤ) (hj : j = r) :
        cast (congrArg (Cycles X) hj) (n • closedCycle j (reducedClosureι y.1)) =
          Finsupp.single y n := by
      subst j
      rw [cast_eq, closedCycle, AssociativityOfProperIntersections.moduleCycle_reducedClosure,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    exact aux _ h
  have hh : cast (congrArg (Cycles X) h) (flatPull (𝟙 X) r 0 he c) = c :=
    DFunLike.congr_fun hFF c
  change _ = ofDimension A r
    (_root_.Specs.SchemeFoundations.ChowFirstChernAction.cycleClass r c)
  calc
    _ = ofDimension A r (cast (congrArg A.chow h)
        (_root_.Specs.SchemeFoundations.ChowFirstChernAction.cycleClass _ (flatPull (𝟙 X) r 0 he c))) :=
      (ofDimension_cast A h _).symm
    _ = _ := by rw [← cycleClass_cast (A := A) h, hh]

omit [IsAlgClosed k] in
private theorem graph_over {f : X ⟶ Y} (hf : f ≫ q = p) :
    graph f hf ≫ productMap p q = p := by
  simp [graph, productMap]

private theorem graphTotal_push_one
    (ringPull : _root_.Specs.SchemeFoundations.FlatPullbackOfChowProducts.gradedRingPullbackType.{u})
    (intersection : graphIntersectionType.{u}) (D : ProductChow A B)
    {f : X ⟶ Y} (hf : f ≫ q = p) [IsProper (graph f hf)]
    (J : ProperChow A D.product (graph f hf)) :
    ofDimension D.product (A.dim : ℤ) (graphClass D f hf) = pushTotal J 1 := by
  letI := D.fstFlat
  letI := D.product.ring
  letI := A.ring
  have oneF := (flatTotal_mul_one ringPull (fstOver D) D.fstPull).2
  have oneA : DirectSum.of A.graded 0 A.ring.one = 1 := DirectSum.of_zero_one _
  have onePull : DirectSum.of D.product.graded 0 (D.fstPull.pull 0 A.ring.one) = 1 := by
    rw [← pullTotal_graded, oneA, oneF]
  have h := congrArg (ofDimension D.product ((A.dim : ℤ) - 0))
    (intersection D f hf J 0 A.ring.one)
  rw [ofDimension_mul, onePull, mul_one, ← pushTotal_dimension, ofDimension_graded, oneA] at h
  simpa only [sub_zero] using h

private theorem inserted_projection
    (projection : projectionFormulaType.{u}) (compFlat : compFlatType.{u})
    (D : ProductChow A B) (j : X ⟶ Y) (f g : Y ⟶ X)
    (hj : j ≫ q = p) (hg : g ≫ p = q)
    [IsProper j] [IsProper f] [Flat g]
    (hfId : j ≫ f = 𝟙 X) (hgId : j ≫ g = 𝟙 X)
    (P : ProperChow B A f) (J : ProperChow A B j) (G : FlatChow B A g)
    (i : ℤ) (a : A.graded i) :
    pushTotal P (pushTotal J 1 * pullTotal G (DirectSum.of A.graded i a)) =
      DirectSum.of A.graded i a := by
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective _ A.projective
  letI : Flat (j ≫ g) := hgId.symm ▸ (inferInstance : Flat (𝟙 X))
  obtain ⟨F⟩ := flatChowExists A A (j ≫ g) (by rw [Category.assoc, hg, hj])
  obtain ⟨K⟩ := properChowExists A A (j ≫ f)
  have pullIdentity {v : X ⟶ X} [Flat v] (hv : v = 𝟙 X) (L : FlatChow A A v) :
      pullTotal L = AddMonoidHom.id _ := by
    subst v
    exact pullTotal_id L
  have pushIdentity {v : X ⟶ X} [IsProper v] (hv : v = 𝟙 X) (L : ProperChow A A v) :
      pushTotal L = AddMonoidHom.id _ := by
    subst v
    exact pushTotal_id ProperPushforwardOnChow.properPushId L
  have pullId := pullIdentity hgId F
  have pushId := pushIdentity hfId K
  have oneA : DirectSum.of A.graded 0 A.ring.one = 1 := by
    letI := A.ring
    exact DirectSum.of_zero_one _
  have hproj := congrArg (ofDimension B ((A.dim : ℤ) - 0 - i))
    (projection D j hj J ((A.dim : ℤ) - 0) i A.ring.one (G.pull i a))
  rw [ofDimension_mul, ← pushTotal_dimension, ← pushTotal_dimension, ofDimension_graded, oneA]
    at hproj
  have hc := compFlat D j g hj hg G F i a
  have hh := DFunLike.congr_fun pullId (DirectSum.of A.graded i a)
  rw [pullTotal_graded] at hh
  have hp := DFunLike.congr_fun (pushTotal_comp ProperPushforwardOnChow.properPushComp J P K)
    (DirectSum.of A.graded i (F.pull i a))
  rw [pullTotal_graded, ← hproj, hc, ofDimension_mul, ofDimension_graded, oneA, one_mul,
    ← AddMonoidHom.comp_apply]
  exact hp.trans (by rw [pushId]; exact hh)

omit [IsAlgClosed k] in
private theorem diagonal_over (q : Y ⟶ Spec (.of k)) :
    graph (𝟙 Y) (Category.id_comp q) ≫ productMap q q = q :=
  graph_over _

omit [IsAlgClosed k] in
private theorem graph_id_proper (B : ChowVariety q) :
    IsProper (graph (𝟙 Y) (Category.id_comp q)) := by
  letI : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective _ B.projective
  have h : graph (𝟙 Y) (Category.id_comp q) = pullback.diagonal q := by
    apply pullback.hom_ext <;> simp [graph]
  rw [h]
  infer_instance

private abbrev leftDiagonal (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) :=
  pullback.lift (pullback.fst p q) (𝟙 (pullback p q))
    (show pullback.fst p q ≫ p = 𝟙 (pullback p q) ≫ productMap p q by simp [productMap])

omit [IsAlgClosed k] in
private theorem diagonalLeft_isPullback :
    IsPullback (pullback.fst p q) (leftDiagonal p q) (graph (𝟙 X) (Category.id_comp p))
      (selectPair (p := p) (pullback.fst p q) (show pullback.fst p q ≫ p = productMap p q from rfl)) := by
  let j := leftDiagonal p q
  let d := graph (𝟙 X) (Category.id_comp p)
  let f := selectPair (p := p) (pullback.fst p q)
    (show pullback.fst p q ≫ p = productMap p q from rfl)
  have hj : pullback.fst p q ≫ d = j ≫ f := by
    apply pullback.hom_ext <;> simp [d, f, j, graph, selectPair, Category.assoc]
  apply IsPullback.of_isLimit' ⟨hj⟩
  apply PullbackCone.IsLimit.mk _
    (fun c => c.snd ≫ pullback.snd p (productMap p q))
  · intro c
    have h := congrArg (fun a => a ≫ pullback.snd p p) c.condition
    simpa [d, f, graph, selectPair, Category.assoc] using h.symm
  · intro c
    apply pullback.hom_ext
    · have h := congrArg (fun a => a ≫ pullback.fst p p) c.condition
      have h' := congrArg (fun a => a ≫ pullback.snd p p) c.condition
      simp [d, f, graph, selectPair, Category.assoc] at h h'
      simpa [j, Category.assoc] using h'.symm.trans h
    · simp [j]
  · intro c a ha hb
    simpa [j, Category.assoc] using congrArg (fun b => b ≫ pullback.snd p (productMap p q)) hb

set_option maxHeartbeats 1500000 in
theorem diagonalUnit_conditional
    (products : productChowExistsType.{u}) (intersection : graphIntersectionType.{u})
    (comp : compFlatType.{u}) (projection : projectionFormulaType.{u}) :
    diagonalUnitType.{u} := by
  intro k _ _ X Y p q A B D₁₁ D₂₂ D₁₂ D₁₁₂ D₁₂₂ r a
  letI := D₁₂.fstFlat
  letI := D₁₂.sndFlat
  letI := D₁₂.sndProper
  letI := D₂₂.sndProper
  letI := D₁₁₂.outer.sndFlat
  letI := D₁₂₂.outer.sndFlat
  letI : IsProper (productMap p p) :=
    ProjectiveMorphismCalculus.isProper_of_classicallyProjective _ D₁₁.product.projective
  letI : IsProper (productMap q q) :=
    ProjectiveMorphismCalculus.isProper_of_classicallyProjective _ D₂₂.product.projective
  have liftCast (i j : ℤ) (h : i = j) (z : Correspondence D₁₂ i) :
      ofDimension D₁₂.product _ (cast (congrArg (Correspondence D₁₂) h) z) =
        ofDimension D₁₂.product _ z := by subst j; rfl
  let i := (D₁₂.product.dim : ℤ) - ((B.dim : ℤ) - r)
  let a' : D₁₂.product.graded i :=
    cast (congrArg D₁₂.product.chow (by dsimp [i]; omega)) a
  have aTotal : ofDimension D₁₂.product ((B.dim : ℤ) - r) a =
      DirectSum.of D₁₂.product.graded i a' := rfl
  constructor
  · let δ := graph (𝟙 X) (Category.id_comp p)
    let j := pullback.lift (pullback.fst p q) (𝟙 (pullback p q))
      (show pullback.fst p q ≫ p = 𝟙 (pullback p q) ≫ productMap p q by simp [productMap])
    have sq : IsPullback (pullback.fst p q) j δ (proj12 (p := p) D₁₂) :=
      diagonalLeft_isPullback
    letI : IsProper δ := graph_id_proper A
    letI : IsProper j := MorphismProperty.of_isPullback sq inferInstance
    letI : IsProper (proj12 (p := p) D₁₂) :=
      letI := D₁₂.fstProper
      inferInstance
    obtain ⟨Pδ⟩ := properChowExists A D₁₁.product δ
    obtain ⟨J⟩ := properChowExists D₁₂.product D₁₁₂.outer.product j
    obtain ⟨Q⟩ := products D₁₂.product D₁₁₂.outer.product
    have jOver : j ≫ productMap p (productMap p q) = productMap p q := by
      simp [j, productMap]
    have hPushId : j ≫ proj13 (p := p) D₁₂ = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [j, proj13, Category.assoc]
    have hPullId : j ≫ pullback.snd p (productMap p q) = 𝟙 _ := by simp [j]
    have shift : D₁₂.fstPull.relDim = D₁₁₂.pull12.relDim := by
      have hf := D₁₂.fstPull.dim_eq
      have hg := D₁₁₂.pull12.dim_eq
      have h₁ := D₁₁₂.outer.dim_eq
      have h₂ := D₁₁.dim_eq
      omega
    have bc := baseChangeTotal ProperFlatChowBaseChange.cycleBaseChange sq
      Pδ D₁₁₂.pull12 J D₁₂.fstPull shift
    have gc := graphTotal_push_one FlatPullbackOfChowProducts.gradedRingPullback
      intersection D₁₁ (Category.id_comp p) Pδ
    have fb := (flatTotal_mul_one FlatPullbackOfChowProducts.gradedRingPullback
      (fstOver D₁₂) D₁₂.fstPull).2
    have hbc := DFunLike.congr_fun bc 1
    simp only [AddMonoidHom.comp_apply, fb] at hbc
    apply ofDimension_injective D₁₂.product
    rw [liftCast _ _ (zero_add r), composeTotal]
    unfold diagonalValue
    rw [ofDimension_cast _ (sub_zero (A.dim : ℤ)).symm, gc, hbc, aTotal]
    exact inserted_projection projection comp Q j _ _ jOver
      (sndOver D₁₁₂.outer)
      hPushId hPullId D₁₁₂.push13 J D₁₁₂.outer.sndPull i a'
  · let δ := graph (𝟙 Y) (Category.id_comp q)
    let j := selectPair (p := p) δ (diagonal_over q)
    have sq : IsPullback (pullback.snd p q) j δ (pullback.snd p (productMap q q)) :=
      selectPair_isPullback δ (diagonal_over q)
    letI : IsProper δ := graph_id_proper B
    letI : IsProper j := MorphismProperty.of_isPullback sq inferInstance
    letI : IsProper (pullback.snd p (productMap q q)) := D₁₂₂.outer.sndProper
    obtain ⟨Pδ⟩ := properChowExists B D₂₂.product δ
    obtain ⟨J⟩ := properChowExists D₁₂.product D₁₂₂.outer.product j
    obtain ⟨Q⟩ := products D₁₂.product D₁₂₂.outer.product
    have jOver : j ≫ productMap p (productMap q q) = productMap p q :=
      selectPair_over _ _
    have hPushId : j ≫ proj13 (p := p) D₂₂ = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [j, δ, graph, proj13, Category.assoc]
    have hPullId : j ≫ proj12 (p := p) D₂₂ = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [j, δ, graph, proj12, Category.assoc]
    have shift : D₁₂.sndPull.relDim = D₁₂₂.outer.sndPull.relDim := by
      have hf := D₁₂.sndPull.dim_eq
      have hg := D₁₂₂.outer.sndPull.dim_eq
      have h₁ := D₁₂₂.outer.dim_eq
      have h₂ := D₁₂.dim_eq
      omega
    have bc := baseChangeTotal ProperFlatChowBaseChange.cycleBaseChange sq
      Pδ D₁₂₂.outer.sndPull J D₁₂.sndPull shift
    have gc := graphTotal_push_one FlatPullbackOfChowProducts.gradedRingPullback
      intersection D₂₂ (Category.id_comp q) Pδ
    have fb := (flatTotal_mul_one FlatPullbackOfChowProducts.gradedRingPullback
      (sndOver D₁₂) D₁₂.sndPull).2
    have hbc := DFunLike.congr_fun bc 1
    simp only [AddMonoidHom.comp_apply, fb] at hbc
    apply ofDimension_injective D₁₂.product
    rw [liftCast _ _ (add_zero r), composeTotal]
    unfold diagonalValue
    rw [ofDimension_cast _ (sub_zero (B.dim : ℤ)).symm, gc, hbc, aTotal, mul_comm]
    exact inserted_projection projection comp Q j _ _ jOver
      (selectPair_over _ (fstOver D₂₂))
      hPushId hPullId D₁₂₂.push13 J D₁₂₂.pull12 i a'

end Units

section Matrices

open scoped BigOperators

theorem matrixDirectSum_conditional : matrixDirectSumType.{u} := by
  intro k _ ι κ _ _ E F e f V W D r
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Fintype κ := Fintype.ofFinite κ
  let M (ij : ι × κ) := Correspondence (D ij.1 ij.2) r
  let equiv : (⨁ ij : ι × κ, M ij) ≃ (∀ ij, M ij) := DFinsupp.equivFunOnFintype
  refine ⟨
    { toFun := fun a => equiv.symm (fun ij => a ij.1 ij.2)
      invFun := fun a i j => a (i, j)
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }, ?_⟩
  · intro a
    rfl
  · intro a
    apply DFinsupp.ext
    rintro ⟨i, j⟩
    rfl
  · intro a b
    apply DFinsupp.ext
    rintro ⟨i, j⟩
    rfl
  · intro a i j
    rfl

private theorem matrixCast_apply {ι κ : Type u} {M : ℤ → ι → κ → Type u}
    {r s : ℤ} (h : r = s) (a : ∀ i j, M r i j) (i : ι) (j : κ) :
    (cast (congrArg (fun l => ∀ i j, M l i j) h) a) i j =
      cast (congrArg (fun l => M l i j) h) (a i j) := by
  subst s
  rfl

private theorem gradeCast_sum {ι : Type u} {M : ℤ → Type u} [∀ d, AddCommMonoid (M d)]
    {r s : ℤ} (h : r = s) (a : ι → M r) (J : Finset ι) :
    cast (congrArg M h) (∑ i ∈ J, a i) = ∑ i ∈ J, cast (congrArg M h) (a i) := by
  subst s
  simp

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
  {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}
  {A : ChowVariety p} {B : ChowVariety q} {C : ChowVariety s}
  {D₁₂ : ProductChow A B} {D₂₃ : ProductChow B C} {D₁₃ : ProductChow A C}

private theorem compose_sum_left {ι : Type u} (D : TripleChow D₁₂ D₂₃ D₁₃) (r s : ℤ)
    (a : ι → Correspondence D₁₂ r) (b : Correspondence D₂₃ s) (J : Finset ι) :
    composeValue D r s (∑ i ∈ J, a i) b = ∑ i ∈ J, composeValue D r s (a i) b := by
  obtain ⟨F, hF⟩ := composeBilinear_conditional D r s
  simpa only [AddMonoidHom.flip_apply, hF] using map_sum (F.flip b) a J

private theorem compose_sum_right {ι : Type u} (D : TripleChow D₁₂ D₂₃ D₁₃) (r s : ℤ)
    (a : Correspondence D₁₂ r) (b : ι → Correspondence D₂₃ s) (J : Finset ι) :
    composeValue D r s a (∑ i ∈ J, b i) = ∑ i ∈ J, composeValue D r s a (b i) := by
  obtain ⟨F, hF⟩ := composeBilinear_conditional D r s
  simpa only [hF] using map_sum (F a) b J

@[simp] private theorem compose_zero_left (D : TripleChow D₁₂ D₂₃ D₁₃) (r s : ℤ)
    (b : Correspondence D₂₃ s) : composeValue D r s 0 b = 0 := by
  obtain ⟨F, hF⟩ := composeBilinear_conditional D r s
  rw [← hF, map_zero, AddMonoidHom.zero_apply]

@[simp] private theorem compose_zero_right (D : TripleChow D₁₂ D₂₃ D₁₃) (r s : ℤ)
    (a : Correspondence D₁₂ r) : composeValue D r s a 0 = 0 := by
  obtain ⟨F, hF⟩ := composeBilinear_conditional D r s
  rw [← hF, map_zero]

private theorem matrixAssociative_of_connected (assoc : composeAssociativeType.{u}) :
    matrixAssociativeType.{u} := by
  intro k _ _ ι κ τ ν _ _ E F G H e f g h V W U Q
    D₁₂ D₂₃ D₃₄ D₁₃ D₂₄ D₁₄ D₁₂₃ D₁₃₄ D₂₃₄ D₁₂₄ r s t a b c
  funext i m
  rw [matrixCast_apply (M := fun l i m => Correspondence (D₁₄ i m) l) (add_assoc r s t)]
  simp only [matrixComposeValue, compose_sum_left, compose_sum_right]
  rw [gradeCast_sum (M := Correspondence (D₁₄ i m)) (add_assoc r s t)]
  simp_rw [gradeCast_sum (M := Correspondence (D₁₄ i m)) (add_assoc r s t)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  exact assoc (D₁₂₃ i j l) (D₁₃₄ i l m) (D₂₃₄ j l m) (D₁₂₄ i j m) r s t
    (a i j) (b j l) (c l m)

private theorem matrixUnit_of_connected (unit : diagonalUnitType.{u}) :
    matrixUnitType.{u} := by
  intro k _ _ ι κ _ _ _ _ E F e f V W D₁₁ D₂₂ D₁₂ D₁₁₂ D₁₂₂ r a
  constructor
  · funext i l
    rw [matrixCast_apply (M := fun d i l => Correspondence (D₁₂ i l) d) (zero_add r)]
    unfold matrixComposeValue
    rw [Finset.sum_eq_single i]
    · simpa [matrixDiagonalValue] using (unit (D₁₁₂ i i l) (D₁₂₂ i l l) r (a i l)).1
    · intro j _ hj
      simp [matrixDiagonalValue, Ne.symm hj]
    · simp
  · funext i l
    rw [matrixCast_apply (M := fun d i l => Correspondence (D₁₂ i l) d) (add_zero r)]
    unfold matrixComposeValue
    rw [Finset.sum_eq_single l]
    · simpa [matrixDiagonalValue] using (unit (D₁₁₂ i i l) (D₁₂₂ i l l) r (a i l)).2
    · intro j _ hj
      simp [matrixDiagonalValue, hj]
    · simp

end Matrices

theorem matrixAssociative_conditional
    (products : productChowExistsType.{u}) (agrees : agreesWithFlatType.{u})
    (comp : compFlatType.{u}) (projection : projectionFormulaType.{u}) :
    matrixAssociativeType.{u} :=
  matrixAssociative_of_connected (composeAssociative_conditional products agrees comp projection)

theorem matrixUnit_conditional
    (products : productChowExistsType.{u}) (intersection : graphIntersectionType.{u})
    (comp : compFlatType.{u}) (projection : projectionFormulaType.{u}) :
    matrixUnitType.{u} :=
  matrixUnit_of_connected (diagonalUnit_conditional products intersection comp projection)

end

end SchemeFoundations.ChowCorrespondences

universe v8_closure_6e967b03bf7ec239_u0
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«chowOperations» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«chowOperationsType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«chowOperations_conditional».{v8_closure_6e967b03bf7ec239_u0} (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«projectionFormula».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«componentwiseProjectionFormula».{v8_closure_6e967b03bf7ec239_u0})
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«componentChowExists» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«componentChowExistsType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«componentChowExists_conditional».{v8_closure_6e967b03bf7ec239_u0}
noncomputable def _root_.«SchemeFoundations».«ChowCorrespondences».«compose» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«composeType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«compose_conditional».{v8_closure_6e967b03bf7ec239_u0}
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«composeAssociative» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«composeAssociativeType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«composeAssociative_conditional».{v8_closure_6e967b03bf7ec239_u0} (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«productChowExists».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«agreesWithFlat».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«compFlat».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«projectionFormula».{v8_closure_6e967b03bf7ec239_u0})
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«composeBilinear» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«composeBilinearType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«composeBilinear_conditional».{v8_closure_6e967b03bf7ec239_u0}
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«connectedChowExists» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«connectedChowExistsType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«connectedChowExists_conditional».{v8_closure_6e967b03bf7ec239_u0}
abbrev _root_.«SchemeFoundations».«ChowCorrespondences».«correspondence» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«correspondenceType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«correspondence_conditional».{v8_closure_6e967b03bf7ec239_u0}
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«correspondenceGrade» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«correspondenceGradeType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«correspondenceGrade_conditional».{v8_closure_6e967b03bf7ec239_u0}
noncomputable def _root_.«SchemeFoundations».«ChowCorrespondences».«diagonal» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«diagonalType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«diagonal_conditional».{v8_closure_6e967b03bf7ec239_u0}
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«diagonalUnit» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«diagonalUnitType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«diagonalUnit_conditional».{v8_closure_6e967b03bf7ec239_u0} (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«productChowExists».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«graphIntersection».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«compFlat».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«projectionFormula».{v8_closure_6e967b03bf7ec239_u0})
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«matrixAssociative» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«matrixAssociativeType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«matrixAssociative_conditional».{v8_closure_6e967b03bf7ec239_u0} (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«productChowExists».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«agreesWithFlat».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«compFlat».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«projectionFormula».{v8_closure_6e967b03bf7ec239_u0})
noncomputable def _root_.«SchemeFoundations».«ChowCorrespondences».«matrixCompose» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«matrixComposeType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«matrixCompose_conditional».{v8_closure_6e967b03bf7ec239_u0}
abbrev _root_.«SchemeFoundations».«ChowCorrespondences».«matrixCorrespondence» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«matrixCorrespondenceType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«matrixCorrespondence_conditional».{v8_closure_6e967b03bf7ec239_u0}
noncomputable def _root_.«SchemeFoundations».«ChowCorrespondences».«matrixDiagonal» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«matrixDiagonalType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«matrixDiagonal_conditional».{v8_closure_6e967b03bf7ec239_u0}
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«matrixDirectSum» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«matrixDirectSumType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«matrixDirectSum_conditional».{v8_closure_6e967b03bf7ec239_u0}
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«matrixUnit» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«matrixUnitType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«matrixUnit_conditional».{v8_closure_6e967b03bf7ec239_u0} (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«productChowExists».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«graphIntersection».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«compFlat».{v8_closure_6e967b03bf7ec239_u0}) (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«projectionFormula».{v8_closure_6e967b03bf7ec239_u0})
theorem _root_.«SchemeFoundations».«ChowCorrespondences».«tripleChowExists» : _root_.«Specs».«SchemeFoundations».«ChowCorrespondences».«tripleChowExistsType».{v8_closure_6e967b03bf7ec239_u0} :=
  @_root_.«SchemeFoundations».«ChowCorrespondences».«tripleChowExists_conditional».{v8_closure_6e967b03bf7ec239_u0} (@_root_.«SchemeFoundations».«GraphPullbackAndChowProjection».«productChowExists».{v8_closure_6e967b03bf7ec239_u0})
