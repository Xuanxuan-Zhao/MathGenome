import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTwoVariableLattice
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
import Mathlib.Algebra.Lie.SemiDirect

open scoped BigOperators

namespace LocalUniformity.InvTwoVariableLattice

open InvTwoVariableSpec InvTagsSpec GradedSpec InvMultidegreeDataSpec
open InvRankDataSpec.Filtration

noncomputable section

universe u v

private theorem shear_properties : shearStatement.{u,v} := by
  intro N t m F x y U
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp [shear]
  · dsimp only [shear]
    rw [show (∑ j, (x + y) j • U.2.1 j) =
        (∑ j, x j • U.2.1 j) + ∑ j, y j • U.2.1 j by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]]
    simp only [add_comm, add_left_comm]

theorem tag_degree_positive {t : ℕ} (a : Tag (totalDegreeSet 2 t)) :
    1 ≤ (tagDegree a).val := by
  by_contra! hz
  apply a.property.2
  have he : InvPolySpec.totalDegree (index a) = 0 := by
    change InvPolySpec.totalDegree (index a) < 1 at hz
    omega
  unfold InvPolySpec.totalDegree at he
  ext j
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
    (f := index a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq he)

def tag_layer {t : ℕ} (a : Tag (totalDegreeSet 2 t)) : Fin t :=
  ⟨(tagDegree a).val - 1, by have := (tagDegree a).isLt; have := tag_degree_positive a; omega⟩

theorem tag_layer_degree {t : ℕ} (a : Tag (totalDegreeSet 2 t)) :
    (tagDegree a).val = (tag_layer a).val + 1 := by
  have := tag_degree_positive a
  dsimp [tag_layer]
  omega

theorem off_support_zero {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (totalDegreeSet 2 t)} {S : Set (Fin 2 → ℕ)}
    (w : supported L S) (a : Tag (totalDegreeSet 2 t)) (ha : index a ∉ S) :
    w.val a = 0 := by
  have hw : project L Sᶜ w.val = 0 := w.property
  have h := congrFun hw a
  simpa [project, ha] using h

def AbelianDirections (E : Type w) := E

namespace AbelianDirections

variable {E : Type w} [AddCommGroup E] [Module ℝ E]

instance : AddCommGroup (AbelianDirections E) := inferInstanceAs (AddCommGroup E)
instance : Module ℝ (AbelianDirections E) := inferInstanceAs (Module ℝ E)

instance : LieRing (AbelianDirections E) where
  bracket _ _ := 0
  add_lie _ _ _ := (zero_add 0).symm
  lie_add _ _ _ := (zero_add 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (zero_add 0).symm

instance : LieAlgebra ℝ (AbelianDirections E) where
  lie_smul r _ _ := (smul_zero r).symm

end AbelianDirections

section Algebra
variable {K : Type w} [LieRing K] [LieAlgebra ℝ K] {m : ℕ}

abbrev Directions (m : ℕ) (K : Type w) := AbelianDirections (Fin m → ℝ) × K
abbrev Tags (m : ℕ) (K : Type w) := AbelianDirections ((Fin m → K) × K)

private def tagAction (b : Directions m K) (V : Tags m K) : Tags m K :=
  show (Fin m → K) × K from
    (fun j => ⁅b.2, (show (Fin m → K) × K from V).1 j⁆,
      ⁅b.2, (show (Fin m → K) × K from V).2⁆ -
        ∑ j, (show Fin m → ℝ from b.1) j • (show (Fin m → K) × K from V).1 j)

private def tagDerivation (b : Directions m K) : LieDerivation ℝ (Tags m K) (Tags m K) where
  toFun := tagAction b
  map_add' U V := by
    change tagAction b (U + V) = _
    rcases (show (Fin m → K) × K from U) with ⟨u,u₀⟩
    rcases (show (Fin m → K) × K from V) with ⟨v,v₀⟩
    change (tagAction b ((u + v, u₀ + v₀) : (Fin m → K) × K) : (Fin m → K) × K) = _
    rcases b with ⟨x,b⟩
    change (fun j => ⁅b, u j + v j⁆, ⁅b,u₀+v₀⁆ - ∑ j, x j • (u j + v j)) =
      ((fun j => ⁅b,u j⁆ + ⁅b,v j⁆), (⁅b,u₀⁆ - ∑ j, x j • u j) + (⁅b,v₀⁆ - ∑ j, x j • v j))
    simp only [lie_add, smul_add, Finset.sum_add_distrib]
    congr 1
    abel
  map_smul' z U := by
    rcases (show (Fin m → K) × K from U) with ⟨u,u₀⟩
    rcases b with ⟨x,b⟩
    change (fun j => ⁅b, z • u j⁆, ⁅b,z • u₀⁆ - ∑ j, x j • (z • u j)) =
      ((fun j => z • ⁅b,u j⁆), z • (⁅b,u₀⁆ - ∑ j, x j • u j))
    simp only [lie_smul, smul_sub, Finset.smul_sum]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm (x j : ℝ) (z : ℝ) (u j : K)
  leibniz' _ _ := by
    change tagAction b 0 = 0 - 0
    rw [sub_self]
    rcases b with ⟨x,b⟩
    change (fun _ : Fin m => ⁅b,(0 : K)⁆, ⁅b,(0 : K)⁆ - ∑ j : Fin m, x j • (0 : K)) = (0 : (Fin m → K) × K)
    simp
    rfl

@[simp] private theorem tagDerivation_apply (b : Directions m K) (V : Tags m K) :
    tagDerivation b V = tagAction b V := rfl

/-- The actions of the untagged algebra and the T coordinates commute. -/
def actionHom : Directions m K →ₗ⁅ℝ⁆ LieDerivation ℝ (Tags m K) (Tags m K) where
  toFun := tagDerivation
  map_add' b c := by
    ext U : 1
    rcases b with ⟨x,b⟩
    rcases c with ⟨y,c⟩
    rcases (show (Fin m → K) × K from U) with ⟨u,u₀⟩
    change (fun j => ⁅b+c,u j⁆, ⁅b+c,u₀⁆ - ∑ j, (x j + y j) • u j) =
      (fun j => ⁅b,u j⁆ + ⁅c,u j⁆, (⁅b,u₀⁆ - ∑ j, x j • u j) + (⁅c,u₀⁆ - ∑ j, y j • u j))
    simp only [add_lie, add_smul, Finset.sum_add_distrib]
    congr 1
    abel
  map_smul' r b := by
    ext U : 1
    rcases b with ⟨x,b⟩
    rcases (show (Fin m → K) × K from U) with ⟨u,u₀⟩
    change (fun j => ⁅r • b,u j⁆, ⁅r • b,u₀⁆ - ∑ j, (r * x j) • u j) =
      (fun j => r • ⁅b,u j⁆, r • (⁅b,u₀⁆ - ∑ j, x j • u j))
    simp [smul_lie, mul_smul, smul_sub, Finset.smul_sum]
  map_lie' {b c} := by
    ext U : 1
    rcases b with ⟨x,b⟩
    rcases c with ⟨y,c⟩
    rcases (show (Fin m → K) × K from U) with ⟨u,u₀⟩
    change (fun j => ⁅⁅b,c⁆, u j⁆, ⁅⁅b,c⁆, u₀⁆ - ∑ j : Fin m, (0 : ℝ) • u j) =
      (fun j => ⁅b,⁅c, u j⁆⁆ - ⁅c,⁅b, u j⁆⁆,
        (⁅b, ⁅c, u₀⁆ - ∑ j, y j • u j⁆ - ∑ j, x j • ⁅c,u j⁆) -
        (⁅c, ⁅b, u₀⁆ - ∑ j, x j • u j⁆ - ∑ j, y j • ⁅b,u j⁆))
    rw [Prod.mk.injEq]
    constructor
    · funext j
      rw [leibniz_lie b c (u j)]
      abel
    · simp only [zero_smul, Finset.sum_const_zero, sub_zero, lie_sub, lie_sum, lie_smul]
      rw [leibniz_lie b c u₀]
      abel

/-- The enlarged square-zero tag Lie algebra, including the shift directions. -/
abbrev ShiftLie (m : ℕ) (K : Type w) [LieRing K] [LieAlgebra ℝ K] :=
  Tags m K ⋊⁅(actionHom : Directions m K →ₗ⁅ℝ⁆ _)⁆ Directions m K

/-- The tuple order agrees with the shift, untagged, e_j and e₀ coordinates. -/
def shiftLieCoordinates :
    ShiftLie m K ≃ₗ[ℝ] (Fin m → ℝ) × K × (Fin m → K) × K where
  toFun U := (U.right.1, U.right.2, U.left)
  invFun U := ⟨U.2.2, U.1, U.2.1⟩
  left_inv U := by cases U; rfl
  right_inv U := by cases U; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftLie_bracket (x y : Fin m → ℝ) (u v : K)
    (U V : Fin m → K) (U₀ V₀ : K) :
    shiftLieCoordinates ⁅shiftLieCoordinates.symm (x,u,U,U₀),
      shiftLieCoordinates.symm (y,v,V,V₀)⁆ =
      (0, ⁅u,v⁆, fun j => ⁅u,V j⁆ - ⁅v,U j⁆,
        (⁅u,V₀⁆ - ⁅v,U₀⁆) + ∑ j, (y j • U j - x j • V j)) := by
  change (0, ⁅u,v⁆, fun j => 0 + ⁅u,V j⁆ - ⁅v,U j⁆,
      0 + (⁅u,V₀⁆ - ∑ j, x j • V j) - (⁅v,U₀⁆ - ∑ j, y j • U j)) = _
  simp only [zero_add, Finset.sum_sub_distrib]
  congr 1
  congr 1
  congr 1
  abel

end Algebra

section GradedAlgebra

open InvPolySpec
open scoped GradedSpec

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} (F : FilteredLieGroup N t)

private def oneIndex (i : ℕ) : Fin 1 → ℕ := fun _ => i

private theorem degree_oneIndex (i : ℕ) : totalDegree (oneIndex i) = i := by
  simp [totalDegree, oneIndex]

private theorem index_one (a : Fin 1 → ℕ) : oneIndex (a 0) = a := by
  funext i
  fin_cases i
  rfl

private def positiveTag : Fin t ≃ Tag (totalDegreeSet 1 t) where
  toFun i := ⟨⟨oneIndex (i.val + 1), by
    rw [degree_oneIndex]
    exact Nat.succ_le_of_lt i.isLt⟩, by
      refine ⟨?_, ?_⟩
      · change totalDegree (oneIndex (i.val + 1)) ≤ t
        rw [degree_oneIndex]
        exact Nat.succ_le_of_lt i.isLt
      · intro h
        have hz := congrFun h (0 : Fin 1)
        change i.val + 1 = 0 at hz
        omega⟩
  invFun a := ⟨index a 0 - 1, by
    have hle : totalDegree (index a) ≤ t := a.val.property
    rw [← index_one (index a), degree_oneIndex] at hle
    have hp : index a 0 ≠ 0 := by
      intro h
      apply a.property.2
      change index a = 0
      rw [← index_one (index a), h]
      rfl
    omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel _ _)
  right_inv a := by
    have hp : index a 0 ≠ 0 := by
      intro h
      apply a.property.2
      change index a = 0
      rw [← index_one (index a), h]
      rfl
    apply Subtype.ext
    apply Subtype.ext
    change oneIndex (index a 0 - 1 + 1) = index a
    rw [show index a 0 - 1 + 1 = index a 0 by omega, index_one]

private theorem positiveTag_degree (i : Fin t) : totalDegree (index (positiveTag i)) = i.val + 1 :=
  degree_oneIndex _

private def lieLayers : BchSpec.LieFiltration N t :=
  Classical.choose (Bch.logarithmFiltration N t F)

private theorem lieLayers_eq (i : ℕ) : ((lieLayers F).layer i).toSubmodule = lieLayerSpace F i := by
  have h := (Classical.choose_spec (Bch.logarithmFiltration N t F) i).1
  change ((lieLayers F).layer i).toSubmodule = Submodule.span ℝ (F.lieLayer i)
  rw [← h]
  exact (Submodule.span_eq _).symm

private def oneFiltration : Filtration N (totalDegreeSet 1 t) where
  layer a := ((lieLayers F).layer (totalDegree a)).toSubmodule
  layer_zero := by
    change ((lieLayers F).layer (totalDegree (0 : Fin 1 → ℕ))).toSubmodule = ⊤
    simp [totalDegree, (lieLayers F).layer_zero]
  decreasing := fun _ _ h => (lieLayers F).decreasing (Finset.sum_le_sum fun i _ => h i)
  trivial a ha := by
    change ¬totalDegree a ≤ t at ha
    simp [(lieLayers F).trivial _ (Nat.lt_of_not_ge ha)]
  bracket_mem := by
    intro a b X Y hx hy
    change ⁅X,Y⁆ ∈ (lieLayers F).layer (totalDegree (a+b))
    rw [show totalDegree (a+b) = totalDegree a + totalDegree b by
      simp [totalDegree, Pi.add_apply, Finset.sum_add_distrib]]
    exact (lieLayers F).bracket_mem _ _ hx hy

private def positiveEquiv : PositiveLayers F ≃ₗ[ℝ] Model (oneFiltration F) :=
  (LinearEquiv.piCongrRight fun i =>
    LinearEquiv.ofEq _ _ (show lieLayerSpace F (i.val+1) =
        (oneFiltration F).layer (index (positiveTag i)) by
      change _ = ((lieLayers F).layer (totalDegree (index (positiveTag i)))).toSubmodule
      rw [positiveTag_degree, lieLayers_eq])).trans
    (LinearEquiv.piCongrLeft ℝ (fun a => (oneFiltration F).layer (index a)) positiveTag)

private theorem positiveEquiv_entry (U : PositiveLayers F) (i : Fin t) :
    (positiveEquiv F U (positiveTag i) : N.Algebra) = (U i : N.Algebra) := by
  unfold positiveEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft'_symm_apply]
  rfl

open private taggedBracket vanishes_of_filtration descendedLieBracket descended_nilpotent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private local instance positiveNorm : NormedAddCommGroup (PositiveLayers F) := by
  letI : NormedAddCommGroup N.Algebra := GradedSpec.algebraNorm N
  letI (i : Fin t) : NormedAddCommGroup (lieLayerSpace F (i.val+1)) :=
    Submodule.normedAddCommGroup _
  exact Pi.normedAddCommGroup

private local instance positiveSpace : NormedSpace ℝ (PositiveLayers F) := by
  letI : NormedAddCommGroup N.Algebra := GradedSpec.algebraNorm N
  letI : NormedSpace ℝ N.Algebra := GradedSpec.algebraNormedSpace N
  letI (i : Fin t) : NormedAddCommGroup (lieLayerSpace F (i.val+1)) :=
    Submodule.normedAddCommGroup _
  letI (i : Fin t) : NormedSpace ℝ (lieLayerSpace F (i.val+1)) :=
    NormedSpace.induced ℝ _ N.Algebra (lieLayerSpace F (i.val+1)).subtype
  exact Pi.normedSpace

@[instance_reducible] private def positiveLieBracket : InvBCHSpec.RealLieBracket (PositiveLayers F) := by
  let e := positiveEquiv F
  exact descendedLieBracket (taggedBracket (oneFiltration F)) e.symm.toLinearMap e.symm.surjective
    (fun U V => e.symm (bracket _ (e U) (e V))) (by
      intro U V
      change e.symm (bracket _ U V) = e.symm (bracket _ (e (e.symm U)) (e (e.symm V)))
      rw [e.apply_symm_apply, e.apply_symm_apply])

private theorem positiveBracket_entry (U V : PositiveLayers F) (i : Fin t) :
    ((positiveLieBracket F).bracket U V i : N.Algebra) = gradedBracket U V i := by
  let e := positiveEquiv F
  let L := oneFiltration F
  change (e.symm (bracket L (e U) (e V)) i : N.Algebra) = _
  rw [← positiveEquiv_entry F (e.symm _) i, LinearEquiv.apply_symm_apply]
  change (∑ a : Tag (totalDegreeSet 1 t), ∑ b : Tag (totalDegreeSet 1 t),
    if index a + index b = index (positiveTag i) then
      ⁅(e U a : N.Algebra), (e V b : N.Algebra)⁆ else 0) = _
  unfold gradedBracket
  rw [← Equiv.sum_comp (positiveTag : Fin t ≃ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (positiveTag : Fin t ≃ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [positiveEquiv_entry, positiveEquiv_entry]
  have he : index (positiveTag k) + index (positiveTag l) = index (positiveTag i) ↔
      k.val + 1 + (l.val + 1) = i.val + 1 := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext j
      exact h
  rw [if_congr he rfl rfl]

/-- The square-zero extension using the actual positive z-graded algebra. -/
@[instance_reducible] private def shiftBracket : InvBCHSpec.RealLieBracket (ShiftCoordinates F m) := by
  letI := positiveLieBracket F
  let e := (shiftLieCoordinates : ShiftLie m (PositiveLayers F) ≃ₗ[ℝ] ShiftCoordinates F m)
  refine {
    bracket := fun X Y => e ⁅e.symm X,e.symm Y⁆
    add_lie := ?_
    lie_add := ?_
    lie_self := ?_
    leibniz_lie := ?_
    lie_smul := ?_ }
  · intro X Y Z
    rw [map_add e.symm, add_lie, map_add e]
  · intro X Y Z
    rw [map_add e.symm, lie_add, map_add e]
  · intro X
    rw [lie_self]
    exact e.toLinearMap.map_zero
  · intro X Y Z
    simp only [e.symm_apply_apply]
    rw [leibniz_lie, map_add e]
  · intro c X Y
    rw [LinearEquiv.map_smul e.symm, lie_smul, LinearEquiv.map_smul e]

private theorem shiftBracket_entry (x y : Fin m → ℝ) (U V : TaggedCoordinates F m) :
    let W := (shiftBracket F).bracket (x,U) (y,V)
    W.1 = 0 ∧ ∀ i,
      (W.2.1 i : N.Algebra) = gradedBracket U.1 V.1 i ∧
      (∀ j, (W.2.2.1 j i : N.Algebra) =
        gradedBracket U.1 (V.2.1 j) i + gradedBracket (U.2.1 j) V.1 i) ∧
      (W.2.2.2 i : N.Algebra) =
        gradedBracket U.1 V.2.2 i + gradedBracket U.2.2 V.1 i +
          ∑ j, (y j • (U.2.1 j i : N.Algebra) - x j • (V.2.1 j i : N.Algebra)) := by
  letI := positiveLieBracket F
  have h := shiftLie_bracket x y U.1 V.1 U.2.1 V.2.1 U.2.2 V.2.2
  change (shiftBracket (m := m) F).bracket (x,U) (y,V) = _ at h
  dsimp only
  rw [h]
  refine ⟨rfl, fun i => ⟨positiveBracket_entry F _ _ _, fun j => ?_, ?_⟩⟩
  · change (((⁅U.1,V.2.1 j⁆ - ⁅V.1,U.2.1 j⁆) i : lieLayerSpace F _) : N.Algebra) = _
    have hs : -⁅V.1,U.2.1 j⁆ = ⁅U.2.1 j,V.1⁆ := lie_skew _ _
    rw [sub_eq_add_neg, hs]
    change (⁅U.1,V.2.1 j⁆ i : N.Algebra) + (⁅U.2.1 j,V.1⁆ i : N.Algebra) = _
    rw [positiveBracket_entry F, positiveBracket_entry F]
  · have hs : (∑ j : Fin m, (y j • U.2.1 j - x j • V.2.1 j)) i =
        ∑ j : Fin m, (y j • U.2.1 j i - x j • V.2.1 j i) := by
      simp [Finset.sum_apply]
    change (((⁅U.1,V.2.2⁆ - ⁅V.1,U.2.2⁆) i : lieLayerSpace F _) : N.Algebra) +
      ((∑ j : Fin m, (y j • U.2.1 j - x j • V.2.1 j)) i : N.Algebra) = _
    have hneg : -⁅V.1,U.2.2⁆ = ⁅U.2.2,V.1⁆ := lie_skew _ _
    rw [hs, sub_eq_add_neg, hneg]
    change (⁅U.1,V.2.2⁆ i : N.Algebra) + (⁅U.2.2,V.1⁆ i : N.Algebra) + _ = _
    simp only [Submodule.coe_sum, Submodule.coe_sub, Submodule.coe_smul]
    rw [positiveBracket_entry F, positiveBracket_entry F]

private theorem convolution_vanishes {U V : PositiveLayers F} (i : Fin t) (a b : ℕ)
    (hu : ∀ j, j.val+1 < a → U j = 0) (hv : ∀ j, j.val+1 < b → V j = 0)
    (hi : i.val+1 < a+b) :
    gradedBracket U V i = 0 := by
  unfold gradedBracket
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  split_ifs with h
  · by_cases hk : k.val+1 < a
    · rw [hu k hk, Submodule.coe_zero, zero_lie]
    · rw [hv l (by omega), Submodule.coe_zero, lie_zero]
  · rfl

/-- The filtration is the sum of homogeneous components at and above the bidegree. -/
private def shiftLayer (a b : ℕ) : Submodule ℝ (ShiftCoordinates F m) where
  carrier := {X | (1 < a ∨ 0 < b → X.1 = 0) ∧
    (∀ i, 0 < a ∨ i.val + 1 < b → X.2.1 i = 0 ∧ ∀ j, X.2.2.1 j i = 0) ∧
    (∀ i, 1 < a ∨ i.val + 1 < b → X.2.2.2 i = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  add_mem' {X Y} hX hY := by
    refine ⟨fun h => ?_, fun i h => ⟨?_, fun j => ?_⟩, fun i h => ?_⟩
    · change X.1 + Y.1 = 0
      rw [hX.1 h, hY.1 h, add_zero]
    · change X.2.1 i + Y.2.1 i = 0
      rw [(hX.2.1 i h).1, (hY.2.1 i h).1, add_zero]
    · change X.2.2.1 j i + Y.2.2.1 j i = 0
      rw [(hX.2.1 i h).2 j, (hY.2.1 i h).2 j, add_zero]
    · change X.2.2.2 i + Y.2.2.2 i = 0
      rw [hX.2.2 i h, hY.2.2 i h, add_zero]
  smul_mem' c X hX := by
    refine ⟨fun h => ?_, fun i h => ⟨?_, fun j => ?_⟩, fun i h => ?_⟩
    · change c • X.1 = 0
      rw [hX.1 h, smul_zero]
    · change c • X.2.1 i = 0
      rw [(hX.2.1 i h).1, smul_zero]
    · change c • X.2.2.1 j i = 0
      rw [(hX.2.1 i h).2 j, smul_zero]
    · change c • X.2.2.2 i = 0
      rw [hX.2.2 i h, smul_zero]

private theorem shiftLayer_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    (shiftLayer F a' b' : Submodule ℝ (ShiftCoordinates F m)) ≤ shiftLayer F a b := by
  intro X hX
  exact ⟨fun h => hX.1 (h.imp (fun h => h.trans_le ha) (fun h => h.trans_le hb)),
    fun i h => hX.2.1 i (h.imp (fun h => h.trans_le ha) (fun h => h.trans_le hb)),
    fun i h => hX.2.2 i (h.imp (fun h => h.trans_le ha) (fun h => h.trans_le hb))⟩

private theorem shiftLayer_bracket {a b c d : ℕ} {X Y : ShiftCoordinates F m}
    (hx : X ∈ shiftLayer F a b) (hy : Y ∈ shiftLayer F c d) :
    (shiftBracket (m := m) F).bracket X Y ∈ shiftLayer (m := m) F (a+c) (b+d) := by
  rcases X with ⟨x,U⟩
  rcases Y with ⟨y,V⟩
  obtain ⟨h0, hw⟩ := shiftBracket_entry F x y U V
  refine ⟨fun _ => h0, fun i hi => ⟨Subtype.ext ?_, fun j => Subtype.ext ?_⟩,
    fun i hi => Subtype.ext ?_⟩
  · change _ = 0
    rw [(hw i).1]
    rcases hi with h | h
    · by_cases ha : 0 < a
      · exact convolution_vanishes F i (t+1) 0
          (fun j _ => (hx.2.1 j (.inl ha)).1) (fun _ h => (Nat.not_lt_zero _ h).elim) (by omega)
      · exact convolution_vanishes F i 0 (t+1)
          (fun _ h => (Nat.not_lt_zero _ h).elim) (fun j _ => (hy.2.1 j (.inl (by omega))).1) (by omega)
    · exact convolution_vanishes F i b d (fun j h => (hx.2.1 j (.inr h)).1)
        (fun j h => (hy.2.1 j (.inr h)).1) h
  · change _ = 0
    rw [(hw i).2.1]
    rcases hi with h | h
    · by_cases ha : 0 < a
      · have h1 : U.1 = 0 := funext fun k => (hx.2.1 k (.inl ha)).1
        have h2 : U.2.1 j = 0 := funext fun k => (hx.2.1 k (.inl ha)).2 j
        simp [h1,h2,gradedBracket]
      · have h1 : V.1 = 0 := funext fun k => (hy.2.1 k (.inl (by omega))).1
        have h2 : V.2.1 j = 0 := funext fun k => (hy.2.1 k (.inl (by omega))).2 j
        simp [h1,h2,gradedBracket]
    · rw [convolution_vanishes F i b d (fun k h => (hx.2.1 k (.inr h)).1)
          (fun k h => (hy.2.1 k (.inr h)).2 j) h,
        convolution_vanishes F i b d (fun k h => (hx.2.1 k (.inr h)).2 j)
          (fun k h => (hy.2.1 k (.inr h)).1) h, add_zero]
  · change _ = 0
    rw [(hw i).2.2]
    rcases hi with h | h
    · have h1 : gradedBracket U.1 V.2.2 i = 0 := by
        by_cases ha : 0 < a
        · have hu : U.1 = 0 := funext fun k => (hx.2.1 k (.inl ha)).1
          simp [hu, gradedBracket]
        · have hv : V.2.2 = 0 := funext fun k => hy.2.2 k (.inl (by omega))
          simp [hv, gradedBracket]
      have h2 : gradedBracket U.2.2 V.1 i = 0 := by
        by_cases hc : 0 < c
        · have hv : V.1 = 0 := funext fun k => (hy.2.1 k (.inl hc)).1
          simp [hv, gradedBracket]
        · have hu : U.2.2 = 0 := funext fun k => hx.2.2 k (.inl (by omega))
          simp [hu, gradedBracket]
      rw [h1,h2,zero_add,zero_add]
      apply Finset.sum_eq_zero
      intro j _
      have hz₁ : y j • (U.2.1 j i : N.Algebra) = 0 := by
        by_cases ha : 0 < a
        · rw [(hx.2.1 i (.inl ha)).2 j, Submodule.coe_zero, smul_zero]
        · have hh : y = 0 := hy.1 (.inl (by omega))
          simp [hh]
      have hz₂ : x j • (V.2.1 j i : N.Algebra) = 0 := by
        by_cases hc : 0 < c
        · rw [(hy.2.1 i (.inl hc)).2 j, Submodule.coe_zero, smul_zero]
        · have hh : x = 0 := hx.1 (.inl (by omega))
          simp [hh]
      rw [hz₁,hz₂,sub_zero]
    · rw [convolution_vanishes F i b d (fun k h => (hx.2.1 k (.inr h)).1)
          (fun k h => hy.2.2 k (.inr h)) h,
        convolution_vanishes F i b d (fun k h => hx.2.2 k (.inr h))
          (fun k h => (hy.2.1 k (.inr h)).1) h, zero_add, zero_add]
      apply Finset.sum_eq_zero
      intro j _
      have hz₁ : y j • (U.2.1 j i : N.Algebra) = 0 := by
        by_cases hd : 0 < d
        · have hh : y = 0 := hy.1 (.inr hd)
          simp [hh]
        · rw [(hx.2.1 i (.inr (by omega))).2 j, Submodule.coe_zero, smul_zero]
      have hz₂ : x j • (V.2.1 j i : N.Algebra) = 0 := by
        by_cases hb : 0 < b
        · have hh : x = 0 := hx.1 (.inr hb)
          simp [hh]
        · rw [(hy.2.1 i (.inr (by omega))).2 j, Submodule.coe_zero, smul_zero]
      rw [hz₁,hz₂,sub_zero]

private def shiftTotalLayer (k : ℕ) : Submodule ℝ (ShiftCoordinates F m) where
  carrier := {X | (1 < k → X.1 = 0) ∧
    (∀ i, i.val + 1 < k → X.2.1 i = 0 ∧ ∀ j, X.2.2.1 j i = 0) ∧
    (∀ i, i.val + 2 < k → X.2.2.2 i = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  add_mem' {X Y} hX hY := by
    refine ⟨fun h => ?_, fun i h => ⟨?_, fun j => ?_⟩, fun i h => ?_⟩
    · change X.1 + Y.1 = 0
      rw [hX.1 h, hY.1 h, add_zero]
    · change X.2.1 i + Y.2.1 i = 0
      rw [(hX.2.1 i h).1, (hY.2.1 i h).1, add_zero]
    · change X.2.2.1 j i + Y.2.2.1 j i = 0
      rw [(hX.2.1 i h).2 j, (hY.2.1 i h).2 j, add_zero]
    · change X.2.2.2 i + Y.2.2.2 i = 0
      rw [hX.2.2 i h, hY.2.2 i h, add_zero]
  smul_mem' c X hX := by
    refine ⟨fun h => ?_, fun i h => ⟨?_, fun j => ?_⟩, fun i h => ?_⟩
    · change c • X.1 = 0
      rw [hX.1 h, smul_zero]
    · change c • X.2.1 i = 0
      rw [(hX.2.1 i h).1, smul_zero]
    · change c • X.2.2.1 j i = 0
      rw [(hX.2.1 i h).2 j, smul_zero]
    · change c • X.2.2.2 i = 0
      rw [hX.2.2 i h, smul_zero]

private theorem shiftTotalLayer_top {k : ℕ} (hk : k ≤ 1) :
    (shiftTotalLayer F k : Submodule ℝ (ShiftCoordinates F m)) = ⊤ := by
  apply top_unique
  intro X _
  exact ⟨fun h => (by omega), fun i h => (by omega), fun i h => (by omega)⟩

private theorem shiftTotalLayer_bot {k : ℕ} (hk : t + 1 < k) :
    (shiftTotalLayer F k : Submodule ℝ (ShiftCoordinates F m)) = ⊥ := by
  apply bot_unique
  intro X hX
  rw [Submodule.mem_bot]
  exact Prod.ext (hX.1 (by omega)) (Prod.ext
    (funext fun i => (hX.2.1 i (by omega)).1)
    (Prod.ext (funext fun j => funext fun i => (hX.2.1 i (by omega)).2 j)
      (funext fun i => hX.2.2 i (by omega))))

private theorem shiftTotalLayer_anti :
    Antitone (shiftTotalLayer (m := m) F) := by
  intro i j hij X hX
  exact ⟨fun h => hX.1 (h.trans_le hij), fun k h => hX.2.1 k (h.trans_le hij),
    fun k h => hX.2.2 k (h.trans_le hij)⟩

private theorem shiftTotalLayer_bracket {a b : ℕ} {X Y : ShiftCoordinates F m}
    (hx : X ∈ shiftTotalLayer F a) (hy : Y ∈ shiftTotalLayer F b) :
    (shiftBracket (m := m) F).bracket X Y ∈ shiftTotalLayer (m := m) F (a+b) := by
  rcases X with ⟨x,U⟩
  rcases Y with ⟨y,V⟩
  obtain ⟨h0, hw⟩ := shiftBracket_entry F x y U V
  refine ⟨fun _ => h0, fun i hi => ⟨Subtype.ext ?_, fun j => Subtype.ext ?_⟩,
    fun i hi => Subtype.ext ?_⟩
  · change _ = 0
    rw [(hw i).1]
    exact convolution_vanishes F i a b (fun j h => (hx.2.1 j h).1)
      (fun j h => (hy.2.1 j h).1) hi
  · change _ = 0
    rw [(hw i).2.1,
      convolution_vanishes F i a b (fun k h => (hx.2.1 k h).1)
        (fun k h => (hy.2.1 k h).2 j) hi,
      convolution_vanishes F i a b (fun k h => (hx.2.1 k h).2 j)
        (fun k h => (hy.2.1 k h).1) hi, add_zero]
  · change _ = 0
    rw [(hw i).2.2,
      convolution_vanishes F i a (b-1) (fun k h => (hx.2.1 k h).1)
        (fun k h => hy.2.2 k (by omega)) (by omega),
      convolution_vanishes F i (a-1) b (fun k h => hx.2.2 k (by omega))
        (fun k h => (hy.2.1 k h).1) (by omega), zero_add, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    have hz₁ : y j • (U.2.1 j i : N.Algebra) = 0 := by
      by_cases hb : 1 < b
      · have hh : y = 0 := hy.1 hb
        simp [hh]
      · rw [(hx.2.1 i (by omega)).2 j, Submodule.coe_zero, smul_zero]
    have hz₂ : x j • (V.2.1 j i : N.Algebra) = 0 := by
      by_cases ha : 1 < a
      · have hh : x = 0 := hx.1 ha
        simp [hh]
      · rw [(hy.2.1 i (by omega)).2 j, Submodule.coe_zero, smul_zero]
    rw [hz₁,hz₂,sub_zero]

private theorem shiftBracket_nilpotent :
    LowerCentralVanishes (shiftBracket (m := m) F) (t + 1) := by
  let W (i : ℕ) := shiftTotalLayer (m := m) F (i+1)
  apply vanishes_of_filtration (shiftBracket F) (t+1) W
    (fun _ _ h => shiftTotalLayer_anti F (Nat.succ_le_succ h))
    (shiftTotalLayer_top F (by omega)) (shiftTotalLayer_bot F (by omega))
  intro i x y hy
  have hx : x ∈ shiftTotalLayer (m := m) F 1 := by
    rw [shiftTotalLayer_top F le_rfl]
    trivial
  change (shiftBracket (m := m) F).bracket x y ∈ shiftTotalLayer F (i+1+1)
  rw [Nat.add_comm (i+1) 1]
  exact shiftTotalLayer_bracket F hx hy


open private descendedLieBracket descended_nilpotent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem shiftLayer_top :
    (shiftLayer F 0 0 : Submodule ℝ (ShiftCoordinates F m)) = ⊤ := by
  apply top_unique
  intro X _
  exact ⟨fun h => (by omega), fun i h => (by omega), fun i h => (by omega)⟩

private theorem shiftLayer_bot {a b : ℕ} (h : 1 < a ∨ t < b) :
    (shiftLayer F a b : Submodule ℝ (ShiftCoordinates F m)) = ⊥ := by
  apply bot_unique
  intro X hX
  rw [Submodule.mem_bot]
  refine Prod.ext (hX.1 (h.imp id (fun h => by omega))) (Prod.ext
    (funext fun i => (hX.2.1 i (h.imp (fun h => by omega) (fun h => by omega))).1)
    (Prod.ext (funext fun j => funext fun i =>
      (hX.2.1 i (h.imp (fun h => by omega) (fun h => by omega))).2 j)
      (funext fun i => hX.2.2 i (h.imp id (fun h => by omega)))))

set_option backward.isDefEq.respectTransparency false in
/-- Realization of the enlarged Lie algebra preserves both filtrations. The
choice of real coordinate basis only lowers the carrier universe. -/
private theorem exists_shift_group {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (ShiftCoordinates F m)) :
    ∃ (P : NilpotentLieGroup.{0,0}) (K : FilteredLieGroup P (t + 1))
      (L : Filtration P (tupleDegreeSet (bidegree 1 t)))
      (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra),
      P.lowerCentral (t + 2) = ⊥ ∧
      (∀ X Y, e ((shiftBracket F).bracket X Y) = ⁅e X,e Y⁆) ∧
      (∀ k X, e X ∈ K.lieLayer k ↔ X ∈ shiftTotalLayer F k) ∧
      ∀ a b X, e X ∈ L.layer (bidegree a b) ↔ X ∈ shiftLayer F a b := by
  letI := shiftBracket (m := m) F
  let p := b.equivFun
  let B (z w : Fin d → ℝ) := p ⁅p.symm z,p.symm w⁆
  have hB (x y : ShiftCoordinates F m) : p ⁅x,y⁆ = B (p x) (p y) := by
    change p ⁅x,y⁆ = p ⁅p.symm (p x),p.symm (p y)⁆
    rw [p.symm_apply_apply, p.symm_apply_apply]
  letI := descendedLieBracket (shiftBracket F) p.toLinearMap p.surjective B hB
  have hnil := descended_nilpotent (shiftBracket F) p.toLinearMap p.surjective B hB (t+1)
    (shiftBracket_nilpotent (m := m) F)
  let l : ShiftCoordinates F m ≃ₗ⁅ℝ⁆ (Fin d → ℝ) :=
    { p with map_lie' := fun {x y} => hB x y }
  let S (k : ℕ) : LieSubalgebra ℝ (ShiftCoordinates F m) :=
    { shiftTotalLayer F k with
      lie_mem' := fun hx hy => shiftTotalLayer_anti F (Nat.le_add_right _ _) (shiftTotalLayer_bracket F hx hy) }
  let T (k : ℕ) := (S k).comap l.symm.toLieHom
  have hT (k : ℕ) (x : ShiftCoordinates F m) : p x ∈ T k ↔ x ∈ shiftTotalLayer F k := by
    change p.symm (p x) ∈ shiftTotalLayer F k ↔ _
    rw [p.symm_apply_apply]
  have hTtop (k : ℕ) (hk : k ≤ 1) : T k = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x, rfl⟩ := p.surjective z
    rw [hT, shiftTotalLayer_top F hk]
    trivial
  have hTbot (k : ℕ) (hk : t + 1 < k) : T k = ⊥ := by
    apply bot_unique
    intro z hz
    obtain ⟨x, rfl⟩ := p.surjective z
    rw [hT, shiftTotalLayer_bot F hk, Submodule.mem_bot] at hz
    simp [hz]
  have hTanti : Antitone T := by
    intro k j hj z hz
    obtain ⟨x, rfl⟩ := p.surjective z
    exact (hT _ _).mpr (shiftTotalLayer_anti F hj ((hT _ _).mp hz))
  have hTbr k j : ∀ ⦃z w : Fin d → ℝ⦄, z ∈ T k → w ∈ T j → ⁅z,w⁆ ∈ T (k+j) := by
    intro z w hz hw
    obtain ⟨x, rfl⟩ := p.surjective z
    obtain ⟨y, rfl⟩ := p.surjective w
    change B (p x) (p y) ∈ T (k+j)
    rw [← hB, hT]
    exact shiftTotalLayer_bracket F ((hT _ _).mp hz) ((hT _ _).mp hw)
  obtain ⟨P, _, f, K, hP, _, hK, _, _⟩ :=
    InvGrid.realizeRationalFiltration (Pi.basisFun ℝ (Fin d)) (t+1) (t+1)
      hnil T (hTtop 0 (by omega)) (hTtop 1 le_rfl) hTanti hTbot hTbr
  let e := l.trans f
  have he (X Y : ShiftCoordinates F m) : e ((shiftBracket F).bracket X Y) = ⁅e X,e Y⁆ :=
    e.map_lie X Y
  let L : Filtration P (tupleDegreeSet (bidegree 1 t)) :=
    { layer := fun a => (shiftLayer F (a 0) (a 1)).comap e.symm.toLinearEquiv.toLinearMap
      layer_zero := by
        change (shiftLayer F 0 0).comap _ = ⊤
        rw [shiftLayer_top F]
        exact Submodule.comap_top _
      decreasing := fun _ _ h =>
        Submodule.comap_mono (shiftLayer_mono F (h 0) (h 1))
      trivial := by
        intro a ha
        have hor : 1 < a 0 ∨ t < a 1 := by
          by_contra! h
          apply ha
          change a ≤ bidegree 1 t
          intro j
          fin_cases j
          · exact h.1
          · exact h.2
        rw [shiftLayer_bot F hor]
        exact LinearMap.ker_eq_bot.mpr e.symm.injective
      bracket_mem := by
        intro a b X Y hx hy
        change e.symm ⁅X,Y⁆ ∈ shiftLayer F (a 0 + b 0) (a 1 + b 1)
        rw [e.symm.map_lie]
        exact shiftLayer_bracket F hx hy }
  refine ⟨P,K,L,e.toLinearEquiv, hP, he, fun k x => ?_, fun a b x => ?_⟩
  · change f (p x) ∈ K.lieLayer k ↔ _
    rw [hK,hT]
  · change e.symm (e x) ∈ shiftLayer F a b ↔ _
    rw [e.symm_apply_apply]



section Adjoint

open scoped GradedSpec

open private conjugation_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- If the second commutator along X vanishes, the action of exp X on Y
has only the constant and linear terms. -/
private theorem conjugation_of_square_zero_ad (P : NilpotentLieGroup.{u,v}) (s : ℕ)
    (hs : P.lowerCentral (s+1) = ⊥) (h₂ : 2 ≤ s) (X Y : P.Algebra)
    (hXY : ⁅X,⁅X,Y⁆⁆ = 0) :
    P.exp X * P.exp Y * (P.exp X)⁻¹ = P.exp (Y + ⁅X,Y⁆) := by
  rw [conjugation_exp]
  apply congrArg P.exp
  have h := ExpDerivative.adjointExponential P s hs X Y
  change ExpDerivative.adjoint P (P.exp X) Y = _ at h
  rw [h]
  let D := LieAlgebra.ad ℝ P.Algebra X
  have hz (k : ℕ) : (D ^ (k+2)) Y = 0 := by
    induction k with
    | zero =>
      rw [zero_add, pow_two]
      exact hXY
    | succ k ih =>
      rw [show k.succ + 2 = k + 2 + 1 by omega, pow_succ']
      change D ((D ^ (k+2)) Y) = 0
      rw [ih, map_zero]
  have hsub : ({0,1} : Finset ℕ) ⊆ Finset.range s := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    apply Finset.mem_range.mpr
    rcases hj with rfl | rfl <;> omega
  change ∑ j ∈ Finset.range s, (1 / (j.factorial : ℝ)) • (D ^ j) Y = Y + ⁅X,Y⁆
  rw [← Finset.sum_subset hsub]
  · simp [D, Finset.sum_insert]
  · intro j _ hnot
    have hj : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [show j = (j-2)+2 by omega, hz, smul_zero]

end Adjoint


section Splitting

open private law_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial

private theorem abelianLowerCentral (E : Type w) [AddCommGroup E] [Module ℝ E] :
    LieModule.lowerCentralSeries ℝ (AbelianDirections E) (AbelianDirections E) 1 = ⊥ := by
  apply bot_unique
  rw [show (1 : ℕ) = 0 + 1 by rfl, LieModule.lowerCentralSeries_succ]
  exact (LieSubmodule.lie_le_iff _ _ _).mpr (fun _ _ _ _ => Submodule.zero_mem _)

private def expAbelianHom (P : NilpotentLieGroup.{u,v}) {s : ℕ}
    (hs : P.lowerCentral (s+1) = ⊥)
    {E : Type w} [AddCommGroup E] [Module ℝ E]
    (f : AbelianDirections E →ₗ⁅ℝ⁆ P.Algebra) : Multiplicative (AbelianDirections E) →* P.G where
  toFun x := P.exp (f x.toAdd)
  map_one' := by
    change P.exp (f 0) = _
    rw [map_zero]
    exact (ExpDerivative.exponential P).1.1
  map_mul' x y := by
    change P.exp (f (x.toAdd + y.toAdd)) = _
    rw [← law_one x.toAdd y.toAdd,
      BchPolynomial.naturality 1 s (abelianLowerCentral E) hs f,
      BchPolynomial.exponential P s hs]

private def logAbelianHom (P : NilpotentLieGroup.{u,v}) {s : ℕ}
    (hs : P.lowerCentral (s+1) = ⊥)
    {E : Type w} [AddCommGroup E] [Module ℝ E]
    (f : P.Algebra →ₗ⁅ℝ⁆ AbelianDirections E) :
    P.G →* Multiplicative (AbelianDirections E) where
  toFun x := Multiplicative.ofAdd (f (P.log x))
  map_one' := by
    have h : P.log 1 = 0 :=
      (congrArg P.log (ExpDerivative.exponential P).1.1.symm).trans
        ((Bch.diffeomorphism P).1 0)
    change Multiplicative.ofAdd (f (P.log 1)) = Multiplicative.ofAdd 0
    rw [h, map_zero f]
  map_mul' x y := by
    change Multiplicative.ofAdd (f (P.log (x*y))) =
      Multiplicative.ofAdd (f (P.log x) + f (P.log y))
    rw [Bch.coordinateLaw P s hs, BchPolynomial.naturality s 1 hs (abelianLowerCentral E) f, law_one]

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {P : NilpotentLieGroup.{0,0}}
  (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra)
  (he : ∀ X Y, e ((shiftBracket F).bracket X Y) = ⁅e X,e Y⁆)
  (hs : P.lowerCentral (t + 2) = ⊥)

private theorem shift_bracket_tag (x : Fin m → ℝ) (U : TaggedCoordinates F m) :
    (shiftBracket F).bracket (x,0) (0,U) = (0,0,0, -∑ j, x j • U.2.1 j) := by
  obtain ⟨h0, h⟩ := shiftBracket_entry F x 0 0 U
  refine Prod.ext h0 (Prod.ext (funext fun i => Subtype.ext ?_) (Prod.ext
    (funext fun j => funext fun i => Subtype.ext ?_) (funext fun i => Subtype.ext ?_)))
  · rw [(h i).1]
    simp [gradedBracket]
  · rw [(h i).2.1]
    simp [gradedBracket]
  · rw [(h i).2.2]
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Submodule.coe_zero, zero_smul, zero_sub,
      Finset.sum_neg_distrib, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Submodule.coe_neg,
      Submodule.coe_sum, Submodule.coe_smul]
    simp [gradedBracket]

private theorem shift_bracket_shift (x y : Fin m → ℝ) :
    (shiftBracket (m := m) F).bracket (x,0) (y,0) = 0 := by
  obtain ⟨h0,h⟩ := shiftBracket_entry F x y 0 0
  refine Prod.ext h0 (Prod.ext (funext fun i => Subtype.ext ?_) (Prod.ext
    (funext fun j => funext fun i => Subtype.ext ?_) (funext fun i => Subtype.ext ?_)))
  · rw [(h i).1]
    simp [gradedBracket]
  · rw [(h i).2.1]
    simp [gradedBracket]
  · rw [(h i).2.2]
    simp [gradedBracket]

private def directionProjection : P.Algebra →ₗ⁅ℝ⁆ AbelianDirections (Fin m → ℝ) where
  toLinearMap := (LinearMap.fst ℝ _ _).comp e.symm.toLinearMap
  map_lie' {x y} := by
    obtain ⟨⟨a,U⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨b,V⟩, rfl⟩ := e.surjective y
    change (e.symm ⁅e (a,U),e (b,V)⁆).1 = 0
    rw [← he, e.symm_apply_apply]
    exact (shiftBracket_entry F a b U V).1

private def directionInclusion : AbelianDirections (Fin m → ℝ) →ₗ⁅ℝ⁆ P.Algebra where
  toLinearMap := e.toLinearMap.comp (LinearMap.inl ℝ _ _)
  map_lie' {x y} := by
    change e 0 = ⁅e (x,0),e (y,0)⁆
    rw [← he]
    exact congrArg e (shift_bracket_shift (F := F) (show Fin m → ℝ from x)
      (show Fin m → ℝ from y)).symm

private def directionHom : P.G →* Multiplicative (Fin m → ℝ) :=
  logAbelianHom P hs (directionProjection e he)

private def directionSection : Multiplicative (Fin m → ℝ) →* P.G :=
  expAbelianHom P hs (directionInclusion e he)

private theorem direction_section_apply (x : Fin m → ℝ) :
    directionSection e he hs (Multiplicative.ofAdd x) = P.exp (e (x,0)) := rfl

private theorem direction_exponential (X : ShiftCoordinates F m) :
    directionHom e he hs (P.exp (e X)) = Multiplicative.ofAdd X.1 := by
  change Multiplicative.ofAdd (e.symm (P.log (P.exp (e X)))).1 = _
  rw [(Bch.diffeomorphism P).1, e.symm_apply_apply]

private def tagGroupOf : Subgroup P.G := (directionHom e he hs).ker

private def tagExpOf : TaggedCoordinates F m ≃ tagGroupOf e he hs where
  toFun U := ⟨P.exp (e (0,U)), direction_exponential e he hs (0,U)⟩
  invFun g := (e.symm (P.log g.val)).2
  left_inv U := by
    change (e.symm (P.log (P.exp (e (0,U))))).2 = U
    rw [(Bch.diffeomorphism P).1, e.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    change P.exp (e (0,(e.symm (P.log g.val)).2)) = g.val
    have h : (e.symm (P.log g.val)).1 = 0 :=
      congrArg Multiplicative.toAdd g.property
    rw [← h]
    change P.exp (e (e.symm (P.log g.val))) = g.val
    rw [e.apply_symm_apply, (Bch.diffeomorphism P).2.1]

private theorem direction_section_rightInverse :
    Function.RightInverse (directionSection e he hs) (directionHom e he hs) := by
  intro x
  change directionHom e he hs (directionSection e he hs (Multiplicative.ofAdd x.toAdd)) =
    Multiplicative.ofAdd x.toAdd
  rw [direction_section_apply, direction_exponential]

/-- Every element has a unique factorization in T-left coordinates. -/
private def orderedShift : (Fin m → ℝ) × tagGroupOf e he hs ≃ P.G where
  toFun X := directionSection e he hs (Multiplicative.ofAdd X.1) * X.2.val
  invFun g :=
    ((directionHom e he hs g).toAdd,
      ⟨(directionSection e he hs (directionHom e he hs g))⁻¹ * g, by
        change directionHom e he hs
          ((directionSection e he hs (directionHom e he hs g))⁻¹ * g) = 1
        rw [map_mul, map_inv, direction_section_rightInverse, inv_mul_cancel]⟩)
  left_inv X := by
    have hk : directionHom e he hs X.2.val = 1 := X.2.property
    have h : directionHom e he hs (directionSection e he hs (Multiplicative.ofAdd X.1) * X.2.val) =
        Multiplicative.ofAdd X.1 := by
      rw [map_mul, direction_section_rightInverse, hk, mul_one]
    refine Prod.ext (congrArg Multiplicative.toAdd h) (Subtype.ext ?_)
    change (directionSection e he hs (directionHom e he hs (_ * _)))⁻¹ * (_ * _) = X.2.val
    rw [h, inv_mul_cancel_left]
  right_inv g := by
    change directionSection e he hs (directionHom e he hs g) *
      ((directionSection e he hs (directionHom e he hs g))⁻¹ * g) = g
    exact mul_inv_cancel_left _ _

private theorem shift_conjugation (ht : 0 < t) (x : Fin m → ℝ) (U : TaggedCoordinates F m) :
    (tagExpOf e he hs (shear x U) : P.G) =
      (directionSection e he hs (Multiplicative.ofAdd x))⁻¹ *
        (tagExpOf e he hs U : P.G) * directionSection e he hs (Multiplicative.ofAdd x) := by
  change P.exp (e (0,shear x U)) =
      (directionSection e he hs (Multiplicative.ofAdd x))⁻¹ *
        P.exp (e (0,U)) * directionSection e he hs (Multiplicative.ofAdd x)
  let X := e (-x,0)
  let Y := e (0,U)
  have hX : (directionSection e he hs (Multiplicative.ofAdd x))⁻¹ = P.exp X := by
    rw [← map_inv]
    rfl
  have hXY : ⁅X,Y⁆ = e (0,0,0,∑ j, x j • U.2.1 j) := by
    rw [← he, shift_bracket_tag]
    simp
  have hXXY : ⁅X,⁅X,Y⁆⁆ = 0 := by
    rw [hXY, ← he, shift_bracket_tag]
    simp
  calc
    _ = P.exp (Y + ⁅X,Y⁆) := by
      congr 1
      rw [hXY, ← map_add e]
      apply congrArg e
      rcases U with ⟨U, V, W⟩
      simp [shear]
    _ = P.exp X * P.exp Y * (P.exp X)⁻¹ :=
      (conjugation_of_square_zero_ad P (t+1) hs (by omega) X Y hXXY).symm
    _ = _ := by rw [← hX, inv_inv]

private def integralDirection (x : Fin m → ℝ) : Prop := ∀ j, ∃ z : ℤ, x j = (z : ℝ)

private def shearTag (x : Fin m → ℝ) (g : tagGroupOf e he hs) : tagGroupOf e he hs :=
  tagExpOf e he hs (shear x ((tagExpOf e he hs).symm g))

private theorem orderedShift_mul (ht : 0 < t) (x y : Fin m → ℝ)
    (g f : tagGroupOf e he hs) :
    orderedShift e he hs (x,g) * orderedShift e he hs (y,f) =
      orderedShift e he hs (x+y, shearTag e he hs y g * f) := by
  have h := shift_conjugation e he hs ht y ((tagExpOf e he hs).symm g)
  rw [Equiv.apply_symm_apply] at h
  change _ * _ = directionSection e he hs (Multiplicative.ofAdd (x+y)) *
    ((shearTag e he hs y g : P.G) * f.val)
  change _ * _ = _ * (((tagExpOf e he hs
    (shear y ((tagExpOf e he hs).symm g))) : P.G) * f.val)
  rw [h, show directionSection e he hs (Multiplicative.ofAdd (x+y)) =
    directionSection e he hs (Multiplicative.ofAdd x) *
      directionSection e he hs (Multiplicative.ofAdd y) from map_mul _ _ _]
  change (directionSection e he hs (Multiplicative.ofAdd x) * g.val) *
    (directionSection e he hs (Multiplicative.ofAdd y) * f.val) = _
  group

private theorem orderedShift_one : orderedShift e he hs (0,1) = 1 := by
  change directionSection e he hs 1 * 1 = 1
  rw [map_one, mul_one]

/-- The subgroup with integral shift coordinates and prescribed shear-invariant
tag subgroup. Its shift period is one, independently of the tag grid spacing. -/
private def semidirectLattice (ht : 0 < t) (D : Subgroup (tagGroupOf e he hs))
    (hD : ∀ x, integralDirection x → ∀ g ∈ D, shearTag e he hs x g ∈ D) :
    Subgroup P.G where
  carrier := orderedShift e he hs '' {X | integralDirection X.1 ∧ X.2 ∈ D}
  one_mem' := ⟨(0,1), ⟨fun _ => ⟨0, by simp⟩, D.one_mem⟩, orderedShift_one e he hs⟩
  mul_mem' := by
    rintro _ _ ⟨⟨x,g⟩, ⟨hx,hg⟩, rfl⟩ ⟨⟨y,f⟩, ⟨hy,hf⟩, rfl⟩
    refine ⟨(x+y,shearTag e he hs y g*f), ⟨?_, D.mul_mem (hD y hy g hg) hf⟩,
      (orderedShift_mul e he hs ht x y g f).symm⟩
    intro j
    obtain ⟨k,hk⟩ := hx j
    obtain ⟨l,hl⟩ := hy j
    change x j = (k : ℝ) at hk
    change y j = (l : ℝ) at hl
    exact ⟨k+l, by simp [hk,hl]⟩
  inv_mem' := by
    rintro _ ⟨⟨x,g⟩, ⟨hx,hg⟩, rfl⟩
    have hn : integralDirection (-x) := by
      intro j
      obtain ⟨k,hk⟩ := hx j
      change x j = (k : ℝ) at hk
      exact ⟨-k, by simp [hk]⟩
    let g' := shearTag e he hs (-x) g
    have hprod :
        orderedShift e he hs (x,g) * orderedShift e he hs (-x,g'⁻¹) = 1 := by
      rw [orderedShift_mul e he hs ht]
      change orderedShift e he hs (x + -x,g' * g'⁻¹) = 1
      rw [add_neg_cancel, mul_inv_cancel, orderedShift_one]
    exact ⟨(-x,g'⁻¹), ⟨hn, D.inv_mem (hD (-x) hn g hg)⟩, eq_inv_of_mul_eq_one_right hprod⟩

private theorem semidirectLattice_mem (ht : 0 < t) (D : Subgroup (tagGroupOf e he hs))
    (hD : ∀ x, integralDirection x → ∀ g ∈ D, shearTag e he hs x g ∈ D)
    (x : Fin m → ℝ) (g : tagGroupOf e he hs) :
    orderedShift e he hs (x,g) ∈ semidirectLattice e he hs ht D hD ↔
      integralDirection x ∧ g ∈ D := by
  change orderedShift e he hs (x,g) ∈
    orderedShift e he hs '' {X | integralDirection X.1 ∧ X.2 ∈ D} ↔ _
  exact (orderedShift e he hs).injective.mem_set_image


end Splitting


section Lattice

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {dims : Fin t → ℕ} (b : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))

def onLayerGrid (q : ℕ) (U : PositiveLayers F) : Prop :=
  ∀ i k, ∃ z : ℤ, (b i).repr (U i) k = (q : ℝ) * (z : ℝ)

def onTagGrid (q : ℕ) (U : TaggedCoordinates F m) : Prop :=
  onLayerGrid b q U.1 ∧ (∀ j, onLayerGrid b q (U.2.1 j)) ∧ onLayerGrid b q U.2.2

private theorem shear_grid_mem {q : ℕ} (x : Fin m → ℝ) (U : TaggedCoordinates F m)
    (hx : ∀ j, ∃ z : ℤ, x j = (z : ℝ)) (hU : onTagGrid b q U) :
    onTagGrid b q (shear x U) := by
  obtain ⟨hbase,hamp,hlast⟩ := hU
  refine ⟨hbase,hamp,?_⟩
  intro i k
  choose z hz using hx
  choose z' hz' using (fun j => hamp j i k)
  obtain ⟨w, hw⟩ := hlast i k
  refine ⟨w + ∑ j, z j * z' j, ?_⟩
  simp only [shear, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, map_smul,
    Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hw, hz, hz',
    Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Every integral shift preserves the grid in both directions. -/
theorem shear_grid_iff {q : ℕ} (x : Fin m → ℝ) (U : TaggedCoordinates F m)
    (hx : ∀ j, ∃ z : ℤ, x j = (z : ℝ)) :
    onTagGrid b q (shear x U) ↔ onTagGrid b q U := by
  refine ⟨fun h => ?_, shear_grid_mem b x U hx⟩
  have hn j : ∃ z : ℤ, (-x) j = (z : ℝ) := by
    obtain ⟨z,hz⟩ := hx j
    exact ⟨-z, by simp [hz]⟩
  have hneg := shear_grid_mem b (-x) (shear x U) hn h
  rw [← (shear_properties (-x) x U).2.1, neg_add_cancel, (shear_properties x x U).1] at hneg
  exact hneg

end Lattice

section TwoTagProjection

open Classical InvPolySpec

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
  (G : GridModel b q (squareZeroSupport : Set _))

private def taggedPairEquiv (hL : UsesOriginalLayers F L) (a : Tag (totalDegreeSet 2 t)) :
    lieLayerSpace F ((tag_layer a).val+1) ≃ₗ[ℝ] L.layer (index a) :=
  LinearEquiv.ofEq _ _ (by
    rw [hL (index a) a.property.1]
    exact congrArg (lieLayerSpace F) (tag_layer_degree a).symm)

private def pairLiftEntry (hL : UsesOriginalLayers F L) (a : Tag (totalDegreeSet 2 t)) :
    (PositiveLayers F × PositiveLayers F) →ₗ[ℝ] L.layer (index a) :=
  (taggedPairEquiv hL a).toLinearMap.comp
    ((LinearMap.proj (tag_layer a)).comp
      (if index a 1 = 0 then LinearMap.fst ℝ _ _ else LinearMap.snd ℝ _ _))

private def liftTwoTags (hL : UsesOriginalLayers F L) :
    (PositiveLayers F × PositiveLayers F) →ₗ[ℝ] supported L (squareZeroSupport : Set _) :=
  (LinearMap.pi fun a => if index a ∈ squareZeroSupport then pairLiftEntry hL a else 0).codRestrict _
    (by
      intro X
      change project L (squareZeroSupport : Set _)ᶜ _ = 0
      funext a
      by_cases ha : index a ∈ squareZeroSupport <;> simp [project, ha])

private theorem liftTwoTags_entry (hL : UsesOriginalLayers F L)
    (U V : PositiveLayers F) (a : Tag (totalDegreeSet 2 t))
    (ha : index a ∈ squareZeroSupport) :
    (((liftTwoTags hL (U,V)).val a) : N.Algebra) =
      if index a 1 = 0 then (U (tag_layer a) : N.Algebra)
      else (V (tag_layer a) : N.Algebra) := by
  change (((if index a ∈ squareZeroSupport then pairLiftEntry hL a else 0) (U,V) :
    L.layer (index a)) : N.Algebra) = _
  rw [ite_eq_left ha]
  by_cases h : index a 1 = 0 <;> simp [pairLiftEntry, taggedPairEquiv, h]

private theorem liftTwoTags_exponential (hL : UsesOriginalLayers F L) (U V : PositiveLayers F) :
    HasTwoTagCoordinates G (G.expCoordinates (liftTwoTags hL (U,V))) U V := by
  intro a i hi ha
  have he : tag_layer a = i :=
    Fin.ext (by have := tag_layer_degree a; omega)
  unfold GridModel.expCoordinates
  rw [(Bch.diffeomorphism G.group).1, G.coordinates.symm_apply_apply,
    liftTwoTags_entry hL U V a ha, he]

/-- The pair of supported tags in a given z degree has exactly the required
indices, for both the untagged and the e₀ term. -/
private def twoTagIndices : (Fin t × Fin 2) ≃
    {a : Tag (totalDegreeSet 2 t) // index a ∈ squareZeroSupport} where
  toFun X := by
    let i := X.1
    let j := X.2
    let a : Fin 2 → ℕ := ![i.val+1-j.val,j.val]
    have ha : totalDegree a = i.val+1 := by
      simp [totalDegree, Fin.sum_univ_two, a]
      omega
    have hD : totalDegree a ≤ t := ha.trans_le (Nat.succ_le_of_lt i.isLt)
    have he : a ≠ 0 := by
      intro h
      rw [h] at ha
      simp [totalDegree] at ha
    exact ⟨⟨⟨a,hD⟩,hD,he⟩, Nat.le_of_lt_succ j.isLt⟩
  invFun a := ⟨tag_layer a.val, ⟨index a.val 1, by
    have hh : index a.val 1 ≤ 1 := a.property
    omega⟩⟩
  left_inv X := by
    obtain ⟨i,j⟩ := X
    refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
    change (totalDegree (![i.val+1-j.val,j.val] : Fin 2 → ℕ)) - 1 = i.val
    simp [totalDegree, Fin.sum_univ_two]
    omega
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hd := tag_layer_degree a.val
    change totalDegree (index a.val) = _ at hd
    rw [totalDegree, Fin.sum_univ_two] at hd
    funext j
    fin_cases j
    · change (tag_layer a.val).val + 1 - index a.val 1 = index a.val 0
      omega
    · rfl

private theorem twoTagIndices_index (i : Fin t) (j : Fin 2) :
    index (twoTagIndices (i,j)).val = ![i.val+1-j.val,j.val] := rfl

private theorem twoTagIndices_layer (i : Fin t) (j : Fin 2) :
    tag_layer (twoTagIndices (i,j)).val = i :=
  congrArg Prod.fst (twoTagIndices.left_inv (i,j))

private theorem sum_two_tags {E : Type w} [AddCommMonoid E]
    (f : Tag (totalDegreeSet 2 t) → E)
    (hf : ∀ a, index a ∉ squareZeroSupport → f a = 0) :
    ∑ a, f a = ∑ i : Fin t, ∑ j : Fin 2, f (twoTagIndices (i,j)).val := by
  classical
  calc
    ∑ a, f a = ∑ a : {a : Tag (totalDegreeSet 2 t) // index a ∈ squareZeroSupport}, f a.val := by
      trans ∑ a ∈ (Finset.univ : Finset (Tag (totalDegreeSet 2 t))).filter
          (fun a => index a ∈ squareZeroSupport), f a
      · exact (Finset.sum_subset (Finset.filter_subset _ _) (by
          intro a _ h
          exact hf a (by simpa using h))).symm
      · apply Finset.sum_subtype
        simp
    _ = ∑ p : Fin t × Fin 2, f (twoTagIndices p).val :=
      (Equiv.sum_comp twoTagIndices (fun a => f a.val)).symm
    _ = _ := Fintype.sum_prod_type _

private theorem twoTagIndices_type (i : Fin t) (j : Fin 2) :
    index (twoTagIndices (i,j)).val 1 = j.val := rfl


private theorem tag_sum_condition (a : Tag (totalDegreeSet 2 t))
    (k l : Fin t) (j j' : Fin 2) :
    index (twoTagIndices (k,j)).val + index (twoTagIndices (l,j')).val = index a ↔
    k.val+1+(l.val+1) = (tag_layer a).val+1 ∧ j.val + j'.val = index a 1 := by
  simp only [twoTagIndices_index]
  have hd := tag_layer_degree a
  change totalDegree (index a) = _ at hd
  rw [totalDegree, Fin.sum_univ_two] at hd
  constructor
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    have h1 := congrFun h (1 : Fin 2)
    change k.val+1-j.val + (l.val+1-j'.val) = index a 0 at h0
    change j.val+j'.val = index a 1 at h1
    exact ⟨by omega,h1⟩
  · rintro ⟨h,h'⟩
    funext u
    fin_cases u
    · change k.val+1-j.val + (l.val+1-j'.val) = index a 0
      omega
    · exact h'

/-- The two tags surviving the projection bracket by ordinary convolution,
and the product of two e₀ entries contributes zero. -/
private theorem liftTwoTags_bracket_entry (hL : UsesOriginalLayers F L)
    (U V W Z : PositiveLayers F) (a : Tag (totalDegreeSet 2 t))
    (ha : index a ∈ squareZeroSupport) :
    (bracket L (liftTwoTags hL (U,V)) (liftTwoTags hL (W,Z)) a : N.Algebra) =
      if index a 1 = 0 then gradedBracket U W (tag_layer a)
        else gradedBracket U Z (tag_layer a) + gradedBracket V W (tag_layer a) := by
  classical
  change (∑ a' : Tag (totalDegreeSet 2 t), ∑ b' : Tag (totalDegreeSet 2 t),
    if index a' + index b' = index a then
      ⁅((liftTwoTags hL (U,V)).val a' : N.Algebra),
        ((liftTwoTags hL (W,Z)).val b' : N.Algebra)⁆ else 0) = _
  rw [sum_two_tags _ (fun a' h => by simp [off_support_zero _ _ h])]
  conv_lhs =>
    arg 2
    intro k
    arg 2
    intro j
    rw [sum_two_tags _ (fun b' h => by simp [off_support_zero _ _ h])]
  have hentry (X Y : PositiveLayers F) (k : Fin t) (j : Fin 2) :
      ((liftTwoTags hL (X,Y)).val (twoTagIndices (k,j)).val : N.Algebra) =
        if j.val = 0 then (X k : N.Algebra) else (Y k : N.Algebra) := by
    rw [liftTwoTags_entry hL _ _ _ (twoTagIndices _).property, twoTagIndices_layer]
    by_cases hj : j.val = 0
    · rw [ite_eq_left hj, ite_eq_left (show index (twoTagIndices (k,j)).val 1 = 0 from hj)]
    · rw [ite_eq_right hj, ite_eq_right (show index (twoTagIndices (k,j)).val 1 ≠ 0 from hj)]
  simp only [hentry, tag_sum_condition, Fin.sum_univ_two]
  have hh : index a 1 ≤ 1 := ha
  by_cases h0 : index a 1 = 0
  · simp [h0, gradedBracket]
  · have h1 : index a 1 = 1 := by omega
    simp [h1, gradedBracket, Finset.sum_add_distrib]


end TwoTagProjection

section ProjectionHom

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
  (G : GridModel b q (squareZeroSupport : Set _)) (hL : UsesOriginalLayers F L)
  {P : NilpotentLieGroup.{0,0}}
  (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra)
  (he : ∀ X Y, e ((shiftBracket F).bracket X Y) = ⁅e X,e Y⁆)
  (hs : P.lowerCentral (t + 2) = ⊥)

private abbrev tagIdeal := (directionProjection e he).ker

private def keepTwoTags : tagIdeal e he →ₗ[ℝ] PositiveLayers F × PositiveLayers F where
  toFun X := ((e.symm X.val).2.1, (e.symm X.val).2.2.2)
  map_add' X Y := by
    change ((e.symm (X.val+Y.val)).2.1, (e.symm (X.val+Y.val)).2.2.2) = _
    rw [map_add e.symm]
    rfl
  map_smul' r X := by
    change ((e.symm (r • X.val)).2.1, (e.symm (r • X.val)).2.2.2) = _
    rw [map_smul e.symm]
    rfl

private theorem tagIdeal_fst (Z : tagIdeal e he) :
    (e.symm Z.val).1 = 0 := Z.property

private def tagLieProjection : tagIdeal e he →ₗ⁅ℝ⁆ G.group.Algebra where
  toLinearMap := G.coordinates.toLinearMap.comp ((liftTwoTags hL).comp (keepTwoTags e he))
  map_lie' {X Y} := by
    let U := (e.symm X.val).2
    let V := (e.symm Y.val).2
    have hx : X.val = e (0,U) := by
      rw [← tagIdeal_fst e he X]
      exact (e.apply_symm_apply _).symm
    have hy : Y.val = e (0,V) := by
      rw [← tagIdeal_fst e he Y]
      exact (e.apply_symm_apply _).symm
    let W := (shiftBracket F).bracket (0,U) (0,V)
    have hw : (e.symm (⁅X,Y⁆ : tagIdeal e he).val) = W := by
      change e.symm ⁅X.val,Y.val⁆ = W
      rw [hx,hy,← he, e.symm_apply_apply]
    apply G.coordinates.symm.injective
    change G.coordinates.symm (G.coordinates (liftTwoTags hL (keepTwoTags e he ⁅X,Y⁆))) =
      G.coordinates.symm ⁅G.coordinates (liftTwoTags hL (U.1,U.2.2)),
        G.coordinates (liftTwoTags hL (V.1,V.2.2))⁆
    rw [G.coordinates.symm_apply_apply]
    apply Subtype.ext
    rw [G.bracket_coordinates]
    funext a
    by_cases ha : index a ∈ squareZeroSupport
    · apply Subtype.ext
      have hk : keepTwoTags e he ⁅X,Y⁆ = (W.2.1,W.2.2.2) := by
        change ((e.symm (⁅X,Y⁆ : tagIdeal e he).val).2.1,
          (e.symm (⁅X,Y⁆ : tagIdeal e he).val).2.2.2) = _
        rw [hw]
      rw [hk, liftTwoTags_entry hL _ _ a ha]
      have hproj (Z : Model L) : project L (squareZeroSupport : Set _) Z a = Z a := by
        simp [project, ha]
      rw [hproj, liftTwoTags_bracket_entry hL _ _ _ _ a ha]
      obtain ⟨_, hW⟩ := shiftBracket_entry F 0 0 U V
      change (if index a 1 = 0 then (W.2.1 (tag_layer a) : N.Algebra)
        else (W.2.2.2 (tag_layer a) : N.Algebra)) = _
      split_ifs
      · exact (hW _).1
      · simpa using (hW (tag_layer a)).2.2
    · rw [off_support_zero _ a ha]
      simp [project, ha]

private def logTag (g : tagGroupOf e he hs) : tagIdeal e he :=
  ⟨P.log g.val, congrArg Multiplicative.toAdd g.property⟩

open private filtration_nilpotent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

private theorem tagIdeal_nilpotent (hP : P.lowerCentral (t+2) = ⊥) :
    LieModule.lowerCentralSeries ℝ (tagIdeal e he) (tagIdeal e he) (t+1) = ⊥ := by
  apply LieIdeal.bot_of_map_eq_bot (f := (tagIdeal e he).incl) Subtype.val_injective
  apply le_bot_iff.mp
  apply (LieIdeal.map_lowerCentralSeries_le (t+1)).trans
  change P.lowerCentral (t+2) ≤ ⊥
  exact le_of_eq hP

private def tagProjectionHom : tagGroupOf e he hs →* G.group.G where
  toFun g := G.group.exp (tagLieProjection G hL e he (logTag e he hs g))
  map_one' := by
    have hlog : logTag e he hs 1 = 0 := by
      apply Subtype.ext
      exact (congrArg P.log (ExpDerivative.exponential P).1.1.symm).trans
        ((Bch.diffeomorphism P).1 0)
    change G.group.exp (tagLieProjection G hL e he (logTag e he hs 1)) = 1
    rw [hlog, map_zero]
    exact (ExpDerivative.exponential G.group).1.1
  map_mul' g f := by
    let x := logTag e he hs g
    let y := logTag e he hs f
    have h₁ : LieModule.lowerCentralSeries ℝ G.group.Algebra G.group.Algebra t = ⊥ := by
      have h := filtration_nilpotent G.space.toFilteredLieGroup
      simpa only [NilpotentLieGroup.lowerCentral, totalDegreeSet, Nat.add_sub_cancel] using h
    have hlog : logTag e he hs (g*f) = BchPolynomialSpec.lawValue (t+1) x y := by
      apply Subtype.ext
      change P.log (g.val*f.val) =
        (tagIdeal e he).incl (BchPolynomialSpec.lawValue (t+1) x y)
      have h₂ : LieModule.lowerCentralSeries ℝ P.Algebra P.Algebra (t+1) = ⊥ := by
        simpa [NilpotentLieGroup.lowerCentral] using hs
      rw [BchPolynomial.naturality (t+1) (t+1) (tagIdeal_nilpotent e he hs) h₂,
        Bch.coordinateLaw P (t+1) hs]
      rfl
    change G.group.exp (tagLieProjection G hL e he (logTag e he hs (g*f))) = _
    rw [hlog, BchPolynomial.naturality (t+1) t (tagIdeal_nilpotent e he hs) h₁,
      BchPolynomial.exponential G.group t (filtration_nilpotent G.space.toFilteredLieGroup)]

private theorem tagProjection_coordinates (U : TaggedCoordinates F m) :
    HasTwoTagCoordinates G (tagProjectionHom G hL e he hs (tagExpOf e he hs U)) U.1 U.2.2 := by
  have h : keepTwoTags e he (logTag e he hs (tagExpOf e he hs U)) = (U.1,U.2.2) := by
    change ((e.symm (P.log (P.exp (e (0,U))))).2.1,
      (e.symm (P.log (P.exp (e (0,U))))).2.2.2) = _
    rw [(Bch.diffeomorphism P).1, e.symm_apply_apply]
  change HasTwoTagCoordinates G
    (G.expCoordinates (liftTwoTags hL (keepTwoTags e he (logTag e he hs (tagExpOf e he hs U))))) _ _
  rw [h]
  exact liftTwoTags_exponential G hL U.1 U.2.2

end ProjectionHom

section SemidirectAssembly

open InvSizeSpec InvExtensionSpec

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
  (G : GridModel b q (squareZeroSupport : Set _)) (hL : UsesOriginalLayers F L)
  {P : NilpotentLieGroup.{0,0}}
  (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra)
  (he : ∀ X Y, e ((shiftBracket F).bracket X Y) = ⁅e X,e Y⁆)
  (hs : P.lowerCentral (t + 2) = ⊥) (ht : 0 < t)

private theorem tagGrid_invariance {dims : Fin t → ℕ}
    (d : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))
    (k : ℕ) (D : Subgroup (tagGroupOf e he hs))
    (hD : ∀ U, tagExpOf e he hs U ∈ D ↔ onTagGrid d k U) :
    ∀ x, integralDirection x → ∀ g ∈ D, shearTag e he hs x g ∈ D := by
  intro x hx g hg
  obtain ⟨U,rfl⟩ := (tagExpOf e he hs).surjective g
  unfold shearTag
  rw [Equiv.symm_apply_apply, hD, shear_grid_iff d x U hx]
  exact (hD U).mp hg

/-- Assemble the nilmanifold model from the controlled integral basis for the
ordered lattice and the common grid of the tag subgroup. -/
private def assembleSemidirectModel {A : ℝ} {C Ddim : ℕ}
    (Y : FilteredNilmanifold P (t+1))
    (BY : AdaptedIntegralBasis Y Ddim)
    (LY : Filtration P (tupleDegreeSet (bidegree 1 t)))
    (hLY : ∀ a b X, e X ∈ LY.layer (bidegree a b) ↔ X ∈ shiftLayer F a b)
    (hY : ∀ k X, e X ∈ Y.lieLayer k ↔ X ∈ shiftTotalLayer F k)
    (hBY : ControlledModel BY A C) (hCY : ControlledFiltration BY A C LY)
    (dims : Fin t → ℕ)
    (d : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))
    (k : ℕ) (hk : 0 < k) (hkC : (k : ℝ) ≤ Q A C)
    (D : Subgroup (tagGroupOf e he hs))
    (hD : ∀ U, tagExpOf e he hs U ∈ D ↔ onTagGrid d k U)
    (hΓ : Y.lattice = semidirectLattice e he hs ht D (tagGrid_invariance e he hs d k D hD))
    (hProj : D ≤ G.space.lattice.comap (tagProjectionHom G hL e he hs)) :
    SemidirectModel (F := F) G m A C where
  group := P
  space := Y
  dim := Ddim
  basis := BY
  filtration := LY
  coordinates := e
  tagGroup := tagGroupOf e he hs
  tagExp := tagExpOf e he hs
  T := directionSection e he hs
  split := orderedShift e he hs
  split_apply _ _ := rfl
  exp_T := direction_section_apply e he hs
  exp_tag _ := rfl
  conjugation := shift_conjugation e he hs ht
  projection := tagProjectionHom G hL e he hs
  projection_log := tagProjection_coordinates G hL e he hs
  gridDim := dims
  gridBasis := d
  gridSpacing := k
  gridSpacing_pos := hk
  gridSpacing_bound := hkC
  lattice_coordinates x U := by
    rw [hΓ, semidirectLattice_mem, hD]
    rfl
  projection_lattice := by
    intro g hg
    apply hProj
    have hx : orderedShift e he hs (0,g) = g.val := by
      change directionSection e he hs 1 * g.val = g.val
      rw [map_one, one_mul]
    change g.val ∈ Y.lattice at hg
    rw [← hx, hΓ, semidirectLattice_mem] at hg
    exact hg.2
  class_bound := hs
  control := hBY
  filtration_control := hCY
  layer_coordinates := fun a b x U => hLY a b (x,U)
  ordinary_coordinates := fun k x U => hY k (x,U)
  bracket_coordinates := by
    intro x y U V
    rw [← he, LinearEquiv.symm_apply_apply]
    exact shiftBracket_entry F x y U V

end SemidirectAssembly

end GradedAlgebra

section GridArithmetic

open private eval_on_grid from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- A common denominator clears the values of a polynomial without constant
term on an integral grid. A further factor in the input spacing remains as
a factor in the output. -/
private theorem polynomial_grid_multiple {d D q : ℕ}
    (hD : 0 < D) (hq : 0 < q)
    (p : MvPolynomial (Fin d) ℚ)
    (hp : ∀ a, ∃ k : ℤ, p.coeff a = (k : ℚ) / D)
    (hp0 : ChartSpec.eval p 0 = 0)
    (z : Fin d → ℤ) :
    ∃ n : ℤ, ChartSpec.eval p (fun i => ((D*q : ℕ) : ℝ) * (z i : ℝ)) =
      (q : ℝ) * (n : ℝ) := by
  let p' := MvPolynomial.C ((q : ℚ)⁻¹) * p
  have hh (x : Fin d → ℝ) : ChartSpec.eval p' x = (q : ℝ)⁻¹ * ChartSpec.eval p x := by
    simp [p', ChartSpec.eval]
  have hp' a : ∃ k : ℤ, p'.coeff a = (k : ℚ) / (D*q : ℕ) := by
    obtain ⟨k,hk⟩ := hp a
    refine ⟨k,?_⟩
    rw [show p'.coeff a = (q : ℚ)⁻¹ * p.coeff a by simp [p', MvPolynomial.coeff_C_mul],
      hk, Nat.cast_mul]
    ring
  have h0 : ChartSpec.eval p' 0 = 0 := by rw [hh, hp0, mul_zero]
  obtain ⟨n,hn⟩ := eval_on_grid (Nat.mul_pos hD hq) p' hp' h0 z
  rw [hh] at hn
  exact ⟨n, (eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast hq.ne')).mp hn.symm |>.symm⟩

end GridArithmetic

section HomogeneousCoordinates

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {dims : Fin t → ℕ}

/-- Index of one basis vector in the shift part or one of the tag copies. -/
private abbrev ShiftIndex (m : ℕ) (dims : Fin t → ℕ) :=
  Fin m ⊕ ((Σ i, Fin (dims i)) ⊕ ((Fin m × (Σ i, Fin (dims i))) ⊕ (Σ i, Fin (dims i))))

private def layerCoordinates
    (b : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1))) :
    PositiveLayers F ≃ₗ[ℝ] ((Σ i, Fin (dims i)) → ℝ) where
  toFun U k := (b k.1).repr (U k.1) k.2
  invFun z i := (b i).equivFun.symm (fun k => z ⟨i,k⟩)
  left_inv U := funext fun i => (b i).equivFun.symm_apply_apply (U i)
  right_inv z := by
    funext ⟨i,k⟩
    exact congrFun ((b i).equivFun.apply_symm_apply (fun k => z ⟨i,k⟩)) k
  map_add' U V := by ext ⟨i,k⟩; simp
  map_smul' c U := by ext ⟨i,k⟩; simp

private def shiftCoordinatesFun
    (b : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1))) :
    ShiftCoordinates F m ≃ₗ[ℝ] (ShiftIndex m dims → ℝ) :=
  let c := layerCoordinates b
  let d := (LinearEquiv.piCongrRight fun _ : Fin m => c).trans
    { toFun := fun f j => f j.1 j.2
      invFun := fun f j k => f (j,k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p := (d.prodCongr c).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm
  let q := (c.prodCongr p).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm
  ((LinearEquiv.refl ℝ _).prodCongr q).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm

private theorem shiftCoordinatesFun_grid
    (b : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))
    (k : ℕ) (x : Fin m → ℝ) (U : TaggedCoordinates F m) :
    (∀ j, ∃ z : ℤ, shiftCoordinatesFun b (x,U) j = (k : ℝ) * (z : ℝ)) ↔
      (∀ j, ∃ z : ℤ, x j = (k : ℝ) * (z : ℝ)) ∧ onTagGrid b k U := by
  constructor
  · intro h
    exact ⟨fun j => h (.inl j), fun i a => h (.inr (.inl ⟨i,a⟩)),
      fun j i a => h (.inr (.inr (.inl (j,⟨i,a⟩)))),
      fun i a => h (.inr (.inr (.inr ⟨i,a⟩)))⟩
  · rintro ⟨hx,hU,hV,hW⟩ (j | ⟨i,a⟩ | ⟨j,i,a⟩ | ⟨i,a⟩)
    · exact hx j
    · exact hU i a
    · exact hV j i a
    · exact hW i a

end HomogeneousCoordinates

section OrderedGrids

open GridsSpec
open private logCoords_expCoords expCoords_logCoords expCoords_eq_exp_fromCoords
  subgroup_of_polynomial integer_polynomial_of_commonDenominator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {P : NilpotentLieGroup.{0,0}}
  (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra)
  (he : ∀ X Y, e ((shiftBracket F).bracket X Y) = ⁅e X,e Y⁆)
  (hs : P.lowerCentral (t+2) = ⊥) (ht : 0 < t)
  {dims : Fin t → ℕ}
  (b : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))
  {d : ℕ} (a : Module.Basis (Fin d) ℝ P.Algebra)

/-- The full BCH grid agrees with the tag grid on the kernel of the
shift map. The ordered lattice includes the full grid and has unit periods. -/
private theorem ordered_lattice_logarithmic_grids {k D : ℕ}
    (hk : 0 < k) (hD : 0 < D) (hDk : D ∣ k)
    (hcoords : ∀ x U (k : ℕ),
      (∀ j, ∃ z : ℤ, a.repr (e (x,U)) j = (k : ℝ) * (z : ℝ)) ↔
        (∀ j, ∃ z : ℤ, x j = (k : ℝ) * (z : ℝ)) ∧ onTagGrid b k U)
    (p : Fin d → MvPolynomial (Fin 2 × Fin d) ℚ)
    (hc : ∀ j α, ∃ z : ℤ, (p j).coeff α = (z : ℚ) / D)
    (hp : ∀ (y : Fin 2 × Fin d → ℝ) j,
      ChartSpec.logCoords a
        (expCoords a (fun i => y (0,i)) * expCoords a (fun i => y (1,i))) j =
        ChartSpec.eval (p j) y) :
    ∃ (Dtag : Subgroup (tagGroupOf e he hs))
      (hTag : ∀ U, tagExpOf e he hs U ∈ Dtag ↔ onTagGrid b k U),
        HasLogarithmicGrids a
          (semidirectLattice e he hs ht Dtag (tagGrid_invariance e he hs b k Dtag hTag)) D k := by
  classical
  obtain ⟨Λ, hΛ⟩ := subgroup_of_polynomial a hD hDk p hc hp
  have hmem g : g ∈ Λ ↔
      ∀ j, ∃ z : ℤ, ChartSpec.logCoords a g j = (k : ℝ) * (z : ℝ) := by
    change g ∈ (Λ : Set P.G) ↔ _
    rw [hΛ]
    constructor
    · rintro ⟨_, ⟨z,rfl⟩, rfl⟩ j
      exact ⟨z j, congrFun (logCoords_expCoords a _) j⟩
    · intro hz
      choose z h using hz
      exact ⟨ChartSpec.logCoords a g, ⟨z, (funext h).symm⟩, expCoords_logCoords a g⟩
  have hexp x U : P.exp (e (x,U)) ∈ Λ ↔
      (∀ j, ∃ z : ℤ, x j = (k : ℝ) * (z : ℝ)) ∧ onTagGrid b k U := by
    rw [hmem]
    simp only [ChartSpec.logCoords]
    rw [(Bch.diffeomorphism P).1]
    exact hcoords x U k
  have hzero : onTagGrid (m := m) b k 0 := by
    unfold onTagGrid onLayerGrid
    exact ⟨fun _ _ => ⟨0,by simp⟩, fun _ _ _ => ⟨0,by simp⟩, fun _ _ => ⟨0,by simp⟩⟩
  let Dtag := Λ.subgroupOf (tagGroupOf e he hs)
  have hTag U : tagExpOf e he hs U ∈ Dtag ↔ onTagGrid b k U := by
    change P.exp (e (0,U)) ∈ Λ ↔ _
    rw [hexp]
    exact ⟨And.right, fun h => ⟨fun _ => ⟨0,by simp⟩,h⟩⟩
  refine ⟨Dtag, hTag, hD, hk, ?_, ?_⟩
  · intro z
    rw [← expCoords_eq_exp_fromCoords]
    let g := expCoords a (fun i => (k : ℝ) * (z i : ℝ))
    have hg : g ∈ Λ :=
      (hmem g).mpr fun i => ⟨z i, congrFun (logCoords_expCoords a _) i⟩
    obtain ⟨⟨x,U⟩, hG⟩ := e.surjective (P.log g)
    have hG' : P.exp (e (x,U)) = g := hG ▸ (Bch.diffeomorphism P).2.1 g
    have hx := ((hexp x U).mp (hG'.symm ▸ hg)).1
    let T := directionSection e he hs
    have hT : T (Multiplicative.ofAdd x) ∈ Λ := (hexp x 0).mpr ⟨hx,hzero⟩
    let f : tagGroupOf e he hs := ⟨(T (Multiplicative.ofAdd x))⁻¹ * g, by
      change directionHom e he hs _ = 1
      rw [map_mul, map_inv, direction_section_rightInverse, ← hG', direction_exponential,
        inv_mul_cancel]⟩
    have hfg : orderedShift e he hs (x,f) = g := by
      change T (Multiplicative.ofAdd x) * ((T (Multiplicative.ofAdd x))⁻¹ * g) = g
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    change g ∈ _
    rw [← hfg, semidirectLattice_mem]
    refine ⟨fun j => ?_, Λ.mul_mem (Λ.inv_mem hT) hg⟩
    obtain ⟨l,hl⟩ := hx j
    exact ⟨(k : ℤ) * l, by simpa using hl⟩
  · intro g hg
    obtain ⟨⟨x,f⟩, rfl⟩ := (orderedShift e he hs).surjective g
    rw [semidirectLattice_mem] at hg
    obtain ⟨U,rfl⟩ := (tagExpOf e he hs).surjective f
    have hleft : ∀ j, ∃ z : ℤ, a.repr (e (x,0)) j = (z : ℝ) := by
      simpa using (hcoords x 0 1).mpr ⟨by simpa [integralDirection] using hg.1, by
        unfold onTagGrid onLayerGrid
        exact ⟨fun _ _ => ⟨0,by simp⟩, fun _ _ _ => ⟨0,by simp⟩, fun _ _ => ⟨0,by simp⟩⟩⟩
    have hright : ∀ j, ∃ z : ℤ, a.repr (e (0,U)) j = (z : ℝ) := by
      have h := (hcoords 0 U k).mpr ⟨fun _ => ⟨0,by simp⟩, (hTag U).mp hg.2⟩
      intro j
      obtain ⟨l,hl⟩ := h j
      exact ⟨(k : ℤ) * l, by simpa using hl⟩
    choose z hz using hleft
    choose w hw using hright
    let Y : Fin 2 × Fin d → ℤ := fun i => if i.1 = 0 then z i.2 else w i.2
    have hY₀ : expCoords a (fun i => (Y (0,i) : ℝ)) = P.exp (e (x,0)) := by
      apply congrArg P.exp
      change a.equivFun.symm _ = e (x,0)
      apply a.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext i
      exact (hz i).symm
    have hY₁ : expCoords a (fun i => (Y (1,i) : ℝ)) = P.exp (e (0,U)) := by
      apply congrArg P.exp
      change a.equivFun.symm _ = e (0,U)
      apply a.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext i
      exact (hw i).symm
    have hcoeff j α : ∃ z : ℤ, (D : ℝ) * ((p j).coeff α : ℝ) = (z : ℝ) := by
      obtain ⟨z,hz⟩ := hc j α
      refine ⟨z,?_⟩
      rw [hz]
      push_cast
      field_simp
    choose polys hpolys using fun j => integer_polynomial_of_commonDenominator (p j) D (hcoeff j)
    refine ⟨fun j => (polys j).eval Y, fun j => ?_⟩
    rw [hpolys j, ← hp, hY₀, hY₁]
    change ChartSpec.logCoords a (P.exp (e (x,0)) * P.exp (e (0,U))) j =
      ((D : ℝ) * _) / (D : ℝ)
    have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp

end OrderedGrids

section CommonLayerBasis

open InvSizeSpec GridsSpec RationalOpsSpec
open private coordinates_leftInverse height_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private ceil_Q input_le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private entryHeight_sum_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L}

private def untagged (i : Fin t) : Tag (totalDegreeSet 2 t) :=
  (twoTagIndices (i,0)).val

private theorem untagged_layer (i : Fin t) : tag_layer (untagged i) = i :=
  twoTagIndices_layer i 0

private def commonLayerBasis (hL : UsesOriginalLayers F L) (i : Fin t) :
    Module.Basis (Fin (b.dim (untagged i))) ℝ (lieLayerSpace F (i.val+1)) :=
  (b.basis (untagged i)).map ((taggedPairEquiv hL (untagged i)).symm.trans
    (LinearEquiv.ofEq _ _ (congrArg (fun j : Fin t => lieLayerSpace F (j.val+1)) (untagged_layer i))))

private theorem commonLayerBasis_val (hL : UsesOriginalLayers F L) (i : Fin t)
    (j : Fin (b.dim (untagged i))) :
    (commonLayerBasis (b := b) hL i j : N.Algebra) = (b.basis (untagged i) j : N.Algebra) := by
  simp [commonLayerBasis, taggedPairEquiv]

/-- A section for the target component's inclusion into the original algebra
gives the coordinate change between the two bases of the same layer. -/
private theorem commonLayerBasis_entry_bound (c : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ {N : NilpotentLieGroup.{u,v}} {t : ℕ} {F : FilteredLieGroup N t}
        {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L}
        {d : ℕ} {M : FilteredNilmanifold N t} (B : AdaptedIntegralBasis M d),
      ControlledCount A c d → IsControlledBasis b B A c →
      ∀ (hL : UsesOriginalLayers F L) (a : Tag (totalDegreeSet 2 t))
        (i : Fin (b.dim (untagged (tag_layer a)))) (j : Fin (b.dim a)),
        RationalEntryHeightAtMost
          ((b.basis a).repr (taggedPairEquiv hL a (commonLayerBasis hL (tag_layer a) i)) j)
          (Q A C) := by
  obtain ⟨C, hC⟩ := Grids.budget.2.2 2 c (c+1)
  refine ⟨C, ?_⟩
  intro A hA N t F L b d M B hd hb hL a i j
  let K := ⌈Q A c⌉₊
  obtain ⟨hK,hQK,hKQ⟩ := ceil_Q hA c
  have had : b.dim a ≤ d := by
    have hli := (b.basis a).linearIndependent.map' (L.layer (index a)).subtype (by simp)
    simpa [Module.finrank_eq_card_basis B.basis] using hli.fintype_card_le_finrank
  choose r hr hR using hb.2.1 a
  let R : Matrix (Fin d) (Fin (b.dim a)) ℚ := fun l i => r i l
  let H₀ := budget d K 0
  have hKH₀ : K ≤ H₀ := input_le_budget d K
  have hR' : MatrixBounded H₀ R := fun l i =>
    (Nat.cast_le.mp ((hR i l).trans hQK)).trans hKH₀
  obtain ⟨S,hS,hrepr⟩ := coordinates_leftInverse B.basis (b.basis a)
    (L.layer (index a)).subtype Subtype.val_injective R (fun i l => (hr i l).symm) H₀ (hK.trans hKH₀) hR'
  let H := budget d K 1
  have hiter := (RationalOps.iteratedGrowth d K 0 (b.dim a) hK had).1
  have hKH : K ≤ H := hKH₀.trans hiter.1
  have hlim : inverseBound (b.dim a) H₀ ≤ H := hiter.2.2.2.2.1
  rw [hrepr]
  apply height_weaken (entryHeight_sum_mul (hK.trans hKH) _ _ ?_ ?_)
  · exact Nat.cast_le.mpr ((RationalOps.iteratedGrowth d K 1 d hK le_rfl).1.2.2.1)
      |>.trans (hC A d K hA hK hd hKQ)
  · exact fun l => ⟨S j l,rfl,Nat.cast_le.mpr ((hS j l).trans hlim)⟩
  · intro l
    change RationalEntryHeightAtMost (B.basis.repr
      (taggedPairEquiv hL a (commonLayerBasis hL (tag_layer a) i) : N.Algebra) l) (H : ℝ)
    change RationalEntryHeightAtMost
      (B.basis.repr (commonLayerBasis hL (tag_layer a) i : N.Algebra) l) (H : ℝ)
    rw [commonLayerBasis_val]
    exact height_weaken (hb.2.1 _ _ _) (hQK.trans (Nat.cast_le.mpr hKH))

end CommonLayerBasis

section ShearedProjection

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
  {G : GridModel b q (squareZeroSupport : Set _)} {A : ℝ} {C : ℕ}
  (H : SemidirectModel (F := F) G m A C)

private def linearShear (x : Fin m → ℝ) : TaggedCoordinates F m →ₗ[ℝ] TaggedCoordinates F m where
  toFun := shear x
  map_add' U V := by simp [shear, smul_add, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' c U := by simp [shear, smul_add, Finset.smul_sum, smul_comm c]

private theorem projectedLog_entry (U : TaggedCoordinates F m)
    (a : Tag (totalDegreeSet 2 t)) (ha : index a ∈ squareZeroSupport) :
    ((G.coordinates.symm (G.group.log (H.projection (H.tagExp U))) : Model L) a : N.Algebra) =
      if index a 1 = 0 then (U.1 (tag_layer a) : N.Algebra) else (U.2.2 (tag_layer a) : N.Algebra) :=
  H.projection_log U a (tag_layer a) (tag_layer_degree a) ha

/-- The projection simply drops all the e_j coordinates for j > 0. -/
private def projectedLog : TaggedCoordinates F m →ₗ[ℝ] G.group.Algebra where
  toFun U := G.group.log (H.projection (H.tagExp U))
  map_add' U V := by
    apply G.coordinates.symm.injective
    rw [map_add G.coordinates.symm]
    apply Subtype.ext
    funext a
    by_cases ha : index a ∈ squareZeroSupport
    · apply Subtype.ext
      change _ = ((_ : L.layer (index a)) : N.Algebra) + _
      rw [projectedLog_entry H (U+V) a ha, projectedLog_entry H U a ha, projectedLog_entry H V a ha]
      split_ifs <;> rfl
    · simp only [off_support_zero _ a ha]
  map_smul' c U := by
    apply G.coordinates.symm.injective
    rw [map_smul G.coordinates.symm]
    apply Subtype.ext
    funext a
    by_cases ha : index a ∈ squareZeroSupport
    · apply Subtype.ext
      change _ = c • ((_ : L.layer (index a)) : N.Algebra)
      rw [projectedLog_entry H (c • U) a ha, projectedLog_entry H U a ha]
      split_ifs <;> rfl
    · simp only [off_support_zero _ a ha]

private def shearedProjection (x : Fin m → ℝ) : H.group.Algebra →ₗ[ℝ] G.group.Algebra :=
  (projectedLog H).comp ((linearShear x).comp
    ((LinearMap.snd ℝ _ _).comp H.coordinates.symm.toLinearMap))

private theorem shearedProjection_apply (x : Fin m → ℝ) (X : H.group.Algebra) :
    shearedProjection H x X =
      G.group.log (H.projection (H.tagExp (shear x (H.coordinates.symm X).2))) := rfl

end ShearedProjection

section ProjectionGrid

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
  (G : GridModel b q (squareZeroSupport : Set _)) (hL : UsesOriginalLayers F L)
  {P : NilpotentLieGroup.{0,0}}
  (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra)
  (he : ∀ X Y, e ((shiftBracket F).bracket X Y) = ⁅e X,e Y⁆)
  (hs : P.lowerCentral (t+2) = ⊥)

private theorem tagProjection_eq_exp (U : TaggedCoordinates F m) :
    tagProjectionHom G hL e he hs (tagExpOf e he hs U) =
      G.group.exp (G.coordinates (liftTwoTags hL (U.1,U.2.2))) := by
  change G.group.exp (G.coordinates (liftTwoTags hL
    (keepTwoTags e he (logTag e he hs (tagExpOf e he hs U))))) = _
  congr 3
  change ((e.symm (P.log (P.exp (e (0,U))))).2.1,
    (e.symm (P.log (P.exp (e (0,U))))).2.2.2) = _
  rw [(Bch.diffeomorphism P).1, e.symm_apply_apply]

/-- Clearing the component change of basis and the original spacing suffices
for the deletion map to carry the common tag grid to the original lattice. -/
private theorem tagProjection_mem_lattice {k : ℕ}
    (h : ∀ (a : Tag (totalDegreeSet 2 t)) (_ : index a ∈ squareZeroSupport)
      (i : Fin (b.dim (untagged (tag_layer a)))) (j : Fin (b.dim a)), ∃ z : ℤ,
        (k : ℝ) *
          (b.basis a).repr (taggedPairEquiv hL a (commonLayerBasis hL (tag_layer a) i)) j =
          (q : ℝ) * (z : ℝ))
    (U : TaggedCoordinates F m) (hU : onTagGrid (commonLayerBasis (b := b) hL) k U) :
    tagProjectionHom G hL e he hs (tagExpOf e he hs U) ∈ G.space.lattice := by
  classical
  rw [tagProjection_eq_exp, G.lattice_coordinates]
  intro a j
  by_cases ha : index a ∈ squareZeroSupport
  · let i := tag_layer a
    let X := if index a 1 = 0 then U.1 i else U.2.2 i
    have hentry : (liftTwoTags hL (U.1,U.2.2)).val a = taggedPairEquiv hL a X := by
      apply Subtype.ext
      rw [liftTwoTags_entry hL U.1 U.2.2 a ha]
      by_cases h₀ : index a 1 = 0 <;> simp [X,i,h₀,taggedPairEquiv]
    have hx : onLayerGrid (commonLayerBasis (b := b) hL) k
        (if index a 1 = 0 then U.1 else U.2.2) := by
      split_ifs
      · exact hU.1
      · exact hU.2.2
    choose n hn using hx i
    choose l hl using fun v => h a ha v j
    refine ⟨∑ v, n v * l v, ?_⟩
    rw [hentry]
    conv_lhs => rw [← (commonLayerBasis (b := b) hL i).sum_repr X]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [show (commonLayerBasis (b := b) hL i).repr X v = (k : ℝ) * (n v : ℝ) by
      by_cases h₀ : index a 1 = 0 <;> simpa [X,h₀] using hn v]
    exact (show ((k : ℝ) * (n v : ℝ)) *
        (b.basis a).repr (taggedPairEquiv hL a (commonLayerBasis hL (tag_layer a) v)) j =
        (q : ℝ) * ((n v : ℝ) * (l v : ℝ)) by
      linear_combination (n v : ℝ) * hl v)
  · rw [off_support_zero (liftTwoTags hL (U.1,U.2.2)) a ha]
    exact ⟨0,by simp⟩

end ProjectionGrid

section OrderedIntegralBasis

open InvSizeSpec InvExtensionSpec GridsSpec
open private ceil_Q height_mono Q_mono power_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private controlled_reference_span from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

/-- Reduction in the two logarithmic grids retains the ordered lattice and
bounds both changes of basis, including the coordinates of every layer. -/
private theorem integral_basis_of_ordered_grids (s k c : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ (P : NilpotentLieGroup.{0,0}) {r d : ℕ} {S : DegreeSet r}
        (F : FilteredLieGroup P k) (L : Filtration P S)
        (a : Module.Basis (Fin d) ℝ P.Algebra) (Γ : Subgroup P.G),
        P.lowerCentral (s+1) = ⊥ → ControlledCount A c d →
        (∀ i j l, RationalEntryHeightAtMost (a.repr ⁅a i,a j⁆ l) (Q A c)) →
        IsAdaptedFlag F a →
        (∀ α ∈ S.indices, ∃ I : Set (Fin d), L.layer α = Submodule.span ℝ (a '' I)) →
        ∀ inner outer : ℕ, (inner : ℝ) ≤ Q A c → (outer : ℝ) ≤ Q A c →
        HasLogarithmicGrids a Γ outer inner →
        ∃ (Y : FilteredNilmanifold P k) (B : AdaptedIntegralBasis Y d),
          Y.lattice = Γ ∧ (∀ i, Y.layer i = F.layer i) ∧
          ControlledModel B A C ∧ ControlledFiltration B A C L ∧
          (∀ i j, RationalEntryHeightAtMost (a.repr (B.basis i) j) (Q A C)) ∧
          (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i) j) (Q A C)) := by
  obtain ⟨E,hE⟩ := Grids.adaptedBasisFromGrids.{0,0} s k
  obtain ⟨D,hD⟩ := Grids.budget.2.2 E c (c+1)
  let C := max c D
  refine ⟨C,?_⟩
  intro A hA P r d S F L a Γ hs hd hbr hflag hl inner outer hi ho hgrid
  let M := ⌈Q A c⌉₊
  obtain ⟨hM,hQM,hMQ⟩ := ceil_Q hA c
  obtain ⟨Y,B,hY,hYK,_,hBA,hB⟩ := hE P d M F Γ a hs hM
    (fun i j l => height_mono (hbr i j l) hQM) hflag inner outer
    (Nat.cast_le.mp (hi.trans hQM)) (Nat.cast_le.mp (ho.trans hQM)) hgrid
  have hC : (budget d M E : ℝ) ≤ Q A C :=
    (hD A d M hA hM hd hMQ).trans (Q_mono hA (le_max_right c D))
  have hdC : ControlledCount A C d := hd.trans (power_mono hA (le_max_left c D))
  have hBr : B.structureConstantsHeightAtMost (Q A C) :=
    fun i j l => height_mono (hB i j l) hC
  have hforward i j := height_mono (hBA.1 i j) hC
  have hreverse i j := height_mono (hBA.2 i j) hC
  refine ⟨Y,B,hY,hYK,⟨hdC, budget d M E, ?_,hC,hB⟩,⟨hdC,hBr,?_⟩,hforward,hreverse⟩
  · exact hM.trans (le_budget d M E hM)
  · intro α hα
    obtain ⟨I,hI⟩ := hl α hα
    rw [hI]
    exact controlled_reference_span a B.basis I hdC hreverse

end OrderedIntegralBasis

section TransportCoordinateBounds

open InvSizeSpec InvTwoVariableLatticeSpec
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem abs_le_of_height {x H : ℝ} (hx : RationalEntryHeightAtMost x H) : |x| ≤ H := by
  obtain ⟨r, rfl, hr⟩ := hx
  exact (Real.norm_eq_abs _ ▸ rational_norm_le_height r).trans hr
open private Q_mono power_mono Q_mul_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
  {G : GridModel b q (squareZeroSupport : Set _)} {A : ℝ} {C : ℕ}
  (H : SemidirectModel (F := F) G m A C)

/-- Once the three maps have been estimated on the homogeneous coordinates,
the integral-basis estimates follow by the two changes of coordinates. -/
private theorem coordinateBounds_of_reference {c r s : ℕ}
    (hA : 2 ≤ A) (a : Module.Basis (Fin H.dim) ℝ H.group.Algebra)
    (hd : ControlledCount A c H.dim)
    (hb₁ : ∀ i j, RationalEntryHeightAtMost (a.repr (H.basis.basis i) j) (Q A r))
    (hb₂ : ∀ i j, RationalEntryHeightAtMost (H.basis.basis.repr (a i) j) (Q A r))
    (jShift : Fin m → Fin H.dim)
    (hshift₁ : ∀ X j, (H.coordinates.symm X).1 j = a.repr X (jShift j))
    (hshift₂ : ∀ j, H.coordinates (Pi.single j (1 : ℝ), 0) = a (jShift j))
    (hproj : ∀ x : Fin m → ℝ, (∀ j, |x j| ≤ 2) → ∀ i j,
      |G.basis.basis.repr (shearedProjection H x (a i)) j| ≤ Q A s)
    (hC : max r (c + (r + s + 1) + 1) ≤ C) :
    CoordinateBounds H := by
  have hr : r ≤ C := (le_max_left _ _).trans hC
  have hp : c + (r + s + 1) + 1 ≤ C := (le_max_right _ _).trans hC
  refine ⟨fun i j => ?_, fun j i => ?_, fun x => ⟨shearedProjection H x, shearedProjection_apply H x, ?_⟩⟩
  · rw [hshift₁]
    exact (abs_le_of_height (hb₁ i _)).trans (Q_mono hA hr)
  · rw [hshift₂]
    exact (abs_le_of_height (hb₂ _ i)).trans (Q_mono hA hr)
  · intro hx i k
    let f := (G.basis.basis.coord k).comp (shearedProjection H x)
    change |f (H.basis.basis i)| ≤ Q A C
    conv_lhs => rw [← a.sum_repr (H.basis.basis i)]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hdim : (H.dim : ℝ) ≤ Q A c :=
      hd.trans (by unfold Q; exact (Real.add_one_le_exp _).trans' (by linarith))
    calc
      _ ≤ ∑ j : Fin H.dim, |a.repr (H.basis.basis i) j * f (a j)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ : Fin H.dim, Q A r * Q A s := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (abs_le_of_height (hb₁ i j)) (hproj x hx j k) (abs_nonneg _) (by
          unfold Q; positivity)
      _ = (H.dim : ℝ) * (Q A r * Q A s) := by simp
      _ ≤ Q A c * Q A (r+s+1) := by
        exact mul_le_mul hdim ((Q_mul_le hA r s).trans (Q_mono hA (by omega))) (by unfold Q; positivity) (by unfold Q; positivity)
      _ ≤ Q A C := (Q_mul_le hA c _).trans (Q_mono hA (by omega))

end TransportCoordinateBounds

section HomogeneousFlag

open GridsSpec

variable {P : NilpotentLieGroup.{0,0}} {d k : ℕ} (F : FilteredLieGroup P k)
  (a : Module.Basis (Fin d) ℝ P.Algebra)

/-- A basis ordered by the layer weights is adapted when each ordinary layer
is spanned by the vectors of sufficiently large weight. -/
private theorem adaptedFlag_of_weight (weight : Fin d → ℕ) (hw : Monotone weight)
    (hl : ∀ n, F.lieLayer n =
      (Submodule.span ℝ (a '' {j | n ≤ weight j}) : Set P.Algebra)) :
    IsAdaptedFlag F a := by
  obtain ⟨L,hL⟩ := Bch.logarithmFiltration P k F
  constructor
  · intro j x y hy
    apply Submodule.span_induction (p := fun y _ => ⁅x,y⁆ ∈ basisTail (fun i => a i) (j+1))
      _ _ _ _ hy
    · rintro _ ⟨i,hi,rfl⟩ _
      have hi' : a i ∈ L.layer (weight i) := by
        change a i ∈ (L.layer (weight i) : Set P.Algebra)
        rw [(hL _).1, hl]
        exact Submodule.subset_span ⟨i,show weight i ≤ weight i from le_rfl,rfl⟩
      have hx : x ∈ L.layer 1 := by rw [L.layer_one]; trivial
      have h := L.bracket_mem 1 (weight i) hx hi'
      rw [Nat.add_comm] at h
      change ⁅x,a i⁆ ∈ (L.layer (weight i+1) : Set P.Algebra) at h
      rw [(hL _).1, hl] at h
      apply Submodule.span_mono _ h
      apply Set.image_mono
      intro p hp
      change weight i + 1 ≤ weight p at hp
      have hip : i < p := lt_of_not_ge fun hpi => (Nat.not_succ_le_self _) (hp.trans (hw hpi))
      change j ≤ i.val at hi
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hi hip)
    · simp
    · intro y z _ _ hy hz
      rw [lie_add]
      exact Submodule.add_mem _ hy hz
    · intro r y _ hy
      rw [lie_smul]
      exact Submodule.smul_mem _ r hy
  · intro n
    classical
    by_cases h : ∃ j : Fin d, n ≤ weight j
    · let p (i : ℕ) := ∃ j : Fin d, i = j.val ∧ n ≤ weight j
      have hp : ∃ i, p i := by obtain ⟨j,hj⟩ := h; exact ⟨j.val,j,rfl,hj⟩
      obtain ⟨j,hj,hjn⟩ := Nat.find_spec hp
      have hset : {i : Fin d | n ≤ weight i} = {i : Fin d | Nat.find hp ≤ i.val} := by
        ext i
        refine ⟨fun hi => Nat.find_min' hp ⟨i,rfl,hi⟩, fun hi => ?_⟩
        change Nat.find hp ≤ i.val at hi
        exact hjn.trans (hw (show j.val ≤ i.val from hj ▸ hi))
      exact ⟨Nat.find hp, hj ▸ j.isLt.le, by rw [hl,hset]; rfl⟩
    · have hset : {i : Fin d | n ≤ weight i} = {i : Fin d | d ≤ i.val} := by
        ext i
        exact ⟨fun hi => (h ⟨i,hi⟩).elim, fun hi => (i.isLt.not_ge hi).elim⟩
      exact ⟨d, le_rfl, by rw [hl,hset]; rfl⟩

end HomogeneousFlag

section WeightedCoordinates

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {dims : Fin t → ℕ}
  (b : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))

private def shiftWeight : ShiftIndex m dims → ℕ × ℕ
  | .inl _ => (1,0)
  | .inr (.inl ⟨i,_⟩) => (0,i.val+1)
  | .inr (.inr (.inl (_,⟨i,_⟩))) => (0,i.val+1)
  | .inr (.inr (.inr ⟨i,_⟩)) => (1,i.val+1)

private theorem layerCoordinates_zero_iff (U : PositiveLayers F) (i : Fin t) :
    (∀ j, layerCoordinates b U ⟨i,j⟩ = 0) ↔ U i = 0 := by
  change (∀ j, (b i).equivFun (U i) j = 0) ↔ U i = 0
  exact ⟨fun h => (b i).equivFun.injective ((funext h).trans (map_zero _).symm),
    fun h => by simp [h]⟩

private theorem shiftLayer_coordinate_support (a n : ℕ) (X : ShiftCoordinates F m) :
    X ∈ shiftLayer F a n ↔
      ∀ k, (shiftWeight k).1 < a ∨ (shiftWeight k).2 < n → shiftCoordinatesFun b X k = 0 := by
  obtain ⟨x,U,V,W⟩ := X
  constructor
  · intro hx
    change (1 < a ∨ 0 < n → x = 0) ∧
      (∀ i, 0 < a ∨ i.val+1 < n → U i = 0 ∧ ∀ j, V j i = 0) ∧
      (∀ i, 1 < a ∨ i.val+1 < n → W i = 0) at hx
    rintro (j | ⟨i,l⟩ | ⟨j,i,l⟩ | ⟨i,l⟩) h
    · exact congrFun (hx.1 h) j
    · exact (layerCoordinates_zero_iff b U i).mpr (hx.2.1 i h).1 l
    · exact (layerCoordinates_zero_iff b (V j) i).mpr ((hx.2.1 i h).2 j) l
    · exact (layerCoordinates_zero_iff b W i).mpr (hx.2.2 i h) l
  · intro h
    exact ⟨fun h' => funext fun j => h (.inl j) h',
      fun i h' => ⟨(layerCoordinates_zero_iff b U i).mp (fun l => h (.inr (.inl ⟨i,l⟩)) h'),
        fun j => (layerCoordinates_zero_iff b (V j) i).mp
          (fun l => h (.inr (.inr (.inl (j,⟨i,l⟩)))) h')⟩,
      fun i h' => (layerCoordinates_zero_iff b W i).mp
        (fun l => h (.inr (.inr (.inr ⟨i,l⟩))) h')⟩

private abbrev totalWeight (k : ShiftIndex m dims) : ℕ :=
  (shiftWeight k).1 + (shiftWeight k).2

private theorem totalLayer_coordinate_support (n : ℕ) (X : ShiftCoordinates F m) :
    X ∈ shiftTotalLayer F n ↔
      ∀ k, totalWeight k < n → shiftCoordinatesFun b X k = 0 := by
  obtain ⟨x,U,V,W⟩ := X
  constructor
  · intro hx
    change (1 < n → x = 0) ∧
      (∀ i, i.val+1 < n → U i = 0 ∧ ∀ j, V j i = 0) ∧
      (∀ i, i.val+2 < n → W i = 0) at hx
    rintro (j | ⟨i,l⟩ | ⟨j,i,l⟩ | ⟨i,l⟩) h
    · exact congrFun (hx.1 h) j
    · exact (layerCoordinates_zero_iff b U i).mpr (hx.2.1 i (by simpa [totalWeight,shiftWeight] using h)).1 l
    · exact (layerCoordinates_zero_iff b (V j) i).mpr ((hx.2.1 i (by simpa [totalWeight,shiftWeight] using h)).2 j) l
    · exact (layerCoordinates_zero_iff b W i).mpr (hx.2.2 i (by dsimp [totalWeight,shiftWeight] at h; omega)) l
  · intro h
    exact ⟨fun h' => funext fun j => h (.inl j) h',
      fun i h' => ⟨(layerCoordinates_zero_iff b U i).mp
          (fun l => h (.inr (.inl ⟨i,l⟩)) (by simpa [totalWeight,shiftWeight] using h')),
        fun j => (layerCoordinates_zero_iff b (V j) i).mp
          (fun l => h (.inr (.inr (.inl (j,⟨i,l⟩)))) (by simpa [totalWeight,shiftWeight] using h'))⟩,
      fun i h' => (layerCoordinates_zero_iff b W i).mp
        (fun l => h (.inr (.inr (.inr ⟨i,l⟩))) (by dsimp [totalWeight,shiftWeight]; omega))⟩

private def weightOrder (m : ℕ) (dims : Fin t → ℕ) :
    Fin (Fintype.card (ShiftIndex m dims)) ≃ ShiftIndex m dims := by
  classical
  let c := Fintype.equivFin (ShiftIndex m dims)
  letI : LinearOrder (ShiftIndex m dims) :=
    LinearOrder.lift' (fun j => toLex (totalWeight j, c j)) (fun j l h =>
      c.injective (congrArg (fun z : ℕ ×ₗ Fin _ => (ofLex z).2) h))
  exact (Fintype.orderIsoFinOfCardEq (ShiftIndex m dims) rfl).toEquiv

private theorem weightOrder_mono :
    Monotone (fun j => totalWeight (weightOrder m dims j)) := by
  classical
  let c := Fintype.equivFin (ShiftIndex m dims)
  letI : LinearOrder (ShiftIndex m dims) :=
    LinearOrder.lift' (fun j => toLex (totalWeight j, c j)) (fun j l h =>
      c.injective (congrArg (fun z : ℕ ×ₗ Fin _ => (ofLex z).2) h))
  intro i j hij
  exact Prod.Lex.monotone_fst _ _
    ((Fintype.orderIsoFinOfCardEq (ShiftIndex m dims) rfl).monotone hij)

variable {P : NilpotentLieGroup.{0,0}} (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra)

private def weightedBasis :
    Module.Basis (Fin (Fintype.card (ShiftIndex m dims))) ℝ P.Algebra :=
  Module.Basis.ofEquivFun ((e.symm.trans (shiftCoordinatesFun b)).trans
    (LinearEquiv.funCongrLeft ℝ ℝ (weightOrder m dims)))

private theorem weightedBasis_repr (X : ShiftCoordinates F m) (j : Fin (Fintype.card (ShiftIndex m dims))) :
    (weightedBasis b e).repr (e X) j = shiftCoordinatesFun b X (weightOrder m dims j) := by
  change shiftCoordinatesFun b (e.symm (e X)) _ = _
  rw [e.symm_apply_apply]

private theorem weightedBasis_support (X : ShiftCoordinates F m)
    (I : Set (Fin (Fintype.card (ShiftIndex m dims)))) :
    e X ∈ Submodule.span ℝ (weightedBasis b e '' I) ↔
      ∀ j ∉ I, shiftCoordinatesFun b X (weightOrder m dims j) = 0 := by
  rw [Module.Basis.mem_span_image]
  constructor
  · intro h j hj
    rw [← weightedBasis_repr b e]
    exact Finsupp.notMem_support_iff.mp (fun hh => hj (h hh))
  · intro h j hj
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hj) ((weightedBasis_repr b e X j).trans (h j hn))

end WeightedCoordinates

section CommonSpacing

open InvSizeSpec
open private Q_prod_le Q_mul_le Q_mono cast_rat_mul_of_dvd from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L}

/-- One spacing clears the given BCH denominator, the spacing in the target,
and the rational coordinate changes into both surviving components. -/
private theorem common_spacing {A : ℝ} {c C : ℕ} (hA : 2 ≤ A)
    (hL : UsesOriginalLayers F L)
    (hcount : ControlledCount A c (∑ a, b.dim a))
    (hchange : ∀ (a : Tag (totalDegreeSet 2 t)) (i : Fin (b.dim (untagged (tag_layer a))))
      (j : Fin (b.dim a)), RationalEntryHeightAtMost
        ((b.basis a).repr (taggedPairEquiv hL a (commonLayerBasis hL (tag_layer a) i)) j)
        (Q A C))
    {q D : ℕ} (hq : 0 < q) (hD : 0 < D)
    (hqA : (q : ℝ) ≤ Q A C) (hDA : (D : ℝ) ≤ Q A C) :
    ∃ k : ℕ, 0 < k ∧ D ∣ k ∧ (k : ℝ) ≤ Q A (C+(c+c)+2) ∧
      ∀ (a : Tag (totalDegreeSet 2 t)) (i : Fin (b.dim (untagged (tag_layer a))))
        (j : Fin (b.dim a)), ∃ z : ℤ,
        (k : ℝ) * (b.basis a).repr
          (taggedPairEquiv hL a (commonLayerBasis hL (tag_layer a) i)) j =
        (q : ℝ) * (z : ℝ) := by
  classical
  choose r hr hR using hchange
  let J := Σ a : Tag (totalDegreeSet 2 t), Fin (b.dim (untagged (tag_layer a))) × Fin (b.dim a)
  let den (i : J) := (r i.1 i.2.1 i.2.2).den
  let E := ∏ j : J, den j
  have hE : 0 < E := Finset.prod_pos (fun j _ => (r j.1 j.2.1 j.2.2).pos)
  have hcountJ : (Fintype.card J : ℝ) ≤ A ^ (c+c) := by
    have hs : Fintype.card J ≤ (∑ a, b.dim a) * (∑ a, b.dim a) := by
      simp only [J,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ =>
        Nat.mul_le_mul_right _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (untagged (tag_layer a))))
    rw [pow_add]
    exact (Nat.cast_le.mpr hs).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul hcount hcount (by positivity) (by positivity))
  have hEQ : (E : ℝ) ≤ Q A (C+(c+c)) :=
    Q_prod_le hA den (fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans (hR i.1 i.2.1 i.2.2)) hcountJ
  refine ⟨q*(D*E), Nat.mul_pos hq (Nat.mul_pos hD hE), ⟨q*E, by ring⟩, ?_, ?_⟩
  · simp only [Nat.cast_mul]
    have hp := (mul_le_mul hDA hEQ (by positivity) (by unfold Q; positivity)).trans
      (Q_mul_le hA C (C+(c+c)))
    rw [max_eq_right (by omega : C ≤ C+(c+c))] at hp
    exact (mul_le_mul hqA hp (by positivity) (by unfold Q; positivity)).trans
      (by simpa only [max_eq_right (by omega : C ≤ C+(c+c)+1)] using
        Q_mul_le hA C (C+(c+c)+1))
  · intro a i j
    rw [← hr a i j]
    obtain ⟨z,hz⟩ := cast_rat_mul_of_dvd (r a i j)
      (Finset.dvd_prod_of_mem den (Finset.mem_univ (⟨a,i,j⟩ : J)))
    refine ⟨(D : ℤ)*z, ?_⟩
    push_cast
    rw [mul_assoc (q : ℝ), mul_assoc (D : ℝ), hz]

end CommonSpacing

section WeightedLayers

open InvSizeSpec GridsSpec
variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {dims : Fin t → ℕ}
  (b : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))
  {P : NilpotentLieGroup.{0,0}} (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra)

private theorem weightedBasis_grid (x : Fin m → ℝ) (U : TaggedCoordinates F m) (k : ℕ) :
    (∀ j, ∃ z : ℤ, (weightedBasis b e).repr (e (x,U)) j = (k : ℝ) * (z : ℝ)) ↔
      (∀ j, ∃ z : ℤ, x j = (k : ℝ) * (z : ℝ)) ∧ onTagGrid b k U := by
  simp only [weightedBasis_repr]
  rw [← shiftCoordinatesFun_grid b]
  exact (weightOrder m dims).forall_congr_right (q := fun j => ∃ z : ℤ,
    shiftCoordinatesFun b (x,U) j = (k : ℝ) * (z : ℝ))

private theorem weightedBasis_ordinary {K : FilteredLieGroup P (t+1)}
    (hK : ∀ k X, e X ∈ K.lieLayer k ↔ X ∈ shiftTotalLayer F k) :
    IsAdaptedFlag K (weightedBasis b e) := by
  apply adaptedFlag_of_weight K (weightedBasis b e) (fun j => totalWeight (weightOrder m dims j))
    weightOrder_mono
  intro n
  ext X
  obtain ⟨Y,rfl⟩ := e.surjective X
  rw [hK, totalLayer_coordinate_support b]
  change _ ↔ e Y ∈ Submodule.span ℝ (weightedBasis b e '' _)
  rw [weightedBasis_support b e]
  simp only [Set.mem_setOf_eq, not_le]
  exact ((weightOrder m dims).forall_congr_right
    (q := fun j => totalWeight j < n → shiftCoordinatesFun b Y j = 0)).symm

private theorem weightedBasis_bidegree {K : Filtration P (tupleDegreeSet (bidegree 1 t))}
    (hK : ∀ a n X, e X ∈ K.layer (bidegree a n) ↔ X ∈ shiftLayer F a n)
    (α : Fin 2 → ℕ) :
    ∃ I : Set (Fin (Fintype.card (ShiftIndex m dims))),
      K.layer α = Submodule.span ℝ (weightedBasis b e '' I) := by
  refine ⟨{j | α 0 ≤ (shiftWeight (weightOrder m dims j)).1 ∧
    α 1 ≤ (shiftWeight (weightOrder m dims j)).2}, ?_⟩
  have ha : bidegree (α 0) (α 1) = α := by
    ext i
    fin_cases i <;> rfl
  ext X
  obtain ⟨Y,rfl⟩ := e.surjective X
  rw [← ha, hK, shiftLayer_coordinate_support b, weightedBasis_support b e]
  simp only [Set.mem_setOf_eq, not_and_or, not_le]
  exact ((weightOrder m dims).forall_congr_right
    (q := fun j => (shiftWeight j).1 < α 0 ∨ (shiftWeight j).2 < α 1 →
      shiftCoordinatesFun b Y j = 0)).symm

private theorem weightedBasis_shift_entry (X : ShiftCoordinates F m) (j : Fin m) :
    X.1 j = (weightedBasis b e).repr (e X) ((weightOrder m dims).symm (.inl j)) := by
  rw [weightedBasis_repr, Equiv.apply_symm_apply]
  rfl

private theorem weightedBasis_shift (j : Fin m) :
    e (Pi.single j (1 : ℝ), 0) = weightedBasis b e ((weightOrder m dims).symm (.inl j)) := by
  classical
  apply (weightedBasis b e).repr.injective
  ext k
  rw [weightedBasis_repr, Module.Basis.repr_self]
  change shiftCoordinatesFun b (Pi.single j (1 : ℝ), 0) (weightOrder m dims k) = _
  have h₀ : shiftCoordinatesFun b (Pi.single j (1 : ℝ), 0) =
      Pi.single (.inl j) (1 : ℝ) := by
    funext l
    rcases l with l | ⟨i,l⟩ | ⟨l,i,r⟩ | ⟨i,l⟩
    · change Pi.single (M := fun _ : Fin m => ℝ) j 1 l = _
      simp [Pi.single_apply]
    · change (b i).repr 0 l = _
      simp [Pi.single_apply]
    · change (b i).repr 0 r = _
      simp [Pi.single_apply]
    · change (b i).repr 0 l = _
      simp [Pi.single_apply]
  rw [h₀, Pi.single_apply, Finsupp.single_apply]
  by_cases h : (weightOrder m dims).symm (.inl j) = k
  · have h' : Sum.inl j = weightOrder m dims k := by simpa using congrArg (weightOrder m dims) h
    simp [h,h']
  · have h' : Sum.inl j ≠ weightOrder m dims k := fun he =>
      h (by simpa using congrArg (weightOrder m dims).symm he)
    simp [h,h', Ne.symm h']

end WeightedLayers

section HomogeneousBrackets

open InvSizeSpec
variable {N : NilpotentLieGroup.{u,v}} {t : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L}

private def layerVector {dims : Fin t → ℕ}
    (d : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))
    (j : Σ i, Fin (dims i)) : PositiveLayers F :=
  Pi.single j.1 (d j.1 j.2)

private theorem gradedBracket_single {dims : Fin t → ℕ}
    (d : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))
    (j k : Σ i, Fin (dims i)) (i : Fin t) :
    gradedBracket (layerVector d j) (layerVector d k) i =
      if j.1.val + 1 + (k.1.val + 1) = i.val + 1 then
        ⁅(d j.1 j.2 : N.Algebra), (d k.1 k.2 : N.Algebra)⁆ else 0 := by
  unfold gradedBracket
  rw [Finset.sum_eq_single j.1]
  · rw [Finset.sum_eq_single k.1]
    · simp [layerVector]
    · intro l _ hl
      simp [layerVector, Pi.single_eq_of_ne hl]
    · simp
  · intro l _ hl
    exact Finset.sum_eq_zero fun s _ => by simp [layerVector, Pi.single_eq_of_ne hl]
  · simp

private theorem gradedBracket_zero_left (U : PositiveLayers F) (i : Fin t) :
    gradedBracket 0 U i = 0 := by simp [gradedBracket]
private theorem gradedBracket_zero_right (U : PositiveLayers F) (i : Fin t) :
    gradedBracket U 0 i = 0 := by simp [gradedBracket]

private theorem height_zero {H : ℝ} (hH : 1 ≤ H) : RationalEntryHeightAtMost 0 H :=
  ⟨0,by norm_num, by simpa [rationalHeight] using hH⟩

private theorem convolution_basis_height {d : ℕ} {M : FilteredNilmanifold N t}
    (B : AdaptedIntegralBasis M d) {A : ℝ} {C : ℕ}
    (hb : IsControlledBasis b B A C) (hQ : 1 ≤ Q A C) (hL : UsesOriginalLayers F L)
    (j k : Σ i, Fin (b.dim (untagged i))) (i : Fin t) (l : Fin (b.dim (untagged i)))
    (X : lieLayerSpace F (i.val+1))
    (hX : (X : N.Algebra) =
      gradedBracket (layerVector (commonLayerBasis hL) j) (layerVector (commonLayerBasis hL) k) i) :
    RationalEntryHeightAtMost ((commonLayerBasis hL i).repr X l) (Q A C) := by
  rw [gradedBracket_single] at hX
  split_ifs at hX with h
  · have ha : index (untagged j.1) + index (untagged k.1) = index (untagged i) := by
      unfold untagged
      rw [twoTagIndices_index, twoTagIndices_index, twoTagIndices_index]
      ext n
      fin_cases n
      · simpa using h
      · rfl
    have hX' : ((commonLayerBasis (b := b) hL i).repr X l) =
        (b.basis (untagged i)).repr
          ⟨⁅(b.basis (untagged j.1) j.2 : N.Algebra),
              (b.basis (untagged k.1) k.2 : N.Algebra)⁆,
            ha ▸ L.bracket_mem (b.basis (untagged j.1) j.2).property
              (b.basis (untagged k.1) k.2).property⟩ l := by
      rw [commonLayerBasis, Module.Basis.map_repr, LinearEquiv.trans_apply]
      congr 2
      apply Subtype.ext
      change (X : N.Algebra) = _
      simpa only [commonLayerBasis_val] using hX
    rw [hX']
    exact hb.2.2 _ _ _ j.2 k.2 l ha
  · have hx : X = 0 := Subtype.ext hX
    simpa [hx] using height_zero hQ

end HomogeneousBrackets

section PureVectors

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {dims : Fin t → ℕ}
  (b : ∀ i, Module.Basis (Fin (dims i)) ℝ (lieLayerSpace F (i.val+1)))

private def pureVector : ShiftIndex m dims → ShiftCoordinates F m
  | .inl j => (Pi.single j 1, 0)
  | .inr (.inl j) => (0, layerVector b j, 0, 0)
  | .inr (.inr (.inl (j,l))) => (0, 0, Pi.single j (layerVector b l), 0)
  | .inr (.inr (.inr j)) => (0, 0, 0, layerVector b j)

private theorem layerCoordinates_layerVector (j k : Σ i, Fin (dims i)) :
    layerCoordinates b (layerVector b j) k = Pi.single (M := fun _ => ℝ) j 1 k := by
  classical
  obtain ⟨i,j⟩ := j
  obtain ⟨l,k⟩ := k
  by_cases h : l = i
  · subst l
    change (b i).repr (Pi.single (M := fun k => lieLayerSpace F (k.val+1)) i (b i j) i) k = _
    simp only [Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    simp [eq_comm]
  · change (b l).repr (Pi.single (M := fun k => lieLayerSpace F (k.val+1)) i (b i j) l) k = _
    rw [Pi.single_eq_of_ne h, map_zero, Finsupp.zero_apply]
    have hh : (⟨l,k⟩ : Σ i, Fin (dims i)) ≠ ⟨i,j⟩ :=
      fun he => h (congrArg Sigma.fst he)
    exact (Pi.single_eq_of_ne (M := fun _ => ℝ) hh 1).symm

private theorem shiftCoordinatesFun_pure (j k : ShiftIndex m dims) :
    shiftCoordinatesFun b (pureVector b j) k = Pi.single (M := fun _ => ℝ) j 1 k := by
  classical
  have huv (j k : Σ i, Fin (dims i)) :
      (b k.1).repr (layerVector b j k.1) k.2 =
        Pi.single (M := fun _ => ℝ) j 1 k := layerCoordinates_layerVector b j k
  rcases j with j | j | ⟨j,l⟩ | j <;> rcases k with k | k | ⟨k,p⟩ | k
  all_goals
    change (shiftCoordinatesFun b (pureVector b _) _) = _
  all_goals
    simp only [pureVector, shiftCoordinatesFun, LinearEquiv.trans_apply,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.piCongrRight_apply, Prod.fst_zero, Prod.snd_zero]
  all_goals try simp [layerCoordinates, Pi.single_apply]
  all_goals try simp [huv, layerCoordinates_layerVector, Pi.single_apply]
  all_goals
    by_cases h : k = j
    · subst k
      simp [huv, layerCoordinates_layerVector, Pi.single_apply]
    · simp [huv, layerCoordinates, Pi.single_eq_of_ne h, Pi.single_apply, h, Ne.symm h]

private theorem weightedBasis_pure {P : NilpotentLieGroup.{0,0}}
    (e : ShiftCoordinates F m ≃ₗ[ℝ] P.Algebra) (j : Fin (Fintype.card (ShiftIndex m dims))) :
    weightedBasis b e j = e (pureVector b (weightOrder m dims j)) := by
  classical
  apply (weightedBasis b e).repr.injective
  ext k
  rw [Module.Basis.repr_self, weightedBasis_repr, shiftCoordinatesFun_pure]
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

end PureVectors

section Dimension

open InvSizeSpec
variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ}
  {L : Filtration N (totalDegreeSet 2 t)} (b : ComponentBases L)

private theorem controlled_shift_dimension {A : ℝ} {c : ℕ} (hA : 2 ≤ A)
    (hb : ControlledCount A c (∑ a, b.dim a)) (hm : ControlledCount A c m) :
    ControlledCount A (2*c+t+2) (Fintype.card (ShiftIndex m (fun i => b.dim (untagged i)))) := by
  classical
  let B := A ^ c
  have hA₀ : 0 ≤ A := by linarith
  have hB : 1 ≤ B := one_le_pow₀ (by linarith : 1 ≤ A)
  let V := ∑ i : Fin t, b.dim (untagged i)
  have hV : (V : ℝ) ≤ (t : ℝ) * B := by
    push_cast [V]
    calc
      _ ≤ ∑ _ : Fin t, B := by
        apply Finset.sum_le_sum
        intro i _
        exact (Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (untagged i)))).trans hb
      _ = _ := by simp
  have ht : (t : ℝ) ≤ A^t := by
    have ht' : (t : ℝ) ≤ (2 : ℝ)^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    exact ht'.trans (pow_le_pow_left₀ (by norm_num) hA _)
  have hdim : Fintype.card (ShiftIndex m (fun i => b.dim (untagged i))) =
      m + (m+2)*V := by
    simp [ShiftIndex,V,Fintype.card_sigma]
    ring
  unfold ControlledCount power at hm ⊢
  rw [hdim, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have huv : (V : ℝ) ≤ A^t * B := hV.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  have hmt : (m : ℝ) + 2 ≤ 3 * B := by linarith
  have hv : 0 ≤ (V : ℝ) := by positivity
  have hX : (m : ℝ) + ((m : ℝ) + 2) * (V : ℝ) ≤ B + 3 * B * (A^t * B) :=
    add_le_add hm (mul_le_mul hmt huv hv (by positivity))
  have hAt : 1 ≤ A^t := one_le_pow₀ (by linarith)
  have h1 : B ≤ A^t * B * B :=
    calc B = 1 * B * 1 := by ring
         _ ≤ A^t * B * B := by gcongr
  have h2 : 4 ≤ A^2 := by nlinarith
  apply hX.trans
  calc
    B + 3 * B * (A^t * B) ≤ 4 * (A^t * B * B) := by linarith
    _ ≤ A^2 * (A^t * B * B) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = A ^ (2*c+t+2) := by rw [show 2*c+t+2 = 2+t+c+c by omega]; simp [pow_add, B]; ring

end Dimension

section QuantitativeAssembly

open GridsSpec InvGridSpec InvSizeSpec InvExtensionSpec InvTwoVariableLatticeSpec
open private Q_mono power_mono height_mono expCoords_eq_exp_fromCoords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private count_weaken controlledFiltration_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem ordered_model_of_homogeneous_estimates (t c : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ (N : NilpotentLieGroup.{u,v}) {m : ℕ} {F : FilteredLieGroup N t}
        {L : Filtration N (totalDegreeSet 2 t)}
        {b : ComponentBases L} {q : ℕ} (G : GridModel b q (squareZeroSupport : Set _))
        (hL : UsesOriginalLayers F L),
        0 < t → 0 < q → (q : ℝ) ≤ Q A c →
        ControlledCount A c (∑ a, b.dim a) →
        ControlledCount A c (Fintype.card (ShiftIndex m (fun i => b.dim (untagged i)))) →
        (∀ (a : Tag (totalDegreeSet 2 t)) (i : Fin (b.dim (untagged (tag_layer a))))
          (j : Fin (b.dim a)), RationalEntryHeightAtMost
            ((b.basis a).repr (taggedPairEquiv hL a (commonLayerBasis hL (tag_layer a) i)) j)
            (Q A c)) →
        (∀ j k l : ShiftIndex m (fun i => b.dim (untagged i)),
          RationalEntryHeightAtMost
            (shiftCoordinatesFun (commonLayerBasis hL)
              ((shiftBracket F).bracket (pureVector (commonLayerBasis hL) j)
                (pureVector (commonLayerBasis hL) k)) l) (Q A c)) →
        (∀ (x : Fin m → ℝ), (∀ j, |x j| ≤ 2) →
          ∀ l : ShiftIndex m (fun i => b.dim (untagged i)), ∀ j,
            let U := shear x (pureVector (commonLayerBasis hL) l).2
            |G.basis.basis.repr (G.coordinates (liftTwoTags hL (U.1,U.2.2))) j| ≤ Q A c) →
        ∃ H : SemidirectModel (F := F) G m A C, CoordinateBounds H := by
  obtain ⟨D,pdeg,adeg,ideg,cdeg,hLaws⟩ := InvGrid.coordinateLaws.{0,0} (t+1) (t+1) c
  let E := max c D
  let R := E+(c+c)+2
  obtain ⟨K,hIntegral⟩ := integral_basis_of_ordered_grids (t+1) (t+1) R
  let C := max (max K R) (c+(K+c+1)+1)
  refine ⟨C,?_⟩
  intro A hA N m F L b q G hL ht hq hqc hcount hdim hchange hbr hcols
  let dims := fun i => b.dim (untagged i)
  let d := Fintype.card (ShiftIndex m dims)
  let dB := commonLayerBasis (b := b) hL
  let a₀ : Module.Basis (Fin d) ℝ (ShiftCoordinates F m) :=
    Module.Basis.ofEquivFun ((shiftCoordinatesFun dB).trans
      (LinearEquiv.funCongrLeft ℝ ℝ (weightOrder m dims)))
  obtain ⟨P,F₀,L₀,e,hs,he,hF₀,hL₀⟩ := exists_shift_group (F := F) a₀
  let a := weightedBasis dB e
  have hbr' i j l : RationalEntryHeightAtMost (a.repr ⁅a i,a j⁆ l) (Q A c) := by
    dsimp only [a]
    rw [weightedBasis_pure dB e i, weightedBasis_pure dB e j, ← he, weightedBasis_repr]
    exact hbr _ _ _
  have hclass : P.lowerCentral (t+1+1) = ⊥ := hs
  have hMul : ControlledCoordinateMap A c D pdeg
      (fun y : Fin 2 × Fin d → ℝ => ChartSpec.logCoords a
        (P.exp (ChartSpec.fromCoords a (fun i => y (0,i))) *
          P.exp (ChartSpec.fromCoords a (fun i => y (1,i))))) :=
    (hLaws A hA P d a hclass hdim hbr').1.1
  obtain ⟨p,hdata⟩ := hMul
  have heval := hdata.2.2.2.1
  obtain ⟨den,hden,hdenQ,hcoeff⟩ := hdata.2.2.1
  have hcE : c ≤ E := le_max_left _ _
  have hER : E ≤ R := by dsimp [R]; omega
  have hcR := hcE.trans hER
  obtain ⟨k,hk,hdenK,hkQ,hmap⟩ := common_spacing hA hL hcount
    (fun a i j => height_mono (hchange a i j) (Q_mono hA hcE))
    hq hden (hqc.trans (Q_mono hA hcE)) (hdenQ.trans (Q_mono hA (le_max_right _ _)))
  have hp : ∀ (y : Fin 2 × Fin d → ℝ) j,
      ChartSpec.logCoords a (expCoords a (fun i => y (0,i)) * expCoords a (fun i => y (1,i))) j =
        ChartSpec.eval (p j) y := by
    intro y j
    rw [expCoords_eq_exp_fromCoords, expCoords_eq_exp_fromCoords]
    exact heval y j
  obtain ⟨Dtag,hTag,hgrid⟩ := ordered_lattice_logarithmic_grids e he hs ht dB a hk hden hdenK
    (weightedBasis_grid dB e) p hcoeff hp
  let Γ := semidirectLattice e he hs ht Dtag (tagGrid_invariance e he hs dB k Dtag hTag)
  obtain ⟨Y,B,hΓ,hYOrd,hMod,hFilt,hforw,hback⟩ := hIntegral A hA P F₀ L₀ a Γ
    hclass (count_weaken hA hcR hdim)
    (fun i j l => height_mono (hbr' i j l) (Q_mono hA hcR))
    (weightedBasis_ordinary dB e hF₀)
    (fun α _ => weightedBasis_bidegree dB e hL₀ α)
    k den hkQ (hdenQ.trans (Q_mono hA ((le_max_right _ _).trans hER))) hgrid
  have hKC : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hRC : R ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hMod' : ControlledModel B A C := by
    obtain ⟨hd',W,hW,hWQ,hBr⟩ := hMod
    exact ⟨count_weaken hA hKC hd', W,hW,hWQ.trans (Q_mono hA hKC),hBr⟩
  have hOrd i X : e X ∈ Y.lieLayer i ↔ X ∈ shiftTotalLayer F i := by
    change P.exp (e X) ∈ Y.layer i ↔ _
    rw [hYOrd]
    exact hF₀ i X
  have hProj : Dtag ≤ G.space.lattice.comap (tagProjectionHom G hL e he hs) := by
    intro g hg
    obtain ⟨U,rfl⟩ := (tagExpOf e he hs).surjective g
    exact tagProjection_mem_lattice G hL e he hs (fun a _ => hmap a) U ((hTag U).mp hg)
  let H := assembleSemidirectModel G hL e he hs ht Y B L₀ hL₀ hOrd hMod'
    (controlledFiltration_weaken B L₀ hA hKC hFilt) dims dB k hk (hkQ.trans (Q_mono hA hRC))
    Dtag hTag hΓ hProj
  refine ⟨H, coordinateBounds_of_reference H (c := c) (r := K) (s := c) hA a hdim hforw hback
    (fun j => (weightOrder m dims).symm (.inl j)) ?_ ?_ ?_ (by dsimp [C]; omega)⟩
  · intro X j
    obtain ⟨Z,rfl⟩ := e.surjective X
    change (e.symm (e Z)).1 j = _
    rw [e.symm_apply_apply]
    exact weightedBasis_shift_entry dB e Z j
  · exact weightedBasis_shift dB e
  · intro x hx i j
    change Fin d at i
    change |G.basis.basis.repr (shearedProjection H x (weightedBasis dB e i)) j| ≤ _
    rw [weightedBasis_pure dB e i]
    change |G.basis.basis.repr (G.group.log
      (tagProjectionHom G hL e he hs (tagExpOf e he hs
        (shear x (e.symm (e (pureVector dB (weightOrder m dims i)))).2)))) j| ≤ _
    rw [e.symm_apply_apply, tagProjection_eq_exp, (Bch.diffeomorphism G.group).1]
    exact hcols x hx _ j

end QuantitativeAssembly

section BracketHeights

open InvSizeSpec
variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L}
  {d : ℕ} {M : FilteredNilmanifold N t}
  (B : AdaptedIntegralBasis M d) {A : ℝ} {C : ℕ}
  (hb : IsControlledBasis b B A C) (hQ : 1 ≤ Q A C) (hL : UsesOriginalLayers F L)

include hQ in
private theorem layerCoefficient_zero {i : Fin t} {X : lieLayerSpace F (i.val+1)}
    (k : Fin (b.dim (untagged i))) (hX : (X : N.Algebra) = 0) :
    RationalEntryHeightAtMost ((commonLayerBasis hL i).repr X k) (Q A C) := by
  rw [show X = 0 from Subtype.ext hX, map_zero, Finsupp.zero_apply]
  exact height_zero hQ

include hQ in
private theorem layerCoefficient_unit {i : Fin t} {X : lieLayerSpace F (i.val+1)}
    (k : Fin (b.dim (untagged i))) (j : Σ i, Fin (b.dim (untagged i))) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1)
    (hX : (X : N.Algebra) = ε • (layerVector (commonLayerBasis hL) j i : N.Algebra)) :
    RationalEntryHeightAtMost ((commonLayerBasis hL i).repr X k) (Q A C) := by
  have hx : X = ε • layerVector (commonLayerBasis hL) j i := Subtype.ext hX
  rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul]
  change RationalEntryHeightAtMost
    (ε * layerCoordinates (commonLayerBasis hL) (layerVector (commonLayerBasis hL) j) ⟨i,k⟩)
    (Q A C)
  rw [layerCoordinates_layerVector]
  classical
  rw [Pi.single_apply]
  split_ifs
  · rw [mul_one]
    rcases hε with rfl | rfl
    · exact ⟨1,by norm_num,by simpa [rationalHeight] using hQ⟩
    · exact ⟨-1,by norm_num,by simpa [rationalHeight] using hQ⟩
  · rw [mul_zero]
    exact height_zero hQ

private theorem shift_unit_action (j r : Fin m) (U : PositiveLayers F) (i : Fin t) :
    (∑ s, (Pi.single (M := fun _ => ℝ) j 1 s) •
      (Pi.single (M := fun _ => PositiveLayers F) r U s i : N.Algebra)) =
      if j = r then (U i : N.Algebra) else 0 := by
  classical
  rw [Finset.sum_eq_single j]
  · by_cases h : j = r
    · subst r
      simp
    · simp [Pi.single_eq_of_ne h, h]
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · simp

set_option maxHeartbeats 1200000 in
include B hb hQ in
private theorem homogeneous_bracket_height
    (j k l : ShiftIndex m (fun i => b.dim (untagged i))) :
    RationalEntryHeightAtMost
      (shiftCoordinatesFun (commonLayerBasis hL)
        ((shiftBracket F).bracket (pureVector (commonLayerBasis hL) j)
          (pureVector (commonLayerBasis hL) k)) l) (Q A C) := by
  classical
  let a := commonLayerBasis (b := b) hL
  let X := pureVector a j
  let Y := pureVector a k
  let W := (shiftBracket F).bracket X Y
  have hW := shiftBracket_entry F X.1 Y.1 X.2 Y.2
  change W.1 = 0 ∧ _ at hW
  rcases l with l | ⟨i,l⟩ | ⟨r,i,l⟩ | ⟨i,l⟩
  · change RationalEntryHeightAtMost (W.1 l) _
    rw [hW.1]
    exact height_zero hQ
  · change RationalEntryHeightAtMost ((a i).repr (W.2.1 i) l) _
    have h := (hW.2 i).1
    rcases j with j | j | ⟨s,j⟩ | j <;> rcases k with k | k | ⟨s',k⟩ | k <;>
      simp only [X,Y,a,pureVector,Prod.fst_zero,Prod.snd_zero,gradedBracket_zero_left,
        gradedBracket_zero_right] at h
    all_goals first | exact layerCoefficient_zero hQ hL l h |
      exact convolution_basis_height B hb hQ hL j k i l _ h
  · change RationalEntryHeightAtMost ((a i).repr (W.2.2.1 r i) l) _
    have h := (hW.2 i).2.1 r
    rcases j with j | j | ⟨s,j⟩ | j <;> rcases k with k | k | ⟨s',k⟩ | k <;>
      simp only [X,Y,a,pureVector,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,
        gradedBracket_zero_left,gradedBracket_zero_right,add_zero,zero_add,Pi.single_apply] at h
    all_goals try (split_ifs at h)
    all_goals try
      simp only [gradedBracket_zero_left,gradedBracket_zero_right, add_zero,zero_add] at h
    all_goals first | exact layerCoefficient_zero hQ hL l h |
      exact convolution_basis_height B hb hQ hL j k i l _ h
  · change RationalEntryHeightAtMost ((a i).repr (W.2.2.2 i) l) _
    have h := (hW.2 i).2.2
    rcases j with j | j | ⟨s,j⟩ | j <;> rcases k with k | k | ⟨s',k⟩ | k <;>
      simp only [X,Y,a,pureVector,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,Submodule.coe_zero,
        gradedBracket_zero_left,gradedBracket_zero_right,add_zero,zero_add,
        zero_smul,smul_zero,sub_zero,zero_sub,sub_self,Finset.sum_const_zero,
        Finset.sum_neg_distrib,shift_unit_action] at h
    all_goals
      first
      | exact layerCoefficient_zero hQ hL l h
      | exact convolution_basis_height B hb hQ hL j k i l _ h
      | split_ifs at h <;> try simp only [neg_zero] at h
    all_goals
      first
      | exact layerCoefficient_zero hQ hL l h
      | refine layerCoefficient_unit hQ hL l k (-1) (Or.inr rfl) ?_
        rw [neg_one_smul]
        exact h
      | refine layerCoefficient_unit hQ hL l j 1 (Or.inl rfl) ?_
        rw [one_smul]
        exact h

end BracketHeights

section HomogeneousProjection

open InvSizeSpec
open private ComponentIndex packed_repr packedBasis_component_self packedBasis_component_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private Q_mul_le Q_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

private theorem basis_linear_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (f : E →ₗ[ℝ] ℝ)
    (X : E) {U V : ℝ} (hU : 0 ≤ U) (hx : ∀ i, |b.repr X i| ≤ U) (hf : ∀ i, |f (b i)| ≤ V) :
    |f X| ≤ (Fintype.card ι : ℝ) * (U * V) := by
  conv_lhs => rw [← b.sum_repr X]
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ i, |b.repr X i * f (b i)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : ι, U*V := by
      exact Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hx i) (hf i) (abs_nonneg _) hU
    _ = _ := by simp

variable {N : NilpotentLieGroup.{u,v}} {t m : ℕ} {F : FilteredLieGroup N t}
  {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
  (G : GridModel b q (squareZeroSupport : Set _)) (hL : UsesOriginalLayers F L)
  {A : ℝ} {C : ℕ}

private theorem component_eq_packed (j : ComponentIndex b (squareZeroSupport : Set _)) :
    (Graded.packedBasis b (squareZeroSupport : Set _)) j =
      componentBasisVector b j.1.val j.1.property j.2 := by
  classical
  apply Subtype.ext
  funext a
  change _ = Pi.single (M := fun a => L.layer (index a)) j.1.val (b.basis j.1.val j.2) a
  by_cases h : a = j.1.val
  · subst a
    rw [Pi.single_eq_same]
    exact packedBasis_component_self b _ j
  · rw [Pi.single_eq_of_ne h]
    exact packedBasis_component_zero b _ j a h

private theorem pure_shear_coefficients (x : Fin m → ℝ) (hx : ∀ j, |x j| ≤ 2)
    (l : ShiftIndex m (fun i => b.dim (untagged i))) :
    let U := shear x (pureVector (commonLayerBasis (b := b) hL) l).2
    ∀ (i : Fin t) (j : Fin (b.dim (untagged i))),
      |(commonLayerBasis (b := b) hL i).repr (U.1 i) j| ≤ 2 ∧
      |(commonLayerBasis (b := b) hL i).repr (U.2.2 i) j| ≤ 2 := by
  classical
  have hs (k : Σ i, Fin (b.dim (untagged i))) (i : Fin t) (j : Fin (b.dim (untagged i))) :
      |(commonLayerBasis (b := b) hL i).repr (layerVector (commonLayerBasis (b := b) hL) k i) j| ≤ 1 := by
    change |layerCoordinates (commonLayerBasis (b := b) hL) (layerVector (commonLayerBasis (b := b) hL) k) ⟨i,j⟩| ≤ 1
    rw [layerCoordinates_layerVector, Pi.single_apply]
    split_ifs <;> norm_num
  have hsum (r : Fin m) (k : Σ i, Fin (b.dim (untagged i))) :
      (∑ j, x j • Pi.single (M := fun _ => PositiveLayers F) r (layerVector (commonLayerBasis (b := b) hL) k) j) =
      x r • layerVector (commonLayerBasis (b := b) hL) k := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  dsimp only
  rcases l with l | l | ⟨r,l⟩ | l
  · simp [pureVector,shear]
  · intro i j
    exact ⟨(hs l i j).trans (by norm_num), by simp [pureVector,shear]⟩
  · intro i j
    constructor
    · simp [pureVector,shear]
    · change |(commonLayerBasis (b := b) hL i).repr
        ((0 + ∑ j, x j • Pi.single (M := fun _ => PositiveLayers F) r (layerVector (commonLayerBasis (b := b) hL) l) j) i) j| ≤ 2
      rw [zero_add,hsum]
      simp only [Pi.smul_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,abs_mul]
      exact (mul_le_mul (hx r) (hs l i j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · intro i j
    constructor
    · simp [pureVector,shear]
    · simpa [pureVector,shear] using (hs l i j).trans (by norm_num : (1 : ℝ) ≤ 2)

set_option maxHeartbeats 1000000 in
private theorem projection_column_bound (hA : 2 ≤ A)
    (hcount : ControlledCount A C (∑ a, b.dim a))
    (hChange : ∀ (a : Tag (totalDegreeSet 2 t)) (i : Fin (b.dim (untagged (tag_layer a))))
      (j : Fin (b.dim a)), RationalEntryHeightAtMost
        ((b.basis a).repr (taggedPairEquiv hL a (commonLayerBasis (b := b) hL (tag_layer a) i)) j) (Q A C))
    (hComponent : ControlledComponentCoordinates G A C)
    (x : Fin m → ℝ) (hx : ∀ j, |x j| ≤ 2)
    (l : ShiftIndex m (fun i => b.dim (untagged i))) (j : Fin G.dim) :
    let U := shear x (pureVector (commonLayerBasis (b := b) hL) l).2
    |G.basis.basis.repr (G.coordinates (liftTwoTags hL (U.1,U.2.2))) j| ≤ Q A (C+4) := by
  classical
  let U := shear x (pureVector (commonLayerBasis (b := b) hL) l).2
  let J := ComponentIndex b (squareZeroSupport : Set _)
  let aB := Graded.packedBasis b (squareZeroSupport : Set _)
  let Z := liftTwoTags hL (U.1,U.2.2)
  let f := (G.basis.basis.coord j).comp G.coordinates.toLinearMap
  have hc : ((∑ a, b.dim a : ℕ) : ℝ) ≤ Q A C :=
    hcount.trans (by unfold Q; exact (Real.add_one_le_exp _).trans' (by linarith))
  have hJ : (Fintype.card J : ℝ) ≤ Q A C :=
    (Nat.cast_le.mpr (Graded.packed_card b (squareZeroSupport : Set _))).trans hc
  have hf (k : J) : |f (aB k)| ≤ Q A C := by
    change |G.basis.basis.repr (G.coordinates (aB k)) j| ≤ _
    rw [component_eq_packed]
    exact abs_le_of_height (hComponent k.1.val k.1.property k.2 j)
  have hZ (k : J) : |aB.repr Z k| ≤ Q A (C+2) := by
    obtain ⟨⟨a,ha⟩,s⟩ := k
    change |(Graded.packedBasis b (squareZeroSupport : Set _)).repr Z ⟨⟨a,ha⟩,s⟩| ≤ _
    rw [packed_repr]
    let X := if index a 1 = 0 then U.1 (tag_layer a) else U.2.2 (tag_layer a)
    have hZa : Z.val a = taggedPairEquiv hL a X := by
      apply Subtype.ext
      change ((liftTwoTags hL (U.1,U.2.2)).val a : N.Algebra) = _
      rw [liftTwoTags_entry hL U.1 U.2.2 a ha]
      by_cases h : index a 1 = 0 <;> simp [X,h,taggedPairEquiv]
    rw [hZa]
    let f₀ := ((b.basis a).coord s).comp (taggedPairEquiv hL a).toLinearMap
    have hX v : |(commonLayerBasis (b := b) hL (tag_layer a)).repr X v| ≤ 2 := by
      by_cases h : index a 1 = 0
      · simpa [X,h] using (pure_shear_coefficients hL x hx l (tag_layer a) v).1
      · simpa [X,h] using (pure_shear_coefficients hL x hx l (tag_layer a) v).2
    have hd : (b.dim (untagged (tag_layer a)) : ℝ) ≤ Q A C :=
      (Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (untagged (tag_layer a))))).trans hc
    change |f₀ X| ≤ _
    have h2 : (2 : ℝ) ≤ Q A C := by
      unfold Q
      have h1 : 1 ≤ power A C := one_le_pow₀ (by linarith)
      linarith [Real.add_one_le_exp (power A C)]
    calc
      _ ≤ (b.dim (untagged (tag_layer a)) : ℝ) * (2 * Q A C) := by
        simpa using basis_linear_bound (commonLayerBasis (b := b) hL (tag_layer a)) f₀ X
          (by norm_num) hX (fun i => abs_le_of_height (hChange a i s))
      _ ≤ Q A C * (Q A C * Q A C) := by gcongr
      _ ≤ Q A C * Q A (C+1) := mul_le_mul_of_nonneg_left
        (by simpa using Q_mul_le hA C C) (by unfold Q; positivity)
      _ ≤ Q A (C+2) := by
        have h := Q_mul_le hA C (C+1)
        rw [max_eq_right (by omega : C ≤ C+1)] at h
        exact h
  change |f Z| ≤ _
  have h1 := basis_linear_bound aB f Z (by unfold Q; positivity) hZ hf
  have h2 := Q_mul_le hA (C+2) C
  have h3 := Q_mul_le hA C (C+3)
  rw [max_eq_left (by omega : C ≤ C+2)] at h2
  rw [max_eq_right (by omega : C ≤ C+3)] at h3
  exact h1.trans ((mul_le_mul hJ h2 (by unfold Q; positivity) (by unfold Q; positivity)).trans h3)

end HomogeneousProjection

open InvTwoVariableLatticeSpec InvSizeSpec InvExtensionSpec
open private Q_mono height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private one_le_Q count_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

/-- The common tag grid, unit periods and all coordinate estimates use a
single exponent chosen before the model and the number of added directions. -/
theorem existsControlledModel : existsControlledModelStatement.{u,v} := by
  intro t c
  obtain ⟨D,hD⟩ := commonLayerBasis_entry_bound.{u,v} c
  let E := max c D
  let S := max (2*c+t+2) (E+4)
  obtain ⟨C,hC⟩ := ordered_model_of_homogeneous_estimates.{u,v} t S
  refine ⟨C,?_⟩
  intro A hA N d M B L b q G ht hB hL hb hq hqA hG hComponent m hm
  have hcE : c ≤ E := le_max_left _ _
  have hDS : D ≤ E := le_max_right _ _
  have hES : E ≤ S := by dsimp [S]; omega
  have hcS : c ≤ S := hcE.trans hES
  have hChange a i j := height_mono (hD A hA B hB.1 hb hL a i j) (Q_mono hA hDS)
  have hComponent' : ControlledComponentCoordinates G A E :=
    fun a ha i j => height_mono (hComponent a ha i j) (Q_mono hA hcE)
  refine hC A hA N G hL ht hq (hqA.trans (Q_mono hA hcS))
    (count_weaken hA hcS hb.1)
    (count_weaken hA (le_max_left _ _) (controlled_shift_dimension b hA hb.1 hm))
    (fun a i j => height_mono (hChange a i j) (Q_mono hA hES)) ?_ ?_
  · intro j k l
    exact height_mono (homogeneous_bracket_height B hb (one_le_Q hA c) hL j k l) (Q_mono hA hcS)
  · intro x hx l j
    exact (projection_column_bound G hL hA (count_weaken hA hcE hb.1)
      hChange hComponent' x hx l j).trans (Q_mono hA (le_max_right _ _))


end

end LocalUniformity.InvTwoVariableLattice
