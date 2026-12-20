import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveColumnComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveGridOperator
import Mathlib.Algebra.Category.ModuleCat.Ulift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TotalComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.HomotopyTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients

noncomputable section

open CategoryTheory CategoryTheory.Limits Bundle HomologicalComplex ComplexShape TopologicalSpace
open scoped DirectSum
open P202Specs.CupProduct (H Cochain NaturalCohomologyRing CohomologyRing hPullback cup delta cocycleValue)
open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.CohomologyPairs (ordinaryCochains)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.CoverComplex.Spec (AbsolutePair Subordinate Tuple intersection)
open Specs.Geo0702.Spin.ProjectiveFormula

namespace Geo0702.Spin.ProjectiveColumnComparison

universe u v z w
private theorem cast_zero {I : Type*} (A : I → Type u) [∀ i, Zero (A i)]
    {i j : I} (e : i = j) : cast (congrArg A e) (0 : A i) = (0 : A j) := by
  cases e
  rfl

@[simp] theorem term_zero {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (k j : ℕ) :
    term f μ x k j 0 = 0 := by
  unfold term
  split
  · rename_i h
    have ha := cast_zero (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u))
      (Int.ofNat_sub h).symm
    rw [ha]
    dsimp only
    rw [map_zero, map_zero, LinearMap.zero_apply]
    exact cast_zero (H F₂ X) (Nat.sub_add_cancel h)
  · rfl

section LocalFormula

open Specs.Geo0702.Spin.ProjectiveFibre (HasPowerBasis)

private theorem pullback_unit {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (y : H F₂ Y 1) :
    hPullback F₂ f 0 (cupPower (μ.ring Y) y 0) = cupPower (μ.ring X) x 0 := by
  let := (μ.ring X).gradedRing
  let := (μ.ring Y).gradedRing
  have h := μ.pullback_homogeneous f 0 (cupPower (μ.ring Y) y 0)
  change μ.pullback f 1 = _ at h
  rw [map_one] at h
  exact DirectSum.of_injective (β := H F₂ X) 0 h.symm

private theorem term_matching_degree {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (y : H F₂ Y 1)
    (k : ℕ) (c : F₂) :
    term f μ x k k
      (cast (congrArg (fun d : ℤ =>
        (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u)) (by simp))
        (c • cupPower (μ.ring Y) y 0)) =
      c • cupPower (μ.ring X) x k := by
  unfold term
  rw [dite_eq_left le_rfl]
  let A (d : ℤ) := (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u)
  let a : A 0 := c • cupPower (μ.ring Y) y 0
  let h₁ : (0 : ℤ) = (k : ℤ) - k := by omega
  let h₂ : (k : ℤ) - k = ((k-k : ℕ) : ℤ) := by omega
  change cast (congrArg (H F₂ X) (Nat.sub_add_cancel (Nat.le_refl k)))
      ((μ.ring X).product (k-k) k (hPullback F₂ f (k-k)
        (cast (congrArg A h₂) (cast (congrArg A h₁) a))) (cupPower (μ.ring X) x k)) = _
  have hh : (congrArg A h₁).trans (congrArg A h₂) = congrArg A (h₁.trans h₂) :=
    Subsingleton.elim _ _
  rw [cast_cast, hh]
  have reduce (n : ℕ) (hn : n = 0) (h : n+k = k) (e : (0 : ℤ) = n) :
      cast (congrArg (H F₂ X) h)
        ((μ.ring X).product n k (hPullback F₂ f n (cast (congrArg A e) a))
          (cupPower (μ.ring X) x k)) =
        cast (congrArg (H F₂ X) (Nat.zero_add k))
          ((μ.ring X).product 0 k (hPullback F₂ f 0 a) (cupPower (μ.ring X) x k)) := by
    subst n
    rfl
  rw [reduce (k-k) (Nat.sub_self k) (Nat.sub_add_cancel le_rfl) (h₁.trans h₂)]
  dsimp only [a]
  rw [map_smul, pullback_unit f μ x y, map_smul]
  simp only [LinearMap.smul_apply]
  have hcast {i l : ℕ} (h : i = l) (a : H F₂ X i) :
      cast (congrArg (H F₂ X) h) (c • a) = c • cast (congrArg (H F₂ X) h) a := by
    subst l
    rfl
  rw [hcast]
  let := (μ.ring X).gradedRing
  apply congrArg (fun t : H F₂ X k => c • t)
  apply DirectSum.of_injective (β := H F₂ X) k
  have hof {i l : ℕ} (h : i = l) (a : H F₂ X i) :
      DirectSum.of _ l (cast (congrArg (H F₂ X) h) a) = DirectSum.of _ i a := by
    subst l
    rfl
  rw [hof (Nat.zero_add k), ← (μ.ring X).product_eq, ← DirectSum.of_mul_of]
  exact one_mul _
  all_goals exact Nat.zero_add k

/-- If the base has just the unit in degree zero and the total space has
the fibre power basis, the sum formula is an isomorphism in every degree. -/
theorem formula_of_unit_base {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (y : H F₂ Y 1) (m k : ℕ)
    (hY₀ : Function.Bijective (fun c : F₂ => c • cupPower (μ.ring Y) y 0))
    (hY : ∀ d : ℤ, d ≠ 0 → Subsingleton (Geo0702.Cohomology.Spec.Absolute F₂ Y d))
    (hX : HasPowerBasis (μ.ring X) x m) :
    Function.Bijective (formula f μ x (m+1) k) := by
  classical
  have hz (j : Fin (m+1)) (hj : j.val ≠ k) (a : Coefficient Y k j.val) : a = 0 :=
    (hY _ (by omega)).elim _ _
  by_cases hk : k ≤ m
  · let i : Fin (m+1) := ⟨k, by omega⟩
    let c : F₂ ≃ Coefficient Y k i.val :=
      (Equiv.ofBijective _ hY₀).trans (Equiv.cast (congrArg (fun d : ℤ =>
        (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u)) (by simp [i])))
    have he (a : ∀ j : Fin (m+1), Coefficient Y k j.val) :
        formula f μ x (m+1) k a = c.symm (a i) • cupPower (μ.ring X) x k := by
      unfold formula
      rw [Finset.sum_eq_single i]
      · have h := term_matching_degree f μ x y k (c.symm (a i))
        change term f μ x k i.val (c (c.symm (a i))) = _ at h
        rwa [c.apply_symm_apply] at h
      · intro j _ hj
        rw [hz j (fun hh => hj (Fin.ext hh)) (a j), term_zero]
      · simp
    constructor
    · intro a b hab
      have h := c.symm.injective ((hX.1 k hk).1 ((he a).symm.trans (hab.trans (he b))))
      funext j
      by_cases hj : j = i
      · subst j
        exact h
      · rw [hz j (fun h' => hj (Fin.ext h')) (a j), hz j (fun h' => hj (Fin.ext h')) (b j)]
    · intro b
      obtain ⟨t, rfl⟩ := (hX.1 k hk).2 b
      let a (j : Fin (m+1)) : Coefficient Y k j.val :=
        if hj : j = i then hj.symm ▸ c t else 0
      exact ⟨a, by rw [he]; simp [a]⟩
  · have hsub (a : ∀ j : Fin (m+1), Coefficient Y k j.val) : a = 0 := by
      funext j
      exact hz j (by have := j.isLt; omega) _
    exact ⟨fun a b _ => (hsub a).trans (hsub b).symm,
      fun b => ⟨0, (hX.2 k (by omega) _).trans (hX.2 k (by omega) b).symm⟩⟩

end LocalFormula

section ContractibleBase

open Opposite
open P202Specs.SingularDegreeZero (point)
open P202Specs.SingularChains (ordinaryComplex)
open P202Specs.CohomologyPairs (ordinaryCohomology ordinaryCohomologyFunctor)

/-- The cohomology isomorphism induced by the forward map of a homotopy equivalence. -/
def homotopyCohomologyIso {X Y : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X Y)
    (q : ℤ) : ordinaryCohomology F₂ F₂ Y q ≅ ordinaryCohomology F₂ F₂ X q := by
  let F := ordinaryCohomologyFunctor F₂ F₂ q
  let f : X ⟶ Y := TopCat.ofHom e.toFun
  let g : Y ⟶ X := TopCat.ofHom e.invFun
  let hf := Classical.choice e.left_inv
  let hg := Classical.choice e.right_inv
  have h₁ := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
    (show TopCat.Homotopy (f ≫ g) (𝟙 X) from hf) q
  have h₂ := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
    (show TopCat.Homotopy (g ≫ f) (𝟙 Y) from hg) q
  change F.map (f ≫ g).op = F.map (𝟙 X).op at h₁
  change F.map (g ≫ f).op = F.map (𝟙 Y).op at h₂
  rw [op_comp, F.map_comp, op_id, F.map_id] at h₁ h₂
  exact ⟨F.map f.op, F.map g.op, h₂, h₁⟩

private def contractibleToPoint (Y : TopCat.{u}) [ContractibleSpace Y] :
    ContinuousMap.HomotopyEquiv Y point.{u} :=
  Classical.choice (ContractibleSpace.hequiv Y point.{u})

/-- A nonzero degree of a contractible intersection is zero in ordinary cohomology. -/
theorem contractibleCohomology_other (Y : TopCat.{u}) [ContractibleSpace Y]
    (q : ℤ) (hq : q ≠ 0) : Subsingleton (ordinaryCohomology F₂ F₂ Y q) := by
  let e := homotopyCohomologyIso (contractibleToPoint Y) q
  let A := ordinaryComplex F₂ F₂ point.{u}
  let ev := P202Specs.UniversalCoefficients.evaluation F₂ F₂ A q
  have : Subsingleton (A.homology q) :=
    ModuleCat.subsingleton_of_isZero (P202.SingularDegreeZero.pointOrdinaryOther F₂ F₂ q hq)
  have hp : Subsingleton (ordinaryCohomology F₂ F₂ point.{u} q) :=
    (show Function.Injective ev from (P202.UniversalCoefficients.evaluation_bijective F₂ A q).1).subsingleton
  exact (ConcreteCategory.bijective_of_isIso e.inv).injective.subsingleton

set_option maxHeartbeats 500000 in
/-- The scalar multiples of the unit exhaust degree zero on a contractible intersection. -/
theorem contractibleCohomology_unit (Y : TopCat.{u}) [ContractibleSpace Y]
    (C : CohomologyRing F₂ Y) (y : H F₂ Y 1) :
    Function.Bijective (fun c : F₂ => c • cupPower C y 0) := by
  let e := homotopyCohomologyIso (contractibleToPoint Y) 0
  let A := ordinaryComplex F₂ F₂ point.{u}
  let ev := LinearEquiv.ofBijective (P202Specs.UniversalCoefficients.evaluation F₂ F₂ A 0)
    (P202.UniversalCoefficients.evaluation_bijective F₂ A 0)
  let eH : A.homology 0 ≃ₗ[F₂] F₂ :=
    Classical.choice (P202.SingularDegreeZero.pointOrdinaryZero F₂ F₂)
  let l : H F₂ Y 0 ≃ₗ[F₂] F₂ := e.symm.toLinearEquiv ≪≫ₗ ev ≪≫ₗ
    LinearEquiv.arrowCongr eH (LinearEquiv.refl F₂ F₂) ≪≫ₗ LinearMap.ringLmapEquivSelf F₂ F₂ F₂
  let := C.gradedRing
  have : Nontrivial (H F₂ Y 0) := l.toEquiv.nontrivial
  have : Nontrivial (P202Specs.CupProduct.HStar F₂ Y) :=
    (DirectSum.of_injective (β := H F₂ Y) 0).nontrivial
  have hn : cupPower C y 0 ≠ 0 := by
    intro h
    apply one_ne_zero (α := P202Specs.CupProduct.HStar F₂ Y)
    change DirectSum.of (H F₂ Y) 0 (cupPower C y 0) = 0
    rw [h, map_zero]
  have hl : l (cupPower C y 0) ≠ 0 := fun hz => hn (l.injective (hz.trans (map_zero l).symm))
  have hb : Function.Bijective (fun c : F₂ => c * l (cupPower C y 0)) :=
    (Equiv.mulRight₀ _ hl).bijective
  apply (l.bijective.of_comp_iff' _).mp
  have he : (⇑l ∘ fun c : F₂ => c • cupPower C y 0) =
      (fun c => c * l (cupPower C y 0)) := by
    funext c
    change l (c • cupPower C y 0) = _
    rw [map_smul, smul_eq_mul]
  rw [he]
  exact hb

end ContractibleBase

section FibreBasis

open Specs.Geo0702.Spin.ProjectiveFibre (HasPowerBasis)

/-- A cohomology equivalence detects the basis by pulling back the degree-one class. -/
theorem hasPowerBasis_of_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ Y 1) (m : ℕ)
    (hf : ∀ k, Function.Bijective (hPullback F₂ f k))
    (h : HasPowerBasis (μ.ring X) (hPullback F₂ f 1 x) m) :
    HasPowerBasis (μ.ring Y) x m := by
  constructor
  · intro j hj
    apply ((hf j).of_comp_iff' _).mp
    have hn := P202.Cohomology.RealProjectiveRing.cupPower_natural μ f x j
    have he : ((hPullback F₂ f j) ∘ fun a : F₂ => a • cupPower (μ.ring Y) x j) =
        fun a : F₂ => a • cupPower (μ.ring X) (hPullback F₂ f 1 x) j := by
      funext a
      change hPullback F₂ f j (a • cupPower (μ.ring Y) x j) = _
      rw [map_smul, hn]
    rw [he]
    exact h.1 j hj
  · intro j hj a
    apply (hf j).injective
    rw [map_zero]
    exact h.2 j hj _

/-- The formula on an intersection whose restriction to a fibre is a homotopy equivalence. -/
theorem formula_on_contractible_base {X Y F : TopCat.{u}} [ContractibleSpace Y]
    (f : X ⟶ Y) (e : ContinuousMap.HomotopyEquiv F X)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (m k : ℕ)
    (h : HasPowerBasis (μ.ring F) (hPullback F₂ (TopCat.ofHom e.toFun) 1 x) m) :
    Function.Bijective (formula f μ x (m+1) k) :=
  formula_of_unit_base f μ x 0 m k (contractibleCohomology_unit Y (μ.ring Y) 0)
    (contractibleCohomology_other Y)
    (hasPowerBasis_of_pullback (TopCat.ofHom e.toFun) μ x m
      (fun q => ConcreteCategory.bijective_of_isIso (homotopyCohomologyIso e (q : ℤ)).hom) h)

end FibreBasis

section ProductSlice

variable {A B Z : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]

/-- In a product over a contractible base, the slice through the contraction
point is a homotopy equivalence. -/
def productSlice (b : B)
    (h : (ContinuousMap.const B b).Homotopic (ContinuousMap.id B)) :
    ContinuousMap.HomotopyEquiv Z (B × Z) where
  toFun := (ContinuousMap.const Z b).prodMk (ContinuousMap.id Z)
  invFun := ⟨Prod.snd, continuous_snd⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := by
    exact h.prodMap (ContinuousMap.Homotopic.refl (ContinuousMap.id Z))

/-- The chart on a fibre of a product presentation. -/
def fibreChart (p : C(A, B)) (e : A ≃ₜ B × Z) (he : ∀ a, (e a).1 = p a) (b : B) :
    {a : A // p a = b} ≃ₜ Z where
  toFun a := (e a.val).2
  invFun z := ⟨e.symm (b,z), (he (e.symm (b,z))).symm.trans
    (congrArg Prod.fst (e.apply_symm_apply (b,z)))⟩
  left_inv a := by
    apply Subtype.ext
    change e.symm (b,(e a.val).2) = a.val
    have hprod : (b,(e a.val).2) = e a.val :=
      Prod.ext ((he a.val).trans a.property).symm rfl
    exact (congrArg e.symm hprod).trans (e.symm_apply_apply a.val)
  right_inv z := congrArg Prod.snd (e.apply_symm_apply (b,z))
  continuous_toFun := (e.continuous.comp continuous_subtype_val).snd
  continuous_invFun := (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

/-- For a product presentation, the homotopy equivalence at the contraction
point has forward map the actual fibre inclusion. -/
def fibreInclusionEquiv (p : C(A, B)) (e : A ≃ₜ B × Z) (he : ∀ a, (e a).1 = p a)
    (b : B) (h : (ContinuousMap.const B b).Homotopic (ContinuousMap.id B)) :
    ContinuousMap.HomotopyEquiv {a : A // p a = b} A :=
  ((fibreChart p e he b).toHomotopyEquiv.trans (productSlice b h)).trans e.symm.toHomotopyEquiv

@[simp] theorem fibreInclusionEquiv_apply (p : C(A, B)) (e : A ≃ₜ B × Z)
    (he : ∀ a, (e a).1 = p a) (b : B)
    (h : (ContinuousMap.const B b).Homotopic (ContinuousMap.id B))
    (a : {a : A // p a = b}) :
    (fibreInclusionEquiv p e he b h).toFun a = a.val :=
  congrArg Subtype.val ((fibreChart p e he b).symm_apply_apply a)

end ProductSlice

section ProjectiveIntersection

open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.ProjectiveFibre (Fibre fibreClass fibreInclusion)
open Specs.Geo0702.Spin.Lines (dual liftTransitions FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- Projection on the inverse image of a base subset, with its subspace topology. -/
def restrictedProjection (B : MetricBundle m ι E) (S : Set Y) :
    C((B.projection ⁻¹' S : Set B.Space), S) :=
  ⟨fun l => ⟨B.projection l.val, l.property⟩,
    ((projection B).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def restrictedFibreHomeomorph (B : MetricBundle m ι E) (S : Set Y) (s : S) :
    Fibre B s.val ≃ₜ {l : (B.projection ⁻¹' S : Set B.Space) // restrictedProjection B S l = s} := by
  have hmem (l : Fibre B s.val) : l.val ∈ B.projection ⁻¹' S := by
    change B.projection l.val ∈ S
    rw [l.property]
    exact s.property
  exact
    { toFun := fun l => ⟨⟨l.val, hmem l⟩, Subtype.ext l.property⟩
      invFun := fun l => ⟨l.val.val, congrArg (fun t : S => t.val) l.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk hmem).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

/-- The projective formula on a contractible intersection with a product
presentation over that intersection. The class is restricted from the
tautological dual on the original projective bundle. -/
theorem formula_on_trivialized_intersection (B : MetricBundle m ι E)
    {κ : Type (max u v)} (T : B.TautologicalPresentation κ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (S : Set Y) [ContractibleSpace S] {Z : Type u} [TopologicalSpace Z]
    (e : (B.projection ⁻¹' S : Set B.Space) ≃ₜ S × Z)
    (he : ∀ l, (e l).1 = restrictedProjection B S l)
    (μ : NaturalCohomologyRing.{0,u} F₂) (k : ℕ) :
    Function.Bijective (formula (TopCat.ofHom (restrictedProjection B S)) μ
      (hPullback F₂ (TopCat.ofHom (ContinuousMap.subtypeVal (B.projection ⁻¹' S))) 1 (w1 D))
      (m+1) k) := by
  obtain ⟨s, hs⟩ := id_nullhomotopic S
  let h := (restrictedFibreHomeomorph B S s).toHomotopyEquiv.trans
    (fibreInclusionEquiv (restrictedProjection B S) e he s hs.symm)
  let inc := TopCat.ofHom (ContinuousMap.subtypeVal (B.projection ⁻¹' S))
  have hc : TopCat.ofHom h.toFun ≫ inc = fibreInclusion B s.val := by
    ext l
    exact congrArg Subtype.val (fibreInclusionEquiv_apply (restrictedProjection B S) e he s hs.symm
      (restrictedFibreHomeomorph B S s l))
  apply formula_on_contractible_base (F := TopCat.of (Fibre B s.val)) _ h μ _ m k
  have hclass : hPullback F₂ (TopCat.ofHom h.toFun) 1 (hPullback F₂ inc 1 (w1 D)) =
      fibreClass B T D s.val := by
    unfold fibreClass
    rw [← hc]
    let F := P202Specs.CohomologyPairs.ordinaryCohomologyFunctor F₂ F₂ 1
    have himage := F.map_comp inc.op (TopCat.ofHom h.toFun).op
    exact (congrArg (fun f => f (w1 D)) himage).symm
  rw [hclass]
  exact Geo0702.Spin.ProjectiveFibre.fibrePowerBasis B T D hD s.val μ

end ProjectiveIntersection

section BundleTransport

open Specs.Geo0702.Spin.Lines (UnitTransitions frameCore)
open Topology Set
variable {A B Z : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]

private def homeomorphCM (e : Z ≃ₜ Z) : C(Z,Z) := ⟨e, e.continuous⟩

private def homeomorphCoordinates (e : Z ≃ₜ Z) : C(Z,Z) × C(Z,Z) :=
  (homeomorphCM e, homeomorphCM e.symm)

local instance homeomorphTopology : TopologicalSpace (Z ≃ₜ Z) :=
  .induced homeomorphCoordinates inferInstance

private theorem continuousHomeomorph_iff {P : Type*} [TopologicalSpace P]
    (f : P → (Z ≃ₜ Z)) :
    Continuous f ↔ Continuous (fun p => homeomorphCM (f p)) ∧
      Continuous (fun p => homeomorphCM (f p).symm) := by
  rw [continuous_induced_rng]
  exact ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

private theorem continuous_homeomorphCM_pair :
    Continuous (homeomorphCM (Z := Z)) ∧ Continuous (fun e : Z ≃ₜ Z => homeomorphCM e.symm) :=
  (continuousHomeomorph_iff (id : (Z ≃ₜ Z) → (Z ≃ₜ Z))).mp continuous_id

local instance homeomorphTopologicalGroup [LocallyCompactSpace Z] : IsTopologicalGroup (Z ≃ₜ Z) where
  continuous_mul := (continuousHomeomorph_iff _).mpr ⟨
    ContinuousMap.continuous_comp'.comp
      ((continuous_homeomorphCM_pair.1.comp continuous_snd).prodMk
        (continuous_homeomorphCM_pair.1.comp continuous_fst)),
    ContinuousMap.continuous_comp'.comp
      ((continuous_homeomorphCM_pair.2.comp continuous_fst).prodMk
        (continuous_homeomorphCM_pair.2.comp continuous_snd))⟩
  continuous_inv := (continuousHomeomorph_iff _).mpr
    ⟨continuous_homeomorphCM_pair.2, continuous_homeomorphCM_pair.1⟩

private theorem continuous_homeomorph_eval [LocallyCompactSpace Z] :
    Continuous (fun q : (Z ≃ₜ Z) × Z => q.1 q.2) :=
  (ContinuousEval.continuous_eval (F := C(Z,Z))).comp
    ((continuous_homeomorphCM_pair.1.comp continuous_fst).prodMk continuous_snd)

private abbrev ProductChart (p : C(A,B)) (V : Set B) (Z : Type z) [TopologicalSpace Z] :=
  {e : (p ⁻¹' V : Set A) ≃ₜ V × Z // ∀ a, (e a).1.val = p a.val}

private def chartFibre {p : C(A,B)} {V : Set B} (c : ProductChart p V Z)
    (y : B) (hy : y ∈ V) : {a : A // p a = y} ≃ₜ Z := by
  have hmem (a : {a : A // p a = y}) : a.val ∈ p ⁻¹' V := by
    change p a.val ∈ V
    rw [a.property]
    exact hy
  have hp (z : Z) : p (c.val.symm (⟨y,hy⟩,z)).val = y := by
    rw [← c.property, c.val.apply_symm_apply]
  exact
    { toFun := fun a => (c.val ⟨a.val,hmem a⟩).2
      invFun := fun z => ⟨(c.val.symm (⟨y,hy⟩,z)).val, hp z⟩
      left_inv := fun a => by
        apply Subtype.ext
        change (c.val.symm (⟨y,hy⟩,(c.val ⟨a.val,hmem a⟩).2)).val = a.val
        have hfst : (⟨y,hy⟩ : V) = (c.val ⟨a.val,hmem a⟩).1 :=
          Subtype.ext ((c.property ⟨a.val,hmem a⟩).trans a.property).symm
        rw [hfst]
        exact congrArg Subtype.val (c.val.symm_apply_apply ⟨a.val,hmem a⟩)
      right_inv := fun z => congrArg Prod.snd (c.val.apply_symm_apply (⟨y,hy⟩,z))
      continuous_toFun := (c.val.continuous.comp (continuous_subtype_val.subtype_mk hmem)).snd
      continuous_invFun := (continuous_subtype_val.comp
        (c.val.symm.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk hp }

private def chartChange {p : C(A,B)} {V W : Set B} (c : ProductChart p V Z) (d : ProductChart p W Z)
    (y : (V ∩ W : Set B)) : Z ≃ₜ Z :=
  (chartFibre d y.val y.property.2).symm.trans (chartFibre c y.val y.property.1)

private theorem continuous_chartChange_apply {p : C(A,B)} {V W : Set B}
    (c : ProductChart p V Z) (d : ProductChart p W Z) :
    Continuous (fun q : ((V ∩ W : Set B) × Z) => chartChange c d q.1 q.2) := by
  let b (q : (V ∩ W : Set B) × Z) : W × Z := (⟨q.1.val, q.1.property.2⟩, q.2)
  have hb : Continuous b := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    continuous_snd
  let a (q : (V ∩ W : Set B) × Z) := d.val.symm (b q)
  have ha : Continuous a := d.val.symm.continuous.comp hb
  have hm (q : (V ∩ W : Set B) × Z) : (a q).val ∈ p ⁻¹' V := by
    change p (a q).val ∈ V
    rw [← d.property, show d.val (a q) = b q from d.val.apply_symm_apply _]
    exact q.1.property.1
  exact (c.val.continuous.comp ((continuous_subtype_val.comp ha).subtype_mk hm)).snd

private theorem continuous_chartChange {p : C(A,B)} {V W : Set B}
    (c : ProductChart p V Z) (d : ProductChart p W Z) :
    Continuous (chartChange c d) := by
  apply (continuousHomeomorph_iff _).mpr
  let F : C(((V ∩ W : Set B) × Z),Z) :=
    ⟨fun q => chartChange c d q.1 q.2, continuous_chartChange_apply c d⟩
  let G : C(((W ∩ V : Set B) × Z),Z) :=
    ⟨fun q => chartChange d c q.1 q.2, continuous_chartChange_apply d c⟩
  exact ⟨F.curry.continuous, G.curry.continuous.comp (continuous_subtype_val.subtype_mk (fun y : (V ∩ W : Set B) =>
    ⟨y.property.2, y.property.1⟩))⟩

variable {ι : Type v}

private def chartTransitions (p : C(A,B)) (V : ι → Set B) (hV : ∀ i, IsOpen (V i))
    (cover : ∀ y, ∃ i, y ∈ V i) (c : ∀ i, ProductChart p (V i) Z) :
    UnitTransitions (Z ≃ₜ Z) B ι := by
  classical
  let g (i j : ι) (y : B) : Z ≃ₜ Z :=
    if h : y ∈ V i ∩ V j then chartChange (c i) (c j) ⟨y,h⟩ else 1
  refine ⟨V,hV,cover,g,?_,?_,?_⟩
  · intro i j
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_chartChange (c i) (c j)).congr (fun y => by
      change chartChange (c i) (c j) y =
        (if h : y.val ∈ V i ∩ V j then chartChange (c i) (c j) ⟨y.val,h⟩ else 1)
      rw [dite_eq_left y.property])
  · intro i y hy
    simp [g, Set.mem_inter_iff, hy, chartChange]
    rfl
  · intro i j k y hi hj hk
    simp only [g, Set.mem_inter_iff, hi, hj, hk, and_self, dite_eq_left]
    ext z
    change chartFibre (c i) y hi ((chartFibre (c j) y hj).symm
      (chartFibre (c j) y hj ((chartFibre (c k) y hk).symm z))) =
        chartFibre (c i) y hi ((chartFibre (c k) y hk).symm z)
    rw [Homeomorph.symm_apply_apply]

open Specs.Geo0702.Core.Principal (PullbackTotal)

private theorem principalSection {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ParacompactSpace B] [T2Space B] [ContractibleSpace B]
    (T : UnitTransitions G B ι) :
    ∃ s : C(B,(frameCore T).TotalSpace), ∀ b, (s b).proj = b := by
  let D := Geo0702.Spin.Lines.realizeFrames T
  obtain ⟨e, he, _⟩ := Geo0702.Spin.HomotopyTransport.contractibleTrivialization
    D.val (ContinuousMap.id B)
  let s (b : B) := e.symm (b,1)
  refine ⟨⟨fun b => (s b).val.2, continuous_snd.comp (continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_id.prodMk continuous_const)))⟩, ?_⟩
  intro b
  have hb : (s b).val.1 = b := (he (s b)).symm.trans
    (congrArg Prod.fst (e.apply_symm_apply (b,1)))
  exact (D.property.1 (s b).val.2).symm.trans ((s b).property.symm.trans hb)

variable [LocallyCompactSpace Z]

private def frameParam (p : C(A,B)) (V : ι → Set B) (hV : ∀ i, IsOpen (V i))
    (cover : ∀ y, ∃ i, y ∈ V i) (c : ∀ i, ProductChart p (V i) Z)
    (s : C(B,(frameCore (chartTransitions p V hV cover c)).TotalSpace)) (y : B) :
    Z ≃ₜ {a : A // p a = y} :=
  (s y).2.trans (chartFibre (c (cover y).choose) y (cover y).choose_spec).symm

private theorem frameParam_chart (p : C(A,B)) (V : ι → Set B) (hV : ∀ i, IsOpen (V i))
    (cover : ∀ y, ∃ i, y ∈ V i) (c : ∀ i, ProductChart p (V i) Z)
    (s : C(B,(frameCore (chartTransitions p V hV cover c)).TotalSpace))
    (hs : ∀ y, (s y).proj = y) (i : ι) (y : B) (hy : y ∈ V i) (z : Z) :
    frameParam p V hV cover c s y z = (chartFibre (c i) y hy).symm
      (((frameCore (chartTransitions p V hV cover c)).localTriv i (s y)).2 z) := by
  classical
  let j := (cover y).choose
  have hj : y ∈ V j := (cover y).choose_spec
  let T := chartTransitions p V hV cover c
  change (chartFibre (c j) y hj).symm ((show Z ≃ₜ Z from (s y).2) z) =
    (chartFibre (c i) y hy).symm (((frameCore T).localTriv i (s y)).2 z)
  rw [(frameCore T).localTriv_apply]
  change _ = (chartFibre (c i) y hy).symm
    ((T.g i ((frameCore T).indexAt (s y).proj) (s y).proj * (show Z ≃ₜ Z from (s y).2)) z)
  rw [hs]
  change _ = (chartFibre (c i) y hy).symm ((T.g i j y * (show Z ≃ₜ Z from (s y).2)) z)
  have hg : T.g i j y = chartChange (c i) (c j) ⟨y,hy,hj⟩ := by
    change (if h : y ∈ V i ∩ V j then chartChange (c i) (c j) ⟨y,h⟩ else 1) = _
    rw [dite_eq_left (show y ∈ V i ∩ V j from ⟨hy,hj⟩)]
  rw [hg, Homeomorph.mul_apply]
  exact ((chartFibre (c i) y hy).symm_apply_apply _).symm

private theorem frameParam_chart_symm (p : C(A,B)) (V : ι → Set B) (hV : ∀ i, IsOpen (V i))
    (cover : ∀ y, ∃ i, y ∈ V i) (c : ∀ i, ProductChart p (V i) Z)
    (s : C(B,(frameCore (chartTransitions p V hV cover c)).TotalSpace))
    (hs : ∀ y, (s y).proj = y) (i : ι) (y : B) (hy : y ∈ V i) (a : {a : A // p a = y}) :
    (frameParam p V hV cover c s y).symm a =
      (((frameCore (chartTransitions p V hV cover c)).localTriv i (s y)).2).symm
        (chartFibre (c i) y hy a) := by
  apply (frameParam p V hV cover c s y).injective
  rw [Homeomorph.apply_symm_apply, frameParam_chart p V hV cover c s hs i y hy,
    Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

/-- A locally trivial bundle with locally compact fibre admits a product
presentation over a contractible paracompact Hausdorff base. -/
private theorem bundleTrivialization
    [ParacompactSpace B] [T2Space B] [ContractibleSpace B]
    (p : C(A,B)) (V : ι → Set B) (hV : ∀ i, IsOpen (V i))
    (cover : ∀ y, ∃ i, y ∈ V i) (c : ∀ i, ProductChart p (V i) Z) :
    ∃ e : A ≃ₜ B × Z, ∀ a, (e a).1 = p a := by
  let T := chartTransitions p V hV cover c
  obtain ⟨s, hs⟩ := principalSection T
  let E (y : B) := frameParam p V hV cover c s y
  let e : A ≃ B × Z :=
    { toFun := fun a => (p a,(E (p a)).symm ⟨a,rfl⟩)
      invFun := fun q => (E q.1 q.2).val
      left_inv := fun a => congrArg Subtype.val ((E (p a)).apply_symm_apply ⟨a,rfl⟩)
      right_inv := fun q => by
        obtain ⟨b,z⟩ := q
        change (p (E b z).val, (E (p (E b z).val)).symm ⟨(E b z).val,rfl⟩) = (b,z)
        have hb := (E b z).property
        apply Prod.ext hb
        have hz (t : B) (ht : p (E b z).val = t) :
            (E t).symm ⟨(E b z).val,ht⟩ = z := by
          have he : t = b := ht.symm.trans hb
          cases he
          exact (E b).symm_apply_apply z
        exact hz _ rfl }
  have hc (i : ι) : Continuous (fun y : V i => ((frameCore T).localTriv i (s y.val)).2) := by
    have h (y : V i) : s y.val ∈ ((frameCore T).localTriv i).source := by
      rw [((frameCore T).localTriv i).mem_source]
      change (s y.val).proj ∈ V i
      rw [hs]
      exact y.property
    exact (((frameCore T).localTriv i).continuousOn.comp_continuous
      (s.continuous.comp continuous_subtype_val) h).snd
  refine ⟨⟨e, ?_, ?_⟩, fun _ => rfl⟩
  · apply continuous_of_continuousOn_iUnion_of_isOpen (s := fun i => p ⁻¹' V i)
    · intro i
      rw [continuousOn_iff_continuous_domRestrict]
      have h (a : (p ⁻¹' V i : Set A)) :
          e a.val = (p a.val, ((frameCore T).localTriv i (s (p a.val))).2.symm (c i |>.val a).2) :=
        Prod.ext rfl (frameParam_chart_symm p V hV cover c s hs i (p a.val) a.property ⟨a.val,rfl⟩)
      apply Continuous.congr _ (fun a => (h a).symm)
      have hf : Continuous fun a : (p ⁻¹' V i : Set A) =>
          (p a.val, ((frameCore T).localTriv i (s ((c i).val a).1.val)).2.symm (c i |>.val a).2) :=
        (p.continuous.comp continuous_subtype_val).prodMk <|
          continuous_homeomorph_eval.comp (((continuous_inv.comp (hc i)).comp
            ((c i).val.continuous.fst)).prodMk (c i).val.continuous.snd)
      apply hf.congr
      intro a
      rw [(c i).property a]
    · intro i
      exact (hV i).preimage p.continuous
    · exact Set.iUnion_eq_univ_iff.mpr fun a => cover (p a)
  · apply continuous_of_continuousOn_iUnion_of_isOpen (s := fun i => Prod.fst ⁻¹' V i)
    · intro i
      rw [continuousOn_iff_continuous_domRestrict]
      let v (a : (Prod.fst ⁻¹' V i : Set (B × Z))) : V i := ⟨a.val.1, a.property⟩
      have hv : Continuous v := (continuous_subtype_val.fst).subtype_mk _
      have h (a : (Prod.fst ⁻¹' V i : Set (B × Z))) :
          e.symm a.val = ((c i).val.symm
            (v a, ((frameCore T).localTriv i (s a.val.1)).2 a.val.2)).val :=
        congrArg Subtype.val (frameParam_chart p V hV cover c s hs i a.val.1 a.property a.val.2)
      apply Continuous.congr _ (fun a => (h a).symm)
      exact continuous_subtype_val.comp ((c i).val.symm.continuous.comp
        (hv.prodMk (continuous_homeomorph_eval.comp ((hc i).comp hv |>.prodMk
          continuous_subtype_val.snd))))
    · intro i
      exact (hV i).preimage continuous_fst
    · exact Set.iUnion_eq_univ_iff.mpr fun a : B × Z => cover a.1

end BundleTransport

section ProjectiveTrivialization

open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open P202Specs.RealProjectiveHomology (Space)
open P202Specs.SpheresDisks (sphere)

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

private def restrictProjectiveChart (B : MetricBundle m ι E) (S : Set Y) (i : ι) :
    ProductChart (restrictedProjection B S) (Subtype.val ⁻¹' (B.chart i).baseSet)
      (MetricBundle.StandardProjective m) := by
  let p := restrictedProjection B S
  let V := (Subtype.val : S → Y) ⁻¹' (B.chart i).baseSet
  let c := Geo0702.Spin.Projectivization.projectiveChart B i
  let A := (p ⁻¹' V : Set (B.projection ⁻¹' S : Set B.Space))
  let pack (l : A) : (B.projection ⁻¹' (B.chart i).baseSet : Set B.Space) :=
    ⟨l.val.val, l.property⟩
  have hS (l : A) : (c.val (pack l)).1.val ∈ S := by
    rw [c.property.1]
    exact l.val.property
  let coords (l : A) : V × MetricBundle.StandardProjective m :=
    (⟨⟨(c.val (pack l)).1.val, hS l⟩,(c.val (pack l)).1.property⟩,(c.val (pack l)).2)
  let input (q : V × MetricBundle.StandardProjective m) :
      (B.chart i).baseSet × MetricBundle.StandardProjective m :=
    (⟨q.1.val.val,q.1.property⟩,q.2)
  let l' (q : V × MetricBundle.StandardProjective m) := c.val.symm (input q)
  have hl (q : V × MetricBundle.StandardProjective m) : B.projection (l' q).val = q.1.val.val :=
    (c.property.1 _).symm.trans (congrArg (fun w => w.1.val) (c.val.apply_symm_apply (input q)))
  let uncoords (q : V × MetricBundle.StandardProjective m) : A :=
    ⟨⟨(l' q).val, by change B.projection (l' q).val ∈ S; rw [hl]; exact q.1.val.property⟩,
      (l' q).property⟩
  have hpack : Continuous pack :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hin : Continuous input :=
    ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk _)).prodMk
      continuous_snd
  refine ⟨{
    toFun := coords
    invFun := uncoords
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, ?_⟩
  · intro l
    apply Subtype.ext
    apply Subtype.ext
    change (c.val.symm (c.val (pack l))).val = l.val.val
    exact congrArg Subtype.val (c.val.symm_apply_apply (pack l))
  · intro q
    have hc := c.val.apply_symm_apply (input q)
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext (congrArg (fun w => w.1.val) hc))
    · change (c.val (c.val.symm (input q))).2 = q.2
      exact congrArg Prod.snd hc
  · have hh := c.val.continuous.comp hpack
    exact (((continuous_subtype_val.comp hh.fst).subtype_mk hS).subtype_mk _).prodMk hh.snd
  · exact ((continuous_subtype_val.comp (c.val.symm.continuous.comp hin)).subtype_mk _).subtype_mk _
  · intro l
    exact Subtype.ext (c.property.1 (pack l))

private theorem projectiveCompact (m : ℕ) : CompactSpace (Space m) := by
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  infer_instance

/-- Over a contractible subspace of the metrizable base the original
projectivization has a fibrewise product presentation. -/
theorem projectiveTrivialization (B : MetricBundle m ι E) [TopologicalSpace.MetrizableSpace Y]
    (S : Set Y) [ContractibleSpace S] :
    ∃ e : (B.projection ⁻¹' S : Set B.Space) ≃ₜ S × ULift.{u} (Space m),
      ∀ l, (e l).1 = restrictedProjection B S l := by
  have := projectiveCompact m
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  exact bundleTrivialization (restrictedProjection B S) (fun i => Subtype.val ⁻¹' (B.chart i).baseSet)
    (fun i => (B.chart i).open_baseSet.preimage continuous_subtype_val)
    (fun y => B.covers y.val) (fun i =>
      ⟨(restrictProjectiveChart B S i).val.trans
        ((Homeomorph.refl _).prodCongr Homeomorph.ulift.symm), (restrictProjectiveChart B S i).property⟩)

open Specs.Geo0702.Spin.Lines (dual liftTransitions FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)

/-- The local projective formula over every nonempty contractible
intersection of the good cover. -/
theorem formulaOnIntersection [TopologicalSpace.MetrizableSpace Y] (B : MetricBundle m ι E)
    {κ : Type (max u v)} (T : B.TautologicalPresentation κ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (S : Set Y) [ContractibleSpace S]
    (μ : NaturalCohomologyRing.{0,u} F₂) (k : ℕ) :
    Function.Bijective (formula (TopCat.ofHom (restrictedProjection B S)) μ
      (hPullback F₂ (TopCat.ofHom (ContinuousMap.subtypeVal (B.projection ⁻¹' S))) 1 (w1 D))
      (m+1) k) := by
  obtain ⟨e, he⟩ := projectiveTrivialization B S
  exact formula_on_trivialized_intersection B T D hD S e he μ k

end ProjectiveTrivialization

section ColumnCoordinates

open P202Specs.SingularChains (Simplex boundary face)
open Geo0702.CoverComplex.Spec (C Local LocalSimplex pairOn simplexInclusion vertical supported)
open Geo0702.CoverComplex (column localSimplexEquiv)
open private vertical_apply inclusion_face from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

/-- Nonnegative singular cochains in their actual simplex-value coordinates. -/
def singularCochainComplex (X : TopCat.{u}) :
    CochainComplex (ModuleCat.{u} F₂) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of F₂ (Cochain F₂ X q))
    (fun q => ModuleCat.ofHom (delta F₂ X q)) (by
      intro q
      apply ModuleCat.hom_ext
      ext a : 1
      exact LinearMap.congr_fun (P202.CupProduct.delta_squared F₂ X q) a)

/-- Extending the nonnegative complex recovers the ordinary integer-graded dual complex. -/
def singularCochainExtendIso (X : TopCat.{u}) :
    ordinaryCochains F₂ F₂ X ≅ (singularCochainComplex X).extend embeddingUpNat := by
  let A := ordinaryCochains F₂ F₂ X
  let K := singularCochainComplex X
  let I (q : ℕ) : A.X (q : ℤ) ≅ K.X q :=
    (P202Specs.CohomologyPairs.ordinaryCochainsEquiv F₂ F₂ X q).toModuleIso
  let J (q : ℕ) : (K.extend embeddingUpNat).X (q : ℤ) ≅ K.X q :=
    K.extendXIso embeddingUpNat (i := q) rfl
  have hA (q : ℕ) : IsZero (A.X (Int.negSucc q)) :=
    ((P202.CohomologyPairs.negative F₂ F₂).1 X (Int.negSucc q) (by omega)).1
  have hK (q : ℕ) : IsZero ((K.extend embeddingUpNat).X (Int.negSucc q)) :=
    K.isZero_extend_X embeddingUpNat _ (fun i hi => by change (i : ℤ) = Int.negSucc q at hi; omega)
  let e (q : ℤ) : A.X q ≅ (K.extend embeddingUpNat).X q :=
    match q with
    | .ofNat n => I n ≪≫ (J n).symm
    | .negSucc n => (hA n).iso (hK n)
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro i j hij
  cases i with
  | negSucc q => exact (hA q).eq_of_src _ _
  | ofNat q =>
      have hj : j = ((q+1 : ℕ) : ℤ) := by change (q : ℤ)+1 = j at hij; omega
      subst j
      change ((I q).hom ≫ (J q).inv) ≫ (K.extend embeddingUpNat).d (q : ℤ) ((q+1 : ℕ) : ℤ) =
        A.d (q : ℤ) ((q+1 : ℕ) : ℤ) ≫ (I (q+1)).hom ≫ (J (q+1)).inv
      have hk := K.extend_d_eq embeddingUpNat (i := q) (j := q+1)
        (i' := (q : ℤ)) (j' := ((q+1 : ℕ) : ℤ)) rfl rfl
      change _ = (J q).hom ≫ K.d q (q+1) ≫ (J (q+1)).inv at hk
      rw [hk]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply ModuleCat.hom_ext
      ext a : 1
      simp only [K, singularCochainComplex, CochainComplex.of_d]
      exact (P202.CupProduct.ordinaryCochainsEquiv_d F₂ X q a).symm

/-- The column complex has the conventional singular cohomology in each nonnegative degree. -/
def singularCochainHomologyIso (X : TopCat.{u}) (q : ℕ) :
    (singularCochainComplex X).homology q ≅
      Geo0702.Cohomology.Spec.Absolute F₂ X (q : ℤ) :=
  ((singularCochainComplex X).extendHomologyIso embeddingUpNat (j := q) rfl).symm ≪≫
    (homologyFunctor _ (up ℤ) (q : ℤ)).mapIso (singularCochainExtendIso X).symm

/-- Empty intersections have zero singular cohomology in all degrees
of the column complex. -/
theorem emptyCohomology (X : TopCat.{u}) [IsEmpty X] (q : ℕ) :
    Subsingleton (H F₂ X q) := by
  have hsimplex : IsEmpty (Simplex X q) :=
    ⟨fun s => isEmptyElim (P202Specs.SingularChains.simplexEquiv X q s default)⟩
  have hcochain : Subsingleton (Cochain F₂ X q) := by
    refine ⟨fun a b => ?_⟩
    apply LinearMap.ext
    intro c
    have hc : c = 0 := by
      ext s
      exact isEmptyElim s
    rw [hc, map_zero, map_zero]
  let K := singularCochainComplex X
  have hz : IsZero (K.X q) :=
    ModuleCat.isZero_iff_subsingleton.mpr hcochain
  have hs : IsZero (K.homology q) := (K.sc q).isZero_homology_of_isZero_X₂ hz
  exact ModuleCat.subsingleton_of_isZero ((singularCochainHomologyIso X q).isZero_iff.mp hs)

private def localCoordinates {X : TopCat.{u}} (S : Set X) (q : ℕ) :
    Local F₂ (AbsolutePair X) S q ≃ₗ[F₂] Cochain F₂ (TopCat.of S) q := by
  let e : Simplex (TopCat.of S) q ≃ LocalSimplex (AbsolutePair X) S q :=
    localSimplexEquiv (AbsolutePair X) S q
  let l := Finsupp.llift F₂ F₂ F₂ (Simplex (TopCat.of S) q)
  refine
    { toFun := fun a => l (fun σ => a.val (e σ))
      invFun := fun b => ⟨fun σ => l.symm b (e.symm σ), by
        intro σ hσ
        exact False.elim (hσ ⟨default, rfl⟩)⟩
      left_inv := ?_, right_inv := ?_
      map_add' := fun _ _ => map_add l _ _
      map_smul' := fun _ _ => map_smul l _ _ }
  · intro a
    apply Subtype.ext
    funext σ
    change l.symm (l (fun σ => a.val (e σ))) (e.symm σ) = a.val σ
    simp
  · intro b
    change l (fun σ => l.symm b (e.symm (e σ))) = b
    simp

private theorem localCoordinates_value {X : TopCat.{u}} (S : Set X) (q : ℕ)
    (a : Local F₂ (AbsolutePair X) S q) (σ : Simplex (TopCat.of S) q) :
    localCoordinates S q a (Finsupp.single σ 1) = a.val (simplexInclusion (AbsolutePair X) S q σ) := by
  simp [localCoordinates, Geo0702.CoverComplex.localSimplexEquiv]
  rfl

variable {X : TopCat.{u}} {α : Type z} [LinearOrder α] (U : OpenCover X α)


private abbrev liftModules := ModuleCat.uliftFunctor.{z,u} F₂

private abbrev liftCochains :=
  (liftModules.{u,z}).mapHomologicalComplex (up ℕ)

private abbrev intersectionComplex (p : ℕ) (t : Tuple α p) :=
  (liftCochains.{u,z}).obj (singularCochainComplex (TopCat.of (intersection (P := AbsolutePair X) U t)))

private def columnProjection (p : ℕ) (t : Tuple α p) :
    column F₂ (P := AbsolutePair X) U p ⟶ intersectionComplex U p t :=
  CochainComplex.ofHom
    (fun q => ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
      ((localCoordinates (intersection (P := AbsolutePair X) U t) q).toLinearMap.comp
        (LinearMap.proj t))))
    (by
      intro q
      simp only [column, intersectionComplex, Functor.mapHomologicalComplex_obj_d,
        singularCochainComplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      ext a : 1
      apply ULift.ext
      apply LinearMap.ext
      intro c
      have he :
        delta F₂ (TopCat.of (intersection (P := AbsolutePair X) U t)) q (localCoordinates _ q (a t)) =
          localCoordinates _ (q+1) (vertical (P := AbsolutePair X) F₂ U p q a t) := by
        apply (Finsupp.basisSingleOne : Module.Basis _ F₂ _).ext
        intro σ
        simp only [Finsupp.coe_basisSingleOne]
        change localCoordinates _ q (a t)
            (boundary F₂ F₂ (TopCat.of (intersection (P := AbsolutePair X) U t)) q (Finsupp.single σ 1)) =
          localCoordinates _ (q+1) _ (Finsupp.single σ 1)
        rw [P202.SingularChains.boundary_single, map_sum, localCoordinates_value,
          vertical_apply (P := AbsolutePair X) (U := U)]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_zsmul, localCoordinates_value]
        let S := intersection (P := AbsolutePair X) U t
        have hface := inclusion_face (AbsolutePair X) S
          (show Simplex (pairOn (AbsolutePair X) S).space (q+1) from σ) j
        erw [hface]
        simp
        rfl
      exact LinearMap.congr_fun he c)

private def columnFan (p : ℕ) : Fan (intersectionComplex U p) :=
  Fan.mk (column F₂ (P := AbsolutePair X) U p) (columnProjection U p)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cover column is the product complex of the ordinary cochains of its intersections. -/
def columnProductIso (p : ℕ) :
    column F₂ (P := AbsolutePair X) U p ≅ ∏ᶜ (intersectionComplex U p) :=
  IsLimit.conePointUniqueUpToIso
    (HomologicalComplex.isLimitOfEval _ (columnFan U p) fun q => by
      refine IsLimit.mk (fun s => ModuleCat.ofHom (LinearMap.pi fun t =>
        ((localCoordinates (intersection (P := AbsolutePair X) U t) q).symm.toLinearMap).comp
          (ULift.moduleEquiv.toLinearMap.comp (s.π.app ⟨t⟩).hom))) ?_ ?_
      · intro s t
        apply ModuleCat.hom_ext
        ext x : 1
        apply ULift.ext
        change localCoordinates _ q ((localCoordinates _ q).symm (s.π.app t x).down) = _
        exact LinearEquiv.apply_symm_apply _ _
      · intro s f hf
        apply ModuleCat.hom_ext
        ext x : 1
        funext t
        change f x t = (localCoordinates _ q).symm (s.π.app ⟨t⟩ x).down
        apply (localCoordinates (intersection (P := AbsolutePair X) U t) q).injective
        change localCoordinates (intersection (P := AbsolutePair X) U t) q (f x t) =
          localCoordinates (intersection (P := AbsolutePair X) U t) q
            ((localCoordinates (intersection (P := AbsolutePair X) U t) q).symm (s.π.app ⟨t⟩ x).down)
        let W := TopCat.of (intersection (P := AbsolutePair X) U t)
        have ht := congrArg (fun g => (g x : ULift.{z,u} (Cochain F₂ W q)).down) (hf ⟨t⟩)
        let l := localCoordinates (intersection (P := AbsolutePair X) U t) q
        let b : Cochain F₂ W q := (s.π.app ⟨t⟩ x).down
        change l (f x t) = b at ht
        change l (f x t) = l (l.symm b)
        exact ht.trans (l.apply_symm_apply b).symm)
    (limit.isLimit _)

theorem columnProductIso_projection (p : ℕ) (t : Tuple α p) :
    (columnProductIso U p).hom ≫ Pi.π (intersectionComplex U p) t = columnProjection U p t := by
  unfold columnProductIso
  exact limit.conePointUniqueUpToIso_hom_comp _ (Discrete.mk t)

end ColumnCoordinates


section ProductHomology

variable {β : Type u} {M : Type v} [Category.{w} M] [Abelian M]
  [HasLimitsOfShape (Discrete β) M] [HasExactLimitsOfShape (Discrete β) M]

set_option backward.isDefEq.respectTransparency false in
/-- Homology of a product of complexes when products of that shape are exact. -/
def productHomologyIso (K : β → CochainComplex M ℕ) (q : ℕ) :
    { e : (∏ᶜ K).homology q ≅ ∏ᶜ fun i => (K i).homology q //
      ∀ i, e.hom ≫ Pi.π (fun i => (K i).homology q) i = homologyMap (Pi.π K i) q } := by
  let S : ShortComplex (Discrete β ⥤ M) :=
    ShortComplex.mk
      (Discrete.natTrans (F := Discrete.functor fun i => ((K i).sc q).X₁)
        (G := Discrete.functor fun i => ((K i).sc q).X₂) fun i => ((K i.as).sc q).f)
      (Discrete.natTrans (F := Discrete.functor fun i => ((K i).sc q).X₂)
        (G := Discrete.functor fun i => ((K i).sc q).X₃) fun i => ((K i.as).sc q).g)
      (by
        apply NatTrans.ext
        funext i
        exact ((K i.as).sc q).zero)
  let L := lim (J := Discrete β) (C := M)
  letI : L.PreservesHomology := by dsimp [L]; infer_instance
  let E (n : ℕ) := PreservesProduct.iso (HomologicalComplex.eval M (up ℕ) n) K
  let P := ∏ᶜ K
  have hE (n : ℕ) (i : β) :
      (E n).hom ≫ Pi.π (fun a => (HomologicalComplex.eval M (up ℕ) n).obj (K a)) i =
        (Pi.π K i).f n :=
    piComparison_comp_π (HomologicalComplex.eval M (up ℕ) n) K i
  let η : P.sc q ≅ S.map L := ShortComplex.isoMk
    (E ((up ℕ).prev q)) (E q) (E ((up ℕ).next q))
    (by
      apply Pi.hom_ext
      intro i
      simp only [Category.assoc]
      change (E ((up ℕ).prev q)).hom ≫ L.map S.f ≫ _ =
        P.d ((up ℕ).prev q) q ≫ (E q).hom ≫ _
      erw [limMap_π S.f ⟨i⟩]
      change (E ((up ℕ).prev q)).hom ≫ Pi.π _ i ≫ (K i).d ((up ℕ).prev q) q =
        P.d ((up ℕ).prev q) q ≫ (E q).hom ≫ Pi.π _ i
      rw [← Category.assoc, hE, hE]
      exact (Pi.π K i).comm ((up ℕ).prev q) q)
    (by
      apply Pi.hom_ext
      intro i
      simp only [Category.assoc]
      change (E q).hom ≫ L.map S.g ≫ _ =
        P.d q ((up ℕ).next q) ≫ (E ((up ℕ).next q)).hom ≫ _
      erw [limMap_π S.g ⟨i⟩]
      change (E q).hom ≫ Pi.π _ i ≫ (K i).d q ((up ℕ).next q) =
        P.d q ((up ℕ).next q) ≫ (E ((up ℕ).next q)).hom ≫ Pi.π _ i
      rw [← Category.assoc, hE, hE]
      exact (Pi.π K i).comm q ((up ℕ).next q))
  let e : S.homology ≅ Discrete.functor (fun i => (K i).homology q) :=
    Discrete.natIso fun i =>
      (S.mapHomologyIso ((CategoryTheory.evaluation (Discrete β) M).obj i)).symm
  refine ⟨ShortComplex.homologyMapIso η ≪≫ (S.mapHomologyIso L) ≪≫ L.mapIso e, ?_⟩
  intro i
  let τ : L ⟶ (CategoryTheory.evaluation (Discrete β) M).obj ⟨i⟩ := lim.π (Discrete.mk i)
  have hp : L.map e.hom ≫ Pi.π (fun i => (K i).homology q) i =
      τ.app S.homology ≫ (S.mapHomologyIso ((CategoryTheory.evaluation (Discrete β) M).obj ⟨i⟩)).inv := by
    exact limMap_π e.hom (Discrete.mk i)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [hp, NatTrans.app_homology]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  change ShortComplex.homologyMap η.hom ≫ ShortComplex.homologyMap (S.mapNatTrans τ) =
    ShortComplex.homologyMap ((shortComplexFunctor M (up ℕ) q).map (Pi.π K i))
  rw [← ShortComplex.homologyMap_comp]
  have hη : η.hom ≫ S.mapNatTrans τ = (shortComplexFunctor M (up ℕ) q).map (Pi.π K i) := by
    apply ShortComplex.hom_ext
    · exact hE _ i
    · exact hE _ i
    · exact hE _ i
  exact congrArg (fun f : P.sc q ⟶ (K i).sc q => ShortComplex.homologyMap f) hη

end ProductHomology


section ModelCoordinates

open Specs.Geo0702.Spin.ProjectiveGridOperator (Coordinates CoverGrid Cell)
open Geo0702.CoverComplex.Spec (C Local LocalSimplex pairOn simplexInclusion vertical supported)
open Geo0702.CoverComplex (column localSimplexEquiv)

variable {X : TopCat.{u}} {α : Type z} [LinearOrder α] {U : OpenCover X α}
  {K : CoverGrid.{max u z}}

private def modeledColumnIso (e : Coordinates U K) (p : ℕ) :
    K.X p ≅ column F₂ (P := AbsolutePair X) U p :=
  HomologicalComplex.Hom.isoOfComponents (e.cell p) (by
    intro q n h
    have hn : n = q+1 := h.symm
    subst n
    simpa only [column, CochainComplex.of_d] using e.vertical p q)

private def modeledColumnProjection (e : Coordinates U K) (p : ℕ) (t : Tuple α p) :
    K.X p ⟶ intersectionComplex U p t :=
  (modeledColumnIso e p).hom ≫ columnProjection U p t

private def modeledColumnProductIso (e : Coordinates U K) (p : ℕ) :
    K.X p ≅ ∏ᶜ (intersectionComplex U p) :=
  modeledColumnIso e p ≪≫ columnProductIso U p

@[reassoc]
private theorem modeledColumnProductIso_projection (e : Coordinates U K) (p : ℕ)
    (t : Tuple α p) :
    (modeledColumnProductIso e p).hom ≫ Pi.π (intersectionComplex U p) t =
      modeledColumnProjection e p t := by
  simp only [modeledColumnProductIso, Iso.trans_hom, Category.assoc,
    columnProductIso_projection, modeledColumnProjection]

private theorem modeledColumnProjection_apply (e : Coordinates U K) (p q : ℕ)
    (t : Tuple α p) (a : (K.X p).X q) :
    (((modeledColumnProjection e p t).f q) a).down =
      localCoordinates (intersection (P := AbsolutePair X) U t) q ((e.cell p q).hom a t) :=
  rfl

end ModelCoordinates

section ProductHomologyCoordinates

variable {R : Type v} [Ring R] {β : Type u}
  [HasLimitsOfShape (Discrete β) (ModuleCat.{max u v w} R)]
  [HasExactLimitsOfShape (Discrete β) (ModuleCat.{max u v w} R)]

set_option backward.isDefEq.respectTransparency false in
private def productHomologyEquiv {C : CochainComplex (ModuleCat.{max u v w} R) ℕ}
    (K : β → CochainComplex (ModuleCat.{max u v w} R) ℕ) (e : C ≅ ∏ᶜ K) (q : ℕ) :
    C.homology q ≃ ∀ i, (K i).homology q :=
  ((homologyMapIso e q ≪≫ (productHomologyIso K q).val ≪≫
    ModuleCat.piIsoPi.{v,u,max v w} (fun i => (K i).homology q)).toLinearEquiv).toEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem productHomologyEquiv_apply {C : CochainComplex (ModuleCat.{max u v w} R) ℕ}
    (K : β → CochainComplex (ModuleCat.{max u v w} R) ℕ) (e : C ≅ ∏ᶜ K) (q : ℕ)
    (x : C.homology q) (i : β) :
    productHomologyEquiv K e q x i = homologyMap (e.hom ≫ Pi.π K i) q x := by
  let I := (productHomologyIso K q).val
  have he := ModuleCat.piIsoPi_hom_ker_subtype.{v,u,max v w} (fun i => (K i).homology q) i
  have h : I.hom ≫ (ModuleCat.piIsoPi.{v,u,max v w} (fun i => (K i).homology q)).hom ≫
      ModuleCat.ofHom (LinearMap.proj i) = homologyMap (Pi.π K i) q := by
    rw [he]
    exact (productHomologyIso K q).property i
  rw [homologyMap_comp]
  exact congrArg (fun g => g (homologyMap e.hom q x)) h

end ProductHomologyCoordinates

section LocalCup

open Opposite
open Specs.Geo0702.Spin.ProjectiveGridOperator (Cycle)
open Geo0702.Spin.ProjectiveGridOperator (cochainComponent cochainComponent_coboundary
  cochainComponent_represents ofShiftedComponents ofShiftedComponents_f)

private def restrictCycle {X W : TopCat.{u}} (i : W ⟶ X) (j : ℕ)
    (b : Cycle X j) : Cycle W j :=
  cyclesMap ((P202Specs.CohomologyPairs.ordinaryCochainFunctor F₂ F₂).map i.op) (j : ℤ) b

private theorem restrictCycle_class {X W : TopCat.{u}} (i : W ⟶ X)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (j : ℕ)
    (b : Cycle X j)
    (hb : (ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) b = cupPower (μ.ring X) x j) :
    (ordinaryCochains F₂ F₂ W).homologyπ (j : ℤ) (restrictCycle i j b) =
      cupPower (μ.ring W) (hPullback F₂ i 1 x) j := by
  unfold restrictCycle
  rw [← P202.CupProduct.hPullback_homologyπ, hb]
  exact P202.Cohomology.RealProjectiveRing.cupPower_natural μ i x j

private def liftedSingular (X : TopCat.{u}) :=
  (liftCochains.{u,z}).obj (singularCochainComplex X)

set_option backward.isDefEq.respectTransparency false in
private def localComponent {X Y : TopCat.{u}} (f : X ⟶ Y) (j : ℕ) (b : Cycle X j) :
    (liftedSingular.{u,z} Y).extend (embeddingUp'Add (1 : ℕ) j) ⟶
      liftedSingular.{u,z} X :=
  ofShiftedComponents j
    (fun q => (liftModules.{u,z}).map
      (ModuleCat.ofHom (cochainComponent f q j (cocycleValue F₂ X j b))))
    (by
      intro q
      change (liftModules.{u,z}).map _ ≫ (liftModules.{u,z}).map _ =
        (liftModules.{u,z}).map _ ≫ (liftModules.{u,z}).map _
      have eq : ModuleCat.ofHom (cochainComponent f q j (cocycleValue F₂ X j b)) ≫
          (singularCochainComplex X).d (q+j) (q+1+j) =
          (singularCochainComplex Y).d q (q+1) ≫
            ModuleCat.ofHom (cochainComponent f (q+1) j (cocycleValue F₂ X j b)) := by
        apply ModuleCat.hom_ext
        ext a : 1
        have dvalue (n : ℕ) (hn : q+j+1 = n) (c : Cochain F₂ X (q+j)) :
            (singularCochainComplex X).d (q+j) n c =
              P202Specs.CupProduct.castCochain F₂ hn (delta F₂ X (q+j) c) := by
          subst n
          simp [singularCochainComplex]
        change (singularCochainComplex X).d (q+j) (q+1+j)
            (cochainComponent f q j (cocycleValue F₂ X j b) a) =
          cochainComponent f (q+1) j (cocycleValue F₂ X j b)
            ((singularCochainComplex Y).d q (q+1) a)
        rw [dvalue (q+1+j) (by omega)]
        simp only [singularCochainComplex, CochainComplex.of_d]
        rw [cochainComponent_coboundary f q j _ (P202.CupProduct.cocycleValue_delta F₂ X j b) a]
        have cancel {n n' : ℕ} (h : n = n') (c : Cochain F₂ X n) :
            P202Specs.CupProduct.castCochain F₂ h.symm
              (P202Specs.CupProduct.castCochain F₂ h c) = c := by
          subst n'
          rfl
        exact cancel _ _
      exact ((liftModules.{u,z}).map_comp _ _).symm.trans
        ((congrArg (liftModules.{u,z}).map eq).trans ((liftModules.{u,z}).map_comp _ _)))


end LocalCup

section SingularCycles

open Specs.Geo0702.Spin.ProjectiveGridOperator (Cycle)

private def singularCyclesIso (X : TopCat.{u}) (q : ℕ) :
    (singularCochainComplex X).cycles q ≅ Cycle X q :=
  ((singularCochainComplex X).extendCyclesIso embeddingUpNat (j := q) rfl).symm ≪≫
    cyclesMapIso (singularCochainExtendIso X).symm (q : ℤ)

set_option backward.isDefEq.respectTransparency false in
private theorem singularCyclesIso_class (X : TopCat.{u}) (q : ℕ) :
    (singularCyclesIso X q).hom ≫ (ordinaryCochains F₂ F₂ X).homologyπ (q : ℤ) =
      (singularCochainComplex X).homologyπ q ≫ (singularCochainHomologyIso X q).hom := by
  simp only [singularCyclesIso, singularCochainHomologyIso, Iso.trans_hom, Iso.symm_hom,
    cyclesMapIso_hom, Functor.mapIso_hom, homologyFunctor_map, Category.assoc,
    homologyπ_extendHomologyIso_inv_assoc]
  let K := singularCochainComplex X
  let e := singularCochainExtendIso X
  let j' : ℤ := q
  have h := homologyπ_naturality e.inv j'
  exact (congrArg (fun g => (K.extendCyclesIso embeddingUpNat (j := q) (j' := j') rfl).inv ≫ g) h).symm

set_option backward.isDefEq.respectTransparency false in
private theorem singularCyclesIso_value (X : TopCat.{u}) (q : ℕ)
    (a : (singularCochainComplex X).cycles q) :
    cocycleValue F₂ X q ((singularCyclesIso X q).hom a) =
      (singularCochainComplex X).iCycles q a := by
  let A := ordinaryCochains F₂ F₂ X
  let K := singularCochainComplex X
  let I := (P202Specs.CohomologyPairs.ordinaryCochainsEquiv F₂ F₂ X q).toModuleIso
  let J := K.extendXIso embeddingUpNat (i := q) rfl
  let e := singularCochainExtendIso X
  have he : e.hom.f (q : ℤ) = I.hom ≫ J.inv := rfl
  have hi : e.inv.f (q : ℤ) ≫ I.hom = J.hom := by
    have h := congrArg (fun g : K.extend embeddingUpNat ⟶ K.extend embeddingUpNat =>
      g.f (q : ℤ)) e.inv_hom_id
    change e.inv.f (q : ℤ) ≫ e.hom.f (q : ℤ) = 𝟙 _ at h
    apply (cancel_mono J.inv).mp
    have he' : e.inv.f (q : ℤ) ≫ (I.hom ≫ J.inv) = 𝟙 _ :=
      (congrArg (fun g => e.inv.f (q : ℤ) ≫ g) he.symm).trans h
    exact (Category.assoc _ _ _).trans (he'.trans J.hom_inv_id.symm)
  have hv :
      (singularCyclesIso X q).hom ≫ A.iCycles (q : ℤ) ≫ I.hom = K.iCycles q := by
    simp only [singularCyclesIso, Iso.trans_hom, Iso.symm_hom, cyclesMapIso_hom,
      Category.assoc]
    let V := K.extendCyclesIso embeddingUpNat (j := q) (j' := (q : ℤ)) rfl
    change V.inv ≫ cyclesMap e.inv (q : ℤ) ≫ A.iCycles (q : ℤ) ≫ I.hom = K.iCycles q
    rw [cyclesMap_i_assoc, hi, extendCyclesIso_inv_iCycles_assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun g => g a) hv

set_option backward.isDefEq.respectTransparency false in
private def liftedSingularCyclesIso (X : TopCat.{u}) (q : ℕ) :
    (liftedSingular.{u,z} X).cycles q ≅ (liftModules.{u,z}).obj (Cycle X q) :=
  ((singularCochainComplex X).sc q).mapCyclesIso (liftModules.{u,z}) ≪≫
    (liftModules.{u,z}).mapIso (singularCyclesIso X q)

set_option backward.isDefEq.respectTransparency false in
private def liftedSingularHomologyIso (X : TopCat.{u}) (q : ℕ) :
    (liftedSingular.{u,z} X).homology q ≅ (liftModules.{u,z}).obj
      (Geo0702.Cohomology.Spec.Absolute F₂ X (q : ℤ)) :=
  ((singularCochainComplex X).sc q).mapHomologyIso (liftModules.{u,z}) ≪≫
    (liftModules.{u,z}).mapIso (singularCochainHomologyIso X q)

end SingularCycles

section LiftedCycles

open Specs.Geo0702.Spin.ProjectiveGridOperator (Cycle)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedSingularCyclesIso_class (X : TopCat.{u}) (q : ℕ) :
    (liftedSingular.{u,z} X).homologyπ q ≫ (liftedSingularHomologyIso.{u,z} X q).hom =
      (liftedSingularCyclesIso.{u,z} X q).hom ≫
        (liftModules.{u,z}).map ((ordinaryCochains F₂ F₂ X).homologyπ (q : ℤ)) := by
  let S := (singularCochainComplex X).sc q
  let F := liftModules.{u,z}
  have hmap : (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
    let h := S.homologyData.left
    rw [h.mapCyclesIso_eq F, h.mapHomologyIso_eq F]
    simp only [Iso.trans_hom, Category.assoc, ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
      Functor.mapIso_hom, Iso.symm_hom]
    change (h.map F).cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv =
      (h.map F).cyclesIso.hom ≫ F.map h.cyclesIso.inv ≫ F.map S.homologyπ
    rw [← Functor.map_comp, ← Functor.map_comp, h.π_comp_homologyIso_inv]
  change (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom ≫
      F.map (singularCochainHomologyIso X q).hom =
    ((S.mapCyclesIso F).hom ≫ F.map (singularCyclesIso X q).hom) ≫
      F.map ((ordinaryCochains F₂ F₂ X).homologyπ (q : ℤ))
  rw [← Category.assoc, hmap]
  simp only [Category.assoc, ← Functor.map_comp, singularCyclesIso_class]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedSingularCyclesIso_value (X : TopCat.{u}) (q : ℕ)
    (a : (liftedSingular.{u,z} X).cycles q) :
    cocycleValue F₂ X q (((liftedSingularCyclesIso.{u,z} X q).hom a).down) =
      ((liftedSingular.{u,z} X).iCycles q a).down := by
  let S := (singularCochainComplex X).sc q
  let F := liftModules.{u,z}
  let b := ((S.mapCyclesIso F).hom a).down
  change cocycleValue F₂ X q ((singularCyclesIso X q).hom b) = _
  rw [singularCyclesIso_value]
  exact congrArg (fun g => (g a).down) (S.mapCyclesIso_hom_iCycles F)

end LiftedCycles

section Restriction

open Specs.Geo0702.Spin.ProjectiveGridOperator (Cycle ComponentModel Coordinates CoverGrid
  inverseImageCover shift front)
open Geo0702.Spin.ProjectiveGridOperator (cochainComponent ofShiftedComponents_f)
open Geo0702.CoverComplex.Spec (LocalSimplex simplexInclusion mapSimplex)
open P202Specs.SingularChains (Simplex)
open P202Specs.AlexanderWhitney (interval)

variable {X Y : TopCat.{u}} {α : Type z} [LinearOrder α] {f : X ⟶ Y}
  {U : OpenCover Y α}

private abbrev sourceIntersection (p : ℕ) (t : Tuple α p) :=
  intersection (P := AbsolutePair Y) U t

private abbrev targetIntersection (p : ℕ) (t : Tuple α p) :=
  intersection (P := AbsolutePair X) (inverseImageCover f U) t

private def intersectionMap (p : ℕ) (t : Tuple α p) :
    TopCat.of (targetIntersection (f := f) (U := U) p t) ⟶ TopCat.of (sourceIntersection (U := U) p t) :=
  TopCat.ofHom ⟨fun x => ⟨f x.1, Set.mem_iInter.mpr fun k => Set.mem_iInter.mp x.2 k⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private abbrev intersectionInclusion (p : ℕ) (t : Tuple α p) :
    TopCat.of (targetIntersection (f := f) (U := U) p t) ⟶ X :=
  TopCat.ofHom (ContinuousMap.subtypeVal _)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem component_restriction
    {K L : CoverGrid.{max u z}} (eY : Coordinates U K)
    (eX : Coordinates (inverseImageCover f U) L)
    (j : ℕ) (b : Cycle X j) (g : shift j K ⟶ L)
    (hg : ComponentModel eY eX j b g)
    (p : ℕ) (t : Tuple α p) :
    g.f p ≫ modeledColumnProjection eX p t =
      extendMap (modeledColumnProjection eY p t) (embeddingUp'Add (1 : ℕ) j) ≫
        localComponent.{u,z} (intersectionMap (f := f) (U := U) p t) j
          (restrictCycle (intersectionInclusion p t) j b) := by
  classical
  let rise := embeddingUp'Add (1 : ℕ) j
  ext n : 1
  by_cases hn : j ≤ n
  · obtain ⟨q, rfl⟩ : ∃ q, n = q+j := ⟨n-j, (Nat.sub_add_cancel hn).symm⟩
    let e := (K.X p).extendXIso rise (i := q) (i' := q+j) rfl
    -- Precompose both sides with the source coordinates and the extension isomorphism.
    have he : (extendMap (modeledColumnProjection eY p t) rise).f (q+j) =
        e.hom ≫ (modeledColumnProjection eY p t).f q ≫
          ((intersectionComplex U p t).extendXIso rise (i := q) (i' := q+j) rfl).inv :=
      extendMap_f _ _ rfl
    simp only [HomologicalComplex.comp_f]
    rw [he]
    have hLocal :
        (localComponent.{u,z} (intersectionMap (f := f) (U := U) p t) j
          (restrictCycle (intersectionInclusion p t) j b)).f (q+j) =
          ((intersectionComplex U p t).extendXIso rise (i := q) (i' := q+j) rfl).hom ≫
            (liftModules.{u,z}).map (ModuleCat.ofHom
              (cochainComponent (intersectionMap (f := f) (U := U) p t) q j
                (cocycleValue F₂ _ j (restrictCycle (intersectionInclusion p t) j b)))) := by
      unfold localComponent
      exact ofShiftedComponents_f _ _ _ _
    rw [hLocal]
    apply (cancel_epi e.inv).mp
    apply (cancel_epi (eY.cell p q).inv).mp
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    apply ModuleCat.hom_ext
    ext a : 1
    apply ULift.ext
    change (((modeledColumnProjection eX p t).f (q+j))
        ((g.f p).f (q+j) (e.inv ((eY.cell p q).inv a)))).down =
      cochainComponent (intersectionMap (f := f) (U := U) p t) q j
        (cocycleValue F₂ _ j (restrictCycle (intersectionInclusion p t) j b))
        (((modeledColumnProjection eY p t).f q) ((eY.cell p q).inv a)).down
    rw [modeledColumnProjection_apply, modeledColumnProjection_apply]
    have ha : (eY.cell p q).hom ((eY.cell p q).inv a) = a :=
      (eY.cell p q).toLinearEquiv.apply_symm_apply a
    rw [ha]
    apply (Finsupp.basisSingleOne : Module.Basis _ F₂ _).ext
    intro σ
    simp only [Finsupp.coe_basisSingleOne, localCoordinates_value]
    let s := simplexInclusion (AbsolutePair X) (targetIntersection (f := f) (U := U) p t) (q+j) σ
    have hσ := hg.2 p q a t s
    change _ = cochainComponent _ _ _ _ _ (Finsupp.single σ 1)
    change _ = cup F₂ _ q j (P202Specs.CupProduct.pullback F₂ _ q _) _ (Finsupp.single σ 1)
    rw [P202.CupProduct.cup_single, one_mul]
    unfold restrictCycle
    rw [P202.CupProduct.cocycleValue_pullback]
    simp only [P202Specs.CupProduct.pullback, LinearMap.lcomp_apply]
    let S := sourceIntersection (U := U) p t
    let f₀ := intersectionMap (f := f) (U := U) p t
    let i := intersectionInclusion (f := f) (U := U) p t
    let σ₀ := interval σ 0 q (by omega)
    let σ₁ := interval σ q j (by omega)
    have hfront : simplexInclusion (AbsolutePair Y) S q (mapSimplex f₀ σ₀) = front t s := by
      apply Subtype.ext
      rfl
    have hback : mapSimplex i σ₁ = interval s.val q j (by omega) := rfl
    have h₀ := congrArg (localCoordinates S q (a t))
      (P202.SingularChains.chainMap_single F₂ F₂ f₀ q σ₀ (1 : F₂))
    have h₁ := congrArg (cocycleValue F₂ X j b)
      (P202.SingularChains.chainMap_single F₂ F₂ i j σ₁ (1 : F₂))
    have h₀' := (h₀.trans (localCoordinates_value S q (a t) (mapSimplex f₀ σ₀))).trans
      (congrArg (a t).val hfront)
    have h₁' := h₁.trans (congrArg (fun τ => cocycleValue F₂ X j b (Finsupp.single τ 1)) hback)
    exact hσ.trans (congrArg₂ (· * ·) h₀' h₁').symm
  · exact ((K.X p).isZero_extend_X rise n (fun q h => by
      change q+j = n at h
      omega)).eq_of_src _ _

end Restriction

section LocalComponentClass

open Specs.Geo0702.Spin.ProjectiveGridOperator (Cycle)
open Geo0702.Spin.ProjectiveGridOperator (cochainComponent cochainComponent_represents ofShiftedComponents_f)

set_option backward.isDefEq.respectTransparency false in
private theorem localComponent_class {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (q j : ℕ) (b : Cycle X j)
    (a : ((liftedSingular.{u,z} Y).extend (embeddingUp'Add (1 : ℕ) j)).homology (q+j)) :
    (((liftedSingularHomologyIso.{u,z} X (q+j)).hom)
      (homologyMap (localComponent.{u,z} f j b) (q+j) a)).down =
      (μ.ring X).product q j
        (hPullback F₂ f q
          (((liftedSingularHomologyIso.{u,z} Y q).hom)
            (((liftedSingular.{u,z} Y).extendHomologyIso (embeddingUp'Add (1 : ℕ) j)
              (j := q) (j' := q+j) rfl).hom a)).down)
        ((ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) b) := by
  let K := liftedSingular.{u,z} Y
  let L := liftedSingular.{u,z} X
  let rise : (up ℕ).Embedding (up ℕ) := embeddingUp'Add (1 : ℕ) j
  let F := liftModules.{u,z}
  let g := localComponent.{u,z} f j b
  let e := K.extendCyclesIso rise (j := q) (j' := q+j) rfl
  let E := K.extendHomologyIso rise (j := q) (j' := q+j) rfl
  have hπ : Function.Surjective ((K.extend rise).homologyπ (q+j)) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨a₀, rfl⟩ := hπ a
  let a' : Cycle Y q := ((liftedSingularCyclesIso.{u,z} Y q).hom (e.hom a₀)).down
  let c₀ := cyclesMap g (q+j) a₀
  let c' : Cycle X (q+j) := ((liftedSingularCyclesIso.{u,z} X (q+j)).hom c₀).down
  have h₁ := congrArg (fun m => m a₀) (homologyπ_naturality g (q+j))
  have h₂ := congrArg (fun m => m a₀) (K.homologyπ_extendHomologyIso_hom rise (j := q) (j' := q+j) rfl)
  have h₃ := congrArg (fun m => (m (e.hom a₀)).down) (liftedSingularCyclesIso_class.{u,z} Y q)
  have h₄ := congrArg (fun m => (m c₀).down) (liftedSingularCyclesIso_class.{u,z} X (q+j))
  change homologyMap g (q+j) ((K.extend rise).homologyπ (q+j) a₀) = L.homologyπ (q+j) c₀ at h₁
  change E.hom ((K.extend rise).homologyπ (q+j) a₀) = K.homologyπ q (e.hom a₀) at h₂
  change (((liftedSingularHomologyIso.{u,z} Y q).hom) (K.homologyπ q (e.hom a₀))).down =
    (ordinaryCochains F₂ F₂ Y).homologyπ (q : ℤ) a' at h₃
  change (((liftedSingularHomologyIso.{u,z} X (q+j)).hom) (L.homologyπ (q+j) c₀)).down =
    (ordinaryCochains F₂ F₂ X).homologyπ ((q+j : ℕ) : ℤ) c' at h₄
  change (((liftedSingularHomologyIso.{u,z} X (q+j)).hom)
      (homologyMap g (q+j) ((K.extend rise).homologyπ (q+j) a₀))).down = _
  rw [h₁, h₄]
  change _ = (μ.ring X).product q j
    (hPullback F₂ f q (((liftedSingularHomologyIso.{u,z} Y q).hom)
      (E.hom ((K.extend rise).homologyπ (q+j) a₀))).down)
    ((ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) b)
  rw [h₂, h₃]
  obtain ⟨c, hc, hclass⟩ := cochainComponent_represents f μ q j a' b
  suffices c' = c by rw [this]; exact hclass
  apply P202.CupProduct.cocycleValue_injective F₂ X (q+j)
  rw [hc, liftedSingularCyclesIso_value, liftedSingularCyclesIso_value]
  have hg :
      g.f (q+j) = (K.extendXIso rise (i := q) rfl).hom ≫
        F.map (ModuleCat.ofHom (cochainComponent f q j (cocycleValue F₂ X j b))) := by
    dsimp only [g, localComponent]
    apply ofShiftedComponents_f
  have hv : (cyclesMap g (q+j)) ≫ L.iCycles (q+j) =
      e.hom ≫ K.iCycles q ≫
        F.map (ModuleCat.ofHom (cochainComponent f q j (cocycleValue F₂ X j b))) := by
    rw [cyclesMap_i, hg, extendCyclesIso_hom_iCycles_assoc]
  exact congrArg (fun m => (m a₀).down) hv

end LocalComponentClass

section ColumnHomologyCoordinates

open Specs.Geo0702.Spin.ProjectiveGridOperator (Coordinates CoverGrid shift)

variable {X : TopCat.{u}} {α : Type z} [LinearOrder α] {U : OpenCover X α}
  {K : CoverGrid.{max u z}}

private theorem moduleProductsExact : AB4StarOfSize.{w} (ModuleCat.{w} F₂) :=
  ⟨fun J => HasExactLimitsOfShape.domain_of_functor (Discrete J)
    (forget₂ (ModuleCat.{w} F₂) AddCommGrpCat.{w})⟩

local instance tupleLimits (p : ℕ) :
    HasLimitsOfShape (Discrete (Tuple α p)) (ModuleCat.{max u z} F₂) :=
  ModuleCat.hasLimitsOfShape

local instance tupleExact (p : ℕ) :
    HasExactLimitsOfShape (Discrete (Tuple α p)) (ModuleCat.{max u z} F₂) :=
  (@AB4StarOfSize_shrink.{z,u,max u z,max (u+1) (z+1)}
    (ModuleCat.{max u z} F₂) _ _ (moduleProductsExact.{max u z})).ofShape (Tuple α p)

private def columnCohomologyEquiv (e : Coordinates U K) (p k : ℕ) :
    (K.X p).homology k ≃ ∀ t : Tuple α p, H F₂ (TopCat.of (sourceIntersection (U := U) p t)) k :=
  (productHomologyEquiv (intersectionComplex U p) (modeledColumnProductIso e p) k).trans
    (Equiv.piCongrRight fun t =>
      (liftedSingularHomologyIso.{u,z} (TopCat.of (sourceIntersection (U := U) p t)) k).toLinearEquiv.toEquiv.trans
        Equiv.ulift)

set_option backward.isDefEq.respectTransparency false in
private theorem columnCohomologyEquiv_apply (e : Coordinates U K) (p k : ℕ)
    (a : (K.X p).homology k) (t : Tuple α p) :
    columnCohomologyEquiv e p k a t =
      (((liftedSingularHomologyIso.{u,z} (TopCat.of (sourceIntersection (U := U) p t)) k).hom)
        (homologyMap (modeledColumnProjection e p t) k a)).down := by
  change (((liftedSingularHomologyIso.{u,z} (TopCat.of (sourceIntersection (U := U) p t)) k).hom)
      (productHomologyEquiv (intersectionComplex U p) (modeledColumnProductIso e p) k a t)).down = _
  rw [productHomologyEquiv_apply, modeledColumnProductIso_projection]

private theorem negativeCohomology (X : TopCat.{u}) (n : ℤ) (h : n < 0) :
    Subsingleton (Geo0702.Cohomology.Spec.Absolute F₂ X n) :=
  ModuleCat.subsingleton_of_isZero ((P202.CohomologyPairs.negative F₂ F₂).1 X n h).2

private def shiftedColumnCohomologyEquivOfLE (e : Coordinates U K) (p j k : ℕ) (h : j ≤ k) :
    ((shift j K).X p).homology k ≃ ∀ t : Tuple α p,
      Coefficient (TopCat.of (sourceIntersection (U := U) p t)) k j :=
  let rise : (up ℕ).Embedding (up ℕ) := embeddingUp'Add (1 : ℕ) j
  (((K.X p).extendHomologyIso rise (j := k-j) (j' := k) (Nat.sub_add_cancel h)).toLinearEquiv.toEquiv.trans
    (columnCohomologyEquiv e p (k-j))).trans (Equiv.piCongrRight fun t =>
      Equiv.cast (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂
        (TopCat.of (sourceIntersection (U := U) p t)) d : Type u)) (by omega)))

private def shiftedColumnCohomologyEquivOfLT (e : Coordinates U K) (p j k : ℕ) (h : k < j) :
    ((shift j K).X p).homology k ≃ ∀ t : Tuple α p,
      Coefficient (TopCat.of (sourceIntersection (U := U) p t)) k j := by
  let rise : (up ℕ).Embedding (up ℕ) := embeddingUp'Add (1 : ℕ) j
  have hX : IsZero (((K.X p).extend rise).X k) :=
    (K.X p).isZero_extend_X rise k (fun q hq => by
      change q+j = k at hq
      omega)
  letI : Subsingleton (((shift j K).X p).homology k) :=
    ModuleCat.subsingleton_of_isZero ((((K.X p).extend rise).sc k).isZero_homology_of_isZero_X₂ hX)
  letI (t : Tuple α p) : Subsingleton (Coefficient (TopCat.of (sourceIntersection (U := U) p t)) k j) :=
    negativeCohomology _ _ (by omega)
  exact Equiv.ofBijective (fun _ => 0) ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun a => ⟨0, Subsingleton.elim _ _⟩⟩

private def shiftedColumnCohomologyEquiv (e : Coordinates U K) (p j k : ℕ) :
    ((shift j K).X p).homology k ≃ ∀ t : Tuple α p,
      Coefficient (TopCat.of (sourceIntersection (U := U) p t)) k j :=
  if h : j ≤ k then shiftedColumnCohomologyEquivOfLE e p j k h
  else shiftedColumnCohomologyEquivOfLT e p j k (Nat.lt_of_not_ge h)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem shiftedColumnCohomologyEquiv_apply (e : Coordinates U K) (p j q : ℕ)
    (a : ((shift j K).X p).homology (q+j)) (t : Tuple α p) :
    shiftedColumnCohomologyEquiv e p j (q+j) a t =
      cast (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂
        (TopCat.of (sourceIntersection (U := U) p t)) d : Type u)) (by omega : (q : ℤ) = (q+j : ℕ) - (j : ℤ)))
        (columnCohomologyEquiv e p q
          ((K.X p).extendHomologyIso (embeddingUp'Add (1 : ℕ) j) (j := q) (j' := q+j) rfl |>.hom a) t) := by
  have hj : j ≤ q+j := by omega
  have hEq : shiftedColumnCohomologyEquiv e p j (q+j) =
      shiftedColumnCohomologyEquivOfLE e p j (q+j) hj :=
    dite_eq_left hj
  rw [hEq]
  let I (d : ℤ) := (Geo0702.Cohomology.Spec.Absolute F₂
    (TopCat.of (sourceIntersection (U := U) p t)) d : Type u)
  have reduce (n : ℕ) (h : n+j = q+j) (h' : (n : ℤ) = (q+j : ℕ) - (j : ℤ)) :
      cast (congrArg I h') (columnCohomologyEquiv e p n
        ((K.X p).extendHomologyIso (embeddingUp'Add (1 : ℕ) j) h |>.hom a) t) =
      cast (congrArg I (by omega : (q : ℤ) = (q+j : ℕ) - (j : ℤ)))
        (columnCohomologyEquiv e p q
          ((K.X p).extendHomologyIso (embeddingUp'Add (1 : ℕ) j) (j := q) (j' := q+j) rfl |>.hom a) t) := by
    have hn : n = q := Nat.add_right_cancel h
    subst n
    rfl
  exact reduce (q+j-j) (by omega) (by omega)

end ColumnHomologyCoordinates

section CohomologyFormula

open Specs.Geo0702.Spin.ProjectiveGridOperator (Cycle ComponentModel Coordinates CoverGrid
  inverseImageCover shift)
open Geo0702.Spin.ProjectiveGridOperator (cochainComponent)

private theorem term_add {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (q j : ℕ) (a : H F₂ Y q) :
    term f μ x (q+j) j
      (cast (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u))
        (by omega : (q : ℤ) = (q+j : ℕ) - (j : ℤ))) a) =
      (μ.ring X).product q j (hPullback F₂ f q a) (cupPower (μ.ring X) x j) := by
  let A (d : ℤ) := (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u)
  unfold term
  rw [dite_eq_left (by omega : j ≤ q+j)]
  dsimp only
  rw [cast_cast]
  have reduce (n : ℕ) (h : n = q) (h' : n+j = q+j) (ha : (q : ℤ) = (n : ℤ)) :
      cast (congrArg (H F₂ X) h')
        ((μ.ring X).product n j (hPullback F₂ f n (cast (congrArg A ha) a))
          (cupPower (μ.ring X) x j)) =
      (μ.ring X).product q j (hPullback F₂ f q a) (cupPower (μ.ring X) x j) := by
    subst n
    rfl
  exact reduce (q+j-j) (by omega) (by omega) (by omega)

set_option backward.isDefEq.respectTransparency false in
private theorem component_homology_formula
    {X Y : TopCat.{u}} {α : Type z} [LinearOrder α] {f : X ⟶ Y} {U : OpenCover Y α}
    {K L : CoverGrid.{max u z}} (eY : Coordinates U K)
    (eX : Coordinates (inverseImageCover f U) L)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1)
    (j : ℕ) (b : Cycle X j)
    (hb : (ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) b = cupPower (μ.ring X) x j)
    (g : shift j K ⟶ L) (hg : ComponentModel eY eX j b g)
    (p k : ℕ) (t : Tuple α p) (a : ((shift j K).X p).homology k) :
    columnCohomologyEquiv eX p k (homologyMap (g.f p) k a) t =
      term (intersectionMap p t) μ (hPullback F₂ (intersectionInclusion p t) 1 x) k j
        (shiftedColumnCohomologyEquiv eY p j k a t) := by
  by_cases h : j ≤ k
  · obtain ⟨q, rfl⟩ : ∃ q, k = q+j := ⟨k-j, (Nat.sub_add_cancel h).symm⟩
    rw [shiftedColumnCohomologyEquiv_apply, term_add, columnCohomologyEquiv_apply,
      columnCohomologyEquiv_apply]
    let rise : (up ℕ).Embedding (up ℕ) := embeddingUp'Add (1 : ℕ) j
    let W := TopCat.of (targetIntersection (f := f) (U := U) p t)
    let V := TopCat.of (sourceIntersection (U := U) p t)
    let b' := restrictCycle (intersectionInclusion (f := f) (U := U) p t) j b
    let loc := localComponent.{u,z} (intersectionMap (f := f) (U := U) p t) j b'
    let pr := modeledColumnProjection eY p t
    let E := (K.X p).extendHomologyIso rise (j := q) (j' := q+j) rfl
    let E' := (liftedSingular.{u,z} V).extendHomologyIso rise (j := q) (j' := q+j) rfl
    let hV := liftedSingularHomologyIso.{u,z} V q
    let hW := liftedSingularHomologyIso.{u,z} W (q+j)
    have hcomp : homologyMap (g.f p) (q+j) ≫ homologyMap (modeledColumnProjection eX p t) (q+j) =
        homologyMap (extendMap pr rise) (q+j) ≫ homologyMap loc (q+j) := by
      rw [← homologyMap_comp, ← homologyMap_comp, component_restriction eY eX j b g hg p t]
    have he : E'.hom (homologyMap (extendMap pr rise) (q+j) a) =
        homologyMap pr q (E.hom a) :=
      congrArg (fun m => m a) (extendHomologyIso_hom_naturality pr rise (j := q) (j' := q+j) rfl)
    change (hW.hom ((homologyMap (g.f p) (q+j) ≫
        homologyMap (modeledColumnProjection eX p t) (q+j)) a)).down = _
    rw [hcomp]
    change (hW.hom (homologyMap loc (q+j) (homologyMap (extendMap pr rise) (q+j) a))).down = _
    rw [localComponent_class, he, restrictCycle_class _ μ x j b hb]
  · unfold term
    rw [dite_eq_right h]
    have hz := (K.X p).isZero_extend_X (embeddingUp'Add (1 : ℕ) j) k (fun q hq => by
      change q+j = k at hq
      omega)
    have hs := ModuleCat.subsingleton_of_isZero
      ((((shift j K).X p).sc k).isZero_homology_of_isZero_X₂ hz)
    rw [hs.elim a 0, map_zero, columnCohomologyEquiv_apply, map_zero, map_zero]
    rfl

end CohomologyFormula

section GoodIntersections

open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.Lines (dual liftTransitions FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)
open Specs.Geo0702.Spin.ProjectiveGridOperator (inverseImageCover)
open Geo0702.Augmentation.Spec (GoodCover)

variable {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] {ι : Type v}
  {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

private theorem formulaOnSubset (B : MetricBundle m ι E) {κ : Type (max u v)}
    (T : B.TautologicalPresentation κ) (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (S : Set Y) (hS : S.Nonempty → ContractibleSpace S)
    (μ : NaturalCohomologyRing.{0,u} F₂) (k : ℕ) :
    Function.Bijective (formula (TopCat.ofHom (restrictedProjection B S)) μ
      (hPullback F₂ (TopCat.ofHom (ContinuousMap.subtypeVal (B.projection ⁻¹' S))) 1 (w1 D))
      (m+1) k) := by
  by_cases h : S.Nonempty
  · letI := hS h
    exact formulaOnIntersection B T D hD S μ k
  · letI : IsEmpty S := ⟨fun s => h ⟨s.val,s.property⟩⟩
    letI : IsEmpty (B.projection ⁻¹' S : Set B.Space) :=
      ⟨fun s => h ⟨B.projection s.val,s.property⟩⟩
    have hcoeff (d : ℤ) : Subsingleton (Geo0702.Cohomology.Spec.Absolute F₂ (TopCat.of S) d) := by
      cases d with
      | ofNat q => exact emptyCohomology (TopCat.of S) q
      | negSucc q => exact negativeCohomology (TopCat.of S) (Int.negSucc q) (by omega)
    letI (j : Fin (m+1)) : Subsingleton (Coefficient (TopCat.of S) k j.val) := hcoeff _
    letI := emptyCohomology (TopCat.of (B.projection ⁻¹' S)) k
    exact ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨0, Subsingleton.elim _ c⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem formulaOnCoverIntersection (B : MetricBundle m ι E) {κ : Type (max u v)}
    (T : B.TautologicalPresentation κ) (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    {α : Type z} [LinearOrder α] (U : OpenCover (TopCat.of Y) α) (hU : GoodCover U)
    (μ : NaturalCohomologyRing.{0,u} F₂) (p k : ℕ) (t : Tuple α p) :
    Function.Bijective (formula (intersectionMap (f := projection B) (U := U) p t) μ
      (hPullback F₂ (intersectionInclusion (f := projection B) (U := U) p t) 1 (w1 D))
      (m+1) k) := by
  let S := sourceIntersection (U := U) p t
  have aux (W : Set B.Space) (hW : W = B.projection ⁻¹' S)
      (fW : TopCat.of W ⟶ TopCat.of S) (hf : ∀ x : W, (fW x).val = B.projection x.val) :
      Function.Bijective (formula fW μ
        (hPullback F₂ (TopCat.ofHom (ContinuousMap.subtypeVal W)) 1 (w1 D)) (m+1) k) := by
    subst W
    have he : fW = TopCat.ofHom (restrictedProjection B S) := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      exact Subtype.ext (hf x)
    rw [he]
    exact formulaOnSubset B T D hD S (hU p t) μ k
  exact aux _ (Geo0702.Spin.ProjectiveGridOperator.intersection_inverseImage (projection B) U p t)
    _ (fun _ => rfl)

end GoodIntersections

open Specs.Geo0702.Spin.ProjectiveGridOperator (Coordinates CoverGrid shift shiftSum)
open Specs.Geo0702.Spin.ProjectiveColumnComparison (projectiveColumnsQuasiIso_type)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem projectiveColumnsQuasiIso : projectiveColumnsQuasiIso_type.{u,v,z} := by
  intro Y _ _ _ ι E _ _ m _ B κ T D hD α _ U hU μ K L eY eX g hg p
  classical
  obtain ⟨b, hb, h, hh, rfl⟩ := hg
  rw [quasiIso_iff]
  intro k
  let f := projection B
  let x := Specs.Geo0702.Spin.OrientationClass.w1 D
  let V : Fin (m+1) → CoverGrid.{max u z} := fun j => shift j.val K
  letI : HasExactLimitsOfShape (Discrete (Fin (m+1))) (ModuleCat.{max u z} F₂) :=
    (@AB4StarOfSize_shrink.{0,max u z,max u z,max (u+1) (z+1)}
      (ModuleCat.{max u z} F₂) _ _ (moduleProductsExact.{max u z})).ofShape (Fin (m+1))
  let evalCol := HomologicalComplex.eval (CochainComplex (ModuleCat.{max u z} F₂) ℕ) (up ℕ) p
  let sourceIso := PreservesProduct.iso evalCol V
  let S := fun t : Tuple α p => TopCat.of (sourceIntersection (U := U) p t)
  let W := fun t : Tuple α p => TopCat.of (targetIntersection (f := f) (U := U) p t)
  let src :=
    ((productHomologyEquiv (fun j => (V j).X p) sourceIso k).trans
      (Equiv.piCongrRight fun j => shiftedColumnCohomologyEquiv eY p j.val k)).trans
      (Equiv.piComm fun (j : Fin (m+1)) (t : Tuple α p) => Coefficient (S t) k j.val)
  let tgt := columnCohomologyEquiv eX p k
  let localFormula (t : Tuple α p) :=
    formula (intersectionMap (f := f) (U := U) p t) μ
      (hPullback F₂ (intersectionInclusion (f := f) (U := U) p t) 1 x) (m+1) k
  let localEquiv := Equiv.piCongrRight fun t => Equiv.ofBijective (localFormula t)
    (formulaOnCoverIntersection B T D hD U hU μ p k t)
  let G := (∑ j : Fin (m+1), Pi.π V j ≫ h j)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hEq (a : ((shiftSum K (m+1)).X p).homology k) (t : Tuple α p) :
      tgt (homologyMap (G.f p) k a) t = localFormula t (src a t) := by
    have hsrc (j : Fin (m+1)) :
        src a t j = shiftedColumnCohomologyEquiv eY p j.val k
          (homologyMap ((Pi.π V j).f p) k a) t := by
      change shiftedColumnCohomologyEquiv eY p j.val k
        (productHomologyEquiv (fun j => (V j).X p) sourceIso k a j) t = _
      rw [productHomologyEquiv_apply]
      have hpr : sourceIso.hom ≫ Pi.π (fun j => (V j).X p) j = (Pi.π V j).f p :=
        piComparison_comp_π evalCol V j
      rw [hpr]
      rfl
    have hG : G.f p = ∑ j : Fin (m+1), (Pi.π V j).f p ≫ (h j).f p := by
      change (HomologicalComplex.eval _ (up ℕ) p).map G = _
      dsimp only [G]
      rw [Functor.map_sum]
      rfl
    have hgH : homologyMap (G.f p) k =
        ∑ j : Fin (m+1), homologyMap ((Pi.π V j).f p) k ≫ homologyMap ((h j).f p) k := by
      rw [hG]
      change (homologyFunctor _ (up ℕ) k).map _ = _
      rw [Functor.map_sum]
      simp only [homologyFunctor_map, homologyMap_comp]
    change columnCohomologyEquiv eX p k (homologyMap (G.f p) k a) t = _
    rw [columnCohomologyEquiv_apply, hgH]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      map_sum]
    change (ULift.moduleEquiv.toLinearMap : _ →ₗ[F₂] H F₂ (W t) k) (∑ j : Fin (m+1), _) = _
    rw [map_sum]
    unfold localFormula formula
    apply Finset.sum_congr rfl
    intro j _
    rw [hsrc, ← component_homology_formula eY eX μ x j.val (b j) (hb j) (h j) (hh j) p k t,
      columnCohomologyEquiv_apply]
    rfl
  have hh' : (fun a => homologyMap (G.f p) k a) = (src.trans (localEquiv.trans tgt.symm)) := by
    funext a
    apply tgt.injective
    funext t
    exact (hEq a t).trans (congrFun (tgt.apply_symm_apply (localEquiv (src a))).symm t)
  change Function.Bijective (fun a => homologyMap (G.f p) k a)
  rw [hh']
  exact Equiv.bijective _

end Geo0702.Spin.ProjectiveColumnComparison
