import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimpCochain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Chains
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.CategoryTheory.Idempotents.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian

noncomputable section
open CategoryTheory Opposite AlgebraicTopology DoldKan HomologicalComplex
open scoped Simplicial
open P202Specs.AlexanderWhitney P202Specs.CupProduct
namespace JointTopology.SimpCochain
universe u
set_option backward.isDefEq.respectTransparency false
variable {X Y : SSet.{u}} (A : X.Subcomplex)

theorem relativeCup : relativeCup_type.{u} := by
  intro X A p q a b h x hx
  unfold cup
  rcases h with ha | hb
  · rw [ha _ (A.map _ hx), zero_mul]
  · rw [hb _ (A.map _ hx), mul_zero]

theorem natural : natural_type.{u} := by
  intro X Y A B f hf
  let l (i : SimplexCategoryᵒᵖ) : rel B i →ₗ[ℚ] rel A i :=
    { toFun := fun a => ⟨a.val ∘ f.app i, fun x hx => a.property _ (hf i x hx)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let t : diagram A ⟶ diagram B :=
    { app := fun i => (ModuleCat.ofHom (l i)).op
      naturality := by
        intro i j g
        apply Quiver.Hom.unop_inj
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        funext x
        exact congrArg a.val (ConcreteCategory.congr_hom (f.naturality g) x) }
  refine ⟨(unopFunctor _ _).map ((alternatingFaceMapComplex _).map t).op, ?_⟩
  intro n a
  exact ⟨rfl, fun ha x hx => ha _ (SSet.degenerate_app_apply hx f)⟩

theorem faces : faces_type.{u} := by
  intro X A n a x
  let ev : ((diagram A) _⦋n+1⦌ ⟶ (diagram A) _⦋n⦌) →+ ℚ :=
    { toFun := fun f => (f.unop a : C A (n+1)).val x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (((alternatingFaceMapComplex _).obj (diagram A)).d (n+1) n) = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, map_sum]
  simp only [map_zsmul]
  rfl

def evalSingular (T : TopCat.{u}) (n : ℕ) : Cochain ℚ T n ≃ₗ[ℚ] absC T n :=
  (Finsupp.llift ℚ ℚ ℚ _).symm.trans
    { toFun := fun a => ⟨a, by intro x hx; cases hx⟩
      invFun := fun a => a.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem singular : singular_type.{u} := by
  intro T
  refine ⟨evalSingular T, fun _ _ _ => rfl, ?_, ?_⟩
  · intro n a
    apply Subtype.ext
    funext x
    rw [faces (X := TopCat.toSSet.obj T) ⊥ n (evalSingular T n a) x]
    change a (P202Specs.SingularChains.boundary ℚ ℚ T n (Finsupp.single x 1)) = _
    rw [Singular.boundary_single ℚ ℚ T n x 1, map_sum]
    simp only [map_zsmul]
    rfl
  · intro p q a b
    funext x
    change P202Specs.CupProduct.cup ℚ T p q a b (Finsupp.single x 1) = _
    simp only [P202Specs.CupProduct.cup, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    rfl

abbrev proj : complex A ⟶ complex A :=
  (unopFunctor _ _).map (PInfty (X := diagram A)).op

private def point {n : ℕ} (a : C A n) :
    (diagram A) _⦋n⦌ ⟶ op (ModuleCat.of ℚ (ULift.{u} ℚ)) :=
  (ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ (C A n) a).comp
    ULift.moduleEquiv.toLinearMap)).op

private lemma point_normal {n : ℕ} (a : C A n) :
    DegeneraciesVanish (X := diagram A) (n := n) (point A a) ↔ Normal A a := by
  cases n with
  | zero => simp [Normal]
  | succ n =>
    rw [degeneraciesVanish_succ_iff]
    constructor
    · intro h x hx
      rw [SSet.degenerate_eq_iUnion_range_σ] at hx
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      have e := ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop (h i))
        (ULift.up (1 : ℚ))
      change reindex A (SimplexCategory.σ i).op ((1 : ℚ) • a) = 0 at e
      rw [one_smul] at e
      exact congrArg (fun z : C A n => z.val y) e
    · intro h i
      apply Quiver.Hom.unop_inj
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      apply Subtype.ext
      funext y
      change r.down • a.val (X.σ i y) = 0
      rw [h _ (X.σ_mem_degenerate i y), smul_zero]

lemma fixed_iff {n : ℕ} (a : C A n) :
    (proj A).f n a = a ↔ Normal A a := by
  rw [← point_normal, degeneraciesVanish_iff_QInfty_f_comp]
  have h := PInfty_f_add_QInfty_f (X := diagram A) n =≫ point A a
  rw [Preadditive.add_comp, Category.id_comp] at h
  constructor
  · intro ha
    have hp : (PInfty (X := diagram A)).f n ≫ point A a = point A a := by
      apply Quiver.Hom.unop_inj
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change ((proj A).f n).hom (r.down • a) = r.down • a
      rw [map_smul]
      exact congrArg (r.down • ·) ha
    rw [hp] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  · intro hq
    rw [hq, add_zero] at h
    have e := ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h) (ULift.up (1 : ℚ))
    change (proj A).f n ((1 : ℚ) • a) = (1 : ℚ) • a at e
    rwa [one_smul] at e

theorem normalization : normalization_type.{u} := by
  intro X A
  have hp : proj A ≫ proj A = proj A := by
    unfold proj
    rw [← Functor.map_comp, ← op_comp, PInfty_idem]
  obtain ⟨N, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split _ _ hp
  have ht : Homotopy (r ≫ i) (𝟙 _) := by
    rw [hr]
    exact (homotopyPInftyToId (X := diagram A)).unop
  have left (n : ℕ) (b : N.X n) : r.f n (i.f n b) = b :=
    ConcreteCategory.congr_hom (congrArg (fun g : N ⟶ N => g.f n) hi) b
  refine ⟨N, ⟨i, r, Homotopy.ofEq hi, ht⟩, fun n => Function.LeftInverse.injective (left n), ?_⟩
  intro n a
  change (∃ b, i.f n b = a) ↔ _
  rw [← fixed_iff, ← hr, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  constructor
  · rintro ⟨b, rfl⟩
    rw [left]
  · exact fun h => ⟨_, h⟩

/-- Pullback restricts uniquely to the normalized summands. This works for
any choices of splittings of the normalization projectors. -/
lemma restrictNormalized (B : Y.Subcomplex)
    {NA NB : CochainComplex (ModuleCat.{u} ℚ) ℕ}
    (i : NA ⟶ complex A) (r : complex A ⟶ NA)
    (j : NB ⟶ complex B) (s : complex B ⟶ NB)
    (hi : i ≫ r = 𝟙 _) (hr : r ≫ i = proj A)
    (hj : j ≫ s = 𝟙 _) (hs : s ≫ j = proj B)
    (g : complex B ⟶ complex A)
    (hg : ∀ n (a : C B n), Normal B a → Normal A (g.f n a)) :
    ∃! k : NB ⟶ NA, k ≫ i = j ≫ g := by
  refine ⟨j ≫ g ≫ r, ?_, ?_⟩
  · change (j ≫ g ≫ r) ≫ i = j ≫ g
    rw [Category.assoc, Category.assoc, hr]
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change (proj A).f n (g.f n (j.f n b)) = g.f n (j.f n b)
    apply (fixed_iff A _).mpr
    apply hg
    apply (fixed_iff B _).mp
    have h : j ≫ proj B = j := by rw [← hs, ← Category.assoc, hj, Category.id_comp]
    exact ConcreteCategory.congr_hom (congrArg (fun f : NB ⟶ complex B => f.f n) h) b
  · intro k hk
    rw [← Category.assoc, ← hk, Category.assoc, hi, Category.comp_id]

lemma evalSingular_pull {T U : TopCat.{u}} (f : T ⟶ U) (n : ℕ) (a : Cochain ℚ U n) :
    (evalSingular T n (pullback ℚ f n a)).val =
      (evalSingular U n a).val ∘ (TopCat.toSSet.map f).app (op ⦋n⦌) := by
  funext x
  change a (((P202Specs.SingularChains.chainMap ℚ ℚ f).f n).hom (Finsupp.single x 1)) = _
  rw [P202.SingularChains.chainMap_single]
  rfl

open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs in
lemma evalSingular_relative (P : Pair.{u}) (n : ℕ) (a : Cochain ℚ P.space n) :
    a ∈ vanishingCochains ℚ ℚ P n ↔
    (evalSingular P.space n a).val ∈
      rel (SSet.Subcomplex.range (TopCat.toSSet.map P.inclusion)) (op ⦋n⦌) := by
  change pullback ℚ P.inclusion n a = 0 ↔ _
  rw [← (evalSingular P.sub n).injective.eq_iff, map_zero, Subtype.ext_iff,
    evalSingular_pull]
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := hx
    exact congrFun h y
  · intro h
    funext y
    exact h _ ⟨y, rfl⟩

end JointTopology.SimpCochain
