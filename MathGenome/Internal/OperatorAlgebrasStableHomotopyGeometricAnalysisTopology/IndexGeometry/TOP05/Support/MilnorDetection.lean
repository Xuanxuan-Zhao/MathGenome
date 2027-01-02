import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SteenrodBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorDetection
open MilnorSpec UniversalHomologySpec ModOperationsSpec SteenrodBasisSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ}
def CoordinatesOnWords (a : Words E S p) : Prop :=
  ∀ j, ∃ (c : (S (j : ℕ) ⟶ S j ⊗ E) ≃+ ZMod p)
    (d : HH E S j ≃+ (StableWord p j → ZMod p)),
    c ((ρ_ (S j)).inv ≫ S j ◁ MonObj.one) = 1 ∧
    ∀ x v, d x v = c (x ≫ evalMap E (a j v))
end
namespace Diagonal
open RightBasisSpec BraidedCategory
set_option linter.unusedSectionVars false
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  {p : ℕ} {Y : C} {n : ℤ}

lemma external_span (hk : Kunneth E S E)
    (H : AddSubgroup (S n ⟶ (E ⊗ E) ⊗ Y))
    (h : ∀ j x y, external E S E Y n j x y ∈ H)
    (z : S n ⟶ (E ⊗ E) ⊗ Y) : z ∈ H := by
  obtain ⟨hb,hu⟩ := hk.1 Y n
  let q := QuotientAddGroup.mk' H
  have a : q = 0 := (hu _ (fun j x => q.comp (external E S E Y n j x)) (by
    constructor
    · intro j x x'
      simp only [hb.1,AddMonoidHom.comp_add]
    · intro j k x b y
      exact congrArg q (hb.2 j k x b y))).unique
        (fun _ _ _ => rfl) (by
          intro j x y
          exact (QuotientAddGroup.eq_zero_iff _ |>.mpr (h j x y)).symm)
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun a z)

variable [∀ Z : C, (tensorRight Z).Additive]

def project (a : Words E S p) (j : ℕ) (v : StableWord p j) (Y : C) :
    (E ⊗ E) ⊗ Y ⟶ (S j ⊗ E) ⊗ Y := RightBasisSpec.extend E (a j v) ▷ Y

lemma reconstruct [Fact p.Prime] (a : Words E S p) (ha : CoordinatesOnWords a)
    (j : ℕ) [Fintype (StableWord p j)] :
    ∃ b : StableWord p j → HH E S j, ∀ x : HH E S j,
      ∑ v, (x ≫ RightBasisSpec.extend E (a j v)) ≫ RightBasisSpec.extend E (b v) = x := by
  classical
  obtain ⟨c,d,hc,hd⟩ := ha j
  let b := fun v => d.symm (Pi.single v 1) ≫ (β_ E E).hom
  refine ⟨b,fun x => ?_⟩
  let x' := x ≫ (β_ E E).hom
  have flip : x' ≫ (β_ E E).hom = x := by simp [x']
  have coeff (v : StableWord p j) :
      (x ≫ RightBasisSpec.extend E (a j v)) ≫ RightBasisSpec.extend E (b v) =
        (d x' v).val • b v := by
    have e : x ≫ RightBasisSpec.extend E (a j v) =
        (d x' v).val • ((ρ_ (S (j : ℤ))).inv ≫ S j ◁ MonObj.one) := by
      apply c.injective
      rw [map_nsmul,hc,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,hd,evalMap,
        ← Category.assoc,flip]
    rw [e,Preadditive.nsmul_comp,Category.assoc,RightBasis.onGenerator]
  simp_rw [coeff]
  have h : ∑ v, (d x' v).val • d.symm (Pi.single v 1) = x' := by
    apply d.injective
    ext w
    simp only [map_sum,map_nsmul,AddEquiv.apply_symm_apply,Finset.sum_apply,Pi.smul_apply]
    simp [Pi.single_apply,nsmul_eq_mul]
  simp only [b,← Preadditive.nsmul_comp,← Preadditive.sum_comp,h,flip]

lemma external_sum {I : Type} (s : Finset I) {j : ℤ} (x : I → (S j ⟶ E ⊗ E))
    (y : S n ⟶ (S j ⊗ E) ⊗ Y) :
    external E S E Y n j (∑ v ∈ s, x v) y =
      ∑ v ∈ s, external E S E Y n j (x v) y := by
  let f : (S j ⟶ E ⊗ E) →+ (S n ⟶ (E ⊗ E) ⊗ Y) :=
    { toFun := fun t => external E S E Y n j t y
      map_zero' := by
        have h := DFunLike.congr_fun ((RightBasis.balanced S E E Y n).1 j 0 0) y
        rw [zero_add,AddMonoidHom.add_apply] at h
        exact (add_left_cancel (h.symm.trans (add_zero _).symm))
      map_add' := fun t u => DFunLike.congr_fun ((RightBasis.balanced S E E Y n).1 j t u) y }
  exact map_sum f x s

lemma recover [Fact p.Prime] (hd : Duality E S (field.{0} p))
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ E ⊗ E))
    (a : Words E S p) (ha : CoordinatesOnWords a)
    (fin : ∀ j, Finite (StableWord p j))
    (z : S n ⟶ (E ⊗ E) ⊗ Y)
    (hz : ∀ j v, z ≫ project a j v Y = 0) : z = 0 := by
  classical
  let := fun j => Fintype.ofFinite (StableWord p j)
  choose b hb using reconstruct a ha
  let r (j : ℕ) := ∑ v, project a j v Y ≫ RightBasisSpec.extend E (b j v) ▷ Y
  let R (N : ℕ) := ∑ j ∈ Finset.range N, r j
  let H : AddSubgroup (S n ⟶ (E ⊗ E) ⊗ Y) :=
    { carrier := {w | ∃ k : ℕ, ∀ N ≥ k, w ≫ R N = w}
      zero_mem' := ⟨0,fun _ _ => Limits.zero_comp⟩
      add_mem' := by
        rintro x y ⟨k,h⟩ ⟨l,g⟩
        exact ⟨max k l,fun N hn => by rw [Preadditive.add_comp,h N (by omega),g N (by omega)]⟩
      neg_mem' := by
        rintro x ⟨k,h⟩
        exact ⟨k,fun N hn => by rw [Preadditive.neg_comp,h N hn]⟩ }
  have mem (j : ℤ) (x : S j ⟶ E ⊗ E) (y : S n ⟶ (S j ⊗ E) ⊗ Y) :
      external E S E Y n j x y ∈ H := by
    by_cases hj : j < 0
    · let := neg j hj
      have q := ((hd.1 E).1 Y n).1.1 j x x
      rw [Subsingleton.elim (x+x) x] at q
      rw [show external E S E Y n j x = 0 from add_left_cancel (q.symm.trans (add_zero _).symm)]
      exact H.zero_mem
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
    refine ⟨i+1,fun N hn => ?_⟩
    have step (k : ℕ) : external E S E Y n i x y ≫ r k =
        external E S E Y n i
          (∑ v, (x ≫ RightBasisSpec.extend E (a k v)) ≫ RightBasisSpec.extend E (b k v)) y := by
      rw [external_sum]
      unfold r
      rw [Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro v _
      change (y ≫ RightBasisSpec.extend E x ▷ Y) ≫ _ = y ≫ _ ▷ Y
      rw [RightBasis.assoc,RightBasis.assoc]
      simp only [project,comp_whiskerRight,Category.assoc]
    unfold R
    rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hn),step,hb]
    intro k _ hki
    have aux (v : StableWord p k) : x ≫ RightBasisSpec.extend E (a k v) = 0 :=
      (hd.2 k).choose_spec.1 i (by omega) |>.elim _ _
    unfold r
    rw [Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro v _
    change (y ≫ RightBasisSpec.extend E x ▷ Y) ≫ _ = _
    have e : RightBasisSpec.extend E (0 : S i ⟶ S k ⊗ E) = 0 := by
      unfold RightBasisSpec.extend
      rw [show (0 : S i ⟶ S k ⊗ E) ▷ E = 0 from (tensorRight E).map_zero _ _,Limits.zero_comp]
    rw [project,Category.assoc,← comp_whiskerRight_assoc,← RightBasis.assoc,aux,e,
      show (0 : S i ⊗ E ⟶ S k ⊗ E) ▷ Y = 0 from (tensorRight Y).map_zero _ _,
      Limits.zero_comp,Limits.comp_zero]
  obtain ⟨k,h⟩ := external_span (hd.1 E) H mem z
  exact (h k le_rfl).symm.trans (by
    simp only [R,r,Preadditive.comp_sum,← Category.assoc,hz,Limits.zero_comp,Finset.sum_const_zero])

variable [∀ Z : C, (tensorLeft Z).Additive]

lemma detect [Fact p.Prime] (hd : Duality E S (field.{0} p))
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ E ⊗ E))
    (a : Words E S p) (ha : CoordinatesOnWords a)
    (fin : ∀ j, Finite (StableWord p j))
    (x y : S n ⟶ E ⊗ E ⊗ E)
    (h : ∀ j v, x ≫ E ◁ evalMap E (a j v) = y ≫ E ◁ evalMap E (a j v)) : x = y := by
  let r := (β_ E (E ⊗ E)).hom ≫ (β_ E E).hom ▷ E
  rw [← cancel_mono r,← sub_eq_zero]
  apply recover hd neg a ha fin
  intro j v
  have e : r ≫ project a j v E = E ◁ evalMap E (a j v) ≫ (β_ _ _).hom := by
    unfold r
    rw [project,Category.assoc,← comp_whiskerRight,← braiding_naturality_right]
    rfl
  rw [Preadditive.sub_comp,Category.assoc x r,Category.assoc y r,e,← Category.assoc,
    ← Category.assoc,h,sub_self]

open ModOperations.Coefficients

lemma residual (u : S 0 ≅ 𝟙_ C) (m : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ E ⊗ E))
    (a : Words E S p) (ha : CoordinatesOnWords a)
    (n j : ℕ) (x y : S n ⟶ S j ⊗ E ⊗ E)
    (h : ∀ i, i+j = n → ∀ v, x ≫ S j ◁ evalMap E (a i v) =
      y ≫ S j ◁ evalMap E (a i v)) : x = y := by
  let b := (m (-(j : ℤ)) j).some ≪≫ eqToIso (congrArg S (neg_add_cancel _)) ≪≫ u
  let d := (m j (-(j : ℤ))).some ≪≫ eqToIso (congrArg S (add_neg_cancel _)) ≪≫ u
  let F := CategoryTheory.Equivalence.mk _ _ (tensorCancel b).symm (tensorCancel d)
  let t := (m j ((n : ℤ)-j)).some ≪≫ eqToIso (congrArg S (show (j : ℤ)+(n-j) = n by omega))
  let f := F.fullyFaithfulFunctor
  let X := f.preimage (t.hom ≫ x)
  let Y := f.preimage (t.hom ≫ y)
  have eq : X = Y := by
    by_cases hn : (n : ℤ)-j < 0
    · exact (neg _ hn).elim _ _
    obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
    have test (v : StableWord p i) : X ≫ evalMap E (a i v) = Y ≫ evalMap E (a i v) := by
      apply f.map_injective
      rw [Functor.map_comp,Functor.map_comp]
      unfold X Y
      rw [f.map_preimage,f.map_preimage,Category.assoc,Category.assoc]
      exact congrArg (fun z => t.hom ≫ z) (h i (by omega) v)
    clear_value X Y
    generalize (n : ℤ)-j = k at X Y test hi
    subst k
    obtain ⟨c,g,_,hg⟩ := ha i
    apply g.injective
    funext v
    rw [hg,hg,test]
  apply (cancel_epi t.hom).mp
  exact f.homEquiv.symm.injective eq

end Diagonal

theorem detection : MilnorDetectionSpec.detection := by
  intro C _ _ _ _ E _ S p _ _ _ hd u m neg a ha fin n x y h
  apply Diagonal.detect hd neg a ha fin
  intro j w
  rw [← cancel_mono (α_ E (S j) E).inv,← cancel_mono ((β_ E (S j)).hom ▷ E),
    ← cancel_mono (α_ (S j) E E).hom]
  apply Diagonal.residual u.some m neg a ha n j
  intro i hi v
  rw [← cancel_mono (α_ (S j) (S i) E).inv]
  simpa only [contract,Category.assoc] using h i j hi v w

section
open BraidedCategory RightBasisSpec
open scoped MonObj
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] [IsCommMonObj E]
  {T U X Y : C}
set_option linter.unusedSectionVars false

lemma linear (b : X ⟶ T ⊗ E) :
    μ[E] ▷ X ≫ evalMap E b =
      (α_ E E X).hom ≫ E ◁ evalMap E b ≫ evalMap E (𝟙 (T ⊗ E)) := by
  unfold evalMap
  rw [braiding_naturality_left_assoc,braiding_naturality_right_assoc,
    comp_whiskerRight,Category.assoc]
  have e := RightBasis.assoc (𝟙 (X ⊗ E)) b
  rw [Category.id_comp] at e
  have r : RightBasisSpec.extend E b ▷ E ≫ RightBasisSpec.extend E (𝟙 (T ⊗ E)) =
      RightBasisSpec.extend E (𝟙 (X ⊗ E)) ≫ RightBasisSpec.extend E b := by
    rw [← e]
    simp only [RightBasisSpec.extend,id_whiskerRight,Category.id_comp]
  rw [r]
  have q : μ[E] ▷ X ≫ evalMap E b = (β_ E E).hom ▷ X ≫ μ[E] ▷ X ≫ evalMap E b := by
    rw [← comp_whiskerRight_assoc,IsCommMonObj.mul_comm]
  rw [evalMap,braiding_naturality_left_assoc] at q
  simp only [RightBasisSpec.extend,id_whiskerRight,Category.id_comp,Category.assoc,
    braiding_tensor_left_hom,braiding_tensor_right_hom,Iso.hom_inv_id_assoc,
    ] at q ⊢
  exact q

lemma action (T : C) :
    evalMap E (𝟙 (T ⊗ E)) =
      (α_ E T E).inv ≫ (β_ E T).hom ▷ E ≫ (α_ T E E).hom ≫ T ◁ μ[E] := by
  simp only [evalMap,RightBasisSpec.extend,id_whiskerRight,Category.id_comp,
    braiding_tensor_right_hom,Category.assoc,Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp,IsCommMonObj.mul_comm]

def slide (A T Z : C) :=
  (α_ A T Z).inv ≫ (β_ A T).hom ▷ Z ≫ (α_ T A Z).hom

@[reassoc] lemma through (b : X ⟶ T ⊗ E) :
    (α_ (E ⊗ E) E X).inv ≫ RightBasisSpec.extend E (𝟙 (E ⊗ E)) ▷ X ≫
      (α_ E E X).hom ≫ E ◁ evalMap E b ≫ slide E T E =
    (E ⊗ E) ◁ evalMap E b ≫ slide (E ⊗ E) T E ≫ T ◁ RightBasisSpec.extend E (𝟙 (E ⊗ E)) := by
  have h : (α_ (E ⊗ E) E X).inv ≫ RightBasisSpec.extend E (𝟙 (E ⊗ E)) ▷ X ≫
      (α_ E E X).hom =
      (α_ E E (E ⊗ X)).hom ≫ E ◁ (α_ E E X).inv ≫ E ◁ (μ[E] ▷ X) := by
    simp only [RightBasisSpec.extend,id_whiskerRight,Category.id_comp]
    monoidal
  rw [← Category.assoc _ _ (E ◁ evalMap E b ≫ _),← Category.assoc,h,Category.assoc,Category.assoc,
    ← whiskerLeft_comp_assoc _ (μ[E] ▷ X),linear,action]
  simp only [whiskerLeft_comp,Category.assoc]
  rw [slide,associator_inv_naturality_right_assoc,whisker_exchange_assoc,associator_naturality_right]
  simp only [slide,RightBasisSpec.extend,id_whiskerRight,Category.id_comp,
    braiding_tensor_left_hom]
  monoidal

def gen (T E : C) [MonObj E] := (ρ_ T).inv ≫ T ◁ (MonObj.one (X := E))

lemma gen_span {p : ℕ} (c : (T ⟶ T ⊗ E) ≃+ ZMod p) (x : T ⟶ T ⊗ E) :
    ∃ n : ℤ, x = n • gen T E := by
  let z := c.symm 1
  have span (t : T ⟶ T ⊗ E) : ∃ n : ℤ, t = n • z := by
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective (c t)
    exact ⟨n,c.injective (by simp [z,zsmul_eq_mul,hn])⟩
  obtain ⟨n,hn⟩ := span (gen T E)
  obtain ⟨k,hk⟩ := span (z ≫ RightBasisSpec.extend E z)
  obtain ⟨l,hl⟩ := span x
  have e : z = k • gen T E := by
    calc
      _ = gen T E ≫ RightBasisSpec.extend E z := by rw [gen,Category.assoc,RightBasis.onGenerator]
      _ = _ := by rw [hn,Preadditive.zsmul_comp,hk,smul_comm]
  exact ⟨l*k,by rw [hl,e,mul_smul]⟩

lemma gen_slide (x : X ⟶ E ⊗ E) (T : C) :
    (x ⊗ₘ gen T E) ≫ slide (E ⊗ E) T E ≫ T ◁ RightBasisSpec.extend E (𝟙 (E ⊗ E)) =
    (β_ X T).hom ≫ T ◁ x := by
  have h : (x ⊗ₘ gen T E) ≫ slide (E ⊗ E) T E =
      x ▷ T ≫ (β_ (E ⊗ E) T).hom ≫ T ◁ gen (E ⊗ E) E := by
    unfold slide gen
    rw [MonoidalCategory.tensorHom_def,whiskerLeft_comp,Category.assoc,Category.assoc,
      associator_inv_naturality_right_assoc,whisker_exchange_assoc]
    monoidal
  rw [← Category.assoc,h,Category.assoc,Category.assoc,← whiskerLeft_comp,
    gen,Category.assoc,RightBasis.onGenerator,whiskerLeft_id,Category.comp_id,
    braiding_naturality_left]

variable [∀ Z : C, (tensorLeft Z).Additive]

def pair (x : X ⟶ E ⊗ E) (y : Y ⟶ E ⊗ E) :=
  (x ⊗ₘ y) ≫ (α_ (E ⊗ E) E E).inv ≫ RightBasisSpec.extend E (𝟙 (E ⊗ E)) ▷ E ≫
    (α_ E E E).hom

lemma factor (x : X ⟶ E ⊗ E) (y : Y ⟶ E ⊗ E) (a : E ⟶ U ⊗ E) (b : E ⟶ T ⊗ E) :
    pair x y ≫ contract E a b =
      (x ⊗ₘ (y ≫ evalMap E b)) ≫ slide (E ⊗ E) T E ≫
        T ◁ RightBasisSpec.extend E (𝟙 (E ⊗ E)) ≫ T ◁ evalMap E a ≫ (α_ T U E).inv := by
  have h : contract E a b = E ◁ evalMap E b ≫ slide E T E ≫ T ◁ evalMap E a ≫ (α_ T U E).inv := by
    simp only [contract,slide,Category.assoc]
  simp only [pair,h,Category.assoc,through_assoc]
  simp only [MonoidalCategory.tensorHom_def,whiskerLeft_comp,Category.assoc]

lemma factor_scalar (x : X ⟶ E ⊗ E) (y : T ⟶ E ⊗ E) (a : E ⟶ U ⊗ E) (b : E ⟶ T ⊗ E)
    (r : ℤ) (hr : y ≫ evalMap E b = r • gen T E) :
    pair x y ≫ contract E a b =
      r • ((β_ X T).hom ≫ T ◁ (x ≫ evalMap E a) ≫ (α_ T U E).inv) := by
  have e : (x ⊗ₘ (r • gen T E)) = r • (x ⊗ₘ gen T E) := by
    rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,
      ← Preadditive.comp_zsmul]
    exact congrArg (fun z => x ▷ T ≫ z) ((tensorLeft (E ⊗ E)).map_zsmul (f := gen T E) (r := r))
  rw [factor,hr,e,Preadditive.zsmul_comp,← Category.assoc _ _ (T ◁ evalMap E a ≫ _),
    ← Category.assoc,gen_slide,whiskerLeft_comp,Category.assoc,Category.assoc]

lemma gen_shift (T U E : C) [MonObj E] :
    T ◁ gen U E ≫ (α_ T U E).inv = gen (T ⊗ U) E := by
  unfold gen
  monoidal

lemma scalar {p : ℕ} [Fact p.Prime] (c : (T ⟶ T ⊗ E) ≃+ ZMod p)
    (hc : c (gen T E) = 1) (z : T ⟶ T ⊗ E) : z = (c z).val • gen T E := by
  apply c.injective
  rw [map_nsmul,hc,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

end

theorem matching : MilnorDetectionSpec.matching := by
  intro C _ _ _ _ E _ _ S p _ _ _ a m i j n x y e v w c d hc hd
  subst n
  let r := (c (x ≫ evalMap E (a i v))).val
  let s := (d (y ≫ evalMap E (a j w))).val
  have hy : y ≫ evalMap E (a j w) = (s : ℤ) • gen (S j) E := by
    rw [natCast_zsmul]
    exact scalar d hd _
  have hx : S j ◁ (x ≫ evalMap E (a i v)) = r • (S j ◁ gen (S i) E) := by
    exact (congrArg (fun z => S j ◁ z) (scalar c hc _)).trans
      ((tensorLeft (S j)).map_nsmul (f := gen (S i) E) (n := r))
  change ((m i j).hom ≫ pair x y) ≫ _ =
    (r*s) • ((m i j).hom ≫ (β_ (S i) (S j)).hom ≫ gen (S j ⊗ S i) E)
  rw [Category.assoc,factor_scalar x y _ _ _ hy,natCast_zsmul,hx,Preadditive.nsmul_comp,
    gen_shift,Preadditive.comp_nsmul,Preadditive.comp_nsmul,Preadditive.comp_nsmul,
    Nat.mul_comm,mul_smul]

theorem mismatch : MilnorDetectionSpec.mismatch := by
  intro C _ _ _ _ E _ _ S p _ _ hd a m i j n k l x y e v w h
  subst n
  change ((m i j).hom ≫ pair x y) ≫ _ = _
  rw [Category.assoc]
  by_cases hj : j = l
  · subst l
    obtain ⟨c,_,_⟩ := hd.2 j
    obtain ⟨r,hr⟩ := gen_span (c.trans AddEquiv.ulift) (y ≫ evalMap E (a j w))
    have hx : x ≫ evalMap E (a k v) = 0 :=
      (hd.2 k).choose_spec.1 i (by omega) |>.elim _ _
    rw [factor_scalar _ _ _ _ _ hr,hx,
      show S j ◁ (0 : S i ⟶ S k ⊗ E) = 0 from (tensorLeft (S j)).map_zero _ _,
      Limits.zero_comp,Limits.comp_zero,smul_zero,Limits.comp_zero]
  · have hy : y ≫ evalMap E (a l w) = 0 :=
      (hd.2 l).choose_spec.1 j (by omega) |>.elim _ _
    rw [factor,hy,MonoidalCategory.tensorHom_def,
      show (E ⊗ E) ◁ (0 : S j ⟶ S l ⊗ E) = 0 from (tensorLeft (E ⊗ E)).map_zero _ _,
      Limits.comp_zero,Limits.zero_comp,Limits.comp_zero]

end IndexGeometry.TOP05.MilnorDetection
