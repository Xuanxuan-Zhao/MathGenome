import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomIntegralTarget
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorCoextension

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ThomIntegralTarget
open MilnorGradedModelSpec MilnorCoextensionSpec MilnorCoextension
open MilnorGradedModel MilnorGradedModel.Linear ThomIntegralTargetSpec
open ModOperationsSpec MilnorSpec TheoriesSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {p : ℕ} {I : Type} (M : Model p)

theorem shear_unit (V : Comodule M.toCoalgebra I) (x : Vec p I) :
    shear M V (ten x (b p (one p))) = ext V.coact x := by
  simp only [shear,bt,← ext_comp,ext_b,deg_one,sign,mul_zero,pow_zero,one_smul,
    rightUnit]
  exact congrArg (fun f => ext f x) (funext fun i => ext_identity _)

theorem comparison : ThomIntegralTargetSpec.comparison M := by
  intro I V x
  dsimp only
  rw [shear_unit]
  have h : counit M (ext V.coact x) = x := by
    rw [counit,← ext_comp]
    simp only [V.counit,ext_identity]
  exact ⟨rfl,h,fun s bars => Prod.ext (funext fun i => M.restrict _) h⟩

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {F : C} [MonObj F] {S : ℤ → C} {Z : C}
  (η : 𝟙_ C ⟶ Z) (red : Z ⟶ F)

theorem smash (hd : Duality F S (field.{0} p)) (X : C) : smashUnit F S Z η X := by
  refine ⟨hd.1 X,?_⟩
  intro n j x y
  simpa using (hd.1 X).2 X _ _ (𝟙 X) η n j x y

omit [SymmetricCategory C] [Preadditive C] in
lemma coact_natural :
    coact F Z ≫ F ◁ (F ◁ red) = F ◁ red ≫ coact F F := by
  simp only [coact,← MonoidalCategory.whiskerLeft_comp,Category.assoc,
    whisker_exchange, leftUnitor_inv_naturality_assoc]
end

open ThomComoduleSpec (SplitIndex encodePowers powersOf)
def forget {d : ℕ} (x : SplitIndex p d) : B p :=
  ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩

variable (e : ∀ d, SplitIndex p d ≃ Index p d)
def emb (d : ℕ) : Index p d ↪ B p :=
  ⟨fun i => forget ((e d).symm i), fun _ _ h => (e d).symm.injective
    (Subtype.ext (congrArg (fun z : B p => z.val) h))⟩

lemma range_iff (n : ℕ) (x : A p) :
    homogeneous deg n x ↔ x ∈ Set.range (Finsupp.embDomain (emb e n)) := by
  rw [Finsupp.mem_range_embDomain_iff]
  constructor
  · intro h i hi
    let y : SplitIndex p n := ⟨i.val,i.property.1,i.property.2.1,i.property.2.2,h i hi⟩
    exact ⟨e n y,by simp [emb,y,forget]⟩
  intro h i hi
  obtain ⟨j,rfl⟩ := h hi
  exact ((e n).symm j).property.2.2.2

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {F : C} [MonObj F] {S : ℤ → C}
  (u : S 0 ≅ 𝟙_ C) (m : Join S)
  (ξ : ∀ k, HH F S (xiDeg p k)) (τ : ∀ k, HH F S (tauDeg p k))

def rep (i : B p) := mon u m ξ τ (deg i) (e _ (idx i))
local notation "R" => rep e u m ξ τ

omit [Preadditive C] in
lemma rep_at {d : ℕ} (i : SplitIndex p d) (h : deg (forget i) = d) :
    castGrade S h (R (forget i)) = mon u m ξ τ d (e _ i) := by
  cases i with
  | mk a ha =>
    rcases ha with ⟨h1,h2,h3,rfl⟩
    rfl

lemma coords_emb (n : ℕ) (x : Vec p (Index p n)) :
    coords F S R n (Finsupp.embDomain (emb e n) x) =
      x.sum fun i c => c.val • mon u m ξ τ n i := by
  rw [coords,Finsupp.sum,Finsupp.support_embDomain,Finset.sum_map,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : deg (emb e n i) = n := ((e n).symm i).property.2.2.2
  rw [dite_eq_left h,Finsupp.embDomain_apply_self]
  have a := rep_at e u m ξ τ ((e n).symm i) h
  rw [Equiv.apply_symm_apply] at a
  exact congrArg (fun z => (x i).val • z) a

lemma coordinates (hb : ∀ d, Function.Bijective (fun c : Index p d →₀ ZMod p =>
    c.sum fun l s => s.val • mon u m ξ τ d l)) (n : ℕ) (a : HH F S n) :
    ∃! x : A p, homogeneous deg n x ∧ coords F S R n x = a := by
  obtain ⟨x,hx⟩ := (hb n).2 a
  refine ⟨Finsupp.embDomain (emb e n) x,⟨(range_iff e _ _).2 ⟨x,rfl⟩,?_⟩,?_⟩
  · rw [coords_emb]; exact hx
  rintro y ⟨hy,eq⟩
  obtain ⟨z,rfl⟩ := (range_iff e _ _).1 hy
  rw [coords_emb] at eq
  exact congrArg _ ((hb n).1 (eq.trans hx.symm))

open MilnorGradedModel.Spectrum
variable [Fact p.Prime]

lemma coord_unit
    (hk : ∀ d x, (powersOf (e d x).val.1,powersOf (e d x).val.2) = encodePowers p x.val)
    (hu : ∀ i (x : HH F S i), mul F S m x (unit F S u) = x) :
    coords F S R 0 (b p (one p)) = unit F S u := by
  let l : Index p 0 := ⟨([],[]),by simp⟩
  have h : emb e 0 l = one p := by
    apply code_injective
    have a := (hk 0 ((e 0).symm l)).symm
    rw [Equiv.apply_symm_apply] at a
    exact a.trans (by simp [l,powersOf,code,one,encodePowers])
  rw [← h,b,← Finsupp.embDomain_single,coords_emb,Finsupp.sum_single_index (by simp),
      ZMod.val_one,one_smul]
  exact hu _ _

variable (r : ∀ i : B p, HH F S (deg i))

def pairRep (z : B p × B p) : S (↑(deg z.1 + deg z.2 : ℕ)) ⟶ F ⊗ F ⊗ F :=
  pureTensor F S m (r z.1) (r z.2) rfl

omit [SymmetricCategory C] [Fact p.Prime] in
lemma pair_eval (n : ℕ) (x : Tensor p (B p) (B p)) :
    evaluate (d := fun z : B p × B p => deg z.1 + deg z.2) (pairRep m r) n x =
      x.sum fun z c => if h : deg z.1 + deg z.2 = n then
        c.val • pureTensor F S m (r z.1) (r z.2) h else 0 := by
  unfold evaluate Finsupp.sum
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  split
  next h => subst n; rfl
  rfl

variable [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [IsCommMonObj F]
lemma coaction (hd : Duality F S (field.{0} p))
    (hc : ∀ i, r i ≫ coact F F =
      (M.comul i).sum fun z s => if h : deg z.1 + deg z.2 = deg i then
        s.val • pureTensor F S m (r z.1) (r z.2) h else 0)
    (n : ℕ) (x : A p) (hx : homogeneous deg n x) :
    coords F S r n x ≫ coact F F =
      (ext M.comul x).sum fun z c => if h : deg z.1 + deg z.2 = n then
        c.val • pureTensor F S m (r z.1) (r z.2) h else 0 := by
  rw [← pair_eval m r]
  change evaluate (d := deg) r n x ≫ _ = _
  refine vector_induction x ?_ ?_ ?_ ?_
  · rw [ext_zero,evaluate_zero,evaluate_zero,Limits.zero_comp]
  · intro a b ha hb
    rw [ext_add,eval_add (torsion_three hd),eval_add (torsion_hh hd),Preadditive.add_comp,ha,hb]
  · intro c a ha
    rw [ext_smul,eval_smul (torsion_three hd),eval_smul (torsion_hh hd),Preadditive.nsmul_comp,ha]
  intro i hi
  rw [← hx i hi,ext_b,evaluate_b,pair_eval,hc]
end

open scoped Classical
local notation "v" => t p 0

lemma D_iff (x : A p) : fixed M E0 x ↔ D M x = 0 := by
  refine ⟨dOfFixed M x,fun h => ?_⟩
  rw [fixed,splitR,h,bt,bt,ext_zero,add_zero]

lemma D_slice (x : A p) : D M x = ext slice (ext M.comul x) := by
  unfold D rho
  rw [mask,← ext_comp]
  congr 1
  funext z
  split
  · rw [ext_b]
  next h =>
    have hn : z.2 ≠ v := fun e => h (e.symm ▸ vn)
    simp [slice,hn,ext_zero]

lemma delta_deg {n : ℕ} {x : A p} (h : homogeneous deg n x) :
    homogeneous (fun z => deg z.1 + deg z.2) n (ext M.comul x) := by
  refine SupportedOn.extend (q := fun z : B p × B p => deg z.1 + deg z.2 = n) ?_
  intro i hi z hz
  simpa only [M.degree,h i hi] using M.graded i z hz

lemma slice_deg {n : ℕ} {x : Tensor p (B p) (B p)}
    (h : homogeneous (fun z => deg z.1 + deg z.2) n x) :
    ∀ i ∈ (ext slice x).support, deg i + 1 = n := by
  apply SupportedOn.extend (q := fun i => deg i + 1 = n)
  intro z hz
  unfold slice
  split
  next he => exact SupportedOn.basis (by simpa only [he,dv] using h z hz)
  simp [SupportedOn]

section
open MilnorDetection MilnorGradedModel.Spectrum
open scoped MonObj
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  [Fact p.Prime] (m : Join S) (r : ∀ i : B p, HH F S (deg i))
  (β : F ⟶ S 1 ⊗ F)

def testMap : F ⊗ F ⊗ F ⟶ S 1 ⊗ F ⊗ F :=
  F ◁ evalMap F β ≫ slide F (S 1) F

set_option linter.unusedSectionVars false
lemma inserted :
    coact F F ≫ testMap β = F ◁ β ≫ slide F (S 1) F := by
  have h : (λ_ F).inv ≫ η[F] ▷ F ≫ evalMap F β = β := by
    rw [evalMap,BraidedCategory.braiding_naturality_left_assoc,
      leftUnitor_inv_braiding_assoc,RightBasis.onGenerator]
  rw [coact,testMap,← whiskerLeft_comp_assoc,Category.assoc,h]

def liftTest (a : ℕ) (x : HH F S a) : S (↑(a+1 : ℕ)) ⟶ S 1 ⊗ F ⊗ F :=
  (m a 1).hom ≫ (β_ (S a) (S 1)).hom ≫ S 1 ◁ x

omit [∀ Z : C, (tensorRight Z).Additive] in
lemma test_term {a d : ℕ} (x : HH F S a) (y : HH F S d)
    (h : y ≫ evalMap F β = 0) :
    pureTensor F S m x y rfl ≫ testMap β = 0 := by
  simp only [pureTensor,castGrade,testMap,Category.assoc,through]
  rw [MonoidalCategory.tensorHom_def,Category.assoc,← whiskerLeft_comp_assoc,h]
  have hz : (F ⊗ F) ◁ (0 : S d ⟶ S 1 ⊗ F) = 0 := (tensorLeft _).map_zero _ _
  rw [hz,Limits.zero_comp,Limits.comp_zero,Limits.comp_zero]

lemma test_gen {a : ℕ} (x : HH F S a) (y : HH F S 1)
    (h : y ≫ evalMap F β = gen (S 1) F) :
    pureTensor F S m x y rfl ≫ testMap β = liftTest m a x := by
  simp only [pureTensor,castGrade,testMap,Category.assoc,through,liftTest]
  rw [← gen_slide x (S 1)]
  simp only [MonoidalCategory.tensorHom_def,Category.assoc,← whiskerLeft_comp_assoc,h]
  rfl

def NormalBeta : Prop :=
  (∀ i, i ≠ v → r i ≫ evalMap F β = 0) ∧
  castGrade S dv (r v) ≫ evalMap F β = gen (S 1) F

lemma test_sum (hd : Duality F S (field.{0} p)) (hn : NormalBeta r β) (a : ℕ) (y : Tensor p (B p) (B p))
    (hy : homogeneous (fun z : B p × B p => deg z.1 + deg z.2) (a+1) y) :
    evaluate (d := (fun z : B p × B p => deg z.1 + deg z.2)) (pairRep m r) (a+1) y ≫ testMap β =
      liftTest m a (coords F S r a (ext slice y)) := by
  change _ = liftTest m a (evaluate (d := deg) r a _)
  have lt (x : HH F S a) (y : HH F S a) :
      liftTest m a (x+y) = liftTest m a x + liftTest m a y := by
    have h : S 1 ◁ (x+y) = S 1 ◁ x + S 1 ◁ y := (tensorLeft _).map_add
    simp only [liftTest,h,Preadditive.comp_add]
  have ls (x : HH F S a) (n : ℕ) :
      liftTest m a (n • x) = n • liftTest m a x := by
    have h : S 1 ◁ (n • x) = n • S 1 ◁ x := (tensorLeft _).map_nsmul
    simp only [liftTest,h,Preadditive.comp_nsmul]
  have lz : liftTest m a (0 : HH F S a) = 0 := by simpa using ls 0 0
  refine vector_induction y ?_ ?_ ?_ ?_
  · rw [evaluate_zero,Limits.zero_comp,ext_zero,evaluate_zero,lz]
  · intro u w hu hw
    rw [eval_add (torsion_three hd),Preadditive.add_comp,hu,hw,ext_add,eval_add (torsion_hh hd),lt]
  · intro c u hu
    rw [eval_smul (torsion_three hd),Preadditive.nsmul_comp,hu,ext_smul,eval_smul (torsion_hh hd),ls]
  rintro ⟨i,j⟩ hij
  have h : deg i + deg j = a+1 := hy _ hij
  rw [ext_b,slice]
  dsimp only
  by_cases he : j = v
  · subst j
    have eq : deg i = a := by rw [dv] at h; omega
    subst a
    rw [ite_eq_left rfl,evaluate_b,evaluate_cast _ _ h,evaluate_b (d := fun z : B p × B p => deg z.1 + deg z.2) (pairRep m r) (i,v)]
    have pass {k : ℕ} (z : HH F S k) (ek : k = 1) (hk : deg i + k = deg i + 1) :
        castGrade S hk (pureTensor F S m (r i) z rfl) =
          pureTensor F S m (r i) (castGrade S ek z) rfl := by subst k; rfl
    unfold pairRep
    rw [pass _ dv h,test_gen _ _ _ _ hn.2]
  · rw [ite_eq_right he,evaluate_zero,lz,evaluate_cast _ _ h,evaluate_b (d := fun z : B p × B p => deg z.1 + deg z.2) (pairRep m r) (i,j)]
    have zero {n k : ℕ} (e : n = k) (z : S n ⟶ F ⊗ F ⊗ F) (hz : z ≫ testMap β = 0) :
        castGrade S e z ≫ testMap β = 0 := by subst k; exact hz
    exact zero h _ (test_term m β _ _ (hn.1 j he))

lemma test_zero (hd : Duality F S (field.{0} p)) (hn : NormalBeta r β)
    (y : Tensor p (B p) (B p))
    (hy : homogeneous (fun z => deg z.1 + deg z.2) 0 y) :
    evaluate (d := fun z : B p × B p => deg z.1 + deg z.2) (pairRep m r) 0 y ≫ testMap β = 0 := by
  refine vector_induction y ?_ ?_ ?_ ?_
  · rw [evaluate_zero,Limits.zero_comp]
  · intro u w hu hw
    rw [eval_add (torsion_three hd),Preadditive.add_comp,hu,hw,zero_add]
  · intro c u hu
    rw [eval_smul (torsion_three hd),Preadditive.nsmul_comp,hu,smul_zero]
  rintro ⟨i,j⟩ hij
  have h : deg i + deg j = 0 := hy _ hij
  have he : j ≠ v := by rintro rfl; rw [dv] at h; omega
  rw [evaluate_cast _ _ h,evaluate_b (d := fun z : B p × B p => deg z.1 + deg z.2) (pairRep m r) (i,j)]
  have zero {n k : ℕ} (e : n = k) (z : S n ⟶ F ⊗ F ⊗ F) (hz : z ≫ testMap β = 0) :
      castGrade S e z ≫ testMap β = 0 := by subst k; exact hz
  exact zero h _ (test_term m β _ _ (hn.1 j he))

lemma test_kernel [Functor.Faithful (tensorLeft (S 1))]
    (hd : Duality F S (field.{0} p)) (hn : NormalBeta r β)
    (hz : ∀ n x, homogeneous deg n x → coords F S r n x = 0 → x = 0)
    (hc : ∀ i, r i ≫ coact F F =
      (M.comul i).sum fun z s => if h : deg z.1 + deg z.2 = deg i then
        s.val • pureTensor F S m (r z.1) (r z.2) h else 0)
    (n : ℕ) (x : A p) (hx : homogeneous deg n x) :
    fixed M E0 x ↔ coords F S r n x ≫ F ◁ β = 0 := by
  have hy := delta_deg M hx
  have iso : IsIso (slide F (S 1) F) := by unfold slide; infer_instance
  rw [D_iff,D_slice,← cancel_mono (slide F (S 1) F),Limits.zero_comp,
    Category.assoc,← inserted,← Category.assoc,coaction M m r hd hc n x hx,← pair_eval m r]
  cases n with
  | zero =>
    rw [test_zero m r β hd hn _ hy,eq_self,iff_true]
    ext i
    by_contra h
    have := slice_deg hy i (Finsupp.mem_support_iff.mpr h)
    omega
  | succ a =>
    rw [test_sum m r β hd hn _ _ hy]
    constructor
    · intro h
      rw [h]
      have eq : coords F S r a 0 = 0 := by simp [coords]
      have z : S 1 ◁ (0 : HH F S a) = 0 := (tensorLeft _).map_zero _ _
      rw [eq,liftTest,z,Limits.comp_zero,Limits.comp_zero]
    intro h
    apply hz a _ (fun i hi => Nat.succ.inj (slice_deg hy i hi))
    apply (tensorLeft (S 1)).map_injective
    rw [Functor.map_zero]
    apply (cancel_epi (β_ (S a) (S 1)).hom).mp
    apply (cancel_epi (m a 1).hom).mp
    rw [Limits.comp_zero,Limits.comp_zero]
    exact h
end

section
variable [Fact p.Prime]

/-- Degree one in the actual Milnor indexing has exactly one generator. -/
lemma only_one (i : B p) (hi : deg i = 1) : i = v := by
  have hp : p.Prime := Fact.out
  have small {f : ℕ → ℕ} {x : Exp} (h : ThomComoduleSpec.degreeSum f x ≤ 1)
      (k : ℕ) (hk : 1 < f k) : x k = 0 := by
    by_contra ne
    have mem : f k ∈ x.toMultiset.map f := Multiset.mem_map_of_mem f
      (by simpa using ne)
    have le := Multiset.le_sum_of_mem mem
    exact hk.not_ge (le.trans h)
  unfold deg at hi
  have he : E i := by
    unfold E
    ext k
    by_cases hk : k = 0
    · subst k; exact i.property.1
    have h := Nat.one_lt_pow hk hp.one_lt
    exact small (x := i.val.1) (f := fun j => 2*(p^j-1)) (by omega) k (by omega)
  have h0 : E0 i := by
    refine ⟨he,fun k hk => ?_⟩
    by_cases h : p = 2
    · subst p
      by_cases z : k = 0
      · subst k; exact i.property.2.2 rfl
      simp [slot] at hk
      simp only [ite_true] at hi
      have hl : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
      apply small (x := i.val.2) (f := xiDeg 2) (by omega)
      simp [xiDeg]; omega
    simp [slot,h] at hk
    rw [ite_eq_right h] at hi
    have h1 := Nat.one_lt_pow hk hp.one_lt
    exact small (x := i.val.2) (f := tauDeg p) (by omega) k (by unfold tauDeg; omega)
  rcases either i h0 with h|h
  · change deg i = 1 at hi
    rw [h,deg_one] at hi
    contradiction
  exact h
end

section
open MilnorDetection MilnorGradedModel.Spectrum
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  [Fact p.Prime] (r : ∀ i : B p, HH F S (deg i))
  (β : F ⟶ S 1 ⊗ F)

omit [∀ Z : C, (tensorRight Z).Additive] in
/-- Any nonzero degree-one operation can be normalized on the first Milnor
generator without changing the kernel of its action on homology. -/
lemma normalize (hd : Duality F S (field.{0} p)) (hne : β ≠ 0)
    (hb : ∀ a : HH F S 1, ∃ x : A p, homogeneous deg 1 x ∧ coords F S r 1 x = a) :
    ∃ γ : F ⟶ S 1 ⊗ F, NormalBeta r γ ∧
      ∀ n (a : HH F S n), (a ≫ F ◁ γ = 0 ↔ a ≫ F ◁ β = 0) := by
  obtain ⟨c,off,hc⟩ := hd.2 1
  obtain ⟨d,hd'⟩ := hc F
  let l := c.trans AddEquiv.ulift
  let z := castGrade S dv (r v)
  have test (f : F ⟶ S 1 ⊗ F) (x : HH F S 1) :
      l (x ≫ evalMap F f) = (d f x).down := congrArg ULift.down (hd' f x).symm
  have nonzero : l (z ≫ evalMap F β) ≠ 0 := by
    rw [test]
    intro h
    apply hne
    apply d.injective
    apply AddMonoidHom.ext; intro a
    obtain ⟨x,hx,rfl⟩ := hb a
    rw [map_zero,AddMonoidHom.zero_apply]
    have h0 : d β z = 0 := ULift.ext h
    unfold coords Finsupp.sum
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have eq := only_one i (hx i hi)
    subst i
    dsimp only
    rw [dite_eq_left dv,map_nsmul,h0,smul_zero]
  have gn : l (gen (S 1) F) ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := gen_span l (z ≫ evalMap F β)
    exact nonzero (by rw [hn,map_zsmul,h,smul_zero])
  let a := l (gen (S 1) F) / l (z ≫ evalMap F β)
  have ha : a ≠ 0 := div_ne_zero gn nonzero
  let γ := a.val • β
  refine ⟨γ,⟨?_,?_⟩,?_⟩
  · intro i hi
    exact (off (deg i) (by exact_mod_cast (show deg i ≠ 1 from fun h => hi (only_one i h)))).elim _ _
  · apply l.injective
    change l (z ≫ evalMap F γ) = _
    rw [test]
    simp only [γ,map_nsmul,AddMonoidHom.smul_apply]
    change a.val • (d β z).down = _
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val,← test]
    exact div_mul_cancel₀ _ nonzero
  intro n x
  have inv : (a⁻¹).val • γ = β := by
    apply d.injective
    apply AddMonoidHom.ext; intro y
    simp only [γ,map_nsmul,AddMonoidHom.smul_apply]
    apply ULift.ext
    change (a⁻¹).val • (a.val • (d β y).down) = _
    rw [nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,inv_mul_cancel_left₀ ha]
  have scale (k : ℕ) (f : F ⟶ S 1 ⊗ F) (h : x ≫ F ◁ f = 0) :
      x ≫ F ◁ (k • f) = 0 := by
    have he : F ◁ (k • f) = k • F ◁ f := (tensorLeft _).map_nsmul
    rw [he,Preadditive.comp_nsmul,h,smul_zero]
  exact ⟨fun h => inv ▸ scale (a⁻¹).val γ h,scale a.val β⟩
end

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  [Fact p.Prime] [Functor.Faithful (tensorLeft (S 1))]
  (m : Join S) (r : ∀ i : B p, HH F S (deg i))
  {Z : C} (red : Z ⟶ F) (β : F ⟶ S 1 ⊗ F)

theorem identify_of_exact (hd : Duality F S (field.{0} p))
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ F ⊗ F))
    (hb : ∀ n (a : HH F S n), ∃! x : A p, homogeneous deg n x ∧ coords F S r n x = a)
    (hc : ∀ i, r i ≫ coact F F =
      (M.comul i).sum fun z s => if h : deg z.1 + deg z.2 = deg i then
        s.val • pureTensor F S m (r z.1) (r z.2) h else 0)
    (hne : β ≠ 0)
    (hin : ∀ j : ℤ, Function.Injective (fun a : S j ⟶ F ⊗ Z => a ≫ F ◁ red))
    (hex : ∀ j : ℤ, Function.Exact (fun a : S j ⟶ F ⊗ Z => a ≫ F ◁ red)
      (fun a => a ≫ F ◁ β)) : identifies M F S Z red r m := by
  obtain ⟨γ,hn,hγ⟩ := normalize r β hd hne (fun a => (hb 1 a).exists)
  have hz : ∀ n x, homogeneous deg n x → coords F S r n x = 0 → x = 0 := by
    intro n x hx h
    exact (hb n 0).unique ⟨hx,h⟩ ⟨by simp [homogeneous],by simp [coords]⟩
  have eq (n : ℕ) (x : A p) (hx : homogeneous deg n x) :
      fixed M E0 x ↔ ∃ a : S n ⟶ F ⊗ Z, a ≫ F ◁ red = coords F S r n x :=
    (test_kernel M m r γ hd hn hz hc n x hx).trans ((hγ n _).trans (hex n _))
  refine ⟨fun j hj => ⟨fun a b => hin j ((neg j hj).elim _ _)⟩,fun n => hin n,eq,?_,?_⟩
  · intro n a
    obtain ⟨x,⟨hx,he⟩,hu⟩ := hb n (a ≫ F ◁ red)
    exact ⟨x,⟨hx,(eq n x hx).2 ⟨a,he.symm⟩,he.symm⟩,fun y hy => hu y ⟨hy.1,hy.2.2.symm⟩⟩
  intro n a x hx h
  rw [coact_natural,← Category.assoc,h,coaction M m r hd hc n x hx]
end

/-- Unpack the balanced formula with coefficients first as in the Milnor coaction.
The right input is the degree-zero homology unit suspended by the degree of x. -/
theorem unitTensor {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {F : C} [MonObj F] {S : ℤ → C} {X Z : C} {η : 𝟙_ C ⟶ Z}
    (h : smashUnit F S Z η X) (n : ℤ) (x : S n ⟶ F ⊗ X) :
    x ≫ F ◁ ((ρ_ X).inv ≫ X ◁ η) =
      RightBasisSpec.external F S X Z n n (x ≫ (β_ F X).hom)
        ((ρ_ (S n)).inv ≫ S n ◁ (MonObj.one ≫ (ρ_ F).inv ≫ F ◁ η) ≫
          (α_ (S n) F Z).inv) ≫ (β_ X F).hom ▷ Z ≫ (α_ F X Z).hom := by
  let y := (ρ_ (S n)).inv ≫ S n ◁ (MonObj.one (X := F)) ≫ (ρ_ (S n ⊗ F)).inv
  have hy : (ρ_ (S n)).inv ≫ S n ◁ (MonObj.one ≫ (ρ_ F).inv ≫ F ◁ η) ≫
      (α_ (S n) F Z).inv = y ≫ (S n ⊗ F) ◁ η := by
    simp only [y,whiskerLeft_comp,Category.assoc,associator_inv_naturality_right,
      rightUnitor_tensor_inv]
  have hx : RightBasisSpec.external F S X (𝟙_ C) n n (x ≫ (β_ F X).hom) y =
      x ≫ (β_ F X).hom ≫ (ρ_ (X ⊗ F)).inv := by
    change y ≫ RightBasisSpec.extend F (x ≫ (β_ F X).hom) ▷ (𝟙_ C) = _
    simp only [y,Category.assoc,← rightUnitor_inv_naturality]
    rw [← Category.assoc _ _ (ρ_ (X ⊗ F)).inv,← Category.assoc,
      RightBasis.onGenerator,Category.assoc]
  rw [hy,← h.2,hx,id_tensorHom]
  simp only [Category.assoc,whisker_exchange_assoc,← rightUnitor_inv_naturality_assoc,
    SymmetricCategory.symmetry_assoc,associator_naturality_right,whiskerLeft_comp]
  simp only [rightUnitor_tensor_inv,Category.assoc,Iso.inv_hom_id_assoc]

end IndexGeometry.TOP05.ThomIntegralTarget
end

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ThomIntegralTarget
open ModOperationsSpec MilnorSpec TheoriesSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open IndexGeometry.TOP05.Sequential ModOperations.Coefficients
open private sphereZeroCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

section
open LinearizeSpec OrthogonalSpec
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (a : IsSpectrum (HB A)) (b : IsSpectrum (HB B)) (f : A →ₗ[ℤ] B)

def onCoeff : Map (EMSpec.HSp a) (EMSpec.HSp b) where
  level := EMNormalization.coeffMap f
  natural := by
    intro m n j x
    let k : (S.{0} m) → (S.{0} n) := fun v => ULift.up (compose j v.down)
    have hk : k (S m).point = (S n).point := by cases j <;> rfl
    change Finsupp.mapRange f (map_zero f) (push A (S m).point (S n).point k x) =
      push B (S m).point (S n).point k (Finsupp.mapRange f (map_zero f) x)
    change SumAt A (S m).point at x
    induction x using Finsupp.induction with
    | zero => simp
    | single_add i c x _ _ ih =>
      have h : Finsupp.single i c = symbol A (S m).point i.val c :=
        (Linearize.symbol_ne A _ _ i.property _).symm
      rw [h,map_add,Finsupp.mapRange_add (map_add f),Finsupp.mapRange_add (map_add f),
        map_add,ih,Linearize.push_symbol _ _ _ _ hk,EMNormalization.map_symbol,
        EMNormalization.map_symbol,Linearize.push_symbol _ _ _ _ hk]

abbrev L := stableLocalization.{0}
lemma surjSphere (hf : Function.Surjective f) :
    Function.Surjective (fun x : L.obj Triangles.sphereSeq ⟶
        L.obj (restrict (EMSpec.HSp a)) =>
      x ≫ L.map (restriction.map (show EMSpec.HSp a ⟶ EMSpec.HSp b from onCoeff a b f))) := by
  let Y := restrict (EMSpec.HSp b)
  let X := restrict (EMSpec.HSp a)
  let g : X ⟶ Y := restriction.map (show EMSpec.HSp a ⟶ EMSpec.HSp b from onCoeff a b f)
  obtain ⟨e,he⟩ := JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega
    sphereZeroCW Y (Linearize.stable B b).1
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  obtain ⟨w,rfl⟩ := Quotient.mk_surjective z
  obtain ⟨y,hy⟩ := (Linearize.levelZero B).2.2 (w (ULift.up true))
  obtain ⟨c,rfl⟩ := hf y
  let t := symbol A (S 0).point (ULift.up (unit 0)) c
  let : DiscreteTopology Triangles.S0 := inferInstanceAs (DiscreteTopology (ULift.{0} Bool))
  let q : BasedMap Triangles.S0 (X.obj.stage 0) :=
    ⟨⟨fun v : ULift Bool => if v.down then t else (X.obj.stage 0).point,continuous_of_discreteTopology⟩,rfl⟩
  let r : Triangles.sphereSeq ⟶ X := ⟨suspensionSpectrumExtension q⟩
  refine ⟨L.map r,?_⟩
  rw [he]
  change L.map r ≫ L.map g = _
  rw [← L.map_comp]
  apply congrArg L.map
  apply ObjectProperty.hom_ext
  apply Triangles.free_ext
  rintro ⟨_|_⟩
  · exact (g.hom.level 0).point_eq.trans w.point_eq.symm
  exact (EMNormalization.map_symbol f (S 0).point (ULift.up (unit 0)) c).trans hy
end

section
variable (P : Presentation.{0}) [Preadditive Ho.{0}]
  (S : ℤ → Ho.{0}) (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (X : SequentialSpectrum.{0})

def groupIso (j : ℤ) : (S j ⟶ underlying P X) ≃+ stableGroup X j :=
  (π j _).trans ((((Exactness.comparePi P j).app (underlying P X)).symm ≪≫
    (Triangles.P j).mapIso (P.comparison.unitIso.app (L.obj X)).symm ≪≫
    (Triangles.πfac j).app X).addCommGroupIsoToAddEquiv)

lemma sphereSurj {Y : SequentialSpectrum.{0}} (f : X ⟶ Y)
    (hf : Function.Surjective (fun x : L.obj Triangles.sphereSeq ⟶ L.obj X => x ≫ L.map f))
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) :
    Function.Surjective (fun x : S 0 ⟶ underlying P X =>
      x ≫ P.comparison.functor.map (L.map f)) := by
  let i : P.comparison.functor.obj (L.obj Triangles.sphereSeq) ≅ S 0 :=
    (identifySphere P S π nat 0).some
  intro x
  obtain ⟨y,hy⟩ := P.comparison.functor.map_surjective (i.hom ≫ x)
  obtain ⟨z,rfl⟩ := hf y
  refine ⟨i.inv ≫ P.comparison.functor.map z,?_⟩
  dsimp only
  rw [Category.assoc,← Functor.map_comp,hy,i.inv_hom_id_assoc]
end

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

def Out (f : X ⟶ Y) (g : Y ⟶ Z) :=
  ∀ T : C, Function.Exact (fun a : Z ⟶ T => g ≫ a) (fun b : Y ⟶ T => f ≫ b)

lemma Out.map (h : Out f g) (G : C ⥤ D) [G.IsLeftAdjoint] [G.Additive] :
    Out (G.map f) (G.map g) := by
  let a := Adjunction.ofIsLeftAdjoint G
  intro T b
  have z : a.homEquiv X T 0 = 0 := by
    apply (a.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply,a.homEquiv_counit,G.map_zero,zero_comp]
  change G.map f ≫ b = 0 ↔ ∃ c, G.map g ≫ c = b
  rw [← (a.homEquiv X T).injective.eq_iff,z,a.homEquiv_naturality_left,h]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨(a.homEquiv Z T).symm c,(a.homEquiv Y T).injective ?_⟩
    rw [a.homEquiv_naturality_left,Equiv.apply_symm_apply]
    exact hc
  · rintro ⟨c,rfl⟩
    exact ⟨a.homEquiv Z T c,(a.homEquiv_naturality_left g c).symm⟩

lemma Out.transfer (h : Out f g) {X' Y' Z' : C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (i : X ≅ X') (j : Y ≅ Y') (k : Z ≅ Z')
    (a : f ≫ j.hom = i.hom ≫ f') (b : g ≫ k.hom = j.hom ≫ g') : Out f' g' :=
  by
    let := Triangles.additive.{0}.choose
    exact fun T => Triangles.transportOut i j k a b T (h T)

lemma Out.vanish (h : Out f g) : f ≫ g = 0 :=
  (h Z g).mpr ⟨𝟙 Z,Category.comp_id _⟩

lemma Out.into [HasBinaryBiproducts C] [HasZeroObject C] (h : Out f g) (e : C ≌ stableCategory.{0}) (T : C) :
    Function.Exact (fun a : T ⟶ X => a ≫ f) (fun b : T ⟶ Y => b ≫ g) := by
  let := Triangles.additive.{0}.choose
  let : HasFiniteBiproducts stableCategory.{0} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.functor
  let : e.functor.Additive := Functor.additive_of_preservesBinaryBiproducts _
  intro b
  change b ≫ g = 0 ↔ ∃ a, a ≫ f = b
  constructor
  · intro hb
    obtain ⟨a,ha⟩ := (Exactness.bothWays (h.map e.functor) (e.functor.obj T)
      (e.functor.map b)).mp (by dsimp only; rw [← Functor.map_comp,hb,Functor.map_zero])
    obtain ⟨z,rfl⟩ := e.functor.map_surjective a
    exact ⟨z,e.functor.map_injective ((e.functor.map_comp _ _).trans ha)⟩
  · rintro ⟨a,rfl⟩
    rw [Category.assoc,h.vanish,comp_zero]
end

/-- Complete multiplication by p using a strict representative and transport
all three consecutive exact pairs through the suspension comparison. -/
lemma stableCone [Preadditive stableCategory.{0}] [HasBinaryBiproducts stableCategory.{0}]
    (Z : stableCategory.{0}) (p : ℕ) :
    ∃ (W : stableCategory.{0}) (i : Z ⟶ W) (d : W ⟶ Exactness.shiftF.obj Z),
      Out (p • 𝟙 Z) i ∧ Out i d ∧ Out d (p • 𝟙 _) := by
  let H := Exactness.shiftF.{0}
  let : HasFiniteBiproducts stableCategory.{0} := JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts H
  let : H.Additive := Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨A,B,f,s,t,hf⟩ := Triangles.strictRepresentative (p • 𝟙 Z)
  let c := L.map (convenientCofiberInclusion f)
  let b := L.map (convenientBoundary f)
  let u := Exactness.shiftIso.app A ≪≫ H.mapIso s
  let v := Exactness.shiftIso.app B ≪≫ H.mapIso t.symm
  have h : L.map f ≫ t.inv = s.hom ≫ (p • 𝟙 Z) := by simp [hf]
  have h' : L.map (convenientSuspendedMap f) ≫ v.hom = u.hom ≫ (p • 𝟙 _) := by
    have nat := Exactness.shiftIso.hom.naturality f
    change L.map (convenientSuspendedMap f) ≫ (Exactness.shiftIso.app B).hom =
      (Exactness.shiftIso.app A).hom ≫ H.map (L.map f) at nat
    change _ ≫ (Exactness.shiftIso.app B).hom ≫ H.map t.inv =
      ((Exactness.shiftIso.app A).hom ≫ H.map s.hom) ≫ _
    rw [← Category.assoc,nat,Category.assoc,← H.map_comp,h,H.map_comp,H.map_nsmul,
      H.map_id,Category.assoc]
  obtain ⟨h1,h2,h3⟩ := Triangles.mappingOut f
  refine ⟨_,t.hom ≫ c,b ≫ u.hom,?_,?_,?_⟩
  · exact Out.transfer h1 s t.symm (Iso.refl _) h (by simp [c])
  · exact Out.transfer h2 t.symm (Iso.refl _) u (by simp [c]) (by simp [b])
  · exact Out.transfer h3 (Iso.refl _) u v (by simp [b]) h'

section
variable (P : Presentation.{0}) [Preadditive Ho.{0}] [HasBinaryBiproducts Ho.{0}]
  (S : ℤ → Ho.{0}) (a : ∀ j, RightBasis.spheres P j ≅ S j)
  (X : SequentialSpectrum.{0})
include a in
lemma cone (p : ℕ) :
    let := P.derived
    let Z := underlying P X
    ∃ (W : Ho.{0}) (i : Z ⟶ W) (d : W ⟶ S 1 ⊗ Z),
      Out (p • 𝟙 Z) i ∧ Out i d ∧ Out d (p • 𝟙 _) := by
  let := P.derived
  let := Triangles.additive.{0}.choose
  let := RightBasis.coproducts.{0}
  let : HasFiniteCoproducts stableCategory.{0} := hasFiniteCoproducts_of_hasCoproducts _
  let : HasBinaryBiproducts stableCategory.{0} := HasBinaryBiproducts.of_hasBinaryCoproducts
  let G := P.comparison.functor
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
  let : G.Additive := Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨W,i,d,h1,h2,h3⟩ := stableCone (L.obj X) p
  let z : G.obj (Exactness.shiftF.obj (L.obj X)) ≅ S 1 ⊗ underlying P X :=
    G.mapIso (Exactness.shiftF.mapIso (P.comparison.unitIso.app (L.obj X))) ≪≫
      shiftStep P X 0 ≪≫ ((sphereSmash P S a).2.2 X 1).some
  refine ⟨_,G.map i,G.map d ≫ z.hom,?_,?_,?_⟩
  · simpa only [G.map_nsmul,G.map_id] using h1.map G
  · exact (h2.map G).transfer (Iso.refl _) (Iso.refl _) z (by simp) (by simp)
  · exact (h3.map G).transfer (Iso.refl _) z z (by simp)
      (by simp only [G.map_nsmul,G.map_id,Preadditive.nsmul_comp,Preadditive.comp_nsmul,
        Category.id_comp,Category.comp_id])
end

section
variable (P : Presentation.{0}) [Preadditive Ho.{0}]
  (S : ℤ → Ho.{0}) (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
include P nat in
lemma detects {W F : Ho.{0}} (q : W ⟶ F)
    (hq : ∀ j, Function.Bijective (fun x : S j ⟶ W => x ≫ q)) : IsIso q := by
  suffices IsIso (P.comparison.inverse.map q) from isIso_of_reflects_iso q P.comparison.inverse
  apply RightBasis.whitehead
  intro j
  let t (X : Ho.{0}) := (π j X).trans
    (((Exactness.comparePi P j).app X).symm.addCommGroupIsoToAddEquiv)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply ((t W).bijective.of_comp_iff _).mp
  convert (t F).bijective.comp (hq j) using 1 <;> try rfl
  funext x
  have a := ConcreteCategory.congr_hom ((Exactness.comparePi P j).inv.naturality q) (π j W x)
  dsimp only [Function.comp_apply]
  change _ = (Exactness.comparePi P j).inv.app F (π j F (x ≫ q))
  rw [nat]
  exact a.symm
end

section
variable {C : Type 1} [Category.{1} C] [Preadditive C] [MonoidalCategory C]
  [∀ X : C, (tensorLeft X).Additive] [∀ X : C, (tensorRight X).Additive]
  {S : ℤ → C} {F Z : C} [MonObj F] {p : ℕ} [Fact p.Prime]

lemma field_id (u : S 0 ≅ 𝟙_ C) (l : (S 0 ⟶ F) ≃+ ZMod p) :
    u.hom ≫ MonObj.one (X := F) ≠ 0 ∧ p • 𝟙 F = 0 := by
  let a := u.hom ≫ MonObj.one (X := F)
  have kill (n : ℕ) (h : n • a = 0) : n • 𝟙 F = 0 := by
    have he : n • MonObj.one (X := F) = 0 := by
      apply (cancel_epi u.hom).mp
      rw [Preadditive.comp_nsmul,comp_zero]
      exact h
    have hz : n • F ◁ MonObj.one (X := F) = 0 := by
      change n • (tensorLeft F).map (MonObj.one (X := F)) = 0
      rw [← Functor.map_nsmul,he,Functor.map_zero]
    rw [← (ρ_ F).inv_hom_id,← MonObj.mul_one,← Preadditive.comp_nsmul,
      ← Preadditive.nsmul_comp,hz,zero_comp,comp_zero]
  constructor
  · intro h
    have hi : 𝟙 F = 0 := by simpa using kill 1 (by rw [one_smul]; exact h)
    have hx : l.symm 1 = 0 := by rw [← Category.comp_id (l.symm 1),hi,comp_zero]
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg l hx)
  apply kill
  apply l.injective
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

lemma generators (u : S 0 ≅ 𝟙_ C) (l : (S 0 ⟶ F) ≃+ ZMod p)
    (z : (S 0 ⟶ Z) ≃+ ℤ) (f : Z ⟶ F)
    (hf : Function.Surjective (fun x : S 0 ⟶ Z => x ≫ f)) :
    ∃ (η : 𝟙_ C ⟶ Z) (red : Z ⟶ F),
    z (u.hom ≫ η) = 1 ∧ Function.Bijective (fun n : ℤ => n • η) ∧ η ≫ red = MonObj.one ∧
    Function.Surjective (fun x : S 0 ⟶ Z => x ≫ red) ∧
    ∀ x : S 0 ⟶ Z, x ≫ red = 0 → ∃ y : S 0 ⟶ Z, p • y = x := by
  let t := z.symm 1
  have repr (x : S 0 ⟶ Z) : z x • t = x := by
    apply z.injective
    simp [t]
  let a := u.hom ≫ MonObj.one (X := F)
  obtain ⟨w,hw⟩ := hf a
  let red := z w • f
  have ht : t ≫ red = a := by
    unfold red; rw [Preadditive.comp_zsmul,← Preadditive.zsmul_comp,repr]
    exact hw
  have hn : l a ≠ 0 := (map_ne_zero_iff l l.injective).mpr (field_id u l).1
  refine ⟨u.inv ≫ t,red,by simp [t],⟨?_,?_⟩,?_,?_,?_⟩
  · intro m n h
    have eq := congrArg (fun x => z (u.hom ≫ x)) h
    simpa [Preadditive.comp_zsmul,t,zsmul_eq_mul] using eq
  · intro x
    exact ⟨z (u.hom ≫ x),by dsimp only; rw [← Preadditive.comp_zsmul,repr,u.inv_hom_id_assoc]⟩
  · rw [Category.assoc,ht]; exact u.inv_hom_id_assoc _
  · intro x
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective (l x / l a)
    refine ⟨k • t,l.injective ?_⟩
    dsimp only
    rw [Preadditive.zsmul_comp,ht,map_zsmul,zsmul_eq_mul,hk,div_mul_cancel₀ _ hn]
  intro x hx
  have he : (z x : ZMod p) * l a = 0 := by
    rw [← zsmul_eq_mul,← map_zsmul,← ht,← Preadditive.zsmul_comp,repr,hx,map_zero]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((mul_eq_zero.mp he).resolve_right hn)
  exact ⟨z.symm k,z.injective (by rw [map_nsmul,z.apply_symm_apply,hk,nsmul_eq_mul])⟩
end

section
variable {C : Type 1} [Category.{1} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  [∀ X : C, (tensorLeft X).Additive] [∀ X : C, (tensorRight X).Additive]
  {S : ℤ → C} {F Z W : C} [MonObj F] {p : ℕ} [Fact p.Prime]
  (e : C ≌ stableCategory.{0})
include e in
/-- The lift of reduction across the cone is an isomorphism on stable groups. -/
lemma cone_equivalence (u : S 0 ≅ 𝟙_ C)
    (ms : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
    (z : (S 0 ⟶ Z) ≃+ ℤ)
    (off : ∀ j : ℤ, j ≠ 0 → Subsingleton (S j ⟶ Z))
    (offF : ∀ j : ℤ, j ≠ 0 → Subsingleton (S j ⟶ F))
    (red : Z ⟶ F)
    (surj : Function.Surjective (fun x : S 0 ⟶ Z => x ≫ red))
    (ker : ∀ x : S 0 ⟶ Z, x ≫ red = 0 → ∃ y : S 0 ⟶ Z, p • y = x)
    (i : Z ⟶ W) (d : W ⟶ S 1 ⊗ Z)
    (h1 : Out (p • 𝟙 Z) i) (h2 : Out i d) (h3 : Out d (p • 𝟙 _))
    (q : W ⟶ F) (hq : i ≫ q = red) :
    ∀ j, Function.Bijective (fun x : S j ⟶ W => x ≫ q) := by
  have tors (j : ℤ) (x : S j ⟶ Z) (h : p • x = 0) : x = 0 := by
    by_cases hj : j = 0
    · subst j
      apply z.injective
      have hh := congrArg z h
      rw [map_nsmul,nsmul_eq_mul,map_zero] at hh
      rw [map_zero]
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (show Nat.Prime p from Fact.out).ne_zero)
    exact (off j hj).elim _ _
  intro j
  have onto (x : S j ⟶ W) : ∃ y, y ≫ i = x := by
    apply (h2.into e _ x).mp
    let a := ModOperations.shiftHom ms u Z j 1
    apply a.symm.injective
    rw [map_zero]
    apply tors
    rw [← map_nsmul]
    have h := congrArg (fun f => x ≫ f) h3.vanish
    simp only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] at h
    rw [h,map_zero]
  have kill (x : S j ⟶ W) (h : x ≫ q = 0) : x = 0 := by
    obtain ⟨y,rfl⟩ := onto x
    rw [Category.assoc,hq] at h
    by_cases hj : j = 0
    · subst j
      obtain ⟨a,ha⟩ := ker y h
      exact (h1.into e _ y).mpr ⟨a,by dsimp only; rw [Preadditive.comp_nsmul,Category.comp_id,ha]⟩
    rw [(off j hj).elim y 0,zero_comp]
  constructor
  · intro a b hab
    exact sub_eq_zero.mp (kill (a-b) (by rw [Preadditive.sub_comp,sub_eq_zero]; exact hab))
  intro a
  by_cases hj : j = 0
  · subst j
    obtain ⟨x,hx⟩ := surj a
    exact ⟨x ≫ i,by dsimp only; rw [Category.assoc,hq]; exact hx⟩
  exact ⟨0,(offF j hj).elim _ _⟩

include e in
lemma inject_smash [∀ X : C, (tensorLeft X).IsLeftAdjoint] (red : Z ⟶ W)
    (h : Out (p • 𝟙 Z) red) (kill : p • 𝟙 F = 0) (T : C) :
    Function.Injective (fun x : T ⟶ F ⊗ Z => x ≫ F ◁ red) := by
  have hz : (tensorLeft F).map (p • 𝟙 Z) = 0 := by
    rw [Functor.map_nsmul,CategoryTheory.Functor.map_id]
    change p • 𝟙 (F ⊗ Z) = 0
    rw [← show (tensorRight Z).map (𝟙 F) = 𝟙 (F ⊗ Z) from CategoryTheory.Functor.map_id _ _,
      ← Functor.map_nsmul,kill,Functor.map_zero]
  intro x y hxy
  obtain ⟨a,ha⟩ := ((h.map (tensorLeft F)).into e T (x-y)).mp
    (by dsimp only; rw [Preadditive.sub_comp,sub_eq_zero]; exact hxy)
  dsimp only at ha
  rw [hz,comp_zero] at ha
  exact sub_eq_zero.mp ha.symm
end

section
variable {C : Type 1} [Category.{1} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  [∀ X : C, (tensorLeft X).Additive] [∀ X : C, (tensorRight X).Additive]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {S : ℤ → C} {F Z : C} [MonObj F] {p : ℕ} [Fact p.Prime]
  (e : C ≌ stableCategory.{0})

include e in
/-- The boundary followed by suspended reduction is nonzero by exactness
out of the suspension. After smashing, suspended reduction is injective. -/
lemma bockstein [Functor.Faithful (tensorLeft (S 1))]
    (red : Z ⟶ F) (d : F ⟶ S 1 ⊗ Z)
    (h1 : Out (p • 𝟙 Z) red) (h2 : Out red d) (h3 : Out d (p • 𝟙 _))
    (kill : p • 𝟙 F = 0) (nonzero : red ≠ 0) :
    ∃ β : F ⟶ S 1 ⊗ F, β ≠ 0 ∧
      (∀ j : ℤ, Function.Injective (fun a : S j ⟶ F ⊗ Z => a ≫ F ◁ red)) ∧
      ∀ j : ℤ, Function.Exact (fun a : S j ⟶ F ⊗ Z => a ≫ F ◁ red) (fun a => a ≫ F ◁ β) := by
  let G := tensorLeft (S 1)
  refine ⟨d ≫ G.map red,?_,fun j => inject_smash e red h1 kill _,?_⟩
  · intro hz
    obtain ⟨f,hf⟩ := (h3 _ (G.map red)).mp hz
    have z : p • 𝟙 (G.obj F) = 0 := by rw [← G.map_id,← G.map_nsmul,kill,G.map_zero]
    dsimp only at hf
    have h : G.map red = 0 := by
      rw [← hf,Preadditive.nsmul_comp,Category.id_comp,← Category.comp_id f,
        ← Preadditive.comp_nsmul,z,comp_zero]
    exact nonzero (G.map_injective (h.trans (G.map_zero _ _).symm))
  have shifted : Out (p • 𝟙 (G.obj Z)) (G.map red) := by
    simpa only [G.map_nsmul,G.map_id] using h1.map G
  intro j a
  have inj := inject_smash e (G.map red) shifted kill (S j)
  change a ≫ F ◁ (d ≫ G.map red) = 0 ↔ _
  rw [whiskerLeft_comp,← Category.assoc]
  have iff : (a ≫ F ◁ d) ≫ F ◁ G.map red = 0 ↔ a ≫ F ◁ d = 0 :=
    ⟨fun h => inj (h.trans zero_comp.symm),fun h => by rw [h,zero_comp]⟩
  exact iff.trans ((h2.map (tensorLeft F)).into e (S j) a)
end

set_option maxHeartbeats 3500000
def Reduction (p : ℕ) (P : Presentation.{0}) [Preadditive Ho.{0}]
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p))) : Prop :=
  letI := P.derived
  letI := P.braiding
  let F := underlying P (OrthogonalSpec.restrict (EMSpec.HSp h))
  ∀ (_ : MonObj F) (_ : IsCommMonObj F) (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (u : S 0 ≅ 𝟙_ Ho.{0}),
    (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
    Duality F S (field.{0} p) →
    ∃ hz : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB ℤ),
      let Z := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hz))
      ∃ (η : 𝟙_ Ho.{0} ⟶ Z) (red : Z ⟶ F) (β : F ⟶ S 1 ⊗ F),
        groupIso P S π (OrthogonalSpec.restrict (EMSpec.HSp hz)) 0 (u.hom ≫ η) =
          EMSpec.stabilize hz (EMSpec.gen 0 (OrthogonalSpec.unit 0) (1 : ℤ)) ∧
        Function.Bijective (fun n : ℤ => n • η) ∧ η ≫ red = MonObj.one ∧ β ≠ 0 ∧
        (∀ j : ℤ, Function.Injective (fun a : S j ⟶ F ⊗ Z => a ≫ F ◁ red)) ∧
        ∀ j : ℤ, Function.Exact (fun a : S j ⟶ F ⊗ Z => a ≫ F ◁ red) (fun a => a ≫ F ◁ β)

open CategoryTheory.Limits ModOperations.Coefficients
theorem assembly (hred : ∀ p : ℕ, p.Prime → ∀ (P : Presentation.{0})
    (_ : Preadditive Ho.{0}) h, Reduction p P h) : ThomIntegralTargetSpec.target := by
  intro p hp M g
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨(MilnorCoextension.cofree p hp M g).2,comparison M,?_⟩
  intro P pre h
  let := P.derived
  let := P.braiding
  intro monF comm S π u m ξ τ nat hd neg hu ht
  obtain ⟨e,hk,hb,_,hc⟩ := ht
  obtain ⟨hz,η,red,β,_,hη,hr,hn,hi,he⟩ := hred p hp P pre h monF comm S π u nat hd
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let := RightBasis.leftAdjoints P
  let := fun Y : Ho.{0} => RightBasis.additiveTensor (tensorRight Y)
  let adjL (Y : Ho.{0}) : (tensorLeft Y).IsLeftAdjoint :=
    ((Adjunction.ofIsLeftAdjoint (tensorRight Y)).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight Y).symm).isLeftAdjoint
  let := fun Y : Ho.{0} => RightBasis.additiveTensor (tensorLeft Y)
  have ms := (sphereSmash P S (fun j => (identifySphere P S π nat j).some)).1
  let : (tensorLeft (S 1)).Faithful := inferInstanceAs (ModOperations.cancelSphere ms u 1).functor.Faithful
  refine ⟨hz,η,red,e,hk,hη,hr,?_,?_,fun T R d U _ _ => smash η hd _⟩
  · rw [← whiskerLeft_comp,hr]
    exact (coord_unit e u m ξ τ hk hu).symm
  exact identify_of_exact M m (rep e u m ξ τ) red β hd neg
    (coordinates e u m ξ τ hb) hc hn hi he

theorem reduction (p : ℕ) (hp : p.Prime) (P : Presentation.{0})
    [Preadditive Ho.{0}] (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p))) :
    Reduction p P h := by
  let : Fact p.Prime := ⟨hp⟩
  let := P.derived
  let := P.braiding
  intro m c S π u nat hd
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let := RightBasis.leftAdjoints P
  let := fun Y : Ho.{0} => RightBasis.additiveTensor (tensorRight Y)
  let adjL (Y : Ho.{0}) : (tensorLeft Y).IsLeftAdjoint :=
    ((Adjunction.ofIsLeftAdjoint (tensorRight Y)).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight Y).symm).isLeftAdjoint
  let := fun Y : Ho.{0} => RightBasis.additiveTensor (tensorLeft Y)
  let : HasFiniteCoproducts Ho.{0} := hasFiniteCoproducts_of_hasCoproducts _
  let : HasBinaryBiproducts Ho.{0} := HasBinaryBiproducts.of_hasBinaryCoproducts
  let : HasZeroObject Ho.{0} := Preadditive.hasZeroObject_of_hasCoproduct.{0} _
  let a := fun j => (identifySphere P S π nat j).some
  have ms := (sphereSmash P S a).1
  let : (tensorLeft (S 1)).Faithful := inferInstanceAs (ModOperations.cancelSphere ms u 1).functor.Faithful
  let hz := Linearize.spectrum ℤ
  let X := OrthogonalSpec.restrict (EMSpec.HSp hz)
  let Y := OrthogonalSpec.restrict (EMSpec.HSp h)
  let Z := underlying P X
  let F := underlying P Y
  obtain ⟨⟨z,zn⟩,zo⟩ := EM.groupsH ℤ
  obtain ⟨_,⟨l⟩,lo⟩ := Linearize.stable (field.{0} p) h
  let zi : (S 0 ⟶ Z) ≃+ ℤ := (groupIso P S π X 0).trans z.symm
  let li : (S 0 ⟶ F) ≃+ ZMod p := ((groupIso P S π Y 0).trans l).trans AddEquiv.ulift
  let f : ℤ →ₗ[ℤ] field.{0} p :=
    (AddEquiv.ulift.symm.toAddMonoidHom.comp (Int.castAddHom (ZMod p))).toIntLinearMap
  have hf : Function.Surjective f := AddEquiv.ulift.symm.surjective.comp ZMod.intCast_surjective
  let g : X ⟶ Y := OrthogonalSpec.restriction.map
    (show EMSpec.HSp hz ⟶ EMSpec.HSp h from onCoeff hz h f)
  obtain ⟨η,red,hgen,gen,runit,surj,ker⟩ := generators u li zi
    (P.comparison.functor.map (L.map g)) (sphereSurj P S π X g (surjSphere hz h f hf) nat)
  obtain ⟨hn,kill⟩ := field_id u li
  obtain ⟨W,i,d,h1,h2,h3⟩ := cone P S a X p
  have hkill : (p • 𝟙 Z) ≫ red = 0 := by
    rw [Preadditive.nsmul_comp,Category.id_comp,← Category.comp_id red,← Preadditive.comp_nsmul,
      kill,comp_zero]
  obtain ⟨q,hq⟩ := (h1 F red).mp hkill
  change i ≫ q = red at hq
  have iq : IsIso q := detects P S π nat q (cone_equivalence P.comparison.symm u ms zi
    (fun j hj => ⟨fun x y => (groupIso P S π X j).injective ((zo j hj).elim _ _)⟩)
    (fun j hj => ⟨fun x y => (groupIso P S π Y j).injective ((lo j hj).elim _ _)⟩)
    red surj ker i d h1 h2 h3 q hq)
  let b := inv q ≫ d
  have t1 : Out (p • 𝟙 Z) red :=
    h1.transfer (Iso.refl _) (Iso.refl _) (asIso q) (by simp) (by simpa using hq)
  have t2 : Out red b :=
    h2.transfer (Iso.refl _) (asIso q) (Iso.refl _) (by simpa using hq) (by simp [b])
  have t3 : Out b (p • 𝟙 _) :=
    h3.transfer (asIso q) (Iso.refl _) (Iso.refl _) (by simp [b]) (by simp)
  have nr : red ≠ 0 := by
    intro e
    apply hn
    rw [← runit,e,comp_zero,comp_zero]
  obtain ⟨β,hnβ,hin,he⟩ := bockstein P.comparison.symm red b t1 t2 t3 kill nr
  refine ⟨hz,η,red,β,?_,gen,runit,hnβ,hin,he⟩
  exact (z.symm_apply_eq.mp hgen).trans (zn 1)

theorem target : ThomIntegralTargetSpec.target := assembly (fun p hp P _ h => reduction p hp P h)
end IndexGeometry.TOP05.ThomIntegralTarget
