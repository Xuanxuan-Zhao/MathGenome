import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ModShiftNaturality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ModSuspensionTest
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModOperations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentNormalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMCellComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RightBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentLetters
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMSphereAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentExternal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMHomologyRigidity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresent

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations
open ModOperationsSpec EMRepresentSpec EMNormalization CofiberSpec
universe u
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section
variable {ι : Family.{u}} (hr : Represents ι)
  {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  {X Y : BasedSpace.{u}} {n m : ℕ}
include hr in
lemma representative (hx : Nonempty (Spaces.basedCells X)) (x : H X A n) :
    ∃ f : BasedMap X (K A n), ev ι f = x := by
  obtain ⟨e,he,_⟩ := hr A n X hx
  obtain ⟨z,rfl⟩ := e.surjective x
  induction z using Quotient.inductionOn with
  | _ f => exact ⟨f,(he f).symm⟩

include hr in
lemma pullIdentity (hx : Nonempty (Spaces.basedCells X)) (x : H X A n) :
    pullH (.id X) A n x = x := by
  obtain ⟨f,rfl⟩ := representative hr hx x
  exact (pull_comp (.id X) f (ι A n)).symm

include hr in
lemma sameValue (hx : Nonempty (Spaces.basedCells X))
    {f g : BasedMap X (K A n)} (h : ev ι f = ev ι g) (v : H (K A n) B m) :
    pullH f B m v = pullH g B m v := by
  obtain ⟨e,he,_⟩ := hr A n X hx
  have hfg := e.injective ((he f).trans (h.trans (he g).symm))
  obtain ⟨u⟩ := (show f.hom.HomotopicRel g.hom {X.point} from Quotient.exact hfg)
  have hh : P202Specs.PrismHomotopy.PairHomotopy (SmashSpec.pointed f) (SmashSpec.pointed g) :=
    ⟨u.toHomotopy, by
      rintro t ⟨x,hx'⟩
      exact (u.eq_fst t hx').trans ((congrArg f (show x = X.point from hx')).trans f.point_eq)⟩
  exact ConcreteCategory.congr_hom ((Ordinary.homotopy B).2 hh (m : ℤ)).2 v

include hr in
lemma induced (hx : Nonempty (Spaces.basedCells X)) (v : H (K A n) B m) :
    ∃ t : H X A n → H X B m, ∀ f : BasedMap X (K A n), t (ev ι f) = pullH f B m v := by
  choose f hf using fun x : H X A n => representative hr hx x
  exact ⟨fun x => pullH (f x) B m v, fun g => sameValue hr hx (hf (ev ι g)) v⟩
end

theorem classification : ModOperationsSpec.classification.{u} := by
  intro ι hr hs A B _ _ k l h c
  let D (n : ℕ) : Cohomology.CW.{u} := ⟨K A n,h.convenient n,c n⟩
  let sc (n : ℕ) := (EMCellComparison.susp_object (D n)).2
  intro eval
  constructor
  · intro t ht n
    have e := ht.2 n _ (c _) (sc _) _ _ (hs A h (k+n)).1
    unfold ev at e
    erw [ht.1 (n+1) _ _ (sc (k+n)) (c (k+(n+1))) (sigma A h (k+n))] at e
    exact e
  intro v hv
  choose t ht using fun n (X : BasedSpace.{u}) hx => induced hr (X := X) hx (v n)
  have et : eval t = v := by
    funext n
    have i : ev ι (.id (K A (k+n))) = ι A (k+n) := pullIdentity hr (c _) _
    exact (congrArg (t n _ (c _)) i.symm).trans
      ((ht n _ (c _) _).trans (pullIdentity hr (c _) _))
  refine ⟨t,⟨⟨?_,?_⟩,et⟩,?_⟩
  · intro n X Y hx hy f a
    obtain ⟨g,rfl⟩ := representative hr hy a
    have e : pullH f A _ (ev ι g) = ev ι (g.comp f) := (pull_comp f g _).symm
    rw [e,ht,ht,pull_comp]
  · intro n X hx sx a b hab
    obtain ⟨g,rfl⟩ := representative hr hx a
    have e := suspended_unique hab ((hs A h (k+n)).2 X hx g)
    subst b
    rw [ht,ht,pull_comp]
    exact suspended_pull (hv n) g hx
  · rintro u ⟨hu,eu⟩
    funext n X hx x
    obtain ⟨g,rfl⟩ := representative hr hx x
    rw [ht]
    exact (hu.1 n X _ hx (c _) g _).trans
      (congrArg (pullH g B _) (congrFun eu n))


open BraidedCategory RightBasisSpec
section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  {E X T U : C} [MonObj E]

lemma evalUnit (b : X ⟶ T ⊗ E) :
    (λ_ X).inv ≫ MonObj.one ▷ X ≫ evalMap E b = b := by
  rw [evalMap, braiding_naturality_left_assoc, braiding_tensorUnit_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, RightBasis.onGenerator]

omit [SymmetricCategory C] in
lemma shiftedExtend (a : E ⟶ U ⊗ E) (b : X ⟶ T ⊗ E) :
    extend E (composeOp E a b) =
      b ▷ E ≫ (α_ T E E).hom ≫ T ◁ extend E a ≫ (α_ T U E).inv := by
  simp only [composeOp, extend, comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [← Iso.hom_inv_id_assoc (α_ T E E) ((T ◁ a) ▷ E ≫ _), ← associator_inv_naturality_middle_assoc, pentagon_inv_inv_hom_hom_inv_assoc,
      associator_inv_naturality_right]

/-- At X = E the inserted unit induces the coproduct. At general X the
same identity evaluates the action against the coaction on homology. -/
lemma composition (a : E ⟶ U ⊗ E) (b : X ⟶ T ⊗ E) :
    evalMap E (composeOp E a b) = coact E X ≫ contract E a b := by
  rw [contract,coact,← whiskerLeft_comp_assoc,Category.assoc,evalUnit]
  rw [evalMap,shiftedExtend,← braiding_naturality_right_assoc,
      braiding_tensor_right_hom,evalMap]
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
end

open CategoryTheory.Limits
open scoped Classical DirectSum
section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C]
  {E X T : C} [MonObj E] {I : Type u} {D : I → C}
  (b : ∀ i, D i ⟶ X ⊗ E)
  (hw : IsColimit (Cofan.mk _ (fun i => extend E (b i))))

include hw in
lemma extendCoordinates [(tensorRight E).IsLeftAdjoint]
    (v : ∀ i, D i ⟶ T ⊗ E) :
    ∃ f : X ⟶ T ⊗ E, ∀ i, b i ≫ extend E f = v i := by
  let q := Cofan.IsColimit.desc hw (fun i => extend E (v i))
  have hq i : extend E (b i) ≫ q = extend E (v i) :=
    Cofan.IsColimit.fac hw _ i
  have linear : extend E (𝟙 (X ⊗ E)) ≫ q = extend E q := by
    have hm := isColimitCofanMkObjOfIsColimit (tensorRight E) (fun i => D i ⊗ E)
      (fun i => extend E (b i)) hw
    apply Cofan.IsColimit.hom_ext hm
    intro i
    change extend E (b i) ▷ E ≫ _ ≫ q = extend E (b i) ▷ E ≫ extend E q
    have pre {A B : C} (g : A ⟶ B) {Y : C} (f : B ⟶ Y ⊗ E) :
        g ▷ E ≫ extend E f = extend E (g ≫ f) := by simp only [extend,comp_whiskerRight,Category.assoc]
    have lin {Y : C} (x : D i ⟶ Y ⊗ E) :
        extend E (extend E x) = extend E (𝟙 (D i ⊗ E)) ≫ extend E x := by
      simpa only [Category.id_comp] using RightBasis.assoc (𝟙 (D i ⊗ E)) x
    rw [← Category.assoc,pre,Category.comp_id,pre,hq,lin,lin,Category.assoc,hq]
  let η := (ρ_ X).inv ≫ X ◁ (MonObj.one (X := E))
  have he : extend E (η ≫ q) = q := by
    rw [show extend E (η ≫ q) = η ▷ E ≫ extend E q by
      simp only [extend,comp_whiskerRight,Category.assoc], ← linear, ← Category.assoc]
    have h : η ▷ E ≫ extend E (𝟙 (X ⊗ E)) = 𝟙 _ := by
      simpa only [extend,id_whiskerRight,Category.id_comp] using RightBasis.extendGenerator X E
    rw [h,Category.id_comp]
  refine ⟨η ≫ q, fun i => ?_⟩
  rw [he,← RightBasis.onGenerator (b i),Category.assoc,Category.assoc,hq,RightBasis.onGenerator]
end

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C]
  [Preadditive C] {E X : C} [MonObj E] [(tensorRight E).Additive]
  {S : ℤ → C} {I : Type u} {d : I → ℤ} {b : ∀ i, S (d i) ⟶ X ⊗ E}
  {F : Type u} [AddCommGroup F] {j : ℤ}

def pairing (X : C) (c : (S j ⟶ S j ⊗ E) ≃+ F) :
    (X ⟶ S j ⊗ E) →+ ((S j ⟶ X ⊗ E) →+ F) where
  toFun f := c.toAddMonoidHom.comp (post (S j) (extend E f))
  map_zero' := by
    ext x
    change c (x ≫ extend E (0 : X ⟶ S j ⊗ E)) = 0
    have h : (0 : X ⟶ S j ⊗ E) ▷ E = 0 := (tensorRight E).map_zero _ _
    simp [extend,h]
  map_add' f g := by
    ext x
    change c (x ≫ extend E (f+g)) = c (x ≫ extend E f) + c (x ≫ extend E g)
    have h : (f+g) ▷ E = f ▷ E + g ▷ E := (tensorRight E).map_add
    simp only [extend,h,Preadditive.comp_add,Preadditive.add_comp,map_add]

lemma dualBasis [(tensorRight E).IsLeftAdjoint] (hb : Basis E S d b)
    (hw : IsColimit (Cofan.mk _ (fun i => extend E (b i))))
    (c : (S j ⟶ S j ⊗ E) ≃+ F)
    (off : ∀ i, i ≠ j → Subsingleton (S i ⟶ S j ⊗ E))
    (off' : ∀ i, i ≠ j → Subsingleton (S j ⟶ S i ⊗ E))
    (cyclic : ∀ y : S j ⟶ S j ⊗ E, ∃ n : ℤ,
      y = n • ((ρ_ (S j)).inv ≫ S j ◁ MonObj.one)) :
    Function.Bijective (pairing X c) := by
  constructor
  · intro f g he
    have h (i) : b i ≫ extend E f = b i ≫ extend E g := by
      by_cases hi : d i = j
      · subst j
        exact c.injective (DFunLike.congr_fun he (b i))
      · exact (off _ hi).elim _ _
    have e : extend E f = extend E g := by
      apply Cofan.IsColimit.hom_ext hw
      intro i
      exact (RightBasis.assoc (b i) f).symm.trans
        ((congrArg (extend E) (h i)).trans (RightBasis.assoc (b i) g))
    rw [← RightBasis.onGenerator f,← RightBasis.onGenerator g,e]
  · intro L
    have aux (i) : ∃ v : S (d i) ⟶ S j ⊗ E,
        ∀ y : S j ⟶ S (d i) ⊗ E, c (y ≫ extend E v) = L (y ≫ extend E (b i)) := by
      by_cases hi : d i = j
      · subst j
        refine ⟨c.symm (L (b i)),fun y => ?_⟩
        obtain ⟨n,rfl⟩ := cyclic y
        simp only [Preadditive.zsmul_comp,Category.assoc,RightBasis.onGenerator,
          map_zsmul,AddEquiv.apply_symm_apply]
      · refine ⟨0,fun y => ?_⟩
        rw [(off' _ hi).elim y 0]
        simp
    choose v hv using aux
    obtain ⟨f,hf⟩ := extendCoordinates b hw v
    refine ⟨f,?_⟩
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := (hb j).surjective x
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | of i y =>
      rw [DirectSum.toAddMonoid_of]
      change c ((y ≫ extend E (b i)) ≫ extend E f) = L (y ≫ extend E (b i))
      rw [Category.assoc,← RightBasis.assoc,hf,hv]
end

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] [(tensorRight E).Additive]
  [(tensorRight E).IsLeftAdjoint] {S : ℤ → C} {F : Type u} [AddCommGroup F]

theorem dualityOfBases
    (compare : ∀ X, Comparison E S X)
    (bases : ∀ X, ∃ (I : Type u) (d : I → ℤ) (b : ∀ i, S (d i) ⟶ X ⊗ E), Basis E S d b)
    (coeff : ∀ j, (S j ⟶ S j ⊗ E) ≃+ F)
    (off : ∀ i j, i ≠ j → Subsingleton (S i ⟶ S j ⊗ E))
    (cyclic : ∀ j (y : S j ⟶ S j ⊗ E), ∃ n : ℤ,
      y = n • ((ρ_ (S j)).inv ≫ S j ◁ MonObj.one)) :
    Duality E S F := by
  constructor
  · intro X
    obtain ⟨I,d,b,hb⟩ := bases X
    exact (compare X d b hb).2
  intro j
  refine ⟨coeff j,fun i hi => off i j hi,fun X => ?_⟩
  obtain ⟨I,d,b,hb⟩ := bases X
  obtain ⟨hw⟩ := (compare X d b hb).1
  let e := AddEquiv.ofBijective _ (dualBasis hb hw (coeff j) (fun i hi => off i j hi)
    (fun i hi => off j i hi.symm) (cyclic j))
  let τ : ((S j ⟶ X ⊗ E) →+ F) ≃+ ((S j ⟶ E ⊗ X) →+ F) :=
    { toFun L := L.comp (post (S j) (β_ E X).hom)
      invFun L := L.comp (post (S j) (β_ E X).inv)
      left_inv L := by ext x; change L ((x ≫ _) ≫ _) = L x; simp
      right_inv L := by ext x; change L ((x ≫ _) ≫ _) = L x; simp
      map_add' _ _ := rfl }
  refine ⟨e.trans τ,fun f x => ?_⟩
  change coeff j ((x ≫ (β_ E X).hom) ≫ extend E f) = _
  rw [Category.assoc,evalMap]
end
section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  {E X Y T U : C} [MonObj E] [IsCommMonObj E]
open scoped MonObj
@[reassoc] lemma swap (E X Y : C) :
    tensorμ E X E Y ≫ (β_ (E ⊗ E) (X ⊗ Y)).hom =
    ((β_ E X).hom ⊗ₘ (β_ E Y).hom) ≫ tensorμ X E Y E := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding X E, MonoidalCategory.tensorHom_def]

lemma rightCartan (f : X ⟶ T ⊗ E) (g : Y ⟶ U ⊗ E) :
    tensorμ X E Y E ≫ (X ⊗ Y) ◁ μ[E] ≫ extend E (cross E f g) =
    cross E (extend E f) (extend E g) := by
  have h := tensorμ_natural f (𝟙 E) g (𝟙 E)
  have k := tensorμ_natural (𝟙 T) μ[E] (𝟙 U) μ[E]
  simp only [tensorHom_id,id_tensorHom,id_whiskerRight] at h k
  simp only [cross,extend,comp_whiskerRight,Category.assoc]
  rw [whisker_exchange_assoc,whisker_exchange_assoc,whisker_exchange_assoc,
    associator_naturality_right_assoc,associator_naturality_middle_assoc,
    ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    ← Category.assoc (T ◁ μ[E] ⊗ₘ U ◁ μ[E]), k, Category.assoc,
    ← Category.assoc, ← h, Category.assoc, associator_monoidal_assoc]
  simp only [← whiskerLeft_comp, ← MonoidalCategory.tensorHom_def_assoc, MonObj.mul_mul_mul_comm]

lemma cartan (f : X ⟶ T ⊗ E) (g : Y ⟶ U ⊗ E) :
    homCross E X Y ≫ evalMap E (cross E f g) =
      cross E (evalMap E f) (evalMap E g) := by
  rw [homCross,evalMap,Category.assoc,braiding_naturality_left_assoc,swap_assoc,rightCartan]
  simp only [cross,evalMap,← tensorHom_comp_tensorHom,Category.assoc]

theorem identities (E : C) [MonObj E] [IsCommMonObj E] : ModOperationsSpec.identities E :=
  ⟨fun _ _ _ => composition,fun _ _ _ _ => cartan⟩
end
open scoped Classical DirectSum

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ}

lemma cyclicCoeff {G : Type*} [AddCommGroup G] (e : G ≃+ ZMod p)
    {x : G} (hx : e x = 1) (y : G) : ∃ n : ℤ, y = n • x := by
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective (e y)
  exact ⟨n,e.injective (by rw [map_zsmul,hx,zsmul_one,hn])⟩

lemma assembleBasis {X : C} (I : ℤ → Type u)
    (r : ∀ n, (S n ⟶ X ⊗ E) ≃+ (I n →₀ ZMod p))
    (c : ∀ n, (S n ⟶ S n ⊗ E) ≃+ ZMod p)
    (unit : ∀ n, c n ((ρ_ (S n)).inv ≫ S n ◁ MonObj.one) = 1)
    (off : ∀ i j, i ≠ j → Subsingleton (S i ⟶ S j ⊗ E)) :
    Basis E S (Sigma.fst : (Σ j, I j) → ℤ)
      (fun i => (r i.1).symm (Finsupp.single i.2 1)) := by
  let : DecidableEq (Σ j, I j) := Classical.typeDecidableEq _
  let b (i : Σ j, I j) := (r i.1).symm (Finsupp.single i.2 1)
  intro n
  let D := fun i : Σ j, I j => (S n ⟶ S i.1 ⊗ E)
  let q : (⨁ i, D i) →+ (S n ⟶ X ⊗ E) :=
    DirectSum.toAddMonoid fun i => post (S n) (extend E (b i))
  let g : (I n →₀ ZMod p) →+ (⨁ i, D i) :=
    Finsupp.liftAddHom fun i => (DirectSum.of D ⟨n,i⟩).comp (c n).symm.toAddMonoidHom
  have hg i x : g (Finsupp.single i x) = DirectSum.of D ⟨n,i⟩ ((c n).symm x) :=
    Finsupp.liftAddHom_apply_single _ i x
  have hq i y : q (DirectSum.of D i y) = y ≫ extend E (b i) :=
    DirectSum.toAddMonoid_of _ i y
  have eq (i : I n) (y : S n ⟶ S n ⊗ E) :
      r n (q (DirectSum.of D ⟨n,i⟩ y)) = Finsupp.single i (c n y) := by
    obtain ⟨m,rfl⟩ := cyclicCoeff (c n) (unit n) y
    rw [hq,Preadditive.zsmul_comp,Category.assoc,RightBasis.onGenerator,map_zsmul,map_zsmul,unit]
    change m • r n ((r n).symm _) = _
    rw [AddEquiv.apply_symm_apply]
    exact (map_zsmul (Finsupp.singleAddHom i) m (1 : ZMod p)).symm
  change Function.Bijective q
  constructor
  · have left : (g.comp ((r n).toAddMonoidHom.comp q)) = AddMonoidHom.id _ := by
      apply DirectSum.addHom_ext
      rintro ⟨j,i⟩ y
      by_cases h : n = j
      · subst j
        change g (r n (q (DirectSum.of D ⟨n,i⟩ y))) = DirectSum.of D ⟨n,i⟩ y
        rw [eq,hg,AddEquiv.symm_apply_apply]
      · rw [show y = 0 from (off n j h).elim _ _]
        simp
    intro x y h
    exact (DFunLike.congr_fun left x).symm.trans
      ((congrArg (fun z => g (r n z)) h).trans (DFunLike.congr_fun left y))
  · have right : ((r n).toAddMonoidHom.comp (q.comp g)) = AddMonoidHom.id _ := by
      apply Finsupp.addHom_ext
      intro i x
      change r n (q (g (Finsupp.single i x))) = Finsupp.single i x
      rw [hg,eq,AddEquiv.apply_symm_apply]
    exact fun x => ⟨g (r n x),(r n).injective (DFunLike.congr_fun right (r n x))⟩
end

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ} [Fact p.Prime]

lemma fieldBases (X : C) (G : ℤ → AddCommGrpCat.{u})
    (e : ∀ n, (S n ⟶ X ⊗ E) ≃+ G n)
    (c : ∀ n, (S n ⟶ S n ⊗ E) ≃+ ZMod p)
    (unit : ∀ n, c n ((ρ_ (S n)).inv ≫ S n ◁ MonObj.one) = 1)
    (off : ∀ i j, i ≠ j → Subsingleton (S i ⟶ S j ⊗ E)) :
    ∃ (I : Type u) (d : I → ℤ) (b : ∀ i, S (d i) ⟶ X ⊗ E), Basis E S d b := by
  have kill (n) (x : G n) : p • x = 0 := by
    obtain ⟨y,rfl⟩ := (e n).surjective x
    let η := (ρ_ (S n)).inv ≫ S n ◁ (MonObj.one (X := E))
    have h : p • η = 0 := (c n).injective (by
      rw [map_nsmul,show c n η = 1 from unit n,nsmul_one,ZMod.natCast_self,map_zero])
    rw [← map_nsmul,← RightBasis.onGenerator y,← Category.assoc,← Preadditive.nsmul_comp,h,
      Limits.zero_comp,map_zero]
  let modG (n) : Module (ZMod p) (G n) := AddCommGroup.zmodModule (kill n)
  let I (n) : Type u := Module.Basis.ofVectorSpaceIndex (ZMod p) (G n)
  let r (n) : (S n ⟶ X ⊗ E) ≃+ (I n →₀ ZMod p) :=
    (e n).trans (Module.Basis.ofVectorSpace (ZMod p) (G n)).repr.toAddEquiv
  exact ⟨_,_,_,assembleBasis I r c unit off⟩
end

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ} [Fact p.Prime]

def preIso {A B : C} (e : A ≅ B) (Z : C) : (B ⟶ Z) ≃+ (A ⟶ Z) where
  toFun f := e.hom ≫ f
  invFun g := e.inv ≫ g
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by rw [Preadditive.comp_add]

def cancelSphere (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
    (z : S 0 ≅ 𝟙_ C) (j : ℤ) : C ≌ C :=
  let t (i k : ℤ) (h : i+k=0) :=
    (tensorLeftTensor (S i) (S k)).symm ≪≫
      (tensoringLeft C).mapIso ((mul i k).some ≪≫ eqToIso (congrArg S h) ≪≫ z) ≪≫
      leftUnitorNatIso C
  CategoryTheory.Equivalence.mk (tensorLeft (S j)) (tensorLeft (S (-j)))
    (t (-j) j (neg_add_cancel j)).symm (t j (-j) (add_neg_cancel j))

def shiftHom [∀ X : C, (tensorLeft X).Additive]
    (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) (z : S 0 ≅ 𝟙_ C)
    (E : C) (i j : ℤ) : (S (i-j) ⟶ E) ≃+ (S i ⟶ S j ⊗ E) :=
  let e : (S (i-j) ⟶ E) ≃+ (S j ⊗ S (i-j) ⟶ S j ⊗ E) :=
    { toEquiv := (cancelSphere mul z j).fullyFaithfulFunctor.homEquiv
      map_add' := by intro a b; exact (tensorLeft (S j)).map_add (f := a) (g := b) }
  e.trans (preIso (eqToIso (congrArg S (show i = j + (i-j) by omega)) ≪≫
    (mul j (i-j)).some.symm) _)

lemma normalize [(tensorRight E).Additive] {T : C} (c : (T ⟶ T ⊗ E) ≃+ ZMod p) :
    ∃ d : (T ⟶ T ⊗ E) ≃+ ZMod p, d ((ρ_ T).inv ≫ T ◁ MonObj.one) = 1 := by
  let η := (ρ_ T).inv ≫ T ◁ (MonObj.one (X := E))
  have hn : c η ≠ 0 := by
    intro h
    have he : η = 0 := c.injective (h.trans (map_zero c).symm)
    have hz := RightBasis.extendGenerator T E
    change extend E η = _ at hz
    have hw : (0 : T ⟶ T ⊗ E) ▷ E = 0 := (tensorRight E).map_zero _ _
    rw [he,extend,hw,Limits.zero_comp] at hz
    have ht : c.symm 1 = 0 := by
      rw [← Category.comp_id (c.symm 1),← hz,Limits.comp_zero]
    exact one_ne_zero ((c.apply_symm_apply 1).symm.trans ((congrArg c ht).trans (map_zero c)))
  let a := c η
  let scale : ZMod p ≃+ ZMod p :=
    { toFun x := x / a
      invFun x := x * a
      left_inv x := div_mul_cancel₀ x hn
      right_inv x := mul_div_cancel_right₀ x hn
      map_add' x y := add_div x y a }
  exact ⟨c.trans scale, div_self hn⟩
end

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] [IsCommMonObj E] {S : ℤ → C} {p : ℕ} [Fact p.Prime]
  [∀ X : C, (tensorLeft X).Additive] [(tensorRight E).Additive]
  [(tensorRight E).IsLeftAdjoint]

theorem fieldDuality
    (G : ℤ → C → AddCommGrpCat.{u}) (e : ∀ j X, (S j ⟶ X) ≃+ G j X)
    (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) (z : S 0 ≅ 𝟙_ C)
    (compare : ∀ X, Comparison E S X)
    (e₀ : (S 0 ⟶ E) ≃+ field.{u} p)
    (vanish : ∀ i, i ≠ 0 → Subsingleton (S i ⟶ E)) :
    Duality E S (field.{u} p) ∧ ModOperationsSpec.identities E := by
  have off (i j : ℤ) (h : i ≠ j) : Subsingleton (S i ⟶ S j ⊗ E) := by
    let := vanish (i-j) (sub_ne_zero.mpr h)
    exact (shiftHom mul z E i j).symm.injective.subsingleton
  have norm (j : ℤ) : ∃ d : (S j ⟶ S j ⊗ E) ≃+ ZMod p,
      d ((ρ_ (S j)).inv ≫ S j ◁ MonObj.one) = 1 := by
    have a := (shiftHom mul z E j j).symm
    rw [sub_self] at a
    exact normalize ((a.trans e₀).trans AddEquiv.ulift)
  choose c hc using norm
  exact ⟨dualityOfBases compare
    (fun X => fieldBases X (fun j => G j (X ⊗ E)) (fun j => e j _) c hc off)
    (fun j => (c j).trans AddEquiv.ulift.symm) off
    (fun j => cyclicCoeff (c j) (hc j)), identities E⟩
end

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {F : Type u} [AddCommGroup F]

omit [Preadditive C] in
lemma evalNatural {X Y T : C} (a : X ⟶ Y) (f : Y ⟶ T ⊗ E) :
    evalMap E (a ≫ f) = E ◁ a ≫ evalMap E f := by
  simp only [evalMap,extend,comp_whiskerRight,Category.assoc,braiding_naturality_right_assoc]

/-- A telescope which computes the colimit in field homology detects maps
to shifted field coefficients and realizes every compatible family. -/
theorem glue (hd : Duality E S F) (j : ℤ)
    (G : C ⥤ AddCommGrpCat.{u})
    (e : ∀ X, (S j ⟶ X) ≃+ G.obj X)
    (nat : ∀ X Y (a : X ⟶ Y) x, e Y (x ≫ a) = G.map a (e X x))
    {J : Type u} [Category.{u} J] {D : J ⥤ C} (t : Cocone D)
    (ht : IsColimit ((tensorLeft E ⋙ G).mapCocone t))
    (v : ∀ i, D.obj i ⟶ S j ⊗ E)
    (hv : ∀ i k (a : i ⟶ k), D.map a ≫ v k = v i) :
    ∃! f : t.pt ⟶ S j ⊗ E, ∀ i, t.ι.app i ≫ f = v i := by
  obtain ⟨c,_,h⟩ := hd.2 j
  choose d hd' using h
  let H := tensorLeft E ⋙ G
  let value (X : C) (f : X ⟶ S j ⊗ E) : H.obj X ⟶ AddCommGrpCat.of F :=
    AddCommGrpCat.ofHom ((d X f).comp (e (E ⊗ X)).symm.toAddMonoidHom)
  have he (X : C) (f : X ⟶ S j ⊗ E) (x : S j ⟶ E ⊗ X) :
      value X f (e _ x) = d X f x := by
    change d X f ((e _).symm (e _ x)) = _
    rw [AddEquiv.symm_apply_apply]
  have hn {X Y : C} (a : X ⟶ Y) (f : Y ⟶ S j ⊗ E) :
      H.map a ≫ value Y f = value X (a ≫ f) := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y,rfl⟩ := (e (E ⊗ X)).surjective x
    change value Y f (G.map (E ◁ a) (e _ y)) = value X (a ≫ f) (e _ y)
    erw [← nat,he,he,hd',hd',evalNatural,Category.assoc]
  have hi (X : C) : Function.Injective (value X) := by
    intro f g eq
    apply (d X).injective
    ext x
    rw [← he,← he,eq]
  let u : Cocone (D ⋙ H) :=
    { pt := AddCommGrpCat.of F
      ι := { app := fun i => value _ (v i)
             naturality := by
               intro i k a
               change H.map (D.map a) ≫ value _ (v k) = value _ (v i) ≫ 𝟙 _
               rw [hn,hv,Category.comp_id] } }
  let w : H.obj t.pt ⟶ AddCommGrpCat.of F := ht.desc u
  let f := (d t.pt).symm (w.hom.comp (e _).toAddMonoidHom)
  have hf : value t.pt f = w := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y,rfl⟩ := (e (E ⊗ t.pt)).surjective x
    erw [he]
    exact DFunLike.congr_fun ((d t.pt).apply_symm_apply _) y
  refine ⟨f,fun i => hi _ ?_,fun g hg => hi _ ?_⟩
  · erw [← hn,hf]
    exact ht.fac u i
  · rw [hf]
    apply ht.hom_ext
    intro i
    change H.map (t.ι.app i) ≫ value _ g = H.map (t.ι.app i) ≫ w
    rw [hn,hg]
    exact (ht.fac u i).symm
end


open TheoriesSpec HomotopicalAlgebra
set_option maxHeartbeats 2000000 in
theorem telescopeOperations (P : Presentation.{u}) [Preadditive Ho.{u}]
    [Preadditive TelescopeSpec.H.{u}] (E : Ho.{u}) (S : ℤ → Ho.{u})
    (F : Type u) [AddCommGroup F] (j : ℤ)
    (e : ∀ X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ X Y (a : X ⟶ Y) x, e Y (x ≫ a) = (homotopy j).map a (e X x))
    {D : TelescopeSpec.J.{u} ⥤ TelescopeSpec.H.{u}} (c : Cocone D)
    (hc : TelescopeSpec.Tel D c) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj E], Duality E S F →
    ∀ (v : ∀ i, P.comparison.functor.obj (D.obj i) ⟶ S j ⊗ E),
      (∀ i k (a : i ⟶ k), P.comparison.functor.map (D.map a) ≫ v k = v i) →
      ∃! f : P.comparison.functor.obj c.pt ⟶ S j ⊗ E,
        ∀ i, P.comparison.functor.map (c.ι.app i) ≫ f = v i := by
  let := P.derived
  let := P.braiding
  intro _ hd v hv
  obtain ⟨G,⟨a⟩,col⟩ := Telescope.homotopy j
  apply glue hd j (homotopy j) e nat (P.comparison.functor.mapCocone c) _ v hv
  let := P.model
  let := P.strict
  let := P.sym
  let := P.closedCof
  let := P.descent
  let := (RightBasis.closed P).some
  have tel := Telescope.smash P.d P.maps P.weak_eq P.cof_eq P.comparison.symm
    P.restricts E D c hc
  let t := (tensorLeft E).mapCocone (P.comparison.functor.mapCocone c)
  exact IsColimit.mapCoconeEquiv (RightBasis.piIso P j G a) (c := t) (col _ _ tel).some

open TelescopeSpec (J next step)
section
variable {C : Type (u+1)} [Category.{u+1} C]
  {A B : Type u} [AddCommGroup A] [AddCommGroup B] {ι : Family.{u}}

/-- Compare with a telescope whose stage n represents evaluation on K(A,k+n).
Only the one-step structure map needs to be checked on the stages. -/
theorem compareStages
    (hr : Represents ι) (hs : SuspensionLaw ι) (k l : ℕ)
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A))
    (cells : ∀ m, Nonempty (Spaces.basedCells (K A m)))
    {D : J.{u} ⥤ C} (t : Cocone D) (Z : C)
    (lift : ∀ v : ∀ i, D.obj i ⟶ Z,
      (∀ i j (f : i ⟶ j), D.map f ≫ v j = v i) →
      ∃! a : t.pt ⟶ Z, ∀ i, t.ι.app i ≫ a = v i)
    (r : ∀ n : ℕ, (D.obj ⟨n⟩ ⟶ Z) ≃ EMRepresentSpec.H (K A (k+n)) B (l+n))
    (transition : ∀ (n : ℕ) x y, D.map (step ⟨n⟩) ≫ y = x ↔
      Suspended (r n x) (pullH (sigma A h (k+n)) B _ (r (n+1) y))) :
    ∃ w : (t.pt ⟶ Z) ≃ {v : Values A B k l // Stable A B k l v},
      ∀ a n, (w a).val n _ (cells _) (ι A (k+n)) = r n (t.ι.app ⟨n⟩ ≫ a) := by
  let ev₀ (v : Values A B k l) : Universal A B k l :=
    fun n => v n _ (cells _) (ι A (k+n))
  obtain ⟨necessary,sufficient⟩ := classification ι hr hs A B k l h cells
  let val (a : t.pt ⟶ Z) : Universal A B k l := fun n => r n (t.ι.app ⟨n⟩ ≫ a)
  have compat (a) : Compatible A B k l h (val a) :=
    fun n => (transition n _ _).mp (t.w_assoc (step ⟨n⟩) a)
  choose w hw using fun a => (sufficient _ (compat a)).exists
  let W := fun a => (⟨w a,(hw a).1⟩ : {v : Values A B k l // Stable A B k l v})
  have we (a) : ev₀ (W a).val = val a := (hw a).2
  have inj : Function.Injective W := by
    intro a b hab
    have he : val a = val b := (we a).symm.trans (by rw [hab,we])
    have u := lift (fun i => t.ι.app i ≫ a) (fun i j f => t.w_assoc f a)
    exact u.unique (fun _ => rfl) (fun i => (r i.down).injective (congrFun he.symm i.down))
  have surj : Function.Surjective W := by
    intro v
    have hv := necessary _ v.property
    let y (i : J.{u}) := (r i.down).symm (ev₀ v.val i.down)
    have hy (i) : D.map (step i) ≫ y (next i) = y i := by
      apply (transition i.down _ _).mpr
      simp only [y,next,Equiv.apply_symm_apply]
      exact hv i.down
    let := Triangles.additive.{u}.choose
    have ny (i j) (f : i ⟶ j) : D.map f ≫ y j = y i :=
      (Telescope.natural (F := D) (G := (Functor.const _).obj Z) y
        (fun i => (hy i).trans (Category.comp_id _).symm) f).trans (Category.comp_id _)
    obtain ⟨a,ha,_⟩ := lift y ny
    refine ⟨a,Subtype.ext ((sufficient _ hv).unique ⟨(W a).property,?_⟩ ⟨v.property,rfl⟩)⟩
    change ev₀ (W a).val = ev₀ v.val
    rw [we]
    funext n
    exact (congrArg (r n) (ha ⟨n⟩)).trans ((r n).apply_symm_apply _)
  exact ⟨Equiv.ofBijective W ⟨inj,surj⟩, fun a n => congrFun (we a) n⟩
end

open TheoriesSpec OrthogonalComparison OrthogonalSpec
theorem spectrumDuality (p : ℕ) [Fact p.Prime] (P : Presentation.{u}) [Preadditive Ho.{u}]
    (h : IsSpectrum (LinearizeSpec.HB (field.{u} p))) :
    letI := P.derived
    letI := P.braiding
    let E := underlying P (restrict (EMSpec.HSp h))
    ∀ [MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{u})
      (_ : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X),
      (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) → Nonempty (S 0 ≅ 𝟙_ Ho.{u}) →
      (∀ X, Comparison E S X) → Duality E S (field.{u} p) ∧ ModOperationsSpec.identities E := by
  let := P.derived
  let := P.braiding
  intro E _ _ S π mul z compare
  let R := EMSpec.HSp h
  let t := P.restricts.some.app R
  let iso : orthQ.obj R ≅ E :=
    (P.comparison.counitIso.app (orthQ.obj R)).symm ≪≫ P.comparison.functor.mapIso t
  let a (j) : (S j ⟶ E) ≃+ IndexGeometry.TOP05.Sequential.stableGroup (restrict R) j :=
    (π j E).trans (((homotopy j).mapIso iso.symm ≪≫
      (Theories.homotopyOnRepresentative j).app R).addCommGroupIsoToAddEquiv)
  let := RightBasis.coproducts.{u}
  let : HasCoproducts.{u} Ho.{u} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let adj := RightBasis.leftAdjoints P
  let add := fun Y : Ho.{u} => RightBasis.additiveTensor (tensorRight Y)
  let adjL (Y : Ho.{u}) : (tensorLeft Y).IsLeftAdjoint :=
    ((Adjunction.ofIsLeftAdjoint (tensorRight Y)).ofNatIsoLeft
      (tensorLeftIsoTensorRight Y).symm).isLeftAdjoint
  let addL := fun Y : Ho.{u} => RightBasis.additiveTensor (tensorLeft Y)
  have hh : EMSpec.groups h := EM.groupsH (field.{u} p)
  obtain ⟨⟨e,_⟩,hv⟩ := hh
  apply fieldDuality (fun j X => (homotopy j).obj X) π mul z.some compare
    ((a 0).trans e.symm)
  intro i hi
  let := hv i hi
  exact (a i).injective.subsingleton
end IndexGeometry.TOP05.ModOperations

namespace IndexGeometry.TOP05.ModOperations.Coefficients
open CategoryTheory.Limits HomotopicalAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
universe u
section
open Functor.LaxMonoidal
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]

/-- It suffices for the equations of a lifted multiplication to hold after localization. -/
lemma imageProduct (F : C ⥤ D) [F.Braided]
    {X : C} (i : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X)
    (left : F.map (i ▷ X ≫ m) = F.map (λ_ X).hom)
    (right : F.map (X ◁ i ≫ m) = F.map (ρ_ X).hom)
    (assoc : F.map (m ▷ X ≫ m) = F.map ((α_ X X X).hom ≫ X ◁ m ≫ m))
    (comm : F.map ((β_ X X).hom ≫ m) = F.map m) :
    ∃ R : MonObj (F.obj X), IsCommMonObj (F.obj X) ∧ R.mul = μ F X X ≫ F.map m := by
  let R : MonObj (F.obj X) :=
    { one := ε F ≫ F.map i
      mul := μ F X X ≫ F.map m
      one_mul := by simp [← F.map_comp,left]
      mul_one := by simp [← F.map_comp,right]
      mul_assoc := by
        simp only [comp_whiskerRight,whiskerLeft_comp,Category.assoc,
          μ_natural_left_assoc,μ_natural_right_assoc]
        rw [← F.map_comp,assoc]
        simp }
  refine ⟨R,⟨?_⟩,rfl⟩
  change (β_ _ _).hom ≫ μ F X X ≫ F.map m = μ F X X ≫ F.map m
  rw [← Functor.LaxBraided.braided_assoc,← F.map_comp,comm]

lemma transportProduct {X Y : C} [MonObj X] [IsCommMonObj X] (e : X ≅ Y) :
    ∃ R : MonObj Y, IsCommMonObj Y ∧
      (e.hom ⊗ₘ e.hom) ≫ R.mul = MonObj.mul ≫ e.hom := by
  let R := MonObj.ofIso e
  have eq : (e.hom ⊗ₘ e.hom) ≫ R.mul = MonObj.mul ≫ e.hom := by
    change _ ≫ (e.inv ⊗ₘ e.inv) ≫ MonObj.mul ≫ e.hom = _
    rw [tensorHom_comp_tensorHom_assoc,e.hom_inv_id,id_tensorHom_id,Category.id_comp]
  refine ⟨R,⟨?_⟩,eq⟩
  rw [← cancel_epi (e.hom ⊗ₘ e.hom),BraidedCategory.braiding_naturality_assoc,eq,
    IsCommMonObj.mul_comm_assoc]
end

section
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
  [ModelCategory C] [(cofibrantObjects C).IsMonoidal]
  (L : C ⥤ D) [(CofibrantObject.ι ⋙ L).Braided]
  {A : C} [MonObj A] [IsCommMonObj A]

open scoped MonObj
omit [MonoidalCategory C] [SymmetricCategory C] [(cofibrantObjects C).IsMonoidal] [MonObj A] [IsCommMonObj A] in
lemma liftAlong {Q : C} (q : Q ⟶ A) [Fibration q] [WeakEquivalence q]
    (B : CofibrantObject C) (b : B.obj ⟶ A) :
    ∃ f : B.obj ⟶ Q, f ≫ q = b := by
  have : IsCofibrant B.obj := B.property
  have sq : CommSq (initial.to _) (initial.to _) q b := ⟨by simp⟩
  exact ⟨sq.lift,sq.fac_right⟩

lemma resolvedProduct (Q : CofibrantObject C) (q : Q.obj ⟶ A)
    [Fibration q] [WeakEquivalence q] [IsIso (L.map q)] :
    ∃ R : MonObj (L.obj Q.obj), IsCommMonObj (L.obj Q.obj) ∧
      R.mul ≫ L.map q = Functor.LaxMonoidal.μ (CofibrantObject.ι ⋙ L) Q Q ≫
        L.map ((q ⊗ₘ q) ≫ μ[A]) := by
  let F := CofibrantObject.ι ⋙ L
  obtain ⟨a,ha⟩ := liftAlong q (𝟙_ (CofibrantObject C)) η[A]
  obtain ⟨b,hb⟩ := liftAlong q (Q ⊗ Q) ((q ⊗ₘ q) ≫ μ[A])
  let i : 𝟙_ (CofibrantObject C) ⟶ Q := ObjectProperty.homMk a
  let m : Q ⊗ Q ⟶ Q := ObjectProperty.homMk b
  have eq {X : CofibrantObject C} {f g : X ⟶ Q} (h : f.hom ≫ q = g.hom ≫ q) :
      F.map f = F.map g := by
    change L.map f.hom = L.map g.hom
    rw [← cancel_mono (L.map q),← L.map_comp,← L.map_comp,h]
  have hl : F.map (i ▷ Q ≫ m) = F.map (λ_ Q).hom := by
    apply eq
    change (a ▷ Q.obj ≫ b) ≫ q = (λ_ Q.obj).hom ≫ q
    rw [Category.assoc,hb,← tensorHom_id,tensorHom_comp_tensorHom_assoc,ha,Category.id_comp]
    simp
  have hr : F.map (Q ◁ i ≫ m) = F.map (ρ_ Q).hom := by
    apply eq
    change (Q.obj ◁ a ≫ b) ≫ q = (ρ_ Q.obj).hom ≫ q
    rw [Category.assoc,hb,← id_tensorHom,tensorHom_comp_tensorHom_assoc,ha,Category.id_comp]
    simp
  have hassoc : F.map (m ▷ Q ≫ m) = F.map ((α_ Q Q Q).hom ≫ Q ◁ m ≫ m) := by
    apply eq
    change (b ▷ Q.obj ≫ b) ≫ q = ((α_ Q.obj Q.obj Q.obj).hom ≫ Q.obj ◁ b ≫ b) ≫ q
    simp only [Category.assoc,hb,← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
    have e := congrArg (fun f => ((q ⊗ₘ q) ⊗ₘ q) ≫ f) (MonObj.mul_assoc A)
    simpa only [Category.assoc,associator_naturality_assoc,← tensorHom_id,← id_tensorHom,
      tensorHom_comp_tensorHom_assoc,Category.comp_id] using e
  have hc : F.map ((β_ Q Q).hom ≫ m) = F.map m := by
    apply eq
    change ((β_ Q.obj Q.obj).hom ≫ b) ≫ q = b ≫ q
    rw [Category.assoc,hb,← BraidedCategory.braiding_naturality_assoc,IsCommMonObj.mul_comm]
  obtain ⟨R,comm,mul⟩ := imageProduct F i m hl hr hassoc hc
  refine ⟨R,comm,?_⟩
  rw [mul,Category.assoc]
  change _ ≫ L.map b ≫ L.map q = _
  rw [← L.map_comp,hb]
end

open ModOperationsSpec TheoriesSpec OrthogonalSpec OrthogonalComparison ConvolutionSpec
def strictEM (P : Presentation.{u}) (p : ℕ)
    (h : IsSpectrum (LinearizeSpec.HB (field.{u} p))) : Prop :=
  let := P.strict
  let := P.sym
  let X := EMSpec.HSp h
  ∃ (R : MonObj X) (_ : IsCommMonObj X) (b : Pairing X X X),
    EMSpec.represents h h (· * ·) b ∧
    ∀ i j x y, (show Map _ _ from R.mul).level _ ((P.d X X).p i j x y) = b.pair i j x y

theorem deriveEM (P : Presentation.{u}) (p : ℕ)
    (h : IsSpectrum (LinearizeSpec.HB (field.{u} p))) (hm : strictEM P p h) :
    let := P.derived
    let := P.braiding
    let E := underlying P (restrict (EMSpec.HSp h))
    ∃ R : MonObj E, IsCommMonObj E ∧ derivedProduct P p h R := by
  let := P.model
  let := P.strict
  let := P.sym
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  let A := EMSpec.HSp h
  obtain ⟨R,comm,b,hb,hmul⟩ := hm
  let := R
  let := comm
  obtain ⟨X,hX,q,hf,hw⟩ := CofibrantObject.HoCat.exists_resolution A
  let Q := CofibrantObject.mk X
  have w : orthWeak q := by rw [← P.weak_eq]; exact (weakEquivalence_iff q).mp hw
  have iso := orthWeak.Q_inverts q w
  obtain ⟨T,tc,tm⟩ := resolvedProduct orthQ Q q
  let := T
  let := tc
  let z := P.restricts.some
  let e := (P.comparison.counitIso.app (orthQ.obj A)).symm ≪≫
    P.comparison.functor.mapIso (z.app A)
  obtain ⟨U,uc,um⟩ := transportProduct (asIso (orthQ.map q) ≪≫ e)
  refine ⟨U,uc,z,Q,q,w,R.mul,b,hb,hmul,?_⟩
  exact um.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e.hom) tm).trans (Category.assoc _ _ _)))

section
open DerivedSmash IndexGeometry.TOP05.Convolution LevelSpec
local instance : MonoidalCategory Sp.{u} := Convolution.mon
local instance : SymmetricCategory Sp.{u} := Convolution.sym

/-- Keep the Day model fixed through localization so the strict coefficient
pairing used to build multiplication is the one in the derived comparison. -/
theorem coefficientPresentation :
    ∃ P : Presentation.{u}, ∀ p : ℕ, strictEM P p (Linearize.spectrum (field.{u} p)) := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,hc,_⟩ := StableModel.both.{u}.2
  let cl : MonoidalClosed Sp.{u} := ⟨fun B =>
    ⟨rightF B,(adj B).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight B).symm⟩⟩
  have natural : ∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (canonical A C) (canonical B D) i j (i ⊗ₘ j) :=
    fun {_ _ _ _} i j => mulP i j
  have box : BoxLaw Sp.{u} := boxOfDay hw hc canonical natural
  let cofTensor : (cofibrantObjects Sp.{u}).IsMonoidal := {
    prop_tensor X Y hx hy := leftObj _ (leftTensor box X hx) Y hy
    prop_unit := by
      change IsCofibrant Convolution.sphere.{u}
      rw [isCofibrant_iff,cofibration_iff,hc]
      exact PushoutProduct.sphereCofibrant Convolution.sphere (fun _ => Homeomorph.refl _)
        (fun _ => rfl) (fun _ _ _ _ => rfl) _ initialIsInitial _ }
  obtain ⟨_,_,_,_⟩ := descend orthQ box
  obtain ⟨_,_,e,_,_,_,_,he,_⟩ := theorem1_8.{u}
  let P : Presentation.{u} :=
    { weak_eq := hw
      cof_eq := hc
      d := canonical
      s := fun _ => Homeomorph.refl _
      base := fun _ => rfl
      action := fun _ _ _ _ => rfl
      maps := natural
      assoc := fun a b c => ⟨re a b c,reReal,fun A B C => assocP A B C a b c⟩
      braid := fun a b => ⟨sw b a,swReal,fun A B => braidP A B a b⟩
      unitors := fun a => ⟨sw a 0,unit a,unitReal,fun A x =>
        ⟨lambdaP A a x,(rhoP A a x).trans (A.property.identity a x).symm⟩⟩
      comparison := e
      restricts := he }
  refine ⟨P,fun p => ?_⟩
  let A := field.{u} p
  let R : MonObj (EM.H A) :=
    { one := EM.eta A
      mul := EM.act A A
      one_mul := EM.leftAct A A
      mul_one := EM.rightAct A
      mul_assoc := EM.assocAct A A }
  exact ⟨R,⟨EM.commAct (A := A) mul_comm⟩,EM.actionPair A A, EM.rep A A,
    fun i j x y => EM.actP i j x y⟩
end

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (U : C) (T : C ≌ C) (s : ∀ X, X ⊗ U ≅ T.functor.obj X)
  (B : ℤ → C) (b : ∀ j, T.functor.obj (B j) ≅ B (j+1))

include s b in
lemma iterateAction (X : C) (A : ℤ → C)
    (a : ∀ j, T.functor.obj (A j) ≅ A (j+1)) (z : X ⊗ A 0 ≅ B 0) :
    ∀ i : ℤ, Nonempty (X ⊗ A i ≅ B i) := by
  have next (i) : T.functor.obj (X ⊗ A i) ≅ X ⊗ A (i+1) :=
    (s _).symm ≪≫ (α_ X (A i) U) ≪≫ (tensorLeft X).mapIso (s _ ≪≫ a i)
  intro i
  induction i using Int.induction_on with
  | zero => exact ⟨z⟩
  | succ n ih => exact ⟨(next _).symm ≪≫ T.functor.mapIso ih.some ≪≫ b _⟩
  | pred n ih =>
    let j := -(n : ℤ) - 1
    have e : Nonempty (X ⊗ A (j+1) ≅ B (j+1)) := by
      rw [show j+1 = -(n : ℤ) by dsimp [j]; omega]
      exact ih
    exact ⟨T.fullyFaithfulFunctor.preimageIso (next j ≪≫ e.some ≪≫ (b j).symm)⟩

include s b in
lemma sphereAction (S : ℤ → C) (a : ∀ j, T.functor.obj (S j) ≅ S (j+1))
    (zero : S 0 ≅ 𝟙_ C) (j : ℤ) (i : ℤ) :
    Nonempty (B j ⊗ S i ≅ B (j+i)) := by
  apply iterateAction U T s (fun k => B (j+k)) _ (B j) S a _ i
  · exact fun k => b (j+k) ≪≫ eqToIso (congrArg B (add_assoc j k 1))
  · exact (tensorLeft (B j)).mapIso zero ≪≫ ρ_ _ ≪≫ eqToIso (congrArg B (add_zero j).symm)
end

open ModOperationsSpec TheoriesSpec OrthogonalSpec OrthogonalComparison ConvolutionSpec
open JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs JointGeometry.StableExact.Specs
open IndexGeometry.TOP05.Sequential TriangleSpec
open private forwardShift_convenientShift sphereZeroCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

variable (P : Presentation.{u})
abbrev shift := P.comparison.symm.trans
  (JointGeometry.StableModels.stableShiftEquivalence.trans P.comparison)

def shiftStep (X : ConvenientSpectrum.{u}) (j : ℤ) :
    (shift P).functor.obj (underlying P (levelShift j X)) ≅ underlying P (levelShift (j+1) X) :=
  let T := JointGeometry.StableModels.stableShiftEquivalence.{u}
  let Y := convenientShift j X
  P.comparison.functor.mapIso
    (T.functor.mapIso (P.comparison.unitIso.app (L.obj Y)).symm ≪≫
      (JointGeometry.StableModels.stableShiftEquivalence_forward.some.app Y).symm ≪≫
      L.mapIso (eqToIso (forwardShift_convenientShift X j)))

lemma representIso {C : Type*} [Category* C] (A B : C)
    (e : ∀ X : C, (A ⟶ X) ≃ (B ⟶ X))
    (h : ∀ X Y (f : X ⟶ Y) x, e Y (x ≫ f) = e X x ≫ f) :
    Nonempty (A ≅ B) := by
  let i := (e B).symm (𝟙 B)
  let j := e A (𝟙 A)
  have hi : e B i = 𝟙 B := Equiv.apply_symm_apply _ _
  refine ⟨⟨i,j,(e A).injective ?_,?_⟩⟩
  · rw [h,hi,Category.id_comp]
  · exact (h A B i (𝟙 A)).symm.trans (by rw [Category.id_comp,hi])

lemma identifySphere [Preadditive Ho.{u}] (S : ℤ → Ho.{u})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (j : ℤ) : Nonempty (RightBasis.spheres P j ≅ S j) := by
  let A := L.obj (convenientShift j Triangles.sphereSeq.{u})
  let F := P.comparison.inverse
  let G := Triangles.P.{u} j
  obtain ⟨x,hx⟩ := Triangles.repAll.{u} j
  let i := RightBasis.piIso P j G (Triangles.πfac j)
  let d (X : Ho.{u}) : (RightBasis.spheres P j ⟶ X) ≃ (homotopy j).obj X :=
    ((P.comparison.toAdjunction.homEquiv A X).trans
      (Equiv.ofBijective _ (hx (F.obj X)))).trans (i.app X).addCommGroupIsoToAddEquiv.toEquiv
  apply representIso _ _ (fun X => (d X).trans (π j X).toEquiv.symm)
  intro X Y f y
  apply (π j Y).injective
  change π j Y ((π j Y).symm (d Y (y ≫ f))) =
    π j Y ((π j X).symm (d X y) ≫ f)
  rw [AddEquiv.apply_symm_apply,nat,AddEquiv.apply_symm_apply]
  let η := P.comparison.unitIso.hom.app A
  change i.hom.app Y (G.map (η ≫ F.map (y ≫ f)) x) =
    (homotopy j).map f (i.hom.app X (G.map (η ≫ F.map y) x))
  rw [F.map_comp,← Category.assoc,G.map_comp,ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (i.hom.naturality f) _

abbrev Z := EMCellComparison.ofCW sphereZeroCW.{u}
def insertPoint (Q : Sp.{u}) :
    let := P.strict
    restrict Q ≅ restrict (Q ⊗ EMAssembly.F₀ Z) := by
  let := P.strict
  let d := P.d Q (EMAssembly.F₀ Z)
  let x : (ExactSpec.space Z.{u}).val := ULift.up true
  have : DiscreteTopology (ExactSpec.space Z.{u}).val :=
    inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
  have h : x ≠ Z.val.point := fun e => (show true ≠ false by decide) (congrArg ULift.down e)
  have two (y : Z.{u}.val) : y = x ∨ y = Z.val.point := by
    rcases (show ULift Bool from y) with ⟨b⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  let s := fun n => EMSphereAssembly.twoPointSmash (X := ExactSpec.space Z)
    x h two _ (Q.property.convenient n)
  exact EMSphereAssembly.seqIso (fun n => (s n).mul (EMSphereAssembly.dayH d n))
    (fun n t y => EMSphereAssembly.day_act d (OrthogonalSpec.circle n t) y x)

def sphereUnit :
    let := P.derived
    RightBasis.spheres P 0 ≅ 𝟙_ Ho.{u} := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  let r := EMAssembly.represents P
  let K := EMAssembly.F₀ Z.{u}
  let I := 𝟙_ Sp.{u}
  exact EMAssembly.sigmaIso P Z ≪≫ (orthQ.mapIso (λ_ K)).symm ≪≫
    (r.app (I ⊗ K)).symm ≪≫ (EMAssembly.image P).mapIso (insertPoint P I).symm ≪≫
    r.app I ≪≫ (Functor.Monoidal.εIso (CofibrantObject.ι ⋙ orthQ)).symm

lemma sphereSmash (S : ℤ → Ho.{u}) (a : ∀ j, RightBasis.spheres P j ≅ S j) :
    let := P.derived
    let := P.braiding
    (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) ∧ Nonempty (S 0 ≅ 𝟙_ Ho.{u}) ∧
    ∀ (X : ConvenientSpectrum.{u}) (i : ℤ),
      Nonempty (underlying P (levelShift i X) ≅ S i ⊗ underlying P X) := by
  let := P.derived
  let := P.braiding
  let z := (a 0).symm ≪≫ sphereUnit P
  let T := shift P
  let t (j : ℤ) : T.functor.obj (S j) ≅ S (j+1) :=
    T.functor.mapIso (a j).symm ≪≫ shiftStep P Triangles.sphereSeq j ≪≫ a (j+1)
  let U := orthQ.obj ModShiftNaturality.circleFree.{u}
  let b := JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso.{u}.some ≪≫
    JointGeometry.StableModels.stableShiftEquivalence_forward.some
  let v := ModShiftNaturality.descended P JointGeometry.StableModels.stableShiftEquivalence.functor b
  let s (X : Ho.{u}) : X ⊗ U ≅ T.functor.obj X := β_ X U ≪≫ (v.app X).symm
  refine ⟨sphereAction U T s S t S t z,⟨z⟩,?_⟩
  intro X i
  let B j := underlying P (levelShift j X)
  have e := (sphereAction U T s B (shiftStep P X) S t z 0 i).some
  exact ⟨eqToIso (congrArg B (zero_add i).symm) ≪≫ e.symm ≪≫ β_ _ _⟩

/-- The coefficient spectrum with its derived multiplication, all shifted
representing objects, and the pairing with homology on arbitrary spectra. -/
theorem coefficientData (p : ℕ) (hp : p.Prime) :
    ∃ (P : Presentation.{u}) (_ : Preadditive Ho.{u}),
    letI := P.derived
    letI := P.braiding
    let h := Linearize.spectrum (field.{u} p)
    let E := underlying P (restrict (EMSpec.HSp h))
    ∃ (R : MonObj E) (_ : IsCommMonObj E) (S : ℤ → Ho.{u})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) ∧
      (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) ∧
      Nonempty (S 0 ≅ 𝟙_ Ho.{u}) ∧
      derivedProduct P p h R ∧ Duality E S (field.{u} p) ∧ ModOperationsSpec.identities E ∧
      (∀ (X : ConvenientSpectrum.{u}) (i : ℤ),
        Nonempty (underlying P (levelShift i X) ≅ S i ⊗ underlying P X)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,H⟩ := coefficientPresentation.{u}
  let := P.derived
  let := P.braiding
  let h := Linearize.spectrum (field.{u} p)
  let E := underlying P (restrict (EMSpec.HSp h))
  obtain ⟨R,c,d⟩ := deriveEM P p h (H p)
  obtain ⟨a,S,π,nat,cmp⟩ := RightBasis.result P
  obtain ⟨m,z,s⟩ := sphereSmash P S (fun j => (identifySphere P S π nat j).some)
  obtain ⟨dual,id⟩ := spectrumDuality p P h S π m z (cmp E).1
  exact ⟨P,a,R,c,S,π,nat,m,z,d,dual,id,s⟩

open EMRepresentSpec ExactSpec OrdinarySpectrumSpec
lemma spaceCoordinates [Preadditive Ho.{u}] (ι : Family.{u})
    (A : Type u) [AddCommGroup A] (hr : Represents ι) (hs : SuspensionLaw ι) (T : ℕ → Ho.{u})
    (s : ∀ n : ℕ, underlying P (levelShift n (restrict (EMSpec.HSp (Linearize.spectrum A)))) ≅ T n) :
    let D := fun X : Cohomology.CW.{u} => underlying P (suspensionSpectrumOf (space X))
    ∃ e : ∀ (n : ℕ) X, H (Subtype.val (X : Cohomology.CW.{u})) A n ≃+ (D X ⟶ T n),
      (∀ n (X : Cohomology.CW.{u}) (f : BasedMap X.val (K A n)),
        e n X (ev ι f) = P.comparison.functor.map (extend X n (restrict (EMSpec.HSp (Linearize.spectrum A))) f) ≫ (s n).hom) ∧
      ∀ n (X Y : Cohomology.CW.{u}) (f : BasedMap X.val Y.val) a,
        e n X (pullH f A n a) = P.comparison.functor.map (ExactSpec.induced (X := X) (Y := Y) f) ≫ e n Y a := by
  let pr := Triangles.additive.{u}.choose
  let := RightBasis.coproducts.{u}
  let : HasFiniteCoproducts stableCategory.{u} := hasFiniteCoproducts_of_hasCoproducts _
  let : HasBinaryBiproducts stableCategory.{u} := HasBinaryBiproducts.of_hasBinaryCoproducts
  let F := P.comparison.functor
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let := Functor.additive_of_preservesBinaryBiproducts F
  obtain ⟨a,na,_,ha,_⟩ := OrdinarySpectrum.cohom ι hr hs A pr
  let b (n : ℕ) (X : Cohomology.CW.{u}) :
      (L.obj (suspensionSpectrumOf (space X)) ⟶ L.obj (levelShift n (restrict (EMSpec.HSp (Linearize.spectrum A))))) ≃+
        (underlying P (suspensionSpectrumOf (space X)) ⟶ T n) :=
    { toEquiv := P.comparison.fullyFaithfulFunctor.homEquiv.trans
        (Iso.homCongr (Iso.refl _) (s n))
      map_add' := by
        intro f g
        change 𝟙 _ ≫ F.map (f+g) ≫ _ = (𝟙 _ ≫ F.map f ≫ _) + (𝟙 _ ≫ F.map g ≫ _)
        rw [F.map_add,Preadditive.add_comp,Preadditive.comp_add] }
  refine ⟨fun n X => (a n X).symm.trans (b n X),?_,?_⟩
  · intro n X f
    rw [← ha n X f,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
    exact Category.id_comp (F.map (extend X n (restrict (EMSpec.HSp (Linearize.spectrum A))) f) ≫ (s n).hom)
  intro n X Y f t
  obtain ⟨v,rfl⟩ := (a n Y).surjective t
  have eq : pullH f A n (a n Y v) = a n X (ExactSpec.induced (X := X) (Y := Y) f ≫ v) :=
    (na n f v).symm
  rw [eq,AddEquiv.trans_apply,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
  change 𝟙 _ ≫ F.map (_ ≫ v) ≫ _ = F.map _ ≫ 𝟙 _ ≫ F.map v ≫ _
  rw [F.map_comp,Category.id_comp,Category.id_comp,Category.assoc]

section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C]

lemma composeCoordinates {E X T U V L W R : C}
    (a : E ⟶ V ⊗ E) (b : E ⟶ U ⊗ E) (x : X ⟶ T ⊗ E)
    (f : T ⊗ U ⟶ L) (g : L ⊗ V ⟶ R) (t : U ⊗ V ⟶ W) (h : T ⊗ W ⟶ R)
    (c : T ◁ t ≫ h = (α_ T U V).inv ≫ f ▷ V ≫ g) :
    composeOp E (composeOp E a b ≫ t ▷ E) x ≫ h ▷ E =
      composeOp E a (composeOp E b x ≫ f ▷ E) ≫ g ▷ E := by
  simp only [composeOp,whiskerLeft_comp,Category.assoc]
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight,c]
  simp only [comp_whiskerRight]
  rw [pentagon_inv_assoc,associator_inv_naturality_right_assoc,
    ← whisker_exchange_assoc,associator_inv_naturality_left_assoc]
end

section
variable {C : Type*} [Category* C] [MonoidalCategory C]

def tensorCancel {A B : C} (e : B ⊗ A ≅ 𝟙_ C) :
    tensorLeft A ⋙ tensorLeft B ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => (α_ B A X).symm ≪≫ (tensorRight X).mapIso e ≪≫ λ_ X)
    (by
      intro X Y f
      change B ◁ A ◁ f ≫ (α_ B A Y).inv ≫ e.hom ▷ Y ≫ (λ_ Y).hom =
        ((α_ B A X).inv ≫ e.hom ▷ X ≫ (λ_ X).hom) ≫ f
      rw [Category.assoc,Category.assoc,associator_inv_naturality_right_assoc,whisker_exchange_assoc,leftUnitor_naturality])

lemma cancelSphere {A B U V W L R : C} (e : B ⊗ A ≅ 𝟙_ C) (d : A ⊗ B ≅ 𝟙_ C)
    (f : A ⊗ U ≅ L) (g : L ⊗ V ≅ R) (h : A ⊗ W ≅ R) :
    ∃ t : U ⊗ V ≅ W, A ◁ t.hom ≫ h.hom = (α_ A U V).inv ≫ f.hom ▷ V ≫ g.hom := by
  let F := CategoryTheory.Equivalence.mk _ _ (tensorCancel e).symm (tensorCancel d)
  let a := (α_ A U V).symm ≪≫ (tensorRight V).mapIso f ≪≫ g ≪≫ h.symm
  refine ⟨F.fullyFaithfulFunctor.preimageIso a,?_⟩
  change F.functor.map (F.fullyFaithfulFunctor.preimage a.hom) ≫ h.hom = _
  rw [Functor.FullyFaithful.map_preimage]
  simp [a]

def advance {D X Y X' Y' U : C} (x : X' ≅ D ⊗ X) (y : Y' ≅ D ⊗ Y)
    (f : X ⊗ U ≅ Y) : X' ⊗ U ≅ Y' :=
  (tensorRight U).mapIso x ≪≫ α_ D X U ≪≫ (tensorLeft D).mapIso f ≪≫ y.symm

lemma advance_hom {D X Y X' Y' U : C} (x : X' ≅ D ⊗ X) (y : Y' ≅ D ⊗ Y)
    (f : X ⊗ U ≅ Y) : (advance x y f).hom =
      x.hom ▷ U ≫ (α_ D X U).hom ≫ D ◁ f.hom ≫ y.inv := rfl

lemma advance_assoc {D X Y Z X' Y' Z' U V W : C}
    (x : X' ≅ D ⊗ X) (y : Y' ≅ D ⊗ Y) (z : Z' ≅ D ⊗ Z)
    (f : X ⊗ U ≅ Y) (g : Y ⊗ V ≅ Z) (h : X ⊗ W ≅ Z) (t : U ⊗ V ≅ W)
    (c : X ◁ t.hom ≫ h.hom = (α_ X U V).inv ≫ f.hom ▷ V ≫ g.hom) :
    X' ◁ t.hom ≫ (advance x z h).hom =
      (α_ X' U V).inv ≫ (advance x y f).hom ▷ V ≫ (advance y z g).hom := by
  simp only [advance_hom,
    comp_whiskerRight,Category.assoc]
  rw [whisker_exchange_assoc,associator_naturality_right_assoc,← whiskerLeft_comp_assoc,c]
  simp only [whiskerLeft_comp,Category.assoc]
  rw [← comp_whiskerRight_assoc y.inv y.hom,y.inv_hom_id,id_whiskerRight,Category.id_comp,
    associator_naturality_middle_assoc,← associator_inv_naturality_left_assoc]
  simp
end

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
  (S : ℤ → C) (m : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
  {D : C} (d : ∀ n : ℕ, S (↑(n+1 : ℕ)) ≅ D ⊗ S n)

def sphereMaps : ∀ (n : ℕ) (j : ℤ) (r : ℕ), (n : ℤ) + j = r → (S n ⊗ S j ≅ S r)
  | 0, j, r, e => (m _ _).some ≪≫ eqToIso (congrArg S e)
  | n+1, j, 0, e => (m _ _).some ≪≫ eqToIso (congrArg S e)
  | n+1, j, r+1, e => advance (d n) (d r) (sphereMaps n j r (by omega))

include m d in
theorem coherentMaps (z : S 0 ≅ 𝟙_ C) (k l r : ℕ) :
    let a := sphereMaps S m d
    ∃ t : S ((l : ℤ) - k) ⊗ S ((r : ℤ) - l) ≅ S ((r : ℤ) - k),
    ∀ n : ℕ, S (↑(k+n : ℕ)) ◁ t.hom ≫ (a (k+n) ((r : ℤ) - k) (r+n) (by omega)).hom =
      (α_ _ _ _).inv ≫ (a (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ _ ≫
        (a (l+n) ((r : ℤ) - l) (r+n) (by omega)).hom := by
  intro a
  let e := (m (-(k : ℤ)) k).some ≪≫ eqToIso (congrArg S (neg_add_cancel _)) ≪≫ z
  let f := (m k (-(k : ℤ))).some ≪≫ eqToIso (congrArg S (add_neg_cancel _)) ≪≫ z
  obtain ⟨t,ht⟩ := cancelSphere e f (a k ((l : ℤ) - k) l (by omega))
    (a l ((r : ℤ) - l) r (by omega)) (a k ((r : ℤ) - k) r (by omega))
  refine ⟨t,fun n => ?_⟩
  induction n with
  | zero => exact ht
  | succ n ih =>
    exact advance_assoc (d (k+n)) (d (l+n)) (d (r+n)) _ _ _ _ ih
end

/-- Once the action on represented classes is known, the same identification
intertwines composition, even for spaces given only with a based cell structure. -/
lemma operationComposition {ι : Family.{u}} (hr : Represents ι)
    (A : Type u) [AddCommGroup A] {C : Type (u+1)} [Category.{u+1} C]
    [MonoidalCategory C] [Preadditive C] (E : C) (S : ℤ → C)
    (m : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) (z : S 0 ≅ 𝟙_ C)
    {D : C} (d : ∀ n : ℕ, S (↑(n+1 : ℕ)) ≅ D ⊗ S n)
    (B : Cohomology.CW.{u} → C)
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : Cohomology.CW.{u})) A n ≃+ (B X ⟶ S n ⊗ E))
    (w : ∀ k l : ℕ, (E ⟶ S ((l : ℤ) - k) ⊗ E) ≃ {t : Values A A k l // Stable A A k l t})
    (action : ∀ k l a n (X : Cohomology.CW.{u}) x,
      e (l+n) X ((w k l a).val n X.val X.property.2 x) =
        composeOp E a (e (k+n) X x) ≫
          (sphereMaps S m d (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E) :
    ∀ k l r : ℕ, ∃ t : S ((l : ℤ) - k) ⊗ S ((r : ℤ) - l) ≅ S ((r : ℤ) - k),
      ∀ a b n X hx x,
        (w k r (composeOp E a b ≫ t.hom ▷ E)).val n X hx x =
          (w l r a).val n X hx ((w k l b).val n X hx x) := by
  intro k l r
  obtain ⟨t,ht⟩ := coherentMaps S m d z k l r
  refine ⟨t,?_⟩
  intro a b n X hx x
  let Y : Cohomology.CW.{u} := ⟨K A (k+n),(Linearize.spectrum A).convenient _,EMLetters.cells A _⟩
  obtain ⟨f,rfl⟩ := representative hr hx x
  let c := composeOp E a b ≫ t.hom ▷ E
  unfold ev
  rw [(w k r c).property.1 n X Y.val hx Y.property.2 f,
    (w k l b).property.1 n X Y.val hx Y.property.2 f,
    (w l r a).property.1 n X Y.val hx Y.property.2 f]
  apply congrArg (pullH f A (r+n))
  apply (e (r+n) Y).injective
  rw [action,action,action]
  exact composeCoordinates _ _ _ _ _ _ _ (ht n)

abbrev classifyingSpace (A : Type u) [AddCommGroup A] (n : ℕ) : Cohomology.CW.{u} :=
  ⟨K A n,(Linearize.spectrum A).convenient _,EMLetters.cells A _⟩

abbrev suspensionImage (X : Cohomology.CW.{u}) :=
  underlying P (suspensionSpectrumOf (space X))

lemma universalAction [Preadditive Ho.{u}] {ι : Family.{u}} (hr : Represents ι)
    (A : Type u) [AddCommGroup A] (E : Ho.{u}) (S : ℤ → Ho.{u}) (k l : ℕ) :
    let := P.derived
    ∀ (e : ∀ (n : ℕ) X, H (Subtype.val (X : Cohomology.CW.{u})) A n ≃+
        (suspensionImage P X ⟶ S n ⊗ E))
      (_ : ∀ n (X Y : Cohomology.CW.{u}) (f : BasedMap X.val Y.val) a,
        e n X (pullH f A n a) = P.comparison.functor.map (ExactSpec.induced (X := X) (Y := Y) f) ≫ e n Y a)
      (m : ∀ n : ℕ, S (↑(k+n : ℕ)) ⊗ S ((l : ℤ) - k) ≅ S (↑(l+n : ℕ)))
      (a : E ⟶ S ((l : ℤ) - k) ⊗ E) (t : Values A A k l), Stable A A k l t →
      (∀ n, let X := classifyingSpace A (k+n)
            e (l+n) X (t n X.val X.property.2 (ι A (k+n))) =
              composeOp E a (e (k+n) X (ι A (k+n))) ≫ (m n).hom ▷ E) →
      ∀ n (X : Cohomology.CW.{u}) x, e (l+n) X (t n X.val X.property.2 x) =
        composeOp E a (e (k+n) X x) ≫ (m n).hom ▷ E := by
  intro inst e he m a t ht u n X x
  obtain ⟨f,rfl⟩ := representative hr X.property.2 x
  let Y := classifyingSpace A (k+n)
  unfold ev
  rw [ht.1 n X.val Y.val X.property.2 Y.property.2 f,he _ X Y,he _ X Y,u n]
  simp only [composeOp,Category.assoc,Y]
end IndexGeometry.TOP05.ModOperations.Coefficients

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.ModOperations.Stages
open IndexGeometry.TOP05.Sequential TriangleSpec TelescopeSpec
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A strict approximation with a chosen section at the zeroth space. -/
structure Approx (E : ConvenientSpectrum.{u}) where
  dom : ConvenientSpectrum.{u}
  proj : dom ⟶ E
  unit : BasedMap (E.obj.stage 0) (dom.obj.stage 0)
  retract : ∀ x, proj.hom.level 0 (unit x) = x

abbrev free (E : ConvenientSpectrum.{u}) := suspensionSpectrumOf ⟨E.obj.stage 0,E.property 0⟩

noncomputable def start (E : ConvenientSpectrum.{u}) : Approx E where
  dom := free E
  proj := ⟨suspensionSpectrumExtension (.id _)⟩
  unit := .id _
  retract _ := rfl

variable {E : ConvenientSpectrum.{u}}
noncomputable def prepend (a : Approx (forwardLevelShift E)) : Approx E where
  dom := ⟨{
    stage := fun
      | 0 => E.obj.stage 0
      | n+1 => a.dom.obj.stage n
    structureMap := fun
      | 0 => a.unit.comp (E.obj.structureMap 0)
      | n+1 => a.dom.obj.structureMap n },
    fun
    | 0 => E.property 0
    | n+1 => a.dom.property n⟩
  proj := ⟨{
    level := fun
      | 0 => .id _
      | n+1 => a.proj.hom.level n
    commute := fun
      | 0 => fun _ _ => a.retract _
      | n+1 => a.proj.hom.commute n }⟩
  unit := .id _
  retract _ := rfl

noncomputable def stage (E : ConvenientSpectrum.{u}) : ℕ → Approx E
  | 0 => start E
  | n+1 => prepend (stage (forwardLevelShift E) n)

structure Inclusion (a b : Approx E) where
  map : a.dom ⟶ b.dom
  onUnit : ∀ x, map.hom.level 0 (a.unit x) = b.unit x
  triangle : map ≫ b.proj = a.proj

noncomputable def prolong {a b : Approx (forwardLevelShift E)} (i : Inclusion a b) :
    Inclusion (prepend a) (prepend b) where
  map := ⟨{
    level := fun
      | 0 => .id _
      | n+1 => i.map.hom.level n
    commute := fun
      | 0 => fun _ _ => i.onUnit _
      | n+1 => i.map.hom.commute n }⟩
  onUnit _ := rfl
  triangle := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    rintro (_|n) x
    · rfl
    · exact congrArg (fun f : a.dom ⟶ forwardLevelShift E => f.hom.level n x) i.triangle

noncomputable def first (b : Approx E) : Inclusion (start E) b where
  map := ⟨suspensionSpectrumExtension b.unit⟩
  onUnit _ := rfl
  triangle := by
    apply ObjectProperty.hom_ext
    apply (JointGeometry.StableModels.suspensionSpectrumStrictAdjunction (E.obj.stage 0) E.obj).injective
    exact BasedMap.ext b.retract

noncomputable def inclusion (E : ConvenientSpectrum.{u}) : ∀ n, Inclusion (stage E n) (stage E (n+1))
  | 0 => first _
  | n+1 => prolong (inclusion (forwardLevelShift E) n)

noncomputable def down : J.{u} ⥤ ℕ := (show Monotone (ULift.down : J.{u} → ℕ) from fun _ _ h => h).functor

variable (E) (k : ℕ)
noncomputable def diagram : J.{u} ⥤ ConvenientSpectrum.{u} :=
  down ⋙ CategoryTheory.Functor.ofSequence (X := fun n => (stage E (k+n)).dom)
    (fun n => (inclusion E (k+n)).map)

lemma diagram_step (i : J.{u}) :
    (diagram E k).map (step i) = (inclusion E (k+i.down)).map :=
  CategoryTheory.Functor.ofSequence_map_homOfLE_succ
    (X := fun n => (stage E (k+n)).dom) (fun n => (inclusion E (k+n)).map) i.down

noncomputable def cone : Cocone (diagram E k) where
  pt := E
  ι := {
    app := fun i => (stage E (k+i.down)).proj
    naturality := by
      let := Triangles.additive.{u}.choose
      intro i j f
      refine Telescope.natural (F := diagram E k) (G := (Functor.const _).obj E) (fun i => (stage E (k+i.down)).proj) ?_ f
      intro i
      rw [diagram_step]
      exact (inclusion E _).triangle.trans (Category.comp_id _).symm }

/-- A cocone in which the structure maps eventually become isomorphisms. -/
noncomputable def eventual {C : Type*} [Category* C] {F : J.{u} ⥤ C} (c : Cocone F)
    (n : J.{u}) (h : ∀ i, n ≤ i → IsIso (c.ι.app i)) : IsColimit c := by
  let := h n le_rfl
  refine {
    desc := fun s => inv (c.ι.app n) ≫ s.ι.app n
    fac := ?_
    uniq := ?_ }
  · intro s i
    let j := max i n
    let a : i ⟶ j := homOfLE (le_max_left _ _)
    let b : n ⟶ j := homOfLE (le_max_right _ _)
    let := h j (le_max_right _ _)
    have eq : inv (c.ι.app n) ≫ F.map b = inv (c.ι.app j) := by
      rw [← cancel_mono (c.ι.app j),Category.assoc,c.w,IsIso.inv_hom_id,IsIso.inv_hom_id]
    rw [← s.w b,← Category.assoc (inv _),eq,← c.w a,Category.assoc,
        IsIso.hom_inv_id_assoc,s.w]
  · intro s f hf
    rw [← hf n,IsIso.inv_hom_id_assoc]

noncomputable def groups (j : ℤ) : ConvenientSpectrum.{u} ⥤ ℕ ⥤ AddCommGrpCat.{u} where
  obj X := stablePiDiagram X.obj j
  map f := stablePiNatTrans f.hom j
  map_id X := by
    apply NatTrans.ext
    funext n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨x⟩
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  map_comp f g := by
    apply NatTrans.ext
    funext n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨x⟩
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)

noncomputable def atLevel {X Y : BasedSpace.{u}} (f : BasedMap X Y) (r : ℕ) :=
  AddCommGrpCat.ofHom (piMap f r).toAdditive

lemma idLevel (r : ℕ) : IsIso (atLevel (BasedMap.id (E.obj.stage 0)) r) := by
  have e : atLevel (BasedMap.id (E.obj.stage 0)) r = 𝟙 _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨x⟩
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  rw [e]
  infer_instance

lemma initialLevels (n m r : ℕ) (h : m ≤ n) :
    IsIso (atLevel ((stage E n).proj.hom.level m) r) := by
  induction n generalizing E m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact idLevel E r
  | succ n ih =>
    cases m with
    | zero => exact idLevel E r
    | succ m => exact ih (forwardLevelShift E) m (Nat.le_of_succ_le_succ h)

noncomputable def pointwise (j : ℤ) : IsColimit ((groups j).mapCocone (cone E k)) := by
  apply evaluationJointlyReflectsColimits
  intro m
  apply eventual _ ⟨tailStart j + m⟩
  intro i hi
  exact initialLevels E (k+i.down) (tailStart j + m) (excessDegree j + m)
    (le_trans hi (Nat.le_add_left _ _))

theorem telescope [Preadditive H.{u}] :
    Tel (diagram E k ⋙ L) (L.mapCocone (cone E k)) := by
  apply Telescope.ofPi
  intro j
  have u : IsColimit ((stableGroupFunctor j).mapCocone (cone E k)) :=
    isColimitOfPreserves colim (pointwise E k j)
  exact ⟨IsColimit.mapCoconeEquiv (Triangles.πfac j).symm (c := cone E k) u⟩

abbrev front (n : ℕ) (X : ConvenientSpectrum.{u}) := levelShift n X

noncomputable def dropMap : ∀ (n : ℕ) {X Y : ConvenientSpectrum.{u}}, (X ⟶ Y) → (front n X ⟶ front n Y)
  | 0, _, _, f => f
  | n+1, _, _, f => dropMap n (forwardShiftFunctor.map f)

noncomputable def rotate : ∀ (n : ℕ) (X : ConvenientSpectrum.{u}),
    forwardLevelShift (front n X) ≅ front (n+1) X
  | 0, _ => Iso.refl _
  | n+1, X => rotate n (forwardLevelShift X)

lemma rotate_nat (n : ℕ) {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) :
    forwardShiftFunctor.map (dropMap n f) ≫ (rotate n Y).hom =
      (rotate n X).hom ≫ dropMap (n+1) f := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih => exact ih (forwardShiftFunctor.map f)

abbrev spaceAt (X : ConvenientSpectrum.{u}) (n : ℕ) : Spaces.Objects.{u} :=
  ⟨X.obj.stage n,X.property n⟩

noncomputable def freeTail : ∀ (n : ℕ) (X : ConvenientSpectrum.{u}),
    suspensionSpectrumOf (spaceAt X n) ≅ front n (stage X n).dom
  | 0, _ => Iso.refl _
  | n+1, X => freeTail n (forwardLevelShift X)

noncomputable def extension (X : Spaces.Objects.{u}) : ∀ n (Y : ConvenientSpectrum.{u}),
    BasedMap X.val (Y.obj.stage n) → (suspensionSpectrumOf X ⟶ front n Y)
  | 0, _, f => ⟨suspensionSpectrumExtension f⟩
  | n+1, Y, f => extension X n (forwardLevelShift Y) f

lemma tail_proj (n : ℕ) :
    (freeTail n E).hom ≫ dropMap n (stage E n).proj =
      extension (spaceAt E n) n E (.id _) := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih => exact ih (forwardLevelShift E)

abbrev sus (X : Spaces.Objects.{u}) : Spaces.Objects.{u} :=
  ⟨suspension X.val,suspension_isCGWH _ X.property⟩

noncomputable def freeStep (X : Spaces.Objects.{u}) :
    suspensionSpectrumOf (sus X) ⟶ forwardLevelShift (suspensionSpectrumOf X) :=
  ⟨suspensionSpectrumExtension (.id _)⟩

lemma tail_step (n : ℕ) :
    freeStep (spaceAt E n) ≫ forwardShiftFunctor.map ((freeTail n E).hom ≫
      dropMap n (inclusion E n).map) ≫ (rotate n (stage E (n+1)).dom).hom =
    TriangleSpec.freeMap (X := sus (spaceAt E n)) (Y := spaceAt E (n+1)) (E.obj.structureMap n) ≫
      (freeTail (n+1) E).hom := by
  induction n generalizing E with
  | zero =>
    apply ObjectProperty.hom_ext
    apply (JointGeometry.StableModels.suspensionSpectrumStrictAdjunction _ _).injective
    apply BasedMap.ext
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨t,y⟩
    rfl
  | succ n ih => exact ih (forwardLevelShift E)

noncomputable def freeBack (X : Spaces.Objects.{u}) :
    forwardLevelShift (suspensionSpectrumOf X) ⟶ suspensionSpectrumOf (sus X) :=
  ⟨{
    level := fun n => Nat.rec (motive := fun i =>
      BasedMap ((suspensionSpectrum X.val).stage (i+1))
        ((suspensionSpectrum (sus X).val).stage i)) (.id _) (fun _ f => suspMap f) n
    commute := fun _ _ _ => rfl }⟩

instance freeStepIso (X : Spaces.Objects.{u}) : IsIso (freeStep X) := by
  refine ⟨freeBack X,?_,?_⟩
  · apply ObjectProperty.hom_ext
    exact (JointGeometry.StableModels.suspensionSpectrumStrictAdjunction _ _).injective rfl
  · apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      refine Quot.inductionOn x ?_
      rintro ⟨t,y⟩
      exact congrArg (suspMk _ t) (ih y)

lemma extensionStep (X : Spaces.Objects.{u}) (n : ℕ) (f : BasedMap X.val (E.obj.stage n)) :
    freeStep X ≫ forwardShiftFunctor.map (extension X n E f) ≫ (rotate n E).hom =
      extension (sus X) (n+1) E ((E.obj.structureMap n).comp (suspMap f)) := by
  induction n generalizing E with
  | zero =>
    apply ObjectProperty.hom_ext
    exact (JointGeometry.StableModels.suspensionSpectrumStrictAdjunction _ _).injective rfl
  | succ n ih => exact ih (forwardLevelShift E) f
end IndexGeometry.TOP05.ModOperations.Stages

open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.ModOperations.Coefficients
universe u
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Stages
structure Coordinates {C : Type*} [Category* C] [MonoidalCategory C]
    (I : ConvenientSpectrum.{u} ⥤ C) (S : ℤ → C) where
  D : C
  shift : forwardShiftFunctor ⋙ I ≅ I ⋙ tensorLeft D
  m : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))
  z : S 0 ≅ 𝟙_ C
  d : ∀ n : ℕ, S (↑(n+1 : ℕ)) ≅ D ⊗ S n

namespace Coordinates
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {I : ConvenientSpectrum.{u} ⥤ C} {S : ℤ → C}
    (q : Coordinates I S)

def stepIso (n : ℕ) (X : ConvenientSpectrum.{u}) :
    I.obj (front (n+1) X) ≅ q.D ⊗ I.obj (front n X) :=
  (I.mapIso (rotate n X)).symm ≪≫ q.shift.app (front n X)

lemma step_nat (n : ℕ) {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) :
    I.map (dropMap (n+1) f) ≫ (q.stepIso n Y).hom =
      (q.stepIso n X).hom ≫ q.D ◁ I.map (dropMap n f) := by
  have h := q.shift.hom.naturality (dropMap n f)
  change I.map (forwardShiftFunctor.map _) ≫ _ = _ ≫ q.D ◁ I.map _ at h
  change I.map (dropMap (n+1) f) ≫ I.map (rotate n Y).inv ≫ q.shift.hom.app (front n Y) =
    (I.map (rotate n X).inv ≫ q.shift.hom.app (front n X)) ≫ q.D ◁ I.map (dropMap n f)
  rw [Category.assoc]
  rw [← h,← Category.assoc,← I.map_comp,← Category.assoc,← I.map_comp]
  congr 2
  rw [← cancel_mono (rotate n Y).hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Category.assoc,rotate_nat,Iso.inv_hom_id_assoc]

def expand : ∀ (n : ℕ) (X : ConvenientSpectrum.{u}), I.obj (front n X) ≅ S n ⊗ I.obj X
  | 0, X => (λ_ (I.obj X)).symm ≪≫ (tensorRight (I.obj X)).mapIso q.z.symm
  | n+1, X => q.stepIso n X ≪≫ (tensorLeft q.D).mapIso (expand n X) ≪≫
      (α_ q.D (S n) (I.obj X)).symm ≪≫ (tensorRight (I.obj X)).mapIso (q.d n).symm

lemma expand_succ (n : ℕ) (X : ConvenientSpectrum.{u}) :
    (q.expand (n+1) X).hom = (q.stepIso n X).hom ≫ q.D ◁ (q.expand n X).hom ≫
      (α_ q.D (S n) (I.obj X)).inv ≫ (q.d n).inv ▷ I.obj X := by rw [expand]; rfl

lemma expand_nat (n : ℕ) {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) :
    I.map (dropMap n f) ≫ (q.expand n Y).hom =
      (q.expand n X).hom ≫ S n ◁ I.map f := by
  induction n with
  | zero =>
    change I.map f ≫ (λ_ _).inv ≫ q.z.inv ▷ _ = ((λ_ _).inv ≫ q.z.inv ▷ _) ≫ _ ◁ I.map f
    rw [Category.assoc,← whisker_exchange,← leftUnitor_inv_naturality_assoc]
  | succ n ih =>
    rw [expand_succ,expand_succ,← Category.assoc,step_nat]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc,ih,whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc,whisker_exchange]

def times (n : ℕ) : C ≌ C :=
  let a := (q.m (-(n : ℤ)) n).some ≪≫ eqToIso (congrArg S (neg_add_cancel _)) ≪≫ q.z
  let b := (q.m n (-(n : ℤ))).some ≪≫ eqToIso (congrArg S (add_neg_cancel _)) ≪≫ q.z
  CategoryTheory.Equivalence.mk _ _ (tensorCancel a).symm (tensorCancel b)

abbrev mul := sphereMaps S q.m q.d

variable {X Y E : ConvenientSpectrum.{u}} {n r : ℕ} {j : ℤ}

def raiseMap (h : (n : ℤ) + j = r) :
    (I.obj X ⟶ S j ⊗ I.obj E) ≃ (I.obj (front n X) ⟶ I.obj (front r E)) :=
  (q.times n).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr (q.expand n X).symm
      ((α_ _ _ _).symm ≪≫ (tensorRight _).mapIso (q.mul n j r h) ≪≫ (q.expand r E).symm))

lemma raise_spec (h : (n : ℤ) + j = r) (a : I.obj X ⟶ S j ⊗ I.obj E) :
    q.raiseMap h a ≫ (q.expand r E).hom =
      (q.expand n X).hom ≫ S n ◁ a ≫ (α_ _ _ _).inv ≫ (q.mul n j r h).hom ▷ I.obj E := by
  change ((q.expand n X).hom ≫ S n ◁ a ≫ (α_ _ _ _).inv ≫
    (q.mul n j r h).hom ▷ I.obj E ≫ (q.expand r E).inv) ≫ _ = _
  simp

lemma raise_nat (h : (n : ℤ) + j = r) (a : I.obj Y ⟶ S j ⊗ I.obj E) (f : X ⟶ Y) :
    q.raiseMap h (I.map f ≫ a) = I.map (dropMap n f) ≫ q.raiseMap h a := by
  rw [← cancel_mono (q.expand r E).hom,raise_spec,Category.assoc,raise_spec,
    ← Category.assoc (I.map _),expand_nat,whiskerLeft_comp]
  simp only [Category.assoc]

lemma advance_action {D A B A' B' T V R : C} (x : A' ≅ D ⊗ A) (y : B' ≅ D ⊗ B)
    (f : A ⊗ T ≅ B) (a : V ⟶ T ⊗ R) :
    (α_ D A V).inv ≫ x.inv ▷ V ≫ A' ◁ a ≫ (α_ A' T R).inv ≫ (advance x y f).hom ▷ R =
      D ◁ (A ◁ a ≫ (α_ A T R).inv ≫ f.hom ▷ R) ≫ (α_ D B R).inv ≫ y.inv ▷ R := by
  simp only [advance_hom,comp_whiskerRight,whiskerLeft_comp,Category.assoc]
  rw [← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc (x.inv ▷ T) (x.hom ▷ T),← comp_whiskerRight,x.inv_hom_id]
  simp only [id_whiskerRight,Category.id_comp]
  rw [← associator_inv_naturality_right_assoc,associator_inv_naturality_middle_assoc]
  simp

lemma raise_step (h : (n : ℤ) + j = r) (a : I.obj X ⟶ S j ⊗ I.obj E) :
    q.raiseMap (n := n+1) (r := r+1) (j := j) (by omega) a ≫ (q.stepIso r E).hom =
      (q.stepIso n X).hom ≫ q.D ◁ q.raiseMap h a := by
  let b := q.raiseMap (n := n+1) (r := r+1) (j := j) (by omega) a
  have l : b ≫ (q.expand (r+1) E).hom =
      (q.expand (n+1) X).hom ≫ S (↑(n+1 : ℕ)) ◁ a ≫ (α_ _ _ _).inv ≫
        (advance (q.d n) (q.d r) (q.mul n j r h)).hom ▷ I.obj E :=
    q.raise_spec (n := n+1) (r := r+1) (j := j) (by omega) a
  rw [expand_succ,expand_succ] at l
  simp only [Category.assoc] at l
  rw [advance_action,← whiskerLeft_comp_assoc,← raise_spec,whiskerLeft_comp_assoc] at l
  exact (cancel_mono (q.D ◁ (q.expand r E).hom ≫
    (α_ q.D (S r) (I.obj E)).inv ≫ (q.d r).inv ▷ I.obj E)).mp (by
      simp only [Category.assoc]
      exact l)

def readStage (h : (n : ℤ) + j = r) :
    (I.obj (stage E n).dom ⟶ S j ⊗ I.obj E) ≃
      (I.obj (suspensionSpectrumOf (spaceAt E n)) ⟶ I.obj (front r E)) :=
  (q.raiseMap h).trans (Iso.homCongr (I.mapIso (freeTail n E)).symm (Iso.refl _))

lemma read_eq (h : (n : ℤ) + j = r) (a : I.obj (stage E n).dom ⟶ S j ⊗ I.obj E) :
    q.readStage h a = I.map (freeTail n E).hom ≫ q.raiseMap h a :=
  congrArg (I.map (freeTail n E).hom ≫ ·) (Category.comp_id _)

lemma read_proj (h : (n : ℤ) + j = r) (a : I.obj E ⟶ S j ⊗ I.obj E) :
    q.readStage h (I.map (stage E n).proj ≫ a) =
      I.map (extension (spaceAt E n) n E (.id _)) ≫ q.raiseMap h a := by
  rw [read_eq,raise_nat,← Category.assoc,← I.map_comp,tail_proj]

open IndexGeometry.TOP05.Sequential
variable {V : Spaces.Objects.{u}}

/-- Suspend a represented map, using the same shift on its source and target. -/
def suspend (r : ℕ) (a : I.obj (suspensionSpectrumOf V) ⟶ I.obj (front r E)) :
    I.obj (suspensionSpectrumOf (sus V)) ⟶ I.obj (front (r+1) E) :=
  I.map (freeStep V) ≫ q.shift.hom.app (suspensionSpectrumOf V) ≫
    q.D ◁ a ≫ (q.stepIso r E).inv

lemma suspend_inj (r : ℕ) :
    Function.Injective (q.suspend (E := E) (V := V) r) := by
  intro a b h
  unfold suspend at h
  rw [cancel_epi,cancel_epi,cancel_mono] at h
  let d : S (↑(1 : ℕ)) ≅ q.D := q.d 0 ≪≫ (tensorLeft q.D).mapIso q.z ≪≫ ρ_ _
  apply (q.times 1).functor.map_injective
  change S (↑(1 : ℕ)) ◁ a = S (↑(1 : ℕ)) ◁ b
  rw [← cancel_mono (d.hom ▷ I.obj (front r E)),whisker_exchange,whisker_exchange,h]

lemma suspend_map (r : ℕ) (g : suspensionSpectrumOf V ⟶ front r E) :
    q.suspend r (I.map g) =
      I.map (freeStep V ≫ forwardShiftFunctor.map g ≫ (rotate r E).hom) := by
  have h := q.shift.hom.naturality g
  change I.map (forwardShiftFunctor.map g) ≫ _ = _ ≫ q.D ◁ I.map g at h
  have e : (q.stepIso r E).inv = q.shift.inv.app (front r E) ≫ I.map (rotate r E).hom := rfl
  rw [suspend,e,← Category.assoc (q.shift.hom.app _),← h,Category.assoc,
    Iso.hom_inv_id_app_assoc,I.map_comp,I.map_comp]

lemma suspend_extension (r : ℕ) (f : BasedMap V.val (E.obj.stage r)) :
    q.suspend r (I.map (extension V r E f)) =
      I.map (extension (sus V) (r+1) E ((E.obj.structureMap r).comp (suspMap f))) := by
  rw [suspend_map,extensionStep]

lemma suspend_comp (h : (n : ℤ) + j = r) (a : I.obj X ⟶ S j ⊗ I.obj E)
    (g : suspensionSpectrumOf V ⟶ front n X) :
    q.suspend r (I.map g ≫ q.raiseMap h a) =
      I.map (freeStep V ≫ forwardShiftFunctor.map g ≫ (rotate n X).hom) ≫
        q.raiseMap (j := j) (n := n+1) (r := r+1) (by omega) a := by
  have hnat := q.shift.hom.naturality g
  change I.map (forwardShiftFunctor.map g) ≫ _ = _ ≫ q.D ◁ I.map g at hnat
  have e : (q.stepIso n X).hom = I.map (rotate n X).inv ≫ q.shift.hom.app (front n X) := rfl
  rw [← cancel_mono (q.stepIso r E).hom,Category.assoc, q.raise_step h,
    suspend,whiskerLeft_comp_assoc,I.map_comp,I.map_comp,e]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc (q.shift.hom.app _),← hnat,Category.assoc,
    ← Category.assoc (I.map (rotate n X).hom),← I.map_comp,Iso.hom_inv_id,I.map_id,
    Category.id_comp]

lemma suspend_inclusion (h : (n : ℤ) + j = r)
    (y : I.obj (stage E (n+1)).dom ⟶ S j ⊗ I.obj E) :
    q.suspend r (q.readStage h (I.map (inclusion E n).map ≫ y)) =
      I.map (TriangleSpec.freeMap (X := sus (spaceAt E n)) (Y := spaceAt E (n+1))
        (E.obj.structureMap n)) ≫ q.readStage (j := j) (n := n+1) (r := r+1) (by omega) y := by
  rw [read_eq,raise_nat,← Category.assoc,← I.map_comp,suspend_comp,tail_step,I.map_comp,
    Category.assoc,read_eq]

lemma restriction_iff (h : (n : ℤ) + j = r)
    (x : I.obj (stage E n).dom ⟶ S j ⊗ I.obj E)
    (y : I.obj (stage E (n+1)).dom ⟶ S j ⊗ I.obj E)
    (rep : ∃ f : BasedMap (E.obj.stage n) (E.obj.stage r),
      q.readStage h x = I.map (extension (spaceAt E n) r E f)) :
    I.map (inclusion E n).map ≫ y = x ↔
      ∃ f : BasedMap (E.obj.stage n) (E.obj.stage r),
        q.readStage h x = I.map (extension (spaceAt E n) r E f) ∧
        I.map (TriangleSpec.freeMap (X := sus (spaceAt E n)) (Y := spaceAt E (n+1))
          (E.obj.structureMap n)) ≫ q.readStage (j := j) (n := n+1) (r := r+1) (by omega) y =
        I.map (extension (sus (spaceAt E n)) (r+1) E ((E.obj.structureMap r).comp (suspMap f))) := by
  rw [← (q.readStage h (E := E)).injective.eq_iff,
    ← (q.suspend_inj (E := E) (V := spaceAt E n) r).eq_iff, suspend_inclusion]
  constructor
  · intro ha
    obtain ⟨f,hf⟩ := rep
    exact ⟨f,hf,ha.trans ((congrArg (q.suspend r) hf).trans (q.suspend_extension (E := E) (V := spaceAt E n) r f))⟩
  · rintro ⟨f,hf,hg⟩
    rw [hf,suspend_extension,hg]

end Coordinates
end IndexGeometry.TOP05.ModOperations.Coefficients

namespace IndexGeometry.TOP05.ModOperations
open Coefficients Stages TheoriesSpec OrthogonalSpec EMRepresentSpec
open IndexGeometry.TOP05.Sequential ExactSpec OrdinarySpectrumSpec ModOperationsSpec
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

lemma mapExtension (P : Presentation.{u}) (X : Cohomology.CW.{u}) (n : ℕ)
    (E : ConvenientSpectrum.{u}) (f : BasedMap X.val (E.obj.stage n)) :
    P.comparison.functor.map (extend X n E f) =
      (localizeSpectrum ⋙ P.comparison.functor).map (extension (space X) n E f) := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih => exact ih (forwardLevelShift E) f

/-- On each strict approximation, the spectrum restriction equation is exactly
the suspension condition on the corresponding two universal values. -/
lemma stageTest {ι : Family.{u}} (hr : Represents ι) (hs : SuspensionLaw ι)
    (P : Presentation.{u}) (A : Type u) [AddCommGroup A]
    (h : IsSpectrum (LinearizeSpec.HB A))
    (cells : ∀ i, Nonempty (Spaces.basedCells (K A i)))
    (s : ∀ X : Cohomology.CW.{u}, Cohomology.IsObject (suspension X.val))
    (S : ℤ → Ho.{u}) :
    letI := P.derived
    let I := localizeSpectrum ⋙ P.comparison.functor
    let E := restrict (EMSpec.HSp h)
    ∀ q : Coordinates I S,
    ∃ e : ∀ (n : ℕ) (X : Cohomology.CW.{u}),
        (I.obj (suspensionSpectrumOf (space X)) ⟶ I.obj (front n E)) ≃ H X.val A n,
      (∀ n (X : Cohomology.CW.{u}) (f : BasedMap X.val (K A n)),
        e n X (I.map (extension (space X) n E f)) = ev ι f) ∧
      ∀ (n r : ℕ) (j : ℤ) (d : (n : ℤ) + j = r)
        (x : I.obj (stage E n).dom ⟶ S j ⊗ I.obj E)
        (y : I.obj (stage E (n+1)).dom ⟶ S j ⊗ I.obj E),
        let X : Cohomology.CW.{u} := ⟨K A n,h.convenient _,cells _⟩
        let Y : Cohomology.CW.{u} := ⟨K A (n+1),h.convenient _,cells _⟩
        I.map (inclusion E n).map ≫ y = x ↔
        Suspended (e r X (q.readStage d x))
          (pullH (sigma A h n) A (r+1)
            (e (r+1) Y (q.readStage (j := j) (n := n+1) (r := r+1) (by omega) y))) := by
  let := P.derived
  intro I E q
  obtain ⟨e,he,test⟩ := ModSuspensionTest.result ι hr hs P A h cells s
  have eval (n : ℕ) (X : Cohomology.CW.{u}) (f : BasedMap X.val (K A n)) :
      e n X (I.map (extension (space X) n E f)) = ev ι f := by
    rw [← mapExtension]
    exact he n X f
  refine ⟨e,eval,?_⟩
  intro n r j d x y X Y
  have ex : ∃ f : BasedMap (E.obj.stage n) (E.obj.stage r),
      q.readStage d x = I.map (extension (spaceAt E n) r E f) := by
    obtain ⟨f,hf⟩ := representative hr (cells n) (e r X (q.readStage d x))
    exact ⟨f,(e r X).injective (hf.symm.trans (eval r X f).symm)⟩
  have t := test n r (q.readStage d x)
    (q.readStage (j := j) (n := n+1) (r := r+1) (by omega) y)
  simp only [mapExtension] at t
  exact (q.restriction_iff d x y ex).trans t.symm

/-- Realize operations of degree l-k by gluing their values on the shifted
levels of the coefficient spectrum. The uniqueness clause in telescopeOperations
makes the resulting correspondence injective. -/
lemma compareDegree {ι : Family.{u}} (hr : Represents ι) (hs : SuspensionLaw ι)
    (P : Presentation.{u}) [Preadditive Ho.{u}] (A : Type u) [AddCommGroup A]
    (S : ℤ → Ho.{u}) (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (k l : ℕ) :
    letI := P.derived
    letI := P.braiding
    let I := localizeSpectrum ⋙ P.comparison.functor
    let R := restrict (EMSpec.HSp (Linearize.spectrum A))
    let E := I.obj R
    ∀ [MonObj E], Duality E S A →
    ∀ (q : Coordinates I S)
      (e : ∀ (n : ℕ) X, H (Subtype.val (X : Cohomology.CW.{u})) A n ≃+
        (suspensionImage P X ⟶ S n ⊗ E))
      (_ : ∀ n (X : Cohomology.CW.{u}) (f : BasedMap X.val (K A n)),
        e n X (ev ι f) = P.comparison.functor.map (extend X n R f) ≫ (q.expand n R).hom),
    ∃ w : (E ⟶ S ((l : ℤ) - k) ⊗ E) ≃ {t : Values A A k l // Stable A A k l t},
      ∀ a n, let X := classifyingSpace A (k+n)
        e (l+n) X ((w a).val n X.val X.property.2 (ι A (k+n))) =
          composeOp E a (e (k+n) X (ι A (k+n))) ≫
            (q.mul (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E := by
  let := P.derived
  let := P.braiding
  intro I R E inst hd q e he
  let := Triangles.additive.{u}.choose
  let j : ℤ := (l : ℤ) - k
  let Z := S j ⊗ E
  let X := classifyingSpace A
  let d (i : ℕ) : (↑(k+i : ℕ) : ℤ) + j = ↑(l+i : ℕ) := by dsimp [j]; omega
  obtain ⟨u,hu,trans⟩ := stageTest hr hs P A (Linearize.spectrum A)
    (EMLetters.cells A) EMCellComparison.susp_object S q
  let t := I.mapCocone (cone R k)
  let b (i : ℕ) : (I.obj (stage R (k+i)).dom ⟶ Z) ≃ H (K A (k+i)) A (l+i) :=
    (q.readStage (E := R) (d i)).trans (u (l+i) (X (k+i)))
  have lift := telescopeOperations P E S A j (π j) (nat j)
    (localizeSpectrum.mapCocone (cone R k)) (telescope R k) hd
  have compat (i : ℕ) (x : I.obj (stage R (k+i)).dom ⟶ Z)
      (y : I.obj (stage R (k+(i+1))).dom ⟶ Z) :
      I.map ((diagram R k).map (TelescopeSpec.step ⟨i⟩)) ≫ y = x ↔
      Suspended (b i x) (pullH (sigma A (Linearize.spectrum A) (k+i)) A _ (b (i+1) y)) := by
    rw [diagram_step]
    exact trans (k+i) (l+i) j (d i) x y
  obtain ⟨w,hw⟩ := compareStages (A := A) (B := A) hr hs k l
    (Linearize.spectrum A) (EMLetters.cells A) t Z lift b compat
  have coord (n : ℕ) (Y : Cohomology.CW.{u})
      (v : I.obj (suspensionSpectrumOf (space Y)) ⟶ I.obj (front n R)) :
      e n Y (u n Y v) = v ≫ (q.expand n R).hom := by
    obtain ⟨f,hf⟩ := representative hr Y.property.2 (u n Y v)
    have eq := (u n Y).injective ((hu n Y f).trans hf)
    rw [← hf,he,mapExtension,eq]
  have unit (n : ℕ) :
      e n (X n) (ι A n) =
        I.map (extension (spaceAt R n) n R (.id _)) ≫ (q.expand n R).hom := by
    have id : ev ι (A := A) (n := n) (.id (K A n)) = ι A n :=
      pullIdentity hr (EMLetters.cells A n) _
    rw [← id,he,mapExtension]
    rfl
  refine ⟨w,?_⟩
  intro a i
  change e (l+i) (X (k+i)) ((w a).val i _ (EMLetters.cells A _) _) = _
  rw [hw]
  change e (l+i) (X (k+i)) (u (l+i) (X (k+i))
    (q.readStage (d i) (I.map (stage R (k+i)).proj ≫ a))) =
    composeOp E a (e (k+i) (X (k+i)) (ι A (k+i))) ≫ (q.mul _ _ _ (d i)).hom ▷ E
  rw [coord,Coordinates.read_proj,Category.assoc,Coordinates.raise_spec,unit]
  simp only [composeOp,Category.assoc]
  rfl

lemma chooseCoordinates (P : Presentation.{u}) (S : ℤ → Ho.{u}) :
    letI := P.derived
    (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) →
    Nonempty (S 0 ≅ 𝟙_ Ho.{u}) →
    (∀ (X : ConvenientSpectrum.{u}) (i : ℤ),
        Nonempty (underlying P (levelShift i X) ≅ S i ⊗ underlying P X)) →
    Nonempty (Coordinates (localizeSpectrum ⋙ P.comparison.functor) S) := by
  let := P.derived
  intro m z a
  obtain ⟨D,⟨v⟩⟩ := ModShiftNaturality.result P
  let X := Triangles.sphereSeq.{u}
  let e : underlying P X ≅ 𝟙_ Ho.{u} := sphereUnit P
  let c : S 1 ≅ D :=
    (ρ_ _).symm ≪≫ (tensorLeft _).mapIso e.symm ≪≫ (a X 1).some.symm ≪≫
      v.app X ≪≫ (tensorLeft D).mapIso e ≪≫ ρ_ _
  refine ⟨⟨D,v,m,z.some,fun n => ?_⟩⟩
  exact eqToIso (congrArg S (show (↑(n+1 : ℕ) : ℤ) = 1 + n by omega)) ≪≫
    (m 1 n).some.symm ≪≫ (tensorRight (S n)).mapIso c

theorem realize {ι : Family.{u}} (hr : Represents ι) (hs : SuspensionLaw ι)
    (P : Presentation.{u}) [Preadditive Ho.{u}] (p : ℕ) (S : ℤ → Ho.{u})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) :
    letI := P.derived
    letI := P.braiding
    let A := field.{u} p
    let h := Linearize.spectrum A
    let E := underlying P (restrict (EMSpec.HSp h))
    ∀ [MonObj E], Duality E S A →
      Coordinates (localizeSpectrum ⋙ P.comparison.functor) S → realization P p h ι S := by
  let := P.derived
  let := P.braiding
  intro A h E inst hd q
  let : MonObj ((localizeSpectrum ⋙ P.comparison.functor).obj
    (restrict (EMSpec.HSp (Linearize.spectrum A)))) := inst
  let R := restrict (EMSpec.HSp h)
  let s (n : ℕ) := q.expand n R
  let T := fun n : ℕ => S n ⊗ E
  obtain ⟨e,he,ne⟩ := spaceCoordinates P ι A hr hs T s
  choose w hw using fun k l => compareDegree hr hs P A S π nat k l hd q e he
  have action (k l : ℕ) a n (X : Cohomology.CW.{u}) x :
      e (l+n) X ((w k l a).val n X.val X.property.2 x) =
        composeOp E a (e (k+n) X x) ≫ (q.mul (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E :=
    universalAction P hr A E S k l e ne
      (fun i => q.mul (k+i) ((l : ℤ) - k) (l+i) (by omega)) a _ (w k l a).property
      (hw k l a) n X x
  exact ⟨s,e,q.mul,he,w,action,
    operationComposition hr A E S q.m q.z q.d (suspensionImage P) e w action⟩

theorem result : ModOperationsSpec.result.{u} := by
  obtain ⟨ι,h0,hr,_,hs,_,hp⟩ := EMRepresent.classification.{u}
  refine ⟨ι,h0,hr,hs,hp,?_⟩
  intro p hprime
  obtain ⟨P,a,R,c,S,π,nat,m,z,d,hd,id,sh⟩ := coefficientData.{u} p hprime
  let := P.derived
  let := P.braiding
  obtain ⟨q⟩ := chooseCoordinates P S m z sh
  exact ⟨P,a,Linearize.spectrum (field.{u} p),R,c,S,π,nat,m,z,d,
    realize hr hs P p S π nat hd q,hd,id⟩

end IndexGeometry.TOP05.ModOperations
end

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations
open ModOperationsSpec EMRepresentSpec
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ### Right suspension
The sign in degree n+1 differs from the degree n sign by (-1)^n.
Conjugating the source and target separately works even before one knows
that a natural operation is additive. -/

theorem twiceSign (n : ℕ) : (-1 : ℤ)^n * (-1 : ℤ)^n = 1 := by
  rw [← mul_pow]; simp

theorem twiceOrient (n : ℕ) : orient n * orient n = 1 := by
  induction n with
  | zero => simp [orient]
  | succ n h =>
    rw [orient,mul_mul_mul_comm,twiceSign,h,one_mul]

@[simp] lemma orient_cancel {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) :
    orient n • orient n • x = x := by
  rw [← mul_smul,twiceOrient,one_smul]

section
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {X : BasedSpace.{u}}
  {k l n : ℕ}

lemma suspendScalar {x : H X A n} {y : H (suspension X) A (n+1)}
    (h : Suspended x y) (i : ℤ) : Suspended (i • x) (i • y) := by
  obtain ⟨p,q,t,a,b,c,d,f⟩ := h
  refine ⟨p,q,t,a,b,c,d,?_⟩
  rw [map_zsmul,map_zsmul,f]

lemma convertSuspension {x : H X A n} {y : H (suspension X) A (n+1)} :
    RightSuspended x y ↔ Suspended (orient n • x) (orient (n+1) • y) := by
  constructor
  · intro h
    rw [orient,mul_comm,mul_smul]
    exact suspendScalar h _
  · intro h
    have e := suspendScalar h (orient n)
    rw [orient_cancel,orient,mul_comm,mul_smul,orient_cancel] at e
    exact e

lemma convertBack {x : H X A n} {y : H (suspension X) A (n+1)} :
    RightSuspended (orient n • x) (orient (n+1) • y) ↔ Suspended x y := by
  rw [convertSuspension,orient_cancel,orient_cancel]

lemma turnTwice (t : Values A B k l) : turn A B k l (turn A B k l t) = t := by
  funext n X hx x
  simp only [turn,orient_cancel]

lemma turnIff (t : Values A B k l) :
    RightStable A B k l (turn A B k l t) ↔ Stable A B k l t := by
  constructor
  · intro h
    constructor
    · intro n X Y hx hy f a
      have g := h.1 n X Y hx hy f (orient (k+n) • a)
      simp only [turn,map_zsmul,orient_cancel] at g
      exact (congrArg (orient (l+n) • ·) g).trans (orient_cancel _ _) |>
        fun e => (orient_cancel _ _).symm.trans e
    · intro n X hx hs a b hab
      have g := h.2 n X hx hs _ _ (convertBack.mpr hab)
      change RightSuspended (orient (l+n) • t n X hx (orient (k+n) • orient (k+n) • a))
        (orient (l+n+1) • t (n+1) _ hs (orient (k+n+1) • orient (k+n+1) • b)) at g
      rw [orient_cancel,orient_cancel] at g
      exact convertBack.mp g
  · intro h
    constructor
    · intro n X Y hx hy f a
      have g := congrArg (orient (l+n) • ·) (h.1 n X Y hx hy f (orient (k+n) • a))
      simpa only [turn,map_zsmul] using g
    · intro n X hx hs a b hab
      exact convertBack.mpr (h.2 n X hx hs _ _ (convertSuspension.mp hab))

def turnUniversal (v : Universal A B k l) : Universal A B k l :=
  fun n => orient (l+n) • v n

lemma compatibleTurn (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A)) (v : Universal A B k l) :
    RightCompatible A B k l h v ↔ Compatible A B k l h (turnUniversal v) := by
  unfold RightCompatible Compatible
  apply forall_congr'
  intro n
  rw [convertSuspension,turnUniversal,turnUniversal,map_zsmul]
  rfl

end

theorem transferOf (hc : ModOperationsSpec.classification.{u}) :
    ModOperationsSpec.transfer.{u} := by
  refine ⟨fun _ _ _ _ _ _ t => ⟨turnTwice t,turnIff t⟩,?_,?_⟩
  · intro A B C _ _ _ k l r t u
    funext n X h x
    simp only [turn,orient_cancel]
  intro ι hr hs A B _ _ k l h c eval
  let eval₀ (t : Values A B k l) : Universal A B k l := fun n => t n _ (c _) (ι A (k+n))
  have et (t : Values A B k l) : eval₀ (turn A B k l t) = turnUniversal (eval t) := rfl
  have vt (v : Universal A B k l) : turnUniversal (turnUniversal v) = v := by
    funext n
    exact orient_cancel _ _
  have rt (t : Values A B k l) : RightStable A B k l t ↔ Stable A B k l (turn A B k l t) := by
    rw [← turnIff,turnTwice]
  obtain ⟨f,g⟩ := hc ι hr hs A B k l h c
  constructor
  · intro t ht
    rw [compatibleTurn,← et]
    exact f _ ((rt _).mp ht)
  intro v hv
  obtain ⟨t,⟨ht,he⟩,hu⟩ := g _ ((compatibleTurn h v).mp hv)
  change eval₀ t = turnUniversal v at he
  refine ⟨turn A B k l t,⟨(turnIff t).mpr ht,?_⟩,?_⟩
  · have z := et (turn A B k l t)
    rw [turnTwice,he] at z
    exact (vt _).symm.trans ((congrArg turnUniversal z.symm).trans (vt v))
  · rintro u ⟨hsu,heu⟩
    have e := hu (turn A B k l u) ⟨(rt u).mp hsu,(et u).trans (congrArg turnUniversal heu)⟩
    rw [← e,turnTwice]
end IndexGeometry.TOP05.ModOperations
end

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Models
open EMRepresentSpec LinearizeSpec SpaceBridge EMSphereAssembly Topology
open OrientedSphereModel (Δ simplex_star)
open Linearize.Real (pair pair_chart pairIso chart_map chart_surj R simultaneous)
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

/-! ### Realizations of the smash products used for testing
Realizing the quotient by the two axes supplies the required CW structure.
This also covers a discrete representing space in degree zero. -/

def Model (X : BasedSpace.{u}) := ∃ (T : SSet.{u}) (p : pt ⟶ T), Nonempty (BH (realization T p) X)

def constantPoint (X : BasedSpace.{u}) (x : X) :
    pt ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (X : Type u) where
  app _ := ↾fun _ => x
  naturality _ _ _ := rfl

lemma discrete (X : BasedSpace.{u}) [DiscreteTopology X] : Model X := by
  let T : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (X : Type u)
  let f : T ⟶ TopCat.toSSet.obj X.space := {
    app := fun n => ↾fun x => (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ x)
    naturality := by
      intro a b g
      apply ConcreteCategory.hom_ext
      intro x
      apply (TopCat.toSSetObjEquiv _ b).injective
      ext t
      rfl }
  let m := (sSetTopAdj.homEquiv _ _).symm f
  have hm (n : SimplexCategoryᵒᵖ) (x : T.obj n) (t : Δ n) :
      m (atSimplex T n x t) = x := by
    have hf : sSetTopAdj.homEquiv _ _ m = f := Equiv.apply_symm_apply _ _
    exact congrArg (fun g => TopCat.toSSetObjEquiv X.space n (g.app n x) t) hf
  let s (x : X) := (realization T (constantPoint X x)).point
  have hs (n : SimplexCategoryᵒᵖ) (x : T.obj n) (t : Δ n) : atSimplex T n x t = s x :=
    simplex_star (constantPoint X x) n t
  have h (x : X) : m (s x) = x := hm _ _ _
  refine ⟨T,constantPoint X X.point,⟨⟨{ toFun := m, invFun := s, left_inv := ?_, right_inv := h, continuous_toFun := m.hom.continuous, continuous_invFun := continuous_of_discreteTopology },h _⟩⟩⟩
  intro z
  obtain ⟨n,x,t,rfl⟩ := chart_surj T z
  rw [hm,hs]

lemma space (B : Type u) [AddCommGroup B] (m : ℕ) : Model (K B m) := by
  cases m with
  | zero =>
    let : DiscreteTopology (K B 0) := (Linearize.levelZero B).1
    exact discrete _
  | succ k =>
    obtain ⟨U,q,x,_,_,_,_,_,e,he,_⟩ :=
      OrientedSphereModel.model Linearize.sphereHomeo.{u} (fun j => (Linearize.sphereStep j).point_eq)
        Linearize.orientedCube (fun _ => rfl) (fun _ _ => rfl)
        k (Linearize.Simplex.chart (k+1)) Linearize.Simplex.chart_boundary
    exact ⟨_,Linearize.Real.zeroMap B q,⟨⟨EMLetters.modelHomeo B q e he,
      ((Linearize.linearMap B e e.continuous he).comp (Linearize.Real.fromReal B q)).point_eq⟩⟩⟩

lemma cells {X : BasedSpace.{u}} (h : Model X) : Nonempty (Spaces.basedCells X) := by
  obtain ⟨T,p,⟨e⟩⟩ := h
  let Y := JointGeometry.EMSpaces.basedRealization (X := T) (SSet.yonedaEquiv p)
  have : T2Space (realization T p) := Y.hausdorff
  have : T2Space X := e.e.t2Space
  obtain ⟨j,z,hz,hj⟩ := Y.pointCell
  refine EMLetters.cells_of_vertex _ ⟨Linearize.transportCW Y.cells e.e,j,z,hz,?_⟩
  have eq : Y.point = (realization T p).point :=
    congrArg (atSimplex T _ (SSet.yonedaEquiv p)) (Subsingleton.elim _ _)
  exact (congrArg e.e hj).trans ((congrArg e.e eq).trans e.bp)

section
variable {U V : SSet.{u}} (p : pt ⟶ U) (q : pt ⟶ V)
def leftAxis (V : SSet.{u}) : U ⊗ V ⟶ U ⊗ V where
  app n := ↾fun z => (star p n,z.2)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext (Linearize.star_map p f).symm rfl

def rightAxis (U : SSet.{u}) : U ⊗ V ⟶ U ⊗ V where
  app n := ↾fun z => (z.1,star q n)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext rfl (Linearize.star_map q f).symm

lemma leftPair (x : R U) (y : R V) :
    SSet.toTop.map (leftAxis p V) (pair x y) = pair (realization U p).point y := by
  obtain ⟨n,a,b,t,rfl,rfl⟩ := simultaneous x y
  rw [pair_chart,chart_map,← simplex_star p n t,pair_chart]
  rfl

lemma rightPair (x : R U) (y : R V) :
    SSet.toTop.map (rightAxis q U) (pair x y) = pair x (realization V q).point := by
  obtain ⟨n,a,b,t,rfl,rfl⟩ := simultaneous x y
  rw [pair_chart,chart_map,← simplex_star q n t,pair_chart]
  rfl

def smashProjection {X Y : BasedSpace.{u}} (a : BH (realization U p) X)
    (b : BH (realization V q) Y) : R (U ⊗ V) ⟶ (smash X Y).space :=
  @TopCat.ofHom (R (U ⊗ V)) (smash X Y) _ (inferInstanceAs (TopologicalSpace (smash X Y))) ⟨fun z => smashPoint X Y (a.e ((pairIso U V).hom z).1) (b.e ((pairIso U V).hom z).2),
    (smashQ X Y).continuous.comp ((Convolution.kpMap a.map b.map).comp
      (pairIso U V).hom.hom.continuous)⟩

lemma proj_pair {X Y : BasedSpace.{u}} (a : BH (realization U p) X)
    (b : BH (realization V q) Y) (x : R U) (y : R V) :
    smashProjection p q a b (pair x y) = smashPoint X Y (a.e x) (b.e y) := by
  change smashPoint X Y (a.e ((pairIso U V).hom ((pairIso U V).inv (x,y))).1)
      (b.e ((pairIso U V).hom ((pairIso U V).inv (x,y))).2) = _
  rw [Iso.inv_hom_id_apply]

lemma pair_cases (z : R (U ⊗ V)) : ∃ x y, pair x y = z :=
  ⟨((pairIso U V).hom z).1,((pairIso U V).hom z).2,Iso.hom_inv_id_apply _ _⟩

lemma smashModel {X Y : BasedSpace.{u}} (a : BH (realization U p) X)
    (b : BH (realization V q) Y) : Model (smash X Y) := by
  let f := leftAxis p V
  let g := rightAxis q U
  let T := coequalizer f g
  let k := coequalizer.π f g
  let h := isColimitCoforkMapOfIsColimit SSet.toTop (coequalizer.condition f g)
    (coequalizerIsCoequalizer f g)
  let r := smashProjection p q a b
  have hr : SSet.toTop.map f ≫ r = SSet.toTop.map g ≫ r := by
    apply TopCat.ext
    intro z
    obtain ⟨x,y,rfl⟩ := pair_cases z
    change r (SSet.toTop.map (leftAxis p V) _) = r (SSet.toTop.map (rightAxis q U) _)
    rw [leftPair,rightPair,proj_pair,proj_pair,smashBase (.inl a.bp),smashBase (.inr b.bp)]
  let e := h.desc (Cofork.ofπ r hr)
  have he (z : R (U ⊗ V)) : e (SSet.toTop.map k z) = r z :=
    ConcreteCategory.congr_hom (Cofork.IsColimit.π_desc h (t := Cofork.ofπ r hr)) z
  let d (x : X) (y : Y) := SSet.toTop.map k (pair (a.e.symm x) (b.e.symm y))
  have eq (x : X) (y : Y) : d X.point y = d x Y.point := by
    have et : SSet.toTop.map f ≫ SSet.toTop.map k = SSet.toTop.map g ≫ SSet.toTop.map k := by
      rw [← Functor.map_comp,← Functor.map_comp,coequalizer.condition]
    have H := ConcreteCategory.congr_hom et (pair (a.e.symm x) (b.e.symm y))
    simp only [ConcreteCategory.comp_apply,f,g,leftPair,rightPair] at H
    unfold d
    rw [a.e.symm_apply_eq.mpr a.bp.symm,b.e.symm_apply_eq.mpr b.bp.symm]
    exact H
  let Z := based (R T) (d X.point Y.point)
  let i : BasedMap (smash X Y) Z := Convolution.smashDesc d
    ((SSet.toTop.map k).hom.continuous.comp ((pairIso U V).inv.hom.continuous.comp
      (Convolution.kpMap a.inv.map b.inv.map))) (eq X.point) (fun x => (eq x Y.point).symm)
  have ip (x : R U) (y : R V) : i (r (pair x y)) = SSet.toTop.map k (pair x y) := by
    rw [proj_pair]
    change SSet.toTop.map k (pair (a.e.symm (a.e x)) (b.e.symm (b.e y))) = _
    rw [a.e.symm_apply_apply,b.e.symm_apply_apply]
  let P : pt ⟶ T := (show pt ⟶ U ⊗ V from {
    app := fun n => ↾fun _ => (star p n, star q n)
    naturality := by
      intro m n f
      apply ConcreteCategory.hom_ext
      intro z
      exact Prod.ext (Linearize.star_map p f).symm (Linearize.star_map q f).symm }) ≫ k
  refine ⟨T,P,⟨⟨{toFun := e, invFun := i, left_inv := ?_, right_inv := ?_, continuous_toFun := e.hom.continuous, continuous_invFun := i.hom.continuous},?_⟩⟩⟩
  · intro z
    obtain ⟨z,rfl⟩ := (TopCat.isQuotientMap_of_isColimit_cofork _ h).surjective z
    obtain ⟨x,y,rfl⟩ := pair_cases z
    exact (congrArg i (he _)).trans (ip x y)
  · intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ X Y).surjective z
    change e (SSet.toTop.map k (pair (a.e.symm x) (b.e.symm y))) = _
    rw [he,proj_pair,a.e.apply_symm_apply,b.e.apply_symm_apply]
  · change e (realization T P).point = _
    let n := Opposite.op (SimplexCategory.mk 0)
    let t : Δ n := Classical.ofNonempty
    rw [← simplex_star P n t]
    change e (atSimplex T n (k.app n (star p n,star q n)) t) = _
    rw [← chart_map,he,← pair_chart,proj_pair,simplex_star,smashBase (.inl a.bp)]
end

theorem smashCells (A : Type u) [AddCommGroup A] (n l : ℕ) :
    Nonempty (Spaces.basedCells (smash (K A n) (K A l))) := by
  obtain ⟨_,p,⟨a⟩⟩ := space A n
  obtain ⟨_,q,⟨b⟩⟩ := space A l
  exact cells (smashModel p q a b)
end IndexGeometry.TOP05.ModOperations.Models
end

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Models
open EMRepresentSpec SpaceBridge EMSphereAssembly TheoriesSpec OrthogonalSpec OrthogonalComparison
open ConvolutionSpec ExactSpec EMAssembly HomotopicalAlgebra
open Cohomology (CW)
open IndexGeometry.TOP05.Sequential (suspensionSpectrumOf)
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

variable {X Y X' Y' : CW.{u}}

def sm (X Y : CW.{u}) (h : Nonempty (Spaces.basedCells (smash X.val Y.val))) : CW.{u} :=
  ⟨_,(Convolution.spaceSmash (ExactSpec.space X) (ExactSpec.space Y)).property,h⟩

def smMap {A B C D : BasedSpace.{u}} (f : BasedMap A C) (g : BasedMap B D) :
    BasedMap (smash A B) (smash C D) :=
  Convolution.smashDesc (fun x y => smashPoint _ _ (f x) (g y))
    ((smashQ C D).continuous.comp (Convolution.kpMap f g))
    (fun _ => smashBase (.inl f.point_eq)) (fun _ => smashBase (.inr g.point_eq))

variable (P : Presentation.{u})
abbrev imageCW (X : CW.{u}) := (image P).obj (suspensionSpectrumOf (ExactSpec.space X))
abbrev pushCW (X Y : CW.{u}) (f : BasedMap X.val Y.val) :=
  P.comparison.functor.map (ExactSpec.induced (X := X) (Y := Y) f)

variable (h : Nonempty (Spaces.basedCells (smash X.val Y.val)))
  (h' : Nonempty (Spaces.basedCells (smash X'.val Y'.val)))

def box (X Y : CW.{u}) (h : Nonempty (Spaces.basedCells (smash X.val Y.val))) :
    letI := P.strict
    (F₀ X ⊗ F₀ Y) ≅ F₀ (sm X Y h) :=
  Convolution.freeIso (P.d (F₀ X) (F₀ Y))

lemma boxGen (x : X.val) (y : Y.val) :
    letI := P.strict
    (show Map _ _ from (box P X Y h).inv).level 0
      (Enriched.generator (ExactSpec.space (sm X Y h)) 0 (smashPoint _ _ x y)) =
    (P.d (F₀ X) (F₀ Y)).p 0 0 (Enriched.generator (ExactSpec.space X) 0 x)
      (Enriched.generator (ExactSpec.space Y) 0 y) := by
  let := P.strict
  exact (F₀ X ⊗ F₀ Y).property.identity 0 _

lemma boxNat (f : BasedMap X.val X'.val) (g : BasedMap Y.val Y'.val) :
    letI := P.strict
    (box P X Y h).inv ≫ (Fmap (Y := X) (Z := X') f ⊗ₘ Fmap (Y := Y) (Z := Y') g) =
      Fmap (Y := sm X Y h) (Z := sm X' Y' h') (smMap f g) ≫ (box P X' Y' h').inv := by
  let := P.strict
  apply Enriched.freeEquiv.injective
  apply BasedMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ X.val Y.val).surjective z
  change (show Map _ _ from (Fmap (Y := X) (Z := X') f ⊗ₘ Fmap (Y := Y) (Z := Y') g)).level 0
    ((show Map _ _ from (box P X Y h).inv).level 0
      (Enriched.generator (ExactSpec.space (sm X Y h)) 0 (smashPoint _ _ x y))) =
    (show Map _ _ from (box P X' Y' h').inv).level 0
      (Enriched.generator (ExactSpec.space (sm X' Y' h')) 0 (smashPoint _ _ (f x) (g y)))
  erw [boxGen P h,boxGen P h']
  exact P.maps _ _ 0 0 _ _

def descentIso (X Y : CW.{u}) :
    letI := P.strict
    letI := P.derived
    orthQ.obj (F₀ X) ⊗ orthQ.obj (F₀ Y) ≅ orthQ.obj (F₀ X ⊗ F₀ Y) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  exact Functor.Monoidal.μIso (CofibrantObject.ι ⋙ orthQ)
    ⟨F₀ X,freeCof P X⟩ ⟨F₀ Y,freeCof P Y⟩

/-- Compare suspension spectra using the strong monoidal structure on
cofibrant objects and the free Day convolution isomorphism. -/
def smashIso (X Y : CW.{u}) (h : Nonempty (Spaces.basedCells (smash X.val Y.val))) :
    letI := P.derived
    imageCW P X ⊗ imageCW P Y ≅ imageCW P (sm X Y h) :=
  letI := P.strict
  letI := P.derived
  (sigmaIso P X ⊗ᵢ sigmaIso P Y) ≪≫ descentIso P X Y ≪≫
    orthQ.mapIso (box P X Y h) ≪≫ (sigmaIso P (sm X Y h)).symm

lemma smashNat (f : BasedMap X.val X'.val) (g : BasedMap Y.val Y'.val) :
    letI := P.derived
    (pushCW P X X' f ⊗ₘ pushCW P Y Y' g) ≫ (smashIso P X' Y' h').hom =
    (smashIso P X Y h).hom ≫ pushCW P (sm X Y h) (sm X' Y' h') (smMap f g) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  let a := Fmap (Y := X) (Z := X') f
  let b := Fmap (Y := Y) (Z := Y') g
  let v := Fmap (Y := sm X Y h) (Z := sm X' Y' h') (smMap f g)
  have hn : (orthQ.map a ⊗ₘ orthQ.map b) ≫ (descentIso P X' Y').hom =
      (descentIso P X Y).hom ≫ orthQ.map (a ⊗ₘ b) :=
    Functor.LaxMonoidal.μ_natural (CofibrantObject.ι ⋙ orthQ)
      (show (⟨F₀ X, freeCof P X⟩ : CofibrantObject Sp) ⟶ ⟨F₀ X',freeCof P X'⟩ from ⟨a⟩)
      (show (⟨F₀ Y, freeCof P Y⟩ : CofibrantObject Sp) ⟶ ⟨F₀ Y',freeCof P Y'⟩ from ⟨b⟩)
  have hv : (a ⊗ₘ b) ≫ (box P X' Y' h').hom = (box P X Y h).hom ≫ v := by
    rw [← cancel_epi (box P X Y h).inv,Iso.inv_hom_id_assoc,← Category.assoc]
    erw [boxNat P h h' f g,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hw : (sigmaIso P (sm X Y h)).inv ≫ pushCW P (sm X Y h) (sm X' Y' h') (smMap f g) =
      orthQ.map v ≫ (sigmaIso P (sm X' Y' h')).inv := by
    rw [← cancel_mono (sigmaIso P (sm X' Y' h')).hom,Category.assoc,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
    erw [sigma_nat P (Y := sm X Y h) (Z := sm X' Y' h'),Iso.inv_hom_id_assoc]
  simp only [smashIso,Iso.trans_hom,tensorIso_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  rw [hw,← Category.assoc,tensorHom_comp_tensorHom]
  erw [sigma_nat P (Y := X) (Z := X'), sigma_nat P (Y := Y) (Z := Y'),← tensorHom_comp_tensorHom,
    Category.assoc,← Category.assoc (orthQ.map a ⊗ₘ orthQ.map b),hn,Category.assoc,← Functor.map_comp_assoc,hv,Functor.map_comp_assoc]
end IndexGeometry.TOP05.ModOperations.Models
end

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Pairings
open ModOperationsSpec RightBasisSpec BraidedCategory
open scoped MonObj
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  {E T U V W X Y A B D G : C} [MonObj E]

lemma postCross {T' U' : C} (x : X ⟶ T ⊗ E) (y : Y ⟶ U ⊗ E) (f : T ⟶ T') (g : U ⟶ U') :
    cross E x y ≫ (f ⊗ₘ g) ▷ E = cross E (x ≫ f ▷ E) (y ≫ g ▷ E) := by
  have h := tensorμ_natural f (𝟙 E) g (𝟙 E)
  simp only [tensorHom_id,id_whiskerRight] at h
  simp only [cross,← tensorHom_comp_tensorHom,Category.assoc]
  rw [← Category.assoc (f ▷ E ⊗ₘ g ▷ E),h,Category.assoc,whisker_exchange]

lemma regroup (x : A ⟶ (T ⊗ E) ⊗ E) (y : B ⟶ (U ⊗ E) ⊗ E) :
    cross E x y ≫ tensorμ T E U E ▷ E ≫ ((T ⊗ U) ◁ μ[E]) ▷ E ≫ (α_ (T ⊗ U) E E).hom =
    ((x ≫ (α_ T E E).hom) ⊗ₘ (y ≫ (α_ U E E).hom)) ≫
      tensorμ T (E ⊗ E) U (E ⊗ E) ≫ (T ⊗ U) ◁ (tensorμ E E E E ≫ (E ⊗ E) ◁ μ[E] ≫ μ[E] ▷ E) := by
  simp only [cross,Category.assoc,← tensorHom_comp_tensorHom,whiskerLeft_comp]
  rw [whisker_exchange_assoc,whisker_exchange_assoc,associator_naturality_right,
    associator_naturality_middle_assoc,associator_monoidal_assoc,← whiskerLeft_comp _ (μ[E] ▷ _),← whisker_exchange,whiskerLeft_comp]

lemma swapMul :
    ((β_ E E).hom ⊗ₘ (β_ E E).hom) ≫ tensorμ E E E E ≫ (E ⊗ E) ◁ μ[E] ≫ μ[E] ▷ E =
      homCross E E E ≫ E ◁ μ[E] ≫ (β_ E E).hom := by
  rw [← swap_assoc,← braiding_naturality_left_assoc,← braiding_naturality_right,homCross]
  simp only [Category.assoc]

/-- With respect to the shifted homology class u, the universal class f lifts x.
The coefficient moves past the geometric factor so that evaluation in
the target uses the same order as the Kronecker pairing. -/
def Lifts (f : X ⟶ T ⊗ E) (x : A ⟶ E ⊗ E) (u : T ⊗ A ⟶ X ⊗ E) : Prop :=
  u ≫ f ▷ E ≫ (α_ T E E).hom = T ◁ (x ≫ (β_ E E).hom)

lemma multiply {f : X ⟶ T ⊗ E} {g : Y ⟶ U ⊗ E}
    {x : A ⟶ E ⊗ E} {y : B ⟶ E ⊗ E} {u : T ⊗ A ⟶ X ⊗ E} {v : U ⊗ B ⟶ Y ⊗ E}
    (hu : Lifts f x u) (hv : Lifts g y v) :
    cross E u v ≫ cross E f g ▷ E ≫ (α_ (T ⊗ U) E E).hom =
      tensorμ T A U B ≫ (T ⊗ U) ◁ ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ μ[E] ≫ (β_ E E).hom) := by
  have h := tensorμ_natural (𝟙 T) (x ≫ (β_ E E).hom) (𝟙 U) (y ≫ (β_ E E).hom)
  simp only [id_tensorHom,whiskerLeft_id] at h
  conv_lhs => arg 2; arg 1; rw [cross]
  rw [comp_whiskerRight,comp_whiskerRight,
    Category.assoc ((f ⊗ₘ g) ▷ E),Category.assoc (tensorμ _ _ _ _ ▷ E),← Category.assoc (cross E u v),postCross,regroup]
  rw [Category.assoc u,Category.assoc v,hu,hv,← Category.assoc,h,Category.assoc,← whiskerLeft_comp]
  simp only [← tensorHom_comp_tensorHom,Category.assoc,swapMul]

omit [SymmetricCategory C] in
lemma pairPost (w : D ⟶ E ⊗ E) (f : X ⟶ T ⊗ E) (u : G ⟶ X ⊗ E)
    (b : G ⟶ T ⊗ D) (q : T ⊗ V ≅ W) (a : E ⟶ V ⊗ E)
    (h : u ≫ f ▷ E ≫ (α_ T E E).hom = b ≫ T ◁ w) :
    u ≫ extend E (composeOp E a f ≫ q.hom ▷ E) =
      b ≫ shifted q (w ≫ extend E a) := by
  rw [RightBasis.natural,shiftedExtend,shifted,whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (f ▷ E),← Category.assoc u,h,Category.assoc]

lemma operate {f : X ⟶ T ⊗ E} {x : A ⟶ E ⊗ E} {u : T ⊗ A ⟶ X ⊗ E}
    (hu : Lifts f x u) (q : T ⊗ V ≅ W) (a : E ⟶ V ⊗ E) :
    u ≫ extend E (composeOp E a f ≫ q.hom ▷ E) = shifted q (x ≫ evalMap E a) := by
  have h := pairPost (x ≫ (β_ E E).hom) f u (𝟙 _) q a (by rw [Category.id_comp]; exact hu)
  rw [Category.id_comp,Category.assoc] at h
  exact h

lemma operateMul {f : X ⟶ T ⊗ E} {g : Y ⟶ U ⊗ E}
    {x : A ⟶ E ⊗ E} {y : B ⟶ E ⊗ E} {u : T ⊗ A ⟶ X ⊗ E} {v : U ⊗ B ⟶ Y ⊗ E}
    (hu : Lifts f x u) (hv : Lifts g y v)
    (m : T ⊗ U ≅ D) (q : D ⊗ V ≅ W) (a : E ⟶ V ⊗ E) :
    cross E u v ≫ extend E (composeOp E a (cross E f g ≫ m.hom ▷ E) ≫ q.hom ▷ E) =
      tensorμ T A U B ≫ shifted ((tensorRight V).mapIso m ≪≫ q)
        ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ μ[E] ≫ evalMap E a) := by
  have h := pairPost _ _ _ _ ((tensorRight V).mapIso m ≪≫ q) a (multiply hu hv)
  have e : composeOp E a (cross E f g ≫ m.hom ▷ E) ≫ q.hom ▷ E =
      composeOp E a (cross E f g) ≫ ((tensorRight V).mapIso m ≪≫ q).hom ▷ E := by
    simp only [composeOp,Category.assoc,Iso.trans_hom,Functor.mapIso_hom,
      comp_whiskerRight,← whisker_exchange_assoc,associator_inv_naturality_left_assoc]
    rfl
  rw [e,h]
  simp only [evalMap,Category.assoc]

lemma crossTerm [IsCommMonObj E] (u : A ⟶ X ⊗ E) (v : B ⟶ Y ⊗ E)
    (f : X ⟶ T ⊗ E) (g : Y ⟶ U ⊗ E) (m : T ⊗ U ≅ D) :
    cross E u v ≫ extend E (cross E f g ≫ m.hom ▷ E) =
      cross E (u ≫ extend E f) (v ≫ extend E g) ≫ m.hom ▷ E := by
  rw [RightBasis.natural,← Category.assoc]
  rw [cross,Category.assoc (u ⊗ₘ v),Category.assoc (tensorμ _ _ _ _),rightCartan]
  simp only [cross,← tensorHom_comp_tensorHom,Category.assoc]

end IndexGeometry.TOP05.ModOperations.Pairings
end

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Pairings
open ModOperationsSpec RightBasisSpec
open scoped MonObj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
  {E T U V W X Y A B D G : C} [MonObj E]

def gen (T E : C) [MonObj E] : T ⟶ T ⊗ E := (ρ_ T).inv ≫ T ◁ η[E]

omit [SymmetricCategory C] in
lemma genNat (f : T ⟶ U) : gen T E ≫ f ▷ E = f ≫ gen U E := by
  rw [gen,gen,Category.assoc,whisker_exchange,rightUnitor_inv_naturality_assoc]

lemma genCross (T U E : C) [MonObj E] :
    cross E (gen T E) (gen U E) = gen (T ⊗ U) E := by
  have h := tensorμ_natural (𝟙 T) η[E] (𝟙 U) η[E]
  simp only [id_tensorHom,whiskerLeft_id] at h
  have j : (η[E] ⊗ₘ η[E]) ≫ μ[E] = (λ_ (𝟙_ C)).hom ≫ η[E] := by
    rw [tensorHom_def',Category.assoc,MonObj.one_mul,leftUnitor_naturality]
  have a : ((ρ_ T).inv ⊗ₘ (ρ_ U).inv) ≫ tensorμ T (𝟙_ C) U (𝟙_ C) =
      (ρ_ (T ⊗ U)).inv ≫ (T ⊗ U) ◁ (λ_ (𝟙_ C)).inv := by
    let t := tensorμ T U (𝟙_ C) (𝟙_ C)
    have ht : IsIso t := by unfold t tensorμ; infer_instance
    have he : tensorμ T (𝟙_ C) U (𝟙_ C) = tensorδ T U (𝟙_ C) (𝟙_ C) := by
      simp only [tensorμ,tensorδ,SymmetricCategory.braiding_swap_eq_inv_braiding]
    rw [he,← cancel_mono (t ≫ ((ρ_ T).hom ⊗ₘ (ρ_ U).hom))]
    unfold t
    rw [Category.assoc, tensorδ_tensorμ_assoc, Category.assoc,← tensor_right_unitality, Iso.inv_hom_id, tensorHom_comp_tensorHom]
    simp
  simp only [cross,gen,← tensorHom_comp_tensorHom,Category.assoc]
  rw [← Category.assoc (_ ◁ _ ⊗ₘ _ ◁ _),h,Category.assoc,← Category.assoc,a]
  simp only [Category.assoc,← whiskerLeft_comp,j,Iso.inv_hom_id_assoc]

variable [Preadditive C] [∀ X : C, (tensorRight X).Additive] [∀ X : C, (tensorLeft X).Additive]

lemma crossScalars (i j : ℤ) (f : X ⟶ T ⊗ E) (g : Y ⟶ U ⊗ E) :
    cross E (i • f) (j • g) = (i*j) • cross E f g := by
  have hl : (i • f) ▷ Y = i • f ▷ Y := (tensorRight Y).map_zsmul
  have hr : (T ⊗ E) ◁ (j • g) = j • (T ⊗ E) ◁ g := (tensorLeft _).map_zsmul
  simp only [cross,MonoidalCategory.tensorHom_def,hl,hr,Preadditive.zsmul_comp,Preadditive.comp_zsmul,mul_smul]
  rw [smul_comm j i]

omit [SymmetricCategory C] [∀ X : C, (tensorLeft X).Additive] in
lemma extendScalar (i : ℤ) (f : X ⟶ T ⊗ E) : extend E (i • f) = i • extend E f := by
  have h : (i • f) ▷ E = i • f ▷ E := (tensorRight E).map_zsmul
  simp only [extend,h,Preadditive.zsmul_comp]

omit [SymmetricCategory C] [∀ X : C, (tensorLeft X).Additive] in
def value (a : A ⟶ X ⊗ E) (T : C) : (X ⟶ T ⊗ E) →+ (A ⟶ T ⊗ E) where
  toFun f := a ≫ extend E f
  map_zero' := by
    have h : (0 : X ⟶ T ⊗ E) ▷ E = 0 := (tensorRight E).map_zero _ _
    simp [extend,h]
  map_add' f g := by
    have h : (f+g) ▷ E = f ▷ E + g ▷ E := (tensorRight E).map_add
    simp only [extend,h,Preadditive.add_comp,Preadditive.comp_add]

variable {S : ℤ → C} {p : ℕ} [Fact p.Prime]

omit [∀ X : C, (tensorLeft X).Additive] in
lemma unitCoordinates (hd : Duality E S (field.{u} p)) {n : ℤ} (f : X ≅ S n)
    (x : X ⟶ S n ⊗ E) (hx : x ≠ 0) :
    ∃ i : ℤ, (i : ZMod p) ≠ 0 ∧ x = i • (f.hom ≫ gen (S n) E) := by
  obtain ⟨c,_⟩ := hd.2 n
  obtain ⟨e,he⟩ := normalize (c.trans AddEquiv.ulift)
  obtain ⟨i,hi⟩ := cyclicCoeff e he (f.inv ≫ x)
  have hf : x = i • (f.hom ≫ gen (S n) E) := by
    rw [← Preadditive.comp_zsmul]
    unfold gen
    rw [← hi,Iso.hom_inv_id_assoc]
  refine ⟨i,fun h => hx ?_,hf⟩
  have hz : f.inv ≫ x = 0 := e.injective (by rw [hi,map_zsmul,he,zsmul_one,h,map_zero])
  rw [← cancel_epi f.inv,hz,comp_zero]

/-- In any sphere coordinates, the nonzero class on the smash is a
nonzero multiple of the cross product. The coefficient is a unit mod p. -/
lemma sphereScale (hd : Duality E S (field.{u} p)) {n l r : ℤ}
    (f : X ≅ S n) (g : Y ≅ S l) (m : S n ⊗ S l ≅ S r)
    (x : X ⟶ S n ⊗ E) (y : Y ⟶ S l ⊗ E) (z : X ⊗ Y ⟶ S r ⊗ E)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ c : ℤ, (c : ZMod p) ≠ 0 ∧ z = c • (cross E x y ≫ m.hom ▷ E) := by
  obtain ⟨i,hi,rfl⟩ := unitCoordinates hd f x hx
  obtain ⟨j,hj,rfl⟩ := unitCoordinates hd g y hy
  let w := (f ⊗ᵢ g) ≪≫ m
  obtain ⟨k,hk,rfl⟩ := unitCoordinates hd w z hz
  obtain ⟨c,hc⟩ := ZMod.intCast_surjective ((k : ZMod p) / ((i : ZMod p)*(j : ZMod p)))
  refine ⟨c, by rw [hc]; exact div_ne_zero hk (mul_ne_zero hi hj),?_⟩
  have e : cross E (f.hom ≫ gen (S n) E) (g.hom ≫ gen (S l) E) ≫ m.hom ▷ E =
      w.hom ≫ gen (S r) E := by
    have t : cross E (f.hom ≫ gen (S n) E) (g.hom ≫ gen (S l) E) =
        (f.hom ⊗ₘ g.hom) ≫ cross E (gen (S n) E) (gen (S l) E) := by
      simp only [cross,← tensorHom_comp_tensorHom,Category.assoc]
    rw [t,genCross,Category.assoc,genNat]
    exact (Category.assoc _ _ _).symm
  rw [crossScalars,Preadditive.zsmul_comp,e,← mul_smul,← Preadditive.comp_zsmul,
    ← Preadditive.comp_zsmul]
  obtain ⟨d,_⟩ := hd.2 r
  obtain ⟨a,ha⟩ := normalize (d.trans AddEquiv.ulift)
  apply congrArg (w.hom ≫ ·)
  apply a.injective
  simp only [gen,map_zsmul,ha,zsmul_one,Int.cast_mul,hc,div_mul_cancel₀ _ (mul_ne_zero hi hj)]
end IndexGeometry.TOP05.ModOperations.Pairings
end

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Models
open EMRepresentSpec LinearizeSpec SpaceBridge EMSphereAssembly Topology
open EMHomologyRigidity (sphereCW)
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

def castBH {i j : ℕ} (h : i = j) : BH (S.{u} i) (S j) := by
  subst j
  exact ⟨Homeomorph.refl _,rfl⟩

lemma castBH_apply {i j : ℕ} (h : i = j) (x : S.{u} i) :
    (castBH h).e x = h ▸ x := by subst j; rfl

lemma castBack {i j : ℕ} (h : i = j) {x : S.{u} i} {y : S.{u} j}
    (e : (h ▸ x : S.{u} j) = y) : (castBH h.symm).e y = x := by
  subst j
  exact e.symm

def addPoint (X : BasedSpace.{u}) (hx : IsCGWH X) : BH X (smash X (S 0)) := by
  letI : DiscreteTopology (ExactSpec.space (sphereCW.{u} 0)).val := EMExternal.zero_discrete
  exact twoPointSmash (X := ExactSpec.space (sphereCW 0)) EMExternal.onePt EMExternal.ne_base
    (fun x => (EMExternal.dichotomy x).symm) _ hx

/-- The sum of the two sphere coordinates is the based homeomorphism
given by iterating the suspension step in the first coordinate. -/
lemma joinBH (n l : ℕ) :
    ∃ e : BH (smash (S.{u} n) (S l)) (S (n+l)),
      ∀ x y, e.e (smashPoint _ _ x y) = EMExternal.join x y := by
  induction n with
  | zero =>
    let b := (addPoint (S.{u} l) (sphereCW l).property.1).mul (BH.swap _ _)
    let e := b.inv.mul (castBH (Nat.zero_add l).symm)
    refine ⟨e,fun x y => ?_⟩
    rcases EMExternal.dichotomy x with rfl|rfl
    · rw [EMExternal.join_left]
      exact (congrArg e.e (smashBase (.inl rfl))).trans e.bp
    · change (castBH (Nat.zero_add l).symm).e (b.e.symm (b.e y)) = _
      rw [Homeomorph.symm_apply_apply,castBH_apply]
      exact (EMExternal.left_unit y).symm
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    let b := leftStep (ExactSpec.space (sphereCW.{u} l)) n
    let d := (b.inv.mul (e.sus.mul (step (n+l)))).mul (castBH (Nat.succ_add n l).symm)
    refine ⟨d,fun x y => ?_⟩
    obtain ⟨z,rfl⟩ := (step n).e.surjective x
    induction z using Quot.inductionOn with
    | _ z =>
      rcases z with ⟨t,w⟩
      change (castBH (Nat.succ_add n l).symm).e ((step (n+l)).e (e.sus.e
        (b.e.symm (b.e (suspMk _ t (smashPoint _ _ w y)))))) = _
      rw [Homeomorph.symm_apply_apply]
      change (castBH (Nat.succ_add n l).symm).e (EMExternal.stepPoint t
        (e.e (smashPoint _ _ w y))) = EMExternal.join (EMExternal.stepPoint t w) y
      rw [he]
      exact castBack _ (EMExternal.join_step t w y)

lemma joinCells (n l : ℕ) : Nonempty (Spaces.basedCells (smash (S.{u} n) (S l))) := by
  obtain ⟨e,_⟩ := joinBH.{u} n l
  let Y := EMCellComparison.present (sphereCW.{u} (n+l))
  have : T2Space (S.{u} (n+l)) := Y.hausdorff
  have : T2Space (smash (S.{u} n) (S l)) := e.inv.e.t2Space
  obtain ⟨j,z,hz,hj⟩ := Y.pointCell
  refine EMLetters.cells_of_vertex _ ⟨Linearize.transportCW Y.cells e.inv.e,j,z,hz,?_⟩
  exact (congrArg e.inv.e hj).trans e.inv.bp

end IndexGeometry.TOP05.ModOperations.Models
end

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains
open Top03.Products.Expected
namespace IndexGeometry.TOP05.ModOperations.Circle
open EMRepresentSpec ModOperationsSpec SmashSpec OrdinarySpec ProductSpec SpaceBridge EMSphereAssembly
open private continuous_kprod_swap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {p q : ℕ} {X Y : BasedSpace.{u}}

def kSwap (X Y : BasedSpace.{u}) : kFat X Y ⟶ kFat Y X :=
  ⟨@TopCat.ofHom (X × Y) (Y × X) (TopologicalSpace.compactlyGenerated.{u} _)
    (TopologicalSpace.compactlyGenerated.{u} _)
    (@ContinuousMap.mk _ _ (TopologicalSpace.compactlyGenerated.{u} (X × Y))
      (TopologicalSpace.compactlyGenerated.{u} (Y × X)) Prod.swap continuous_kprod_swap),
    fun _ h => Or.symm h⟩

lemma exchange {P Q : Pair.{u}} (f : P ⟶ Q) (e : p=q)
    (x : Chains.relativeCohomology Q C p) :
    regrade e (hPull f C p x) = hPull f C q (regrade e x) := by subst q; rfl

lemma swap (hx : Nonempty (Spaces.basedCells X)) (hy : Nonempty (Spaces.basedCells Y))
    {m : A →ₗ[ℤ] B →ₗ[ℤ] C} {x : H X A p} {y : H Y B q}
    {z : H (smash X Y) C (p+q)} {t : H (smash Y X) C (q+p)}
    (hz : Exterior m x y z) (ht : Exterior m.flip y x t) :
    z = (-1 : ℤ)^(p*q) • pullH (BH.swap X Y).map C (p+q) (regrade (Nat.add_comm q p) t) := by
  obtain ⟨o,r,h⟩ := EMSmashDetection.comparison X Y hx hy
  obtain ⟨_,_,hd,_,hc⟩ := h C
  obtain ⟨w,μ,hμ,hw,e⟩ := hz
  obtain ⟨v,ν,hν,hv,d⟩ := ht
  let a := revUnion (swapProduct (pt X) (pt Y))
  let b := revUnion (swapProduct (thick X) (thick Y))
  have hb : b ≫ downProd Y X = downProd X Y ≫ a := PairMap.ext _ _ rfl
  have hr : kSwap X Y ≫ forgetK Y X = forgetK X Y ≫ a := PairMap.ext _ _ rfl
  have hs : kSwap X Y ≫ collapse Y X = collapse X Y ≫ pointed (BH.swap X Y).map :=
    PairMap.ext _ _ rfl
  have hw' : w = (-1 : ℤ)^(p*q) • hPull a C (p+q) (regrade (Nat.add_comm q p) v) := by
    apply (EMExternal.bijective _ (p+q) hd).1
    rw [hw, OrdinaryProducts.crossClassSwap _ _ A B C m p q μ ν (.inl ⟨o,r⟩) hμ hν,
      ← hv,exchange,map_zsmul,EMExternal.square hb]
  apply (EMExternal.bijective _ (p+q) hc).1
  unfold pullH
  rw [← e,hw',map_zsmul,← EMExternal.square hr,← exchange,d,exchange,EMExternal.square hs,map_zsmul]

lemma convenient (hx : Nonempty (Spaces.basedCells X)) : IsCGWH X := by
  obtain ⟨c⟩ := hx
  obtain ⟨D,⟨h,_⟩,_⟩ := cwComparison X c
  exact basedCW_isCGWH ⟨X,c.val.hausdorff,D,h⟩

end IndexGeometry.TOP05.ModOperations.Circle
end

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Circle
open EMRepresentSpec ModOperationsSpec SmashSpec ProductSpec SpaceBridge EMSphereAssembly
open EMNormalization LinearizeSpec
open EMRepresent (Symbols pairSums pair_formula pair_symbol)
open scoped unitInterval
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
variable {A : Type u} [AddCommGroup A] {n k : ℕ} {X : BasedSpace.{u}}

def times (A : Type u) [AddCommGroup A] : A →ₗ[ℤ] Integers.{u} →ₗ[ℤ] A :=
  LinearMap.mk₂ ℤ (fun a z => z.down • a) (fun _ _ _ => smul_add _ _ _)
    (fun c _ z => smul_comm z.down c _) (fun a z w => add_smul z.down w.down a)
    (fun c a z => mul_smul c z.down a)

def castSum (A : Type u) [AddCommGroup A] (h : n=k) : Symbols A n →+ Symbols A k := by
  subst k
  exact .id _

lemma cast_symb (h : n=k) (x : S.{u} n) (a : A) :
    castSum A h (symb A n x a) = symb A k (h ▸ x) a := by subst k; rfl

lemma cast_ev (ι : Family.{u}) (h : n=k) (f : BasedMap X (K A n)) (g : BasedMap X (K A k))
    (e : ∀ x, castSum A h (f x) = g x) :
    regrade h (ev ι f) = ev ι g := by
  subst k
  have : f = g := BasedMap.ext e
  subst g
  rfl

lemma step_transport {i : ℕ} (h : i = k+1) (g : k=n) (r : i=n+1)
    (t : I) (x : S.{u} i) (y : S.{u} n)
    (e : (h ▸ x : S.{u} (k+1)) = EMExternal.stepPoint t (g.symm ▸ y)) :
    (r ▸ x : S.{u} (n+1)) = EMExternal.stepPoint t y := by
  subst i; subst n
  exact e

lemma join_one (t : I) (x : S.{u} n) :
    ((Nat.add_comm 1 n) ▸ EMExternal.join (EMExternal.stepPoint t EMExternal.onePt) x :
      S.{u} (n+1)) = EMExternal.stepPoint t x := by
  have e := EMExternal.join_step t EMExternal.onePt x
  rw [show EMExternal.join EMExternal.onePt x = (Nat.zero_add n).symm ▸ x from
    EMExternal.left_unit x] at e
  exact step_transport (Nat.succ_add 0 n) (Nat.zero_add n) (Nat.add_comm 1 n) t _ x e

lemma one_formula (t : I) (y : Symbols A n) :
    castSum A (Nat.add_comm 1 n)
      (pairSums (times A).flip 1 n (symb Integers 1 (EMExternal.stepPoint t EMExternal.onePt) 1) y) =
      (show Symbols A (n+1) from sigma A (Linearize.spectrum A) n (suspMk _ t y)) := by
  let f := (castSum A (Nat.add_comm 1 n)).comp
    (pairSums (times A).flip 1 n (symb Integers 1 (EMExternal.stepPoint t EMExternal.onePt) 1))
  let g := LinearizeSpec.push A (S n).point (S (n+1)).point (EMExternal.stepPoint t)
  suffices f = g by exact DFunLike.congr_fun this y
  ext i a : 2
  change castSum A _ (pairSums _ 1 n _ (Finsupp.single i a)) = g (Finsupp.single i a)
  rw [← Linearize.symbol_ne A _ _ i.property, pair_symbol, cast_symb,join_one]
  change symb A (n+1) _ ((1 : ℤ) • a) = _
  rw [one_smul]
  exact (Linearize.assembly_symbol A (Linearize.spectrum A) n t i.val a).symm

def right (X : BasedSpace.{u}) (hx : Nonempty (Spaces.basedCells X)) :
    BasedMap (suspension X) (smash X (S 1)) :=
  ((Models.addPoint X (convenient hx)).sus.mul
    (BH.right X (convenient hx) (Convolution.sphere.property.convenient 0)
      (Convolution.sphere.property.convenient 1) (EMSphereAssembly.step 0))).map

/-- The integral letter in degree one gives the cone suspension on the
left. Graded symmetry on relative cochains puts the circle on the right. -/
theorem comparison {ι : Family.{u}} (hr : Represents ι) (hs : SuspensionLaw ι) (hp : Products ι) :
    circleComparison ι := by
  let v := letter 1 (1 : Integers.{u})
  refine ⟨v,fun x => letter_apply _ x,fun X hx => ⟨right X hx,fun _ _ => rfl,?_⟩⟩
  intro A inst
  refine ⟨times A,fun _ _ => rfl,?_⟩
  intro n x y
  obtain ⟨f,rfl⟩ := representative hr hx x
  have hc := Linearize.sphere_cells.{u} 1
  obtain ⟨F,hF,H⟩ := hp _ _ _ (times A).flip 1 n
  obtain ⟨k,w,μ,hk,hμ,hw,hd⟩ := H _ _ hc hx v f
  have hleft : Exterior (times A).flip (ev ι v) (ev ι f) (ev ι k) := ⟨w,μ,hμ,hw,hd⟩
  let j := right X hx
  let l := (BH.swap X (S 1)).map.comp j
  let g := (sigma A (Linearize.spectrum A) n).comp (suspMap f)
  have he : regrade (Nat.add_comm 1 n) (ev ι (k.comp l)) = ev ι g := by
    apply cast_ev
    rintro ⟨t,x⟩
    change castSum A _ (k (smashPoint _ _ (EMExternal.stepPoint t EMExternal.onePt) x)) = _
    rw [hk,show v _ = _ from letter_apply _ _,hF,← pair_formula]
    exact one_formula t (f x)
  have hsp := (hs A (Linearize.spectrum A) n).2 X hx f
  have eqn (z) (hz : Exterior (times A) (ev ι f) (ev ι v) z) :
      (-1 : ℤ)^n • pullH j A (n+1) z = ev ι g := by
    rw [swap hx hc hz hleft,Nat.mul_one,map_zsmul,← mul_smul,twiceSign,one_smul,
      ← EMNormalization.pull_comp,← he]
    unfold ev
    rw [EMNormalization.pull_comp l k]
    unfold pullH
    exact (exchange (pointed l) (Nat.add_comm 1 n) (ev ι k)).symm
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := EMExternal.exists_ext hx hc (times A) (ev ι f) (ev ι v)
    refine ⟨z,hz,?_⟩
    have h := (eqn z hz).trans (suspended_unique hsp hy)
    have t := congrArg ((-1 : ℤ)^n • ·) h
    simpa only [← mul_smul,twiceSign,one_smul] using t
  · rintro ⟨z,hz,rfl⟩
    unfold RightSuspended
    rw [eqn z hz]
    exact hsp
end IndexGeometry.TOP05.ModOperations.Circle
end

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Models
open ConvolutionSpec TheoriesSpec OrthogonalSpec OrthogonalComparison HomotopicalAlgebra
open IndexGeometry.TOP05.Sequential TriangleSpec
open EMHomologyRigidity (sphereCW)
open EMSphereAssembly (BH)
open Coefficients Stages
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

def freeBH {X Y : Spaces.Objects.{u}} (e : BH X.val Y.val) :
    suspensionSpectrumOf X ≅ suspensionSpectrumOf Y where
  hom := TriangleSpec.freeMap (X := X) (Y := Y) e.map
  inv := TriangleSpec.freeMap (X := Y) (Y := X) e.inv.map
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply (JointGeometry.StableModels.suspensionSpectrumStrictAdjunction _ _).injective
    exact BasedMap.ext (fun x => e.e.symm_apply_apply x)
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply (JointGeometry.StableModels.suspensionSpectrumStrictAdjunction _ _).injective
    exact BasedMap.ext (fun x => e.e.apply_symm_apply x)

def sphereImage (P : Presentation.{u}) (S : ℤ → Ho.{u}) :
    letI := P.derived
    Coordinates (localizeSpectrum ⋙ P.comparison.functor) S →
      ∀ n : ℕ, imageCW P (sphereCW n) ≅ S n := by
  let := P.derived
  intro q
  let L := localizeSpectrum ⋙ P.comparison.functor
  intro n
  induction n with
  | zero =>
    let := P.model
    let := P.strict
    let := P.closedCof
    let := P.descent
    let r := EMAssembly.represents P
    let K := EMAssembly.F₀ (sphereCW.{u} 0)
    let I := 𝟙_ Sp.{u}
    exact EMAssembly.sigmaIso P (sphereCW 0) ≪≫ (orthQ.mapIso (λ_ K)).symm ≪≫
      (r.app (I ⊗ K)).symm ≪≫ (EMAssembly.image P).mapIso (EMAssembly.insertUnit (P.d I K)).symm ≪≫
      r.app I ≪≫ (Functor.Monoidal.εIso (CofibrantObject.ι ⋙ orthQ)).symm ≪≫ q.z.symm
  | succ n ih =>
    let V := ExactSpec.space (sphereCW.{u} n)
    let t := freeBH (X := Stages.sus V) (Y := ExactSpec.space (sphereCW (n+1))) (EMSphereAssembly.step n)
    exact L.mapIso t.symm ≪≫ L.mapIso (asIso (freeStep V)) ≪≫
      q.shift.app (suspensionSpectrumOf V) ≪≫ (tensorLeft q.D).mapIso ih ≪≫ (q.d n).symm

end IndexGeometry.TOP05.ModOperations.Models
end

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Pairings
open EMRepresentSpec ModOperationsSpec EMNormalization Models SpaceBridge
open EMHomologyRigidity (sphereCW)
open private smashQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000

variable {ι : Family.{u}} {A : Type u} [CommRing A] {n l : ℕ}

lemma exteriorScale {X Y : BasedSpace.{u}} (i j : ℤ)
    {x : H X A n} {y : H Y A l} {z : H (smash X Y) A (n+l)}
    (h : Exterior (LinearMap.mul ℤ A) x y z) :
    Exterior (LinearMap.mul ℤ A) (i • x) (j • y) ((i*j) • z) := by
  obtain ⟨w,μ,hμ,hw,hz⟩ := h
  refine ⟨(i*j) • w,μ,hμ,?_,?_⟩
  · simp only [map_zsmul,hw,mul_smul]
    rw [smul_comm i j]
    rfl
  · rw [map_zsmul,map_zsmul,hz]

lemma firstProduct [Nontrivial A] (hr : Represents ι) (hp : Products ι) (n l : ℕ) :
    ∃ z, Exterior (LinearMap.mul ℤ A) (raw hr A n 1) (raw hr A l 1) z ∧ z ≠ 0 := by
  obtain ⟨F,hF,H⟩ := hp _ _ _ (LinearMap.mul ℤ A) n l
  obtain ⟨k,w,μ,hk,hm,hw,hd⟩ := H _ _ (Linearize.sphere_cells n) (Linearize.sphere_cells l)
    (letter n 1) (letter l 1)
  refine ⟨ev ι k,⟨w,μ,hm,hw,hd⟩,?_⟩
  obtain ⟨e,he⟩ := joinBH.{u} n l
  have eq : k = (letter (n+l) (1 : A)).comp e.map := by
    apply BasedMap.ext
    intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ _ _).surjective v
    change k (smashPoint _ _ x y) = letter _ _ (e.e (smashPoint _ _ x y))
    rw [hk,letter_apply,letter_apply,letter_apply,he,EMExternal.on_letters
      (m := LinearMap.mul ℤ A) (p := n) (q := l) hF]
    simp
  have id : e.map.comp e.inv.map = BasedMap.id _ :=
    BasedMap.ext (fun x => e.e.apply_symm_apply x)
  intro h
  rw [eq] at h
  have h' := congrArg (pullH e.inv.map A (n+l)) h
  unfold ev at h'
  rw [pull_comp,← pull_comp e.inv.map e.map,id,pullIdentity hr (Linearize.sphere_cells _),map_zero] at h'
  exact (map_ne_zero_iff (raw hr A (n+l)) (raw hr A (n+l)).injective).mpr one_ne_zero h'

lemma letterEq {a : A} {f : BasedMap (LinearizeSpec.S n) (K A n)} (hr : Represents ι)
    (hf : EMLettersSpec.IsLetter a f) : ev ι f = raw hr A n a :=
  congrArg (fun g => ev ι g) (show f = letter n a from
    BasedMap.ext (fun x => (hf x).trans (letter_apply a x).symm))

lemma smashEq {X X' Y Y' : BasedSpace.{u}} (f : BasedMap X X') (g : BasedMap Y Y')
    (s : BasedMap (smash X Y) (smash X' Y'))
    (h : ∀ x y, s (smashPoint _ _ x y) = smashPoint _ _ (f x) (g y)) :
    s = smMap f g := by
  apply BasedMap.ext
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ _ _).surjective v
  exact h x y
end IndexGeometry.TOP05.ModOperations.Pairings
end

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Pairings
open EMRepresentSpec ModOperationsSpec EMNormalization Models SpaceBridge
open TheoriesSpec OrthogonalSpec Coefficients RightBasisSpec
open EMHomologyRigidity (sphereCW)
open Cohomology (CW)
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

/-- Comparison of arbitrary natural coordinates with ordinary external products.
The scalar is measured once on the two fundamental classes. -/
lemma compareProducts {ι : Family.{u}} (hr : Represents ι) (hp : Products ι)
    (P : Presentation.{u}) [Preadditive Ho.{u}] (p : ℕ) [Fact p.Prime]
    (E : Ho.{u}) (S : ℤ → Ho.{u}) :
    letI := P.derived
    letI := P.braiding
    let A := field.{u} p
    ∀ [MonObj E] [∀ X : Ho.{u}, (tensorRight X).Additive]
      [∀ X : Ho.{u}, (tensorLeft X).Additive], Duality E S A →
    ∀ (_s : ∀ n : ℕ, imageCW P (sphereCW n) ≅ S n)
      (m : Grades S)
      (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{u})) A n ≃+
        (imageCW P X ⟶ S n ⊗ E)),
      (∀ n (X Y : CW.{u}) (f : BasedMap X.val Y.val) a,
        e n X (pullH f A n a) = pushCW P X Y f ≫ e n Y a) →
    ∃ c : ℕ → ℕ → ℤ, (∀ n l, (c n l : ZMod p) ≠ 0) ∧
    ∀ n l (X Y : CW.{u}) (h : Nonempty (Spaces.basedCells (smash X.val Y.val)))
      (x : H X.val A n) (y : H Y.val A l) z,
      Exterior (LinearMap.mul ℤ A) x y z →
      (smashIso P X Y h).hom ≫ e (n+l) (sm X Y h) z =
        c n l • (cross E (e n X x) (e l Y y) ≫ (sumIso S m n l).hom ▷ E) := by
  let := P.derived
  let := P.braiding
  intro A inst ar al hd s m e ne
  suffices good : ∀ n l : ℕ, ∃ c : ℤ, (c : ZMod p) ≠ 0 ∧
      ∀ (X Y : CW.{u}) (h : Nonempty (Spaces.basedCells (smash X.val Y.val)))
        (x : H X.val A n) (y : H Y.val A l) z,
        Exterior (LinearMap.mul ℤ A) x y z →
        (smashIso P X Y h).hom ≫ e (n+l) (sm X Y h) z =
          c • (cross E (e n X x) (e l Y y) ≫ (sumIso S m n l).hom ▷ E) by
    choose c hc he using good
    exact ⟨c,hc,he⟩
  intro n l
  let b := LinearMap.mul ℤ A
  let d := sumIso S m n l
  let L := sphereCW.{u} n
  let R := sphereCW.{u} l
  let h := joinCells.{u} n l
  let D (X Y : CW.{u}) (k : Nonempty (Spaces.basedCells (smash X.val Y.val))) :=
    (e (n+l) (sm X Y k)).trans (preIso (smashIso P X Y k) (S (↑(n+l : ℕ)) ⊗ E))
  let x₀ := raw hr A n 1
  let y₀ := raw hr A l 1
  obtain ⟨z₀,hz₀,hz⟩ := firstProduct (A := A) hr hp n l
  obtain ⟨c,hc,scale⟩ := sphereScale hd (s n) (s l) d (e n L x₀) (e l R y₀) (D L R h z₀)
    (fun h' => one_ne_zero (((raw hr A n).trans (e n L)).injective
      (h'.trans (map_zero _).symm)))
    (fun h' => one_ne_zero (((raw hr A l).trans (e l R)).injective
      (h'.trans (map_zero _).symm)))
    (fun h' => hz ((D L R h).injective (h'.trans (map_zero _).symm)))
  let t (X Y : CW.{u}) (k : Nonempty (Spaces.basedCells (smash X.val Y.val)))
      (x : H X.val A n) (y : H Y.val A l) :=
    (D X Y k).symm (c • (cross E (e n X x) (e l Y y) ≫ d.hom ▷ E))
  have calcT (X Y : CW.{u}) (k : Nonempty (Spaces.basedCells (smash X.val Y.val)))
      (x : H X.val A n) (y : H Y.val A l) :
      (smashIso P X Y k).hom ≫ e (n+l) (sm X Y k) (t X Y k x y) =
        c • (cross E (e n X x) (e l Y y) ≫ d.hom ▷ E) := (D X Y k).apply_symm_apply _
  have nat (X Y U V : CW.{u}) (k : Nonempty (Spaces.basedCells (smash X.val Y.val)))
      (j : Nonempty (Spaces.basedCells (smash U.val V.val)))
      (f : BasedMap X.val U.val) (g : BasedMap Y.val V.val) (x : H U.val A n) (y : H V.val A l) :
      pullH (smMap f g) A (n+l) (t U V j x y) =
        t X Y k (pullH f A n x) (pullH g A l y) := by
    apply (e (n+l) (sm X Y k)).injective
    refine (ne _ (sm X Y k) (sm U V j) (smMap f g) (t U V j x y)).trans ?_
    rw [← cancel_epi (smashIso P X Y k).hom,calcT,← Category.assoc,
      ← smashNat (X := X) (Y := Y) (X' := U) (Y' := V) P k j f g,Category.assoc,calcT,ne _ _ U,ne _ _ V,Preadditive.comp_zsmul]
    simp only [cross,← tensorHom_comp_tensorHom,Category.assoc]
  have spheres (a b' : A) : Exterior b (raw hr A n a) (raw hr A l b')
      (t L R h (raw hr A n a) (raw hr A l b')) := by
    obtain ⟨i,rfl⟩ := cyclicCoeff (AddEquiv.ulift : A ≃+ ZMod p) (x := 1) rfl a
    obtain ⟨j,rfl⟩ := cyclicCoeff (AddEquiv.ulift : A ≃+ ZMod p) (x := 1) rfl b'
    rw [map_zsmul,map_zsmul]
    have ht : t L R h (i • x₀) (j • y₀) = (i*j) • z₀ := by
      apply (D L R h).injective
      rw [map_zsmul,scale]
      unfold t
      rw [AddEquiv.apply_symm_apply,map_zsmul,map_zsmul,crossScalars,
        Preadditive.zsmul_comp,smul_comm c]
    rw [ht]
    exact exteriorScale i j hz₀
  let U := classifyingSpace A n
  let V := classifyingSpace A l
  let j := smashCells A n l
  obtain ⟨z,hz'⟩ := EMExternal.exists_ext U.property.2 V.property.2 b (ι A n) (ι A l)
  have eq : z = t U V j (ι A n) (ι A l) := by
    apply EMSmashDetection.detect A A A n l
    intro a b' f g hf hg r hr'
    rw [smashEq f g r hr']
    refine Eq.trans ?_ (nat L R U V h j f g (ι A n) (ι A l)).symm
    apply EMExternal.unique_ext L.property.2 R.property.2
      (EMExternal.natural_ext hz' f g (smMap f g) (fun _ _ => rfl))
    change Exterior b (ev ι f) (ev ι g) (t L R h (ev ι f) (ev ι g))
    have ht (x : H L.val A n) (y : H R.val A l) (ex : x = raw hr A n a)
        (ey : y = raw hr A l b') : Exterior b x y (t L R h x y) := by
      subst x; subst y
      exact spheres a b'
    exact ht _ _ (letterEq hr hf) (letterEq hr hg)
  rw [eq] at hz'
  refine ⟨c,hc,?_⟩
  intro X Y k x y w hw
  obtain ⟨f,rfl⟩ := representative hr X.property.2 x
  obtain ⟨g,rfl⟩ := representative hr Y.property.2 y
  have h' := EMExternal.natural_ext hz' f g (smMap f g) (fun _ _ => rfl)
  have hn := nat X Y U V k j f g (ι A n) (ι A l)
  have h'' : Exterior b (ev ι f) (ev ι g) (t X Y k (ev ι f) (ev ι g)) :=
    hn ▸ h'
  rw [EMExternal.unique_ext X.property.2 Y.property.2 hw h'']
  exact calcT _ _ _ _ _
end IndexGeometry.TOP05.ModOperations.Pairings
end

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Pairings
open EMRepresentSpec ModOperationsSpec EMNormalization Models
open TheoriesSpec OrthogonalSpec Coefficients Stages HomotopicalAlgebra BraidedCategory
open IndexGeometry.TOP05.Sequential
open Cohomology (CW)
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

lemma makeLift {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
    {E T B X D : C} (x : B ⟶ E ⊗ E) (a : B ⟶ E ⊗ D) (p : D ⟶ E) (v : X ≅ T ⊗ D)
    (ha : a ≫ E ◁ p = x) :
    ∃ u, Lifts (v.hom ≫ T ◁ p) x u := by
  refine ⟨T ◁ (a ≫ (β_ E D).hom) ≫ (α_ T D E).inv ≫ v.inv ▷ E,?_⟩
  unfold Lifts
  rw [comp_whiskerRight,Category.assoc,Category.assoc,Category.assoc,← comp_whiskerRight_assoc,
    Iso.inv_hom_id,id_whiskerRight,Category.id_comp,associator_naturality_middle,
    Iso.inv_hom_id_assoc,← whiskerLeft_comp,Category.assoc,← braiding_naturality_right,
    ← Category.assoc,ha]

/-- After smashing with the coefficient spectrum, every element is already
represented at one stage of the telescope, arbitrarily far out. -/
lemma liftStage (P : Presentation.{u}) [Preadditive Ho.{u}] (R : ConvenientSpectrum.{u}) (i : ℤ) (B : Ho.{u})
    (π : ∀ X, (B ⟶ X) ≃+ (homotopy i).obj X)
    (nat : ∀ X Y (f : X ⟶ Y) x, π Y (x ≫ f) = (homotopy i).map f (π X x)) :
    letI := P.derived
    let I := localizeSpectrum ⋙ P.comparison.functor
    let E := I.obj R
    ∀ (N : ℕ) (x : B ⟶ E ⊗ E), ∃ n : ℕ, N ≤ n ∧
      ∃ a : B ⟶ E ⊗ I.obj (stage R n).dom, a ≫ E ◁ I.map (stage R n).proj = x := by
  let := P.derived
  intro I E N x
  let := Triangles.additive.{u}.choose
  let c := localizeSpectrum.mapCocone (cone R N)
  obtain ⟨G,⟨w⟩,col⟩ := Telescope.homotopy i
  let := P.model
  let := P.strict
  let := P.sym
  let := P.closedCof
  let := P.descent
  let := (RightBasis.closed P).some
  have tel := Telescope.smash P.d P.maps P.weak_eq P.cof_eq P.comparison.symm
    P.restricts E _ c (telescope R N)
  let t := (tensorLeft E).mapCocone (P.comparison.functor.mapCocone c)
  have h := IsColimit.mapCoconeEquiv (RightBasis.piIso P i G w) (c := t) (col _ _ tel).some
  obtain ⟨j,y,hy⟩ := Concrete.isColimit_exists_rep _ h (π _ x)
  obtain ⟨a,ha⟩ := (π (E ⊗ I.obj (stage R (N+j.down)).dom)).surjective y
  refine ⟨N+j.down,Nat.le_add_right _ _,a,(π _).injective ?_⟩
  rw [nat,ha]
  exact hy

abbrev Rmod (A : Type u) [AddCommGroup A] := restrict (EMSpec.HSp (Linearize.spectrum A))

lemma liftUniversal {ι : Family.{u}} (hr : Represents ι)
    (P : Presentation.{u}) [Preadditive Ho.{u}] (A : Type u) [AddCommGroup A] (S : ℤ → Ho.{u})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) :
    letI := P.derived
    letI := P.braiding
    let I := localizeSpectrum ⋙ P.comparison.functor
    let R := Rmod A
    let E := I.obj R
    ∀ (q : Coordinates I S)
      (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{u})) A n ≃+ (imageCW P X ⟶ S n ⊗ E)),
      (∀ n (X : CW.{u}) (f : BasedMap X.val (K A n)),
        e n X (ev ι f) = P.comparison.functor.map (OrdinarySpectrumSpec.extend X n R f) ≫
          (q.expand n R).hom) →
      ∀ (N : ℕ) (i : ℤ) (x : S i ⟶ E ⊗ E), ∃ n : ℕ, N ≤ n ∧
        ∃ u, Lifts (e n (classifyingSpace A n) (ι A n)) x u := by
  let := P.derived
  let := P.braiding
  intro I R E q e he N i x
  obtain ⟨n,hn,a,ha⟩ := liftStage P R i (S i) (π i) (nat i) N x
  let v := I.mapIso (freeTail n R) ≪≫ q.expand n (stage R n).dom
  have h : e n (classifyingSpace A n) (ι A n) =
      v.hom ≫ S n ◁ I.map (stage R n).proj := by
    have id : ev ι (A := A) (n := n) (.id (K A n)) = ι A n :=
      pullIdentity hr (EMLetters.cells A n) _
    rw [← id,he,mapExtension]
    change I.map (extension (spaceAt R n) n R (.id _)) ≫ (q.expand n R).hom = _
    rw [← tail_proj,Functor.map_comp,Category.assoc,q.expand_nat]
    exact (Category.assoc _ _ _).symm
  refine ⟨n,hn,?_⟩
  rw [h]
  exact makeLift x a _ v ha

end IndexGeometry.TOP05.ModOperations.Pairings
end

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Pairings
open EMRepresentSpec ModOperationsSpec RightBasisSpec
open scoped MonObj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000

def sign (G : Type*) [AddCommGroup G] (n : ℕ) : G ≃+ G where
  toFun x := orient n • x
  invFun x := orient n • x
  left_inv := orient_cancel n
  right_inv := orient_cancel n
  map_add' := smul_add _

variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {E T U V W X Y A B D G Z : C} [MonObj E]
    [∀ X : C, (tensorRight X).Additive]

omit [SymmetricCategory C] in
lemma valuePre (u : A ⟶ X ⊗ E) (k : X ⟶ Y) (f : Y ⟶ T ⊗ E) :
    value (u ≫ k ▷ E) T f = u ≫ extend E (k ≫ f) := by
  change (u ≫ k ▷ E) ≫ extend E f = _
  simp only [extend,comp_whiskerRight,Category.assoc]

lemma evalMul {f : X ⟶ T ⊗ E} {g : Y ⟶ U ⊗ E}
    {x : A ⟶ E ⊗ E} {y : B ⟶ E ⊗ E} {u : T ⊗ A ⟶ X ⊗ E} {v : U ⊗ B ⟶ Y ⊗ E}
    (hu : Lifts f x u) (hv : Lifts g y v)
    (m : T ⊗ U ≅ D) (q : D ⊗ V ≅ W) (a : E ⟶ V ⊗ E)
    {k : X ⊗ Y ⟶ Z} {w : Z ⟶ D ⊗ E} {c : ℤ}
    (h : k ≫ w = c • (cross E f g ≫ m.hom ▷ E)) :
    value (cross E u v ≫ k ▷ E) W (composeOp E a w ≫ q.hom ▷ E) =
      c • (tensorμ T A U B ≫ shifted ((tensorRight V).mapIso m ≪≫ q)
        ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ μ[E] ≫ evalMap E a)) := by
  have r : k ≫ composeOp E a w ≫ q.hom ▷ E =
      c • (composeOp E a (cross E f g ≫ m.hom ▷ E) ≫ q.hom ▷ E) := by
    rw [composeOp,← Category.assoc,← Category.assoc k,h]
    simp only [composeOp,Preadditive.zsmul_comp,Category.assoc]
  rw [valuePre,r,extendScalar,Preadditive.comp_zsmul,operateMul hu hv]

lemma evalTerm [IsCommMonObj E] {f : X ⟶ T ⊗ E} {g : Y ⟶ U ⊗ E}
    {x : A ⟶ E ⊗ E} {y : B ⟶ E ⊗ E} {u : T ⊗ A ⟶ X ⊗ E} {v : U ⊗ B ⟶ Y ⊗ E}
    (hu : Lifts f x u) (hv : Lifts g y v)
    {L R : C} (p : T ⊗ V ≅ L) (q : U ⊗ D ≅ R) (m : L ⊗ R ≅ W)
    (a : E ⟶ V ⊗ E) (d : E ⟶ D ⊗ E)
    {k : X ⊗ Y ⟶ Z} {w : Z ⟶ W ⊗ E} {c : ℤ}
    (h : k ≫ w = c • (cross E (composeOp E a f ≫ p.hom ▷ E)
      (composeOp E d g ≫ q.hom ▷ E) ≫ m.hom ▷ E)) :
    value (cross E u v ≫ k ▷ E) W w =
      c • (cross E (shifted p (x ≫ evalMap E a)) (shifted q (y ≫ evalMap E d)) ≫ m.hom ▷ E) := by
  rw [valuePre,h,extendScalar,Preadditive.comp_zsmul,crossTerm,operate hu,operate hv]

end IndexGeometry.TOP05.ModOperations.Pairings
end

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations.Pairings
open EMRepresentSpec ModOperationsSpec BraidedCategory Models
open TheoriesSpec OrthogonalSpec Coefficients
open IndexGeometry.TOP05.Sequential
open Cohomology (CW)
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000

/-- Apply the same evaluation functional to both sides of an ordinary
Cartan identity on the two universal classes. -/
theorem cartanTransfer {ι : Family.{u}} (hr : Represents ι) (hp : Products ι)
    (P : Presentation.{u}) [Preadditive Ho.{u}] (p : ℕ) [Fact p.Prime] (S : ℤ → Ho.{u})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) :
    letI := P.derived
    letI := P.braiding
    let I := localizeSpectrum ⋙ P.comparison.functor
    let A := field.{u} p
    let R := Rmod A
    let E := I.obj R
    ∀ [MonObj E] [IsCommMonObj E], Duality E S A →
    ∀ (q : Coordinates I S)
      (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{u})) A n ≃+ (imageCW P X ⟶ S n ⊗ E))
      (w : Operations E S A),
      (∀ n (X : CW.{u}) (f : BasedMap X.val (K A n)),
        e n X (ev ι f) = P.comparison.functor.map (OrdinarySpectrumSpec.extend X n R f) ≫
          (q.expand n R).hom) →
      (∀ n (X Y : CW.{u}) (f : BasedMap X.val Y.val) a,
        e n X (pullH f A n a) = pushCW P X Y f ≫ e n Y a) →
      (∀ n r a (X : CW.{u}) x, e r X ((w n r a).val 0 X.val X.property.2 x) =
        composeOp E a (e n X x) ≫ (ModOperationsSpec.plus S q.mul n r).hom ▷ E) →
      Cartan E S q.mul p ι w := by
  let := P.derived
  let := P.braiding
  intro I A R E inst comm hd q e w he ne action
  let := RightBasis.coproducts.{u}
  let : HasCoproducts.{u} Ho.{u} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let adj := RightBasis.leftAdjoints P
  let add := fun Y : Ho.{u} => RightBasis.additiveTensor (tensorRight Y)
  let adjL (Y : Ho.{u}) : (tensorLeft Y).IsLeftAdjoint :=
    ((Adjunction.ofIsLeftAdjoint (tensorRight Y)).ofNatIsoLeft
      (tensorLeftIsoTensorRight Y).symm).isLeftAdjoint
  let addL := fun Y : Ho.{u} => RightBasis.additiveTensor (tensorLeft Y)
  let er (n : ℕ) (X : CW.{u}) := (sign _ n).trans (e n X)
  have ner (n : ℕ) (X Y : CW.{u}) (f : BasedMap X.val Y.val) a :
      er n X (pullH f A n a) = pushCW P X Y f ≫ er n Y a := by
    change e n X (orient n • pullH f A n a) = _ ≫ e n Y (orient n • a)
    rw [← map_zsmul,ne n X Y]
  have act (n r : ℕ) a (X : CW.{u}) x :
      er r X (applyRight E S p w n r a X.val X.property.2 x) =
        composeOp E a (er n X x) ≫ (ModOperationsSpec.plus S q.mul n r).hom ▷ E := by
    change e r X (orient r • orient r • (w n r a).val 0 X.val X.property.2 (orient n • x)) = _
    rw [orient_cancel]
    exact action n r a X _
  obtain ⟨c,hc,hprod⟩ := compareProducts hr hp P p E S hd (sphereImage P S q) q.mul er ner
  let b := LinearMap.mul ℤ A
  let K' := classifyingSpace A
  let ξ (n : ℕ) := orient n • ι A n
  have lift (N : ℕ) (i : ℤ) (x : S i ⟶ E ⊗ E) :
      ∃ n : ℕ, N ≤ n ∧ ∃ u, Lifts (er n (K' n) (ξ n)) x u := by
    obtain ⟨n,hn,u,hu⟩ := liftUniversal hr P A S π nat q e he N i x
    refine ⟨n,hn,u,?_⟩
    change Lifts (e n (K' n) (orient n • orient n • ι A n)) x u
    rw [orient_cancel]
    exact hu
  refine ⟨c,hc,?_⟩
  intro i j x y N
  obtain ⟨n,hn,u,hu⟩ := lift N i x
  obtain ⟨l,hl,v,hv⟩ := lift N j y
  let X := K' n
  let Y := K' l
  let hz := smashCells A n l
  let Z := sm X Y hz
  let k := (smashIso P X Y hz).hom
  let t := cross E u v ≫ k ▷ E
  let Φ (r : ℕ) := (value t (S r)).comp (er r Z).toAddMonoidHom
  refine ⟨n,l,hn,hl,X.property.2,Y.property.2,hz,Φ,
    EMExternal.exists_ext X.property.2 Y.property.2 b (ξ n) (ξ l),?_,?_⟩
  · intro z h r a
    have h' := hprod n l X Y hz (ξ n) (ξ l) z h
    change value t (S r) (er r Z (applyRight E S p w (n+l) r a Z.val Z.property.2 z)) = _
    rw [act]
    exact evalMul hu hv (sumIso S q.mul n l) (ModOperationsSpec.plus S q.mul (n+l) r) a h'
  · intro r s a d
    let f := applyRight E S p w n r a X.val X.property.2 (ξ n)
    let g := applyRight E S p w l s d Y.val Y.property.2 (ξ l)
    refine ⟨EMExternal.exists_ext X.property.2 Y.property.2 b f g,?_⟩
    intro z h
    have h' := hprod r s X Y hz f g z h
    unfold f g at h'
    rw [act,act] at h'
    exact evalTerm hu hv (ModOperationsSpec.plus S q.mul n r) (ModOperationsSpec.plus S q.mul l s) (sumIso S q.mul r s) a d h'

end IndexGeometry.TOP05.ModOperations.Pairings
end

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ModOperations
open Coefficients Stages TheoriesSpec OrthogonalSpec EMRepresentSpec
open IndexGeometry.TOP05.Sequential ExactSpec OrdinarySpectrumSpec ModOperationsSpec
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Use a single choice of the shift maps and the equivalences of operations
for both composition and the Cartan pairing. -/
theorem fullRealize {ι : Family.{u}} (hr : Represents ι) (hs : SuspensionLaw ι) (hp : Products ι)
    (P : Presentation.{u}) [Preadditive Ho.{u}] (p : ℕ) [Fact p.Prime] (S : ℤ → Ho.{u})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) :
    letI := P.derived
    letI := P.braiding
    let A := field.{u} p
    let h := Linearize.spectrum A
    let E := underlying P (restrict (EMSpec.HSp h))
    ∀ [inst : MonObj E] [IsCommMonObj E], Duality E S A →
      Coordinates (localizeSpectrum ⋙ P.comparison.functor) S → productRealization P p h ι S inst := by
  let := P.derived
  let := P.braiding
  intro A h E inst comm hd q
  let : MonObj ((localizeSpectrum ⋙ P.comparison.functor).obj
    (restrict (EMSpec.HSp (Linearize.spectrum A)))) := inst
  let : IsCommMonObj ((localizeSpectrum ⋙ P.comparison.functor).obj
    (Pairings.Rmod (field.{u} p))) := comm
  let R := restrict (EMSpec.HSp h)
  let s (n : ℕ) := q.expand n R
  let T := fun n : ℕ => S n ⊗ E
  obtain ⟨e,he,ne⟩ := spaceCoordinates P ι A hr hs T s
  choose w hw using fun k l => compareDegree hr hs P A S π nat k l hd q e he
  have action (k l : ℕ) a n (X : Cohomology.CW.{u}) x :
      e (l+n) X ((w k l a).val n X.val X.property.2 x) =
        composeOp E a (e (k+n) X x) ≫ (q.mul (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E :=
    universalAction P hr A E S k l e ne
      (fun i => q.mul (k+i) ((l : ℤ) - k) (l+i) (by omega)) a _ (w k l a).property
      (hw k l a) n X x
  exact ⟨s,e,q.mul,he,w,action,
    Pairings.cartanTransfer hr hp P p S π nat hd q e w he ne (fun n r a => action n r a 0),
    operationComposition hr A E S q.m q.z q.d (suspensionImage P) e w action⟩

theorem fullResult : ModOperationsSpec.fullResult.{u} := by
  obtain ⟨ι,h0,hr,_,hs,_,hp⟩ := EMRepresent.classification.{u}
  refine ⟨ι,h0,hr,hs,hp,Circle.comparison hr hs hp,?_⟩
  intro p hprime
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P,a,R,c,S,π,nat,m,z,d,hd,id,sh⟩ := coefficientData.{u} p hprime
  let := P.derived
  let := P.braiding
  obtain ⟨q⟩ := chooseCoordinates P S m z sh
  exact ⟨P,a,Linearize.spectrum (field.{u} p),R,c,S,π,nat,m,z,d,
    fullRealize hr hs hp P p S π nat hd q,hd,id⟩

end IndexGeometry.TOP05.ModOperations
end

namespace IndexGeometry.TOP05.ModOperations
universe u
theorem transfer : ModOperationsSpec.transfer.{u} := transferOf classification
end IndexGeometry.TOP05.ModOperations
