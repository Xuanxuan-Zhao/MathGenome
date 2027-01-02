import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RightBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Tower

noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
universe u
namespace IndexGeometry.TOP05.Cobar
open TheoriesSpec AdamsSpec TowerSpec CobarSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section
open RightBasisSpec
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] (E : C) [MonObj E]

@[reassoc] lemma frontNat {X Y : C} (f : X ⟶ Y) :
    front E X ≫ E ◁ f = f ≫ front E Y := by
  rw [front, front, Category.assoc, ← whisker_exchange, ← Category.assoc,
    ← leftUnitor_inv_naturality, Category.assoc]

@[reassoc] lemma contractNat {X Y : C} (f : X ⟶ Y) :
    contract E X ≫ E ◁ f = E ◁ E ◁ f ≫ contract E Y := by
  rw [contract, contract, Category.assoc, ← whisker_exchange,
    associator_inv_naturality_right_assoc]

@[reassoc] lemma mid (Y : C) :
    middle E Y ≫ (α_ E E Y).inv = (RightBasisSpec.etaL E) ▷ Y := by
  rw [middle,front,whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle,
    triangle_assoc_comp_left_inv_assoc,RightBasisSpec.etaL,comp_whiskerRight]

@[reassoc] lemma frontTensor (Y : C) :
    front E (E ⊗ Y) = (RightBasisSpec.etaR E) ▷ Y ≫ (α_ E E Y).hom := by
  rw [front,leftUnitor_tensor_inv,Category.assoc,← associator_naturality_left,
    RightBasisSpec.etaR,comp_whiskerRight,Category.assoc]

lemma coactionLaws (Y : C) : Coaction E Y := by
  constructor
  · rw [contract,mid_assoc,← comp_whiskerRight,RightBasisSpec.etaL,
      Category.assoc,MonObj.mul_one,Iso.inv_hom_id,id_whiskerRight]
  · simp only [middle, ← whiskerLeft_comp, frontNat E (front E Y)]
  · exact contractNat E (front E Y)

variable [SymmetricCategory C] [IsCommMonObj E]
lemma groupoidLaws : CobarSpec.Groupoid E := by
  have : IsMonHom (MonObj.one (X := E)) := by
    constructor
    · simp
    · simp [unitors_equal]
  have sw : RightBasisSpec.etaL E ≫ (β_ E E).hom = RightBasisSpec.etaR E := by
    rw [RightBasisSpec.etaL,Category.assoc,braiding_naturality_right,braiding_tensorUnit_right,Category.assoc,
      Iso.inv_hom_id_assoc,RightBasisSpec.etaR]
  have sw' : RightBasisSpec.etaR E ≫ (β_ E E).hom = RightBasisSpec.etaL E := by
    rw [← sw,Category.assoc,SymmetricCategory.symmetry,Category.comp_id]
  constructor
  · unfold RightBasisSpec.etaL; infer_instance
  · unfold RightBasisSpec.etaR; infer_instance
  · constructor
    · rw [MonObj.tensorObj.one_def, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, MonObj.mul_one, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
    · rw [MonObj.tensorObj.mul_def,Category.assoc,MonObj.mul_mul_mul_comm]
  · unfold middle front; infer_instance
  · infer_instance
  · rw [RightBasisSpec.etaL,Category.assoc,MonObj.mul_one,Iso.inv_hom_id]
  · rw [RightBasisSpec.etaR,Category.assoc,MonObj.one_mul,Iso.inv_hom_id]
  · simp only [RightBasisSpec.etaL,middle,Category.assoc,← whiskerLeft_comp]
    rw [← frontNat,front,unitors_inv_equal,Category.assoc,rightUnitor_inv_naturality_assoc]
  · exact (frontNat E (front E E))
  · rw [middle,← whiskerLeft_comp,front,Category.assoc,MonObj.one_mul,
      Iso.inv_hom_id,whiskerLeft_id]
  · exact coactionLaws E
  · exact sw
  · exact SymmetricCategory.symmetry _ _
  · rw [mid_assoc,← comp_whiskerRight_assoc,sw,← frontTensor_assoc,frontNat]
    rfl
  · change E ◁ RightBasisSpec.etaR E ≫ E ◁ (β_ E E).hom ≫ _ = _
    rw [← whiskerLeft_comp_assoc,sw',RightBasisSpec.etaL,contract,whiskerLeft_comp,
      Category.assoc,associator_inv_naturality_right_assoc,← rightUnitor_tensor_inv_assoc,
      whisker_exchange,← rightUnitor_inv_naturality_assoc]
end

theorem degreeZeroCore : CobarSpec.degreeZero.{u} := by
  intro P E R t x
  let := P.derived
  let : MonObj E := R
  have a : (ρ_ E).inv ≫ front E (smash P E (AdamsSpec.sphere P)) =
      front E E ≫ E ◁ (ρ_ E).inv := (frontNat E _).symm
  have b : (ρ_ E).inv ≫ E ◁ front E (AdamsSpec.sphere P) =
      RightBasisSpec.etaL E ≫ E ◁ (ρ_ E).inv := by
    simp only [RightBasisSpec.etaL,front,Category.assoc,← whiskerLeft_comp]
    change (ρ_ E).inv ≫ E ◁ ((λ_ (𝟙_ Ho.{u})).inv ≫ (MonObj.one (X := E)) ▷ (𝟙_ Ho.{u})) = _
    erw [unitors_inv_equal, rightUnitor_inv_naturality]
  unfold differential
  erw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    one_smul,neg_smul,← sub_eq_add_neg,
    identify,eqToIso.hom,eqToIso.inv,eqToHom_refl,Category.id_comp,Category.comp_id,
    map_sub]
  change (homotopy t).map (front E (E ⊗ (AdamsSpec.sphere P))) ((homotopy t).map (ρ_ E).inv x) -
    (homotopy t).map (E ◁ front E (AdamsSpec.sphere P)) ((homotopy t).map (ρ_ E).inv x) = _
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp,a, ← ConcreteCategory.comp_apply
    (g := (homotopy t).map (E ◁ front E (AdamsSpec.sphere P))), ← Functor.map_comp,b]
  simp only [Functor.map_comp,ConcreteCategory.comp_apply]
  rfl

section
variable {P : Presentation.{u}} (S : SphereSystem P)
@[reassoc] lemma cut (i j k m t d : ℤ) (hm : m = i+j) (ht : t = j+k)
    (hd : d = i+j+k) :
    letI := P.derived
    (S.split m k d (by omega)).hom ≫ (S.split i j m hm).hom ▷ S.S k ≫
        (α_ (S.S i) (S.S j) (S.S k)).hom =
    (S.split i t d (by omega)).hom ≫ S.S i ◁ (S.split j k t ht).hom := by
  subst m t d
  exact S.assoc i j k

lemma signs [Preadditive Ho.{u}]
    (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
    (he : ∀ j X f, e j X f = (homotopy j).map f (S.a j)) :
    letI := P.derived
    letI := P.braiding
    (∀ Y : Ho.{u}, (tensorRight Y).Additive) →
    (∀ Y : Ho.{u}, (tensorLeft Y).Additive) →
    ∀ i j, (S.split i j (i+j) rfl).hom ≫ (β_ (S.S i) (S.S j)).hom =
        Products.sign (i*j) (S.split j i (i+j) (by omega)).hom := by
  let := P.derived
  let := P.braiding
  intro ar al i j
  have one : (S.split 1 j (j+1) (by omega)).hom ≫ (β_ (S.S 1) (S.S j)).hom =
      Products.sign j (S.split j 1 (j+1) rfl).hom := by
    apply (e _ _).injective
    have h := S.interchange j
    rw [S.suspend] at h
    rw [he,Functor.map_comp,ConcreteCategory.comp_apply,h]
    unfold Products.sign
    split
    · rw [he]
    · rw [map_neg,he]
  let H (n : ℤ) := (S.split n j (n+j) rfl).hom ≫ (β_ (S.S n) (S.S j)).hom =
        Products.sign (n*j) (S.split j n (n+j) (by omega)).hom
  have step (n : ℤ) : H (n+1) ↔ H n := by
    let pair (k l : ℤ) (h : 0 = k+l) : tensorRight (S.S k) ⋙ tensorRight (S.S l) ≅ 𝟭 Ho.{u} :=
      (tensorRightTensor _ _).symm ≪≫ (curriedTensor Ho.{u}).flip.mapIso
        ((S.split k l 0 h).symm ≪≫ S.zero) ≪≫ rightUnitorNatIso Ho.{u}
    let eqv := CategoryTheory.Equivalence.mk (tensorRight (S.S 1)) (tensorRight (S.S (-1)))
      (pair _ _ (by omega)).symm (pair _ _ (by omega))
    let : (tensorRight (S.S 1)).IsEquivalence := eqv.isEquivalence_functor
    unfold H
    rw [← cancel_mono (S.S j ◁ (S.split n 1 (n+1) rfl).hom),
      Category.assoc, ← braiding_naturality_left, braiding_tensor_left_hom]
    rw [cut_assoc S n 1 j (n+1) (j+1) (n+1+j) rfl (by omega) (by omega),
      ← whiskerLeft_comp_assoc,one]
    have ml {A B : Ho.{u}} (f : A ⟶ B) : S.S n ◁ (-f) = -(S.S n ◁ f) :=
      (tensorLeft (S.S n)).map_neg
    have mr {A B : Ho.{u}} (f : A ⟶ B) : (-f) ▷ S.S 1 = -(f ▷ S.S 1) :=
      (tensorRight (S.S 1)).map_neg
    have inj {A B : Ho.{u}} (f g : A ⟶ B) : f ▷ S.S 1 = g ▷ S.S 1 ↔ f = g :=
      (tensorRight (S.S 1)).map_injective.eq_iff
    unfold Products.sign
    simp only [add_mul,one_mul,Int.even_add]
    by_cases h : Even j <;> by_cases k : Even (n*j) <;>
      simp only [h,k,ite_true,ite_false,iff_true,iff_false,not_true_eq_false,
         ml,Preadditive.neg_comp,Preadditive.comp_neg,
        ← cut_assoc S n j 1 (n+j) (j+1) (n+1+j) rfl rfl (by omega),
        Iso.hom_inv_id_assoc,← cut S j n 1 (n+j) (n+1) (n+1+j) (by omega) rfl (by omega),
        ← comp_whiskerRight_assoc]
    all_goals
      simp only [← Preadditive.comp_neg, cancel_epi]
      rw [← inj ((S.split n j (n+j) rfl).hom ≫ (β_ (S.S n) (S.S j)).hom)]
      simp only [mr,Preadditive.comp_neg,neg_eq_iff_eq_neg,← Preadditive.neg_comp,neg_neg,cancel_mono]
  change H i
  induction i using Int.induction_on with
  | zero =>
    unfold H
    simp only [zero_mul,Products.sign,Even.zero,ite_true]
    apply (cancel_mono (S.S j ◁ S.zero.hom)).mp
    erw [Category.assoc,← braiding_naturality_left,← Category.assoc]
    have z (d : ℤ) (h : d = j) :
        ((S.split 0 j d (by omega)).hom ≫ S.zero.hom ▷ S.S j) ≫ (β_ (AdamsSpec.sphere P) (S.S j)).hom =
        (S.split j 0 d (by omega)).hom ≫ S.S j ◁ S.zero.hom := by
      subst d
      erw [S.leftUnit,S.rightUnit,braiding_tensorUnit_left,Iso.inv_hom_id_assoc]
    exact z _ (by omega)
  | succ a ih => exact (step _).mpr ih
  | pred a ih => apply (step _).mp; rw [sub_add_cancel]; exact ih
end

open CategoryTheory.Limits RightBasis
theorem algebraCore : CobarSpec.algebra.{u} := by
  intro p
  let := p.derived
  let := p.braiding
  obtain ⟨S⟩ := TowerSpheres.sphereSystems p Tower.sphereTests (fun h x => Tower.smashTriangle h x)
  obtain ⟨a,_⟩ := RightBasis.result.{u} p
  let := a
  let F := p.comparison.inverse
  let := RightBasis.coproducts.{u}
  let : HasCoproducts.{u} Ho.{u} := fun J => Adjunction.hasColimitsOfShape_of_equivalence F
  let : HasFiniteCoproducts Ho.{u} := hasFiniteCoproducts_of_hasCoproducts _
  let : HasBinaryBiproducts Ho.{u} := HasBinaryBiproducts.of_hasBinaryCoproducts
  let e (j : ℤ) (X : Ho.{u}) : (S.S j ⟶ X) ≃+ group X j :=
    { toEquiv := Equiv.ofBijective _ (S.universal j X)
      map_add' := Triangles.addEval (homotopy j) (S.S j) (S.a j) (S.universal j) X }
  let adj := leftAdjoints p
  let ar := fun Y : Ho.{u} => additiveTensor (tensorRight Y)
  have al (Y : Ho.{u}) : (tensorLeft Y).Additive := by
    let := Functor.isLeftAdjoint_of_iso (tensorLeftIsoTensorRight Y).symm
    exact additiveTensor _
  refine ⟨a,S,e,fun _ _ _ => rfl,ar,al,signs S e (fun _ _ _ => rfl) ar al,?_⟩
  intro E r h
  let iso j := RightBasis.piIso p j (Triangles.P j) (Triangles.πfac j)
  let v j X := (e j X).trans ((iso j).symm.app X).addCommGroupIsoToAddEquiv
  have nat j X Y (f : X ⟶ Y) b :
      v j Y (b ≫ f) = (Triangles.P j).map (F.map f) (v j X b) := by
    change (iso j).inv.app Y ((homotopy j).map (b ≫ f) (S.a j)) =
      (Triangles.P j).map (F.map f) ((iso j).inv.app X ((homotopy j).map b (S.a j)))
    rw [Functor.map_comp,ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom ((iso j).inv.naturality f) _
  have hd : Detects S.S := detectTransfer F Triangles.P S.S v nat whitehead
  have hc : CompactFamily S.S := compactTransfer F Triangles.P S.S v nat Compactness.piCoproduct
  exact ⟨groupoidLaws E,RightBasis.comparison hc hd E E⟩


/-- Row r is the cosimplicial E-homology of the r-th stage, with
the homotopy degree lowered r times. The maps b remove the final
factor by the connecting map of that stage. -/
structure Rows where
  G : ℕ → ℕ → AddCommGrpCat.{u}
  σ : ∀ r p, Fin (p+1) → (G r (p+1) →+ G r p)
  b : ∀ r p, G r (p+1) →+ G (r+1) p
  d : ∀ r p, G r p →+ G r (p+1)
  onto : ∀ r p y, ∃ x, b r p x = y ∧ σ r p (Fin.last p) x = 0
  separate : ∀ r p x, b r p x = 0 → σ r p (Fin.last p) x = 0 → x = 0
  natural : ∀ r p (i : Fin (p+1)) x,
    b r p (σ r (p+1) i.castSucc x) = σ (r+1) p i (b r (p+1) x)
  adjacent : ∀ r p (i : Fin (p+1)) x,
    σ r p (Fin.last p) (σ r (p+1) i.castSucc x) =
      σ r p i (σ r (p+1) (Fin.last (p+1)) x)
  commute : ∀ r p x, b r (p+1) (d r (p+1) x) = d (r+1) p (b r p x)
  endZero : ∀ r x, σ r 0 (Fin.last 0) (d r 0 x) = 0
  endFace : ∀ r p x, σ r p (Fin.last p) x = 0 →
    σ r (p+1) (Fin.last (p+1)) (d r (p+1) x) = 0

namespace Rows
variable (W : Rows.{u})

def N (r : ℕ) : (p : ℕ) → AddSubgroup (W.G r p)
  | 0 => ⊤
  | p+1 => ⨅ i, (W.σ r p i).ker

lemma mem (r p : ℕ) (x : W.G r (p+1)) :
    x ∈ W.N r (p+1) ↔ ∀ i, W.σ r p i x = 0 := by
  simp only [N, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

lemma reduce (r p : ℕ) (x : W.G r (p+1)) :
    x ∈ W.N r (p+1) ↔ W.σ r p (Fin.last p) x = 0 ∧ W.b r p x ∈ W.N (r+1) p := by
  rw [W.mem]
  cases p with
  | zero =>
    exact ⟨fun h => ⟨h _,AddSubgroup.mem_top _⟩,fun h i => by
      rw [show i = Fin.last 0 by apply Fin.ext; simp]; exact h.1⟩
  | succ p =>
    rw [W.mem]
    constructor
    · exact fun h => ⟨h _, fun i => by rw [← W.natural,h,map_zero]⟩
    · rintro ⟨h,k⟩ i
      refine Fin.lastCases h (fun j => ?_) i
      apply W.separate r p
      · rw [W.natural,k]
      · rw [W.adjacent,h,map_zero]

def desuspend (r p : ℕ) : W.N r (p+1) ≃+ W.N (r+1) p := by
  let f : W.N r (p+1) →+ W.N (r+1) p :=
    { toFun := fun x => ⟨W.b r p x,((W.reduce r p x).mp x.property).2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply W.separate r p
    · rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val h
    · rw [map_sub, ((W.reduce r p x).mp x.property).1,
        ((W.reduce r p y).mp y.property).1,sub_zero]
  · intro y
    obtain ⟨x,h,k⟩ := W.onto r p y
    exact ⟨⟨x,(W.reduce r p x).mpr ⟨k,h.symm ▸ y.property⟩⟩,Subtype.ext h⟩

lemma closed (r p : ℕ) (x : W.N r p) : W.d r p x ∈ W.N r (p+1) := by
  induction p generalizing r with
  | zero => exact (W.reduce _ _ _).mpr ⟨W.endZero r _,AddSubgroup.mem_top _⟩
  | succ p ih =>
    refine (W.reduce _ _ _).mpr ⟨W.endFace r p _ ((W.mem _ _ _).mp x.property _),?_⟩
    rw [W.commute]
    exact ih (r+1) (W.desuspend r p x)

def normalizedD (r p : ℕ) (x : W.N r p) : W.N r (p+1) := ⟨_,W.closed r p x⟩

/-- The degree after p removals is read at row r+p. -/
def read (r p s : ℕ) (h : s = r+p) : W.N r p ≃+ W.G s 0 :=
  match p with
  | 0 => by subst s; exact AddSubgroup.topEquiv
  | p+1 => (W.desuspend r p).trans (read (r+1) p s (by omega))

lemma readDifferential (r p s : ℕ) (h : s = r+p) (x : W.N r p) :
    W.read r (p+1) (s+1) (by omega) (W.normalizedD r p x) =
    W.b s 0 (W.d s 0 (W.read r p s h x)) := by
  induction p generalizing r with
  | zero => subst s; rfl
  | succ p ih =>
    rw [read,AddEquiv.trans_apply]
    have w : W.desuspend r (p+1) (W.normalizedD r (p+1) x) =
        W.normalizedD (r+1) p (W.desuspend r p x) :=
      Subtype.ext (W.commute r p x)
    rw [w,ih (r+1) (by omega)]
    rfl
end Rows

section
open Multiplication
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} (V : Data D)

def stem (t : ℤ) : ℕ → ℤ
  | 0 => t
  | p+1 => t - (p+1:ℕ)
lemma stem_eq (t : ℤ) (p : ℕ) : stem t p = t-p := by
  cases p <;> simp [stem]

abbrev cell (F : Fiber P R) (X : Ho.{u}) (t : ℤ) (r p : ℕ) :=
  group (cobarObject P E (stage F X r) p) (stem t r)

def merge (F : Fiber P R) (X : Ho.{u}) (t : ℤ) (r p : ℕ) (i : Fin (p+1)) :
    cell F X t r (p+1) →+ cell F X t r p :=
  ((homotopy _).map (degeneracy P E R (stage F X r) p i)).hom

def reindex (p : ℕ) (t n : ℤ) (h : t = p-n) :
    cell F X t p 0 ≃+ V.cpl.E p n :=
  (eqToIso (show cell F X t p 0 = V.cpl.E p n by
    change group (layer F X p) (stem t p) = group (layer F X p) (-n)
    rw [stem_eq,show t-(p:ℤ) = -n by omega])).addCommGroupIsoToAddEquiv

structure Descent (t : ℤ) where
  b : ∀ r p, cell F X t r (p+1) →+ cell F X t (r+1) p
  onto : ∀ r p y, ∃ x, b r p x = y ∧ merge F X t r p (Fin.last p) x = 0
  separate : ∀ r p x, b r p x = 0 → merge F X t r p (Fin.last p) x = 0 → x = 0
  natural : ∀ r p (i : Fin (p+1)) x,
    b r p (merge F X t r (p+1) i.castSucc x) = merge F X t (r+1) p i (b r (p+1) x)
  adjacent : ∀ r p (i : Fin (p+1)) x,
    merge F X t r p (Fin.last p) (merge F X t r (p+1) i.castSucc x) =
      merge F X t r p i (merge F X t r (p+1) (Fin.last (p+1)) x)
  commute : ∀ r p x, b r (p+1) (differential P E R (stage F X r) (p+1) (stem t r) x) =
    differential P E R (stage F X (r+1)) p (stem t (r+1)) (b r p x)
  endZero : ∀ r x, merge F X t r 0 (Fin.last 0)
    (differential P E R (stage F X r) 0 (stem t r) x) = 0
  endFace : ∀ r p x, merge F X t r p (Fin.last p) x = 0 →
    merge F X t r (p+1) (Fin.last (p+1))
      (differential P E R (stage F X r) (p+1) (stem t r) x) = 0
  bottom : ∀ (r : ℕ) (n : ℤ) (h : t = r-n) x,
    reindex V (r+1) t (n+1) (by omega)
      (b r 0 (differential P E R (stage F X r) 0 (stem t r) x)) =
    Couples.j V.cpl (r+1:ℕ) (n+1) (Couples.k V.cpl r n (reindex V r t n h x))

variable {V}
def Descent.rows {t : ℤ} (L : Descent V t) : Rows.{u} where
  G := cell F X t
  σ := merge F X t
  d r p := differential P E R (stage F X r) p (stem t r)
  b := L.b
  onto := L.onto
  separate := L.separate
  natural := L.natural
  adjacent := L.adjacent
  commute := L.commute
  endZero := L.endZero
  endFace := L.endFace

def Descent.first {t : ℤ} (L : Descent V t) (p : ℕ) :
    normalized P E R X p t ≃+ L.rows.N 0 p := by
  have h : normalized P E R X p t = L.rows.N 0 p := by cases p <;> rfl
  exact { toFun := fun x => ⟨x.val,h ▸ x.property⟩
          invFun := fun x => ⟨x.val,h.symm ▸ x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }

def fromWords (L : ∀ t, Descent V t) (p : ℕ) (t n : ℤ) (h : t = p-n) :
    normalized P E R X p t ≃+ V.cpl.E p n :=
  ((L t).first p).trans (((L t).rows.read 0 p p (by omega)).trans (reindex V p t n h))

lemma fromWords_d (L : ∀ t, Descent V t) (p : ℕ) (t n : ℤ) (h : t = p-n)
    (x : normalized P E R X p t) :
    ((fromWords L (p+1) t (n+1) (by omega)).symm
      (Couples.j V.cpl (p+1:ℕ) (n+1) (Couples.k V.cpl p n (fromWords L p t n h x)))).val =
       differential P E R X p t x.val := by
  let W := (L t).rows
  let y := W.normalizedD 0 p ((L t).first p x)
  have hy : fromWords L (p+1) t (n+1) (by omega) (((L t).first (p+1)).symm y) =
      Couples.j V.cpl (p+1:ℕ) (n+1) (Couples.k V.cpl p n (fromWords L p t n h x)) := by
    simp only [fromWords,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
    erw [AddEquiv.trans_apply,show (L t).rows.read 0 (p+1) (p+1) _ y = _ from
      W.readDifferential 0 p p (by omega) ((L t).first p x)]
    exact (L t).bottom p n h _
  rw [← hy,AddEquiv.symm_apply_apply]
  rfl
end
section
open Multiplication
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} {V : Data D}

lemma fromWords_zero (L : ∀ t, Descent V t) (n t : ℤ) (h : t = 0-n) (x : V.cpl.E 0 n) :
    ((fromWords L 0 t n h).symm x).val =
      (homotopy t).map (𝟙 (layer F X 0)) (by rw [h,zero_sub]; exact x) := by
  have he : t = -n := by omega
  subst he
  simp only [eq_mpr_eq_cast,cast_cast]
  erw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
  rfl

lemma nextWords (L : ∀ t, Descent V t) (p : ℕ) (n t : ℤ) (h : t = (p:ℤ)-n)
    (z : V.cpl.E (p+1:ℕ) (n+1)) :
    (homotopy t).map (𝟙 (cobarObject P E X (p+1)))
      (by rw [show t = ((p+1:ℕ):ℤ)-(n+1) by omega]
          exact ((fromWords L (p+1) _ (n+1) rfl).symm z).val) =
      ((fromWords L (p+1) t (n+1) (by omega)).symm z).val := by
  have he : t = ((p+1:ℕ):ℤ)-(n+1) := by omega
  subst he
  erw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
  rfl

def identification (L : ∀ t, Descent V t) : Identification V where
  iso p n := (fromWords L p _ n rfl).symm
  initial n x := fromWords_zero L n _ rfl x
  chain := by
    intro p n x
    have h := fromWords_d L p _ n rfl ((fromWords L p _ n rfl).symm x)
    rw [AddEquiv.apply_symm_apply] at h
    exact (nextWords L p n _ rfl _).trans h
end

section
variable (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E) (Y : Ho.{u})

/-- Degeneracies in the uniformly parenthesized power coordinates. -/
def foldAt : (n : ℕ) → Fin (n+1) → (power P E Y (n+2) ⟶ power P E Y (n+1))
  | n, ⟨0,_⟩ => by
    letI := P.derived
    letI : MonObj E := R
    exact contract E (power P E Y n)
  | n+1, ⟨i+1,h⟩ => by
    letI := P.derived
    exact E ◁ foldAt n ⟨i, Nat.lt_of_succ_lt_succ h⟩

@[reassoc] lemma foldAt_eq (n : ℕ) (i : Fin (n+1)) :
    degeneracy P E R Y n i ≫ (identify P E Y n).hom =
      (identify P E Y (n+1)).hom ≫ foldAt P E R Y n i := by
  let := P.derived
  let : MonObj E := R
  have next (k : ℕ) : (identify P E Y (k+1)).hom = E ◁ (identify P E Y k).hom := by
    unfold identify
    simp only [eqToIso.hom]
    erw [whiskerLeft_eqToHom]
  induction n with
  | zero =>
    have h : i = 0 := by apply Fin.ext; simp
    subst i
    erw [Category.id_comp, Category.comp_id]
    rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · erw [next (n+1),next n]
      change contract E (cobarObject P E Y n) ≫ E ◁ (identify P E Y n).hom =
        E ◁ E ◁ (identify P E Y n).hom ≫ contract E (power P E Y (n+1))
      exact contractNat E _
    · erw [next, next]
      exact (whiskerLeft_comp E _ _).symm.trans
        ((congrArg (fun f => E ◁ f) (ih j)).trans (whiskerLeft_comp E _ _))

lemma adjacentFold (p : ℕ) (i : Fin (p+1)) :
    foldAt P E R Y (p+1) i.castSucc ≫ foldAt P E R Y p (Fin.last p) =
    foldAt P E R Y (p+1) (Fin.last (p+1)) ≫ foldAt P E R Y p i := by
  let := P.derived
  let : MonObj E := R
  induction p with
  | zero =>
    have h : i = 0 := by apply Fin.ext; simp
    subst i
    change contract E (E ⊗ Y) ≫ contract E Y = E ◁ contract E Y ≫ contract E Y
    simp only [contract,whiskerLeft_comp,Category.assoc]
    rw [associator_inv_naturality_left_assoc,associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight,← comp_whiskerRight,MonObj.mul_assoc]
    simp only [comp_whiskerRight,pentagon_inv_inv_hom_inv_inv_assoc]
  | succ p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contractNat E (foldAt P E R Y p (Fin.last p))
    · exact (whiskerLeft_comp E _ _).symm.trans
        ((congrArg (fun f => E ◁ f) (ih j)).trans (whiskerLeft_comp E _ _))

lemma lastFace (p : ℕ) :
    face P E R Y (p+1) (Fin.last (p+1)) ≫ foldAt P E R Y p (Fin.last p) = 𝟙 _ := by
  let := P.derived
  let : MonObj E := R
  induction p with
  | zero =>
    change E ◁ ((λ_ Y).inv ≫ (MonObj.one (X := E)) ▷ Y) ≫ contract E Y = 𝟙 _
    rw [contract,whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight,MonObj.mul_one,triangle_assoc_comp_right,← whiskerLeft_comp,
      Iso.inv_hom_id,whiskerLeft_id]
  | succ p ih =>
    exact (whiskerLeft_comp E _ _).symm.trans
      ((congrArg (fun f => E ◁ f) ih).trans (whiskerLeft_id _ _))

lemma previousFace (p : ℕ) :
    face P E R Y (p+1) (Fin.last p).castSucc ≫ foldAt P E R Y p (Fin.last p) = 𝟙 _ := by
  let := P.derived
  let : MonObj E := R
  induction p with
  | zero =>
    change front E (E ⊗ Y) ≫ contract E Y = 𝟙 _
    rw [front,contract,leftUnitor_tensor_inv,Category.assoc,Category.assoc,
      associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc,← comp_whiskerRight,
      MonObj.one_mul,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight]
  | succ p ih =>
    exact (whiskerLeft_comp E _ _).symm.trans
      ((congrArg (fun f => E ◁ f) ih).trans (whiskerLeft_id _ _))

lemma earlierFace (p : ℕ) (i : Fin (p+1)) :
    face P E R Y (p+2) i.castSucc.castSucc ≫ foldAt P E R Y (p+1) (Fin.last (p+1)) =
    foldAt P E R Y p (Fin.last p) ≫ face P E R Y (p+1) i.castSucc := by
  let := P.derived
  let : MonObj E := R
  induction p with
  | zero =>
    have h : i = 0 := by apply Fin.ext; simp
    subst i
    exact frontNat E (contract E Y)
  | succ p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact frontNat E (foldAt P E R Y (p+1) (Fin.last (p+1)))
    · exact (whiskerLeft_comp E _ _).symm.trans
        ((congrArg (fun f => E ◁ f) (ih j)).trans (whiskerLeft_comp E _ _))

def ins (p : ℕ) (i : Fin (p+2)) :=
  (identify P E Y p).hom ≫ face P E R Y (p+1) i ≫ (identify P E Y (p+1)).inv

lemma insLast (p : ℕ) :
    ins P E R Y p (Fin.last (p+1)) ≫ degeneracy P E R Y p (Fin.last p) = 𝟙 _ := by
  apply (cancel_mono (identify P E Y p).hom).mp
  rw [ins,Category.assoc,Category.assoc,Category.assoc,foldAt_eq,
    Iso.inv_hom_id_assoc,lastFace, Category.comp_id,Category.id_comp]

lemma insPrevious (p : ℕ) :
    ins P E R Y p (Fin.last p).castSucc ≫ degeneracy P E R Y p (Fin.last p) = 𝟙 _ := by
  apply (cancel_mono (identify P E Y p).hom).mp
  rw [ins,Category.assoc,Category.assoc,Category.assoc,foldAt_eq,
    Iso.inv_hom_id_assoc,previousFace, Category.comp_id,Category.id_comp]

lemma insEarlier (p : ℕ) (i : Fin (p+1)) :
    ins P E R Y (p+1) i.castSucc.castSucc ≫ degeneracy P E R Y (p+1) (Fin.last (p+1)) =
    degeneracy P E R Y p (Fin.last p) ≫ ins P E R Y p i.castSucc := by
  apply (cancel_mono (identify P E Y (p+1)).hom).mp
  simp only [ins,Category.assoc,foldAt_eq,foldAt_eq_assoc,Iso.inv_hom_id_assoc,
    Iso.inv_hom_id,Category.comp_id]
  erw [earlierFace]

lemma adjacent (p : ℕ) (i : Fin (p+1)) :
    degeneracy P E R Y (p+1) i.castSucc ≫ degeneracy P E R Y p (Fin.last p) =
    degeneracy P E R Y (p+1) (Fin.last (p+1)) ≫ degeneracy P E R Y p i := by
  apply (cancel_mono (identify P E Y p).hom).mp
  simp only [Category.assoc,foldAt_eq,foldAt_eq_assoc,adjacentFold]
end

section
variable (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E) (Y : Ho.{u}) (j : ℤ)

lemma lastDifferential (p : ℕ) (x : group (cobarObject P E Y p) j) :
    (homotopy j).map (degeneracy P E R Y p (Fin.last p)) (differential P E R Y p j x) =
      ∑ i : Fin p, (-1 : ℤ)^i.val •
        (homotopy j).map (ins P E R Y p i.castSucc.castSucc ≫
          degeneracy P E R Y p (Fin.last p)) x := by
  unfold differential
  simp only [AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,map_sum,map_zsmul,
    ← ConcreteCategory.comp_apply,← Functor.map_comp]
  change (∑ i : Fin (p+2), (-1 : ℤ)^i.val •
    (homotopy j).map (ins P E R Y p i ≫ degeneracy P E R Y p (Fin.last p)) x) = _
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [Fin.val_last,Fin.val_castSucc,insLast,insPrevious,
    CategoryTheory.Functor.map_id,ConcreteCategory.id_apply,pow_succ,mul_neg_one,neg_smul,
    add_neg_cancel_right]

lemma endFace (p : ℕ) (x : group (cobarObject P E Y (p+1)) j)
    (h : (homotopy j).map (degeneracy P E R Y p (Fin.last p)) x = 0) :
    (homotopy j).map (degeneracy P E R Y (p+1) (Fin.last (p+1)))
      (differential P E R Y (p+1) j x) = 0 := by
  rw [lastDifferential]
  simp only [insEarlier,Functor.map_comp,ConcreteCategory.comp_apply,h,map_zero,smul_zero,
    Finset.sum_const_zero]

lemma endZero (x : group (cobarObject P E Y 0) j) :
    (homotopy j).map (degeneracy P E R Y 0 (Fin.last 0)) (differential P E R Y 0 j x) = 0 := by
  rw [lastDifferential]; simp
end
section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {Y Z T : Ho.{u}} (a : smash P E Y ⟶ smash P Z T)

def peel : (p : ℕ) → (power P E Y (p+1) ⟶ smash P (power P E Z p) T)
  | 0 => a
  | p+1 => by
    letI := P.derived
    exact E ◁ peel p ≫ (α_ E (power P E Z p) T).inv

lemma peelFace (R : StableRing P E) (p : ℕ) (i : Fin (p+1)) :
    face P E R Y (p+1) i.castSucc ≫ peel a (p+1) =
    peel a p ≫ right P (face P E R Z p i) T := by
  let := P.derived
  let : MonObj E := R
  have zero (n : ℕ) :
      face P E R Y (n+1) (0 : Fin (n+1)).castSucc ≫ peel a (n+1) =
      peel a n ≫ right P (face P E R Z n 0) T := by
    let f := peel a n
    have first (W : Ho.{u}) (k : ℕ) : face P E R W k 0 = front E (power P E W k) := by cases k <;> rfl
    erw [Fin.castSucc_zero,first,first]
    change front E _ ≫ E ◁ f ≫ (α_ E (power P E Z n) T).inv = f ≫ front E _ ▷ T
    erw [frontNat_assoc,front,front,comp_whiskerRight,Category.assoc,
      associator_inv_naturality_left,leftUnitor_tensor_inv]
    simp
  induction p with
  | zero =>
    have h : i = 0 := by apply Fin.ext; simp
    subst i
    exact zero _
  | succ p ih =>
    refine Fin.cases (zero _) (fun j => ?_) i
    change E ◁ face P E R Y (p+1) j.castSucc ≫ E ◁ _ ≫ _ =
      (_ ≫ _) ≫ (E ◁ face P E R Z p j) ▷ T
    rw [← whiskerLeft_comp_assoc,ih,Category.assoc]
    unfold right
    rw [whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle]

lemma peelFold (R : StableRing P E) (p : ℕ) (i : Fin (p+1)) :
    foldAt P E R Y (p+1) i.castSucc ≫ peel a (p+1) =
    peel a (p+2) ≫ right P (foldAt P E R Z p i) T := by
  let := P.derived
  let : MonObj E := R
  have zero (n : ℕ) :
      foldAt P E R Y (n+1) (0 : Fin (n+1)).castSucc ≫ peel a (n+1) =
      peel a (n+2) ≫ right P (foldAt P E R Z n 0) T := by
    let f := peel a n
    let B := power P E Z n
    have first (W : Ho.{u}) (k : ℕ) : foldAt P E R W k 0 = contract E (power P E W k) := by cases k <;> rfl
    erw [Fin.castSucc_zero,first,first]
    change contract E _ ≫ E ◁ f ≫ (α_ E B T).inv =
      (E ◁ (E ◁ f ≫ (α_ E B T).inv) ≫ (α_ E (E ⊗ B) T).inv) ≫ contract E B ▷ T
    erw [contractNat_assoc,contract,contract,Category.assoc,associator_inv_naturality_left,
      whiskerLeft_comp,comp_whiskerRight]
    simp only [B,smash,Category.assoc,pentagon_inv_assoc]
  induction p with
  | zero =>
    have h : i = 0 := by apply Fin.ext; simp
    subst i
    exact zero _
  | succ p ih =>
    refine Fin.cases (zero _) (fun j => ?_) i
    change E ◁ foldAt P E R Y (p+1) j.castSucc ≫ E ◁ _ ≫ _ =
      (_ ≫ _) ≫ (E ◁ foldAt P E R Z p j) ▷ T
    rw [← whiskerLeft_comp_assoc,ih,Category.assoc]
    unfold right
    rw [whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle]
end
open CategoryTheory.Limits
section
variable {C : Type*} [Category* C] [Preadditive C] {A B D : C}

/-- A splitting with both projections specified. -/
structure Complement (i : A ⟶ B) (r : B ⟶ A) (b : B ⟶ D) where
  s : D ⟶ B
  ir : i ≫ r = 𝟙 A
  ib : i ≫ b = 0
  sr : s ≫ r = 0
  sb : s ≫ b = 𝟙 D
  sum : r ≫ i + b ≫ s = 𝟙 B

namespace Complement
variable {i : A ⟶ B} {r : B ⟶ A} {b : B ⟶ D} (Q : Complement i r b)

def map {K : Type*} [Category* K] [Preadditive K] (L : C ⥤ K) [L.Additive] :
    Complement (L.map i) (L.map r) (L.map b) where
  s := L.map Q.s
  ir := by rw [← L.map_comp,Q.ir,L.map_id]
  ib := by rw [← L.map_comp,Q.ib,L.map_zero]
  sr := by rw [← L.map_comp,Q.sr,L.map_zero]
  sb := by rw [← L.map_comp,Q.sb,L.map_id]
  sum := by rw [← L.map_comp,← L.map_comp,← L.map_add,Q.sum,L.map_id]

def move {D' : C} (e : D ≅ D') : Complement i r (b ≫ e.hom) where
  s := e.inv ≫ Q.s
  ir := Q.ir
  ib := by rw [← Category.assoc,Q.ib,zero_comp]
  sr := by rw [Category.assoc,Q.sr,comp_zero]
  sb := by rw [Category.assoc,← Category.assoc Q.s,Q.sb,Category.id_comp,e.inv_hom_id]
  sum := by rw [Category.assoc b,e.hom_inv_id_assoc,Q.sum]

def transport {A' B' D' : C} {i' : A' ⟶ B'} {r' : B' ⟶ A'} {b' : B' ⟶ D'}
    (x : A' ≅ A) (y : B' ≅ B) (z : D' ≅ D)
    (hi : i' ≫ y.hom = x.hom ≫ i) (hr : r' ≫ x.hom = y.hom ≫ r)
    (hb : b' ≫ z.hom = y.hom ≫ b) : Complement i' r' b' where
  s := z.hom ≫ Q.s ≫ y.inv
  ir := by rw [← cancel_mono x.hom,Category.assoc,hr,← Category.assoc,hi,Category.assoc,Q.ir,
    Category.comp_id,Category.id_comp]
  ib := by rw [← cancel_mono z.hom,Category.assoc,hb,← Category.assoc,hi,Category.assoc,Q.ib,
    comp_zero,zero_comp]
  sr := by rw [← cancel_mono x.hom,Category.assoc,Category.assoc,Category.assoc,hr,
    y.inv_hom_id_assoc,Q.sr,comp_zero,zero_comp]
  sb := by rw [← cancel_mono z.hom,Category.assoc,Category.assoc,Category.assoc,hb,
    y.inv_hom_id_assoc,Q.sb,Category.comp_id,Category.id_comp]
  sum := by
    rw [← cancel_mono y.hom,Preadditive.add_comp,Category.assoc,hi,← Category.assoc,hr,
      Category.assoc b',Category.assoc z.hom,Category.assoc Q.s,y.inv_hom_id,
      Category.comp_id,← Category.assoc b',hb,Category.assoc,Category.assoc,
      ← Preadditive.comp_add,Q.sum,Category.comp_id,Category.id_comp]
end Complement
end

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {Y Z T : Ho.{u}} {a : smash P E Y ⟶ smash P Z T}

def peelSplit [Preadditive Ho.{u}]
    (add : letI := P.derived; (tensorLeft E).Additive)
    (Q : Complement (face P E R Y 1 (Fin.last 1)) (foldAt P E R Y 0 (Fin.last 0)) (peel a 1)) :
    (p : ℕ) → Complement (face P E R Y (p+1) (Fin.last (p+1)))
      (foldAt P E R Y p (Fin.last p)) (peel a (p+1))
  | 0 => Q
  | p+1 => by
    letI := P.derived
    exact ((peelSplit add Q p).map (tensorLeft E)).move (α_ E (power P E Z (p+1)) T).symm

def boundaryMap (a : smash P E Y ⟶ smash P Z T) (p : ℕ) :
    cobarObject P E Y (p+1) ⟶ smash P (cobarObject P E Z p) T :=
  (identify P E Y (p+1)).hom ≫ peel a (p+1) ≫ right P (identify P E Z p).inv T

def cobarSplit [Preadditive Ho.{u}]
    (add : letI := P.derived; (tensorLeft E).Additive)
    (Q : Complement (face P E R Y 1 (Fin.last 1)) (foldAt P E R Y 0 (Fin.last 0)) (peel a 1))
    (p : ℕ) : Complement (ins P E R Y p (Fin.last (p+1)))
      (degeneracy P E R Y p (Fin.last p)) (boundaryMap a p) := by
  letI := P.derived
  refine (peelSplit add Q p).transport (identify P E Y p) (identify P E Y (p+1))
    ((tensorRight T).mapIso (identify P E Z p)) ?_ (foldAt_eq _ _ _ _ _ _) ?_
  · rw [ins,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · change (_ ≫ _ ≫ (tensorRight T).map _) ≫ (tensorRight T).map _ = _
    rw [Category.assoc,Category.assoc,← Functor.map_comp,Iso.inv_hom_id,
      CategoryTheory.Functor.map_id,Category.comp_id]
end
section
variable {P : Presentation.{u}} {E : Ho.{u}}
  {Y Z T : Ho.{u}} (a : smash P E Y ⟶ smash P Z T)
  (R : StableRing P E)

lemma rcomp {A B C : Ho.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    right P f T ≫ right P g T = right P (f ≫ g) T :=
  letI := P.derived
  (comp_whiskerRight f g T).symm

lemma boundaryFace (p : ℕ) (i : Fin (p+2)) :
    ins P E R Y (p+1) i.castSucc ≫ boundaryMap a (p+1) =
    boundaryMap a p ≫ right P (ins P E R Z p i) T := by
  let := P.derived
  simp only [ins,boundaryMap,Category.assoc,Iso.inv_hom_id_assoc]
  erw [← Category.assoc (face _ _ _ _ _ _),peelFace]
  simp only [Category.assoc,rcomp,Iso.inv_hom_id_assoc]

lemma boundaryFold (p : ℕ) (i : Fin (p+1)) :
    degeneracy P E R Y (p+1) i.castSucc ≫ boundaryMap a p =
    boundaryMap a (p+1) ≫ right P (degeneracy P E R Z p i) T := by
  let := P.derived
  have w : (identify P E Z (p+1)).inv ≫ degeneracy P E R Z p i =
      foldAt P E R Z p i ≫ (identify P E Z p).inv := by
    rw [Iso.inv_comp_eq,← Category.assoc,← foldAt_eq, Category.assoc,Iso.hom_inv_id,Category.comp_id]
  simp only [boundaryMap,Category.assoc,foldAt_eq_assoc,rcomp,w]
  erw [← Category.assoc (foldAt _ _ _ _ _ _),peelFold,Category.assoc _ (right _ _ _),rcomp]
end
section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {Y Z T : Ho.{u}} {a : smash P E Y ⟶ smash P Z T}
  [Preadditive Ho.{u}] (add : letI := P.derived; (tensorLeft E).Additive)
  (Q : Complement (face P E R Y 1 (Fin.last 1)) (foldAt P E R Y 0 (Fin.last 0)) (peel a 1))

structure ShiftDown (P : Presentation.{u}) (T : Ho.{u}) (l j : ℤ) where
  e : ∀ X, group (smash P X T) l ≃+ group X j
  natural : ∀ {X Y : Ho.{u}} (f : X ⟶ Y) x,
    e Y ((homotopy l).map (right P f T) x) = (homotopy j).map f (e X x)

variable {l j : ℤ} (H : ShiftDown P T l j)

def strip (a : smash P E Y ⟶ smash P Z T) (p : ℕ) :
    group (cobarObject P E Y (p+1)) l →+ group (cobarObject P E Z p) j :=
  (H.e _).toAddMonoidHom.comp ((homotopy l).map (boundaryMap a p)).hom

omit [Preadditive Ho.{u}] in
lemma stripFace (R : StableRing P E) (p : ℕ) (i : Fin (p+2)) x :
    strip H a (p+1) ((homotopy l).map (ins P E R Y (p+1) i.castSucc) x) =
    (homotopy j).map (ins P E R Z p i) (strip H a p x) := by
  change H.e _ ((homotopy l).map _ _) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,boundaryFace,Functor.map_comp,
    ConcreteCategory.comp_apply,H.natural]
  rfl

omit [Preadditive Ho.{u}] in
lemma stripFold (R : StableRing P E) (p : ℕ) (i : Fin (p+1)) x :
    strip H a p ((homotopy l).map (degeneracy P E R Y (p+1) i.castSucc) x) =
    (homotopy j).map (degeneracy P E R Z p i) (strip H a (p+1) x) := by
  change H.e _ ((homotopy l).map _ _) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,boundaryFold,Functor.map_comp,
    ConcreteCategory.comp_apply,H.natural]
  rfl

include add Q
variable [∀ i : ℤ, (homotopy.{u} i).Additive]

lemma stripOnto (p : ℕ) (y : group (cobarObject P E Z p) j) :
    ∃ x, strip H a p x = y ∧
      (homotopy l).map (degeneracy P E R Y p (Fin.last p)) x = 0 := by
  let w := cobarSplit add Q p
  let z := (H.e _).symm y
  refine ⟨(homotopy l).map w.s z,?_,?_⟩
  · change H.e _ ((homotopy l).map (boundaryMap a p) ((homotopy l).map w.s z)) = y
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,w.sb,CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply,AddEquiv.apply_symm_apply]
  · rw [← ConcreteCategory.comp_apply,← Functor.map_comp,w.sr,Functor.map_zero]
    rfl

lemma stripSeparate (p : ℕ) x (h : strip H a p x = 0)
    (k : (homotopy l).map (degeneracy P E R Y p (Fin.last p)) x = 0) : x = 0 := by
  let w := cobarSplit add Q p
  have q : (homotopy l).map (boundaryMap a p) x = 0 :=
    (H.e _).injective (h.trans (map_zero _).symm)
  have e := ConcreteCategory.congr_hom (congrArg (homotopy l).map w.sum) x
  rw [Functor.map_add,Functor.map_comp,Functor.map_comp,CategoryTheory.Functor.map_id] at e
  change (homotopy l).map _ ((homotopy l).map (degeneracy P E R Y p (Fin.last p)) x) +
    (homotopy l).map w.s ((homotopy l).map (boundaryMap a p) x) = x at e
  rw [k,q,map_zero,map_zero,add_zero] at e
  exact e.symm

lemma stripLast (p : ℕ) x :
    strip H a p ((homotopy l).map (ins P E R Y p (Fin.last (p+1))) x) = 0 := by
  change H.e _ ((homotopy l).map (boundaryMap a p) ((homotopy l).map _ x)) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,(cobarSplit add Q p).ib,Functor.map_zero]
  exact map_zero _

lemma stripDifferential (p : ℕ) x :
    strip H a (p+1) (differential P E R Y (p+1) l x) =
      differential P E R Z p j (strip H a p x) := by
  simp only [differential,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,map_sum,map_zsmul]
  rw [Fin.sum_univ_castSucc]
  change (∑ i : Fin (p+2), (-1 : ℤ)^i.val •
    strip H a (p+1) ((homotopy l).map (ins P E R Y (p+1) i.castSucc) x)) +
    (-1 : ℤ)^(p+2) • strip H a (p+1)
      ((homotopy l).map (ins P E R Y (p+1) (Fin.last (p+2))) x) = _
  rw [stripLast add Q,smul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [stripFace]
  rfl
end
section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {Y Z T : Ho.{u}} {a : smash P E Y ⟶ smash P Z T}
  [Preadditive Ho.{u}] (add : letI := P.derived; (tensorLeft E).Additive)
  (Q : Complement (face P E R Y 1 (Fin.last 1)) (foldAt P E R Y 0 (Fin.last 0)) (peel a 1))
  {l j : ℤ} (H : ShiftDown P T l j)

omit [Preadditive Ho.{u}] in
lemma bottomFace (R : StableRing P E) :
    ins P E R Y 0 0 ≫ boundaryMap a 0 = a ≫ right P (insert P R Z) T := by
  let := P.derived
  have h : ins P E R Y 0 0 = face P E R Y 1 (0 : Fin 1).castSucc := by
    change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id]; rfl
  have k : boundaryMap a 0 = peel a 1 := by
    change 𝟙 _ ≫ _ ≫ (𝟙 _ ▷ T) = _
    rw [Category.id_comp,id_whiskerRight,Category.comp_id]
  rw [h,k]
  exact peelFace a R 0 0

include add Q in
lemma stripBottom [∀ i : ℤ, (homotopy.{u} i).Additive] (x : group (smash P E Y) l) :
    strip H a 0 (differential P E R Y 0 l x) =
      (homotopy j).map (insert P R Z) (H.e Z ((homotopy l).map a x)) := by
  unfold differential
  erw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
  change strip H a 0 ((homotopy l).map (ins P E R Y 0 0) x +
      -((homotopy l).map (ins P E R Y 0 (Fin.last 1)) x)) = _
  erw [map_add,map_neg,stripLast add Q,neg_zero,add_zero]
  change H.e _ ((homotopy l).map (boundaryMap a 0) ((homotopy l).map (ins P E R Y 0 0) x)) = _
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp,bottomFace,
    Functor.map_comp,ConcreteCategory.comp_apply,H.natural]
  rfl
end

section
open Multiplication
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} (V : Data D)

def castDegree (Y : Ho.{u}) {l j : ℤ} (h : l = j) : group Y l ≃+ group Y j :=
  (eqToIso (congrArg (group Y) h)).addCommGroupIsoToAddEquiv

lemma bottomIndex (r : ℕ) (t n : ℤ) (h : t = r-n)
    (x : group (layer F X r) (stem t r)) :
    reindex V (r+1) t (n+1) (by omega)
      ((homotopy (stem t (r+1))).map (insert P R (stage F X (r+1)))
        (delta (V.model.cone r) V.model.hs V.model.e (stem t r) (stem t (r+1))
          (by rw [stem_eq,stem_eq]; omega) x)) =
    Couples.j V.cpl (r+1:ℕ) (n+1) (Couples.k V.cpl r n (reindex V r t n h x)) := by
  have gen (l j : ℤ) (hl : l = -n) (hj : j = -(n+1)) (x : group (layer F X r) l) :
      castDegree (layer F X (r+1)) hj ((homotopy j).map (insert P R (stage F X (r+1)))
        (delta (V.model.cone r) V.model.hs V.model.e l j (by omega) x)) =
      Couples.j V.cpl (r+1:ℕ) (n+1) (Couples.k V.cpl r n (castDegree (layer F X r) hl x)) := by
    subst l j
    rfl
  exact gen _ _ (by rw [stem_eq]; omega) (by rw [stem_eq]; omega) x

variable [Preadditive Ho.{u}]
structure Boundaries (T : Ho.{u}) where
  a : ∀ r, layer F X r ⟶ smash P (stage F X (r+1)) T
  split : ∀ r, Complement (face P E R (stage F X r) 1 (Fin.last 1))
    (foldAt P E R (stage F X r) 0 (Fin.last 0)) (peel (P := P) (E := E) (Y := stage F X r) (a r) 1)
  down : ∀ l j : ℤ, l = j+1 → ShiftDown P T l j
  realizes : ∀ r l j h x,
    (down l j h).e _ ((homotopy l).map (a r) x) =
      delta (V.model.cone r) V.model.hs V.model.e l j h x

variable {V} {T : Ho.{u}}
def descend [∀ i : ℤ, (homotopy.{u} i).Additive]
    (add : letI := P.derived; (tensorLeft E).Additive)
    (B : Boundaries V T) (t : ℤ) : Descent V t := by
  let H (r : ℕ) := B.down (stem t r) (stem t (r+1)) (by rw [stem_eq,stem_eq]; omega)
  refine {
    b := fun r => strip (H r) (E := E) (Y := stage F X r) (B.a r)
    onto := fun r => stripOnto add (B.split r) (H r)
    separate := fun r => stripSeparate add (B.split r) (H r)
    natural := fun r => stripFold (a := B.a r) (Y := stage F X r) (H r) R
    adjacent := ?_
    commute := fun r => stripDifferential add (B.split r) (H r)
    endZero := fun r => endZero P E R (stage F X r) (stem t r)
    endFace := fun r => endFace P E R (stage F X r) (stem t r)
    bottom := ?_ }
  · intro r p i x
    change (homotopy _).map (degeneracy P E R (stage F X r) p _) ((homotopy _).map _ _) =
      (homotopy _).map (degeneracy P E R (stage F X r) p _) ((homotopy _).map _ _)
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,adjacent,Functor.map_comp,
      ConcreteCategory.comp_apply]
  · intro r n h x
    erw [stripBottom add (B.split r)]
    unfold H
    erw [B.realizes]
    exact bottomIndex V r t n h x
end
open CategoryTheory.Limits
section
variable {C K : Type*} [Category* C] [Category* K] [Preadditive C] [Preadditive K]
  {A B D G : C}

/-- Exactness after mapping into every test object. -/
def Out (i : A ⟶ B) (b : B ⟶ D) : Prop :=
  ∀ W : C, Function.Exact (fun f : D ⟶ W => b ≫ f) (fun g : B ⟶ W => i ≫ g)

namespace Out
variable {i : A ⟶ B} {b : B ⟶ D} {g : D ⟶ G}
lemma zero (w : Out i b) : i ≫ b = 0 := (w D b).2 ⟨𝟙 _,Category.comp_id b⟩

lemma map (w : Out i b) (L : C ⥤ K) [L.IsLeftAdjoint] [L.PreservesZeroMorphisms] :
    Out (L.map i) (L.map b) := by
  let adj := Adjunction.ofIsLeftAdjoint L
  intro W x
  constructor
  · intro h
    change L.map i ≫ x = 0 at h
    have k := adj.homEquiv_naturality_left i x
    have z := adj.homEquiv_naturality_left (0 : A ⟶ B) x
    rw [L.map_zero,zero_comp,zero_comp] at z
    rw [h,z] at k
    obtain ⟨y,hy⟩ := (w _ _).mp k.symm
    change b ≫ y = _ at hy
    refine ⟨(adj.homEquiv _ _).symm y,?_⟩
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left,Equiv.apply_symm_apply,hy]
  · rintro ⟨y,rfl⟩
    change L.map i ≫ L.map b ≫ y = 0
    rw [← Category.assoc,← L.map_comp,w.zero,L.map_zero,zero_comp]

lemma iso (w : Out i b) {A' B' D' : C} {i' : A' ⟶ B'} {b' : B' ⟶ D'}
    (x : A' ≅ A) (y : B' ≅ B) (z : D' ≅ D)
    (hi : i' ≫ y.hom = x.hom ≫ i) (hb : b' ≫ z.hom = y.hom ≫ b) : Out i' b' := by
  intro W f
  constructor
  · intro h
    change i' ≫ f = 0 at h
    have k : i ≫ y.inv ≫ f = 0 := by
      rw [← cancel_epi x.hom,← Category.assoc,← hi,Category.assoc,
        y.hom_inv_id_assoc,h,comp_zero]
    obtain ⟨u,hu⟩ := (w W _).mp k
    change b ≫ u = _ at hu
    exact ⟨z.hom ≫ u,by dsimp only; rw [← Category.assoc,hb,Category.assoc,hu,y.hom_inv_id_assoc]⟩
  · rintro ⟨u,rfl⟩
    change i' ≫ b' ≫ u = 0
    have k : i' ≫ b' = 0 := by
      rw [← cancel_mono z.hom,Category.assoc,hb,← Category.assoc,hi,Category.assoc,
        w.zero,comp_zero,zero_comp]
    rw [← Category.assoc,k,zero_comp]

lemma split (w : Out i b) (v : Out b g) (r : B ⟶ A) (hr : i ≫ r = 𝟙 A)
    (h : g = 0) : Nonempty (Complement i r b) := by
  have epi : Epi b := by
    refine ⟨?_⟩
    intro W x y e
    have k : b ≫ (x-y) = 0 := by rw [Preadditive.comp_sub,e,sub_self]
    obtain ⟨f,hf⟩ := (v W _).mp k
    change g ≫ f = _ at hf
    rw [h,zero_comp] at hf
    exact sub_eq_zero.mp hf.symm
  have k : i ≫ (𝟙 B - r ≫ i) = 0 := by
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,hr,Category.id_comp,sub_self]
  obtain ⟨s,hs⟩ := (w B _).mp k
  change b ≫ s = _ at hs
  refine ⟨⟨s,hr,w.zero,?_,?_,?_⟩⟩
  · rw [← cancel_epi b,← Category.assoc,hs,Preadditive.sub_comp,Category.id_comp,
      Category.assoc,hr,Category.comp_id,sub_self,comp_zero]
  · rw [← cancel_epi b,← Category.assoc,hs,Preadditive.sub_comp,Category.id_comp,
      Category.assoc,w.zero,comp_zero,sub_zero,Category.comp_id]
  · rw [hs,add_sub_cancel]
end Out
end
open CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open Sequential
section
variable {P : Presentation.{u}} {A B C T : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}

def tip (K : Calibration P T) {U : SequentialSpectrum.{u}} (x : A ≅ (seq P).obj U) :
    smash P A T ≅ (seq P).obj (suspensionFunctor.obj U) :=
  letI := P.derived
  letI := P.braiding
  (β_ A T) ≪≫ (tensorLeft T).mapIso x ≪≫ K.compare.app U

lemma tipNat (K : Calibration P T) (W : TowerSpec.Cone P f g) :
    right P f T ≫ (tip K W.b).hom =
      (tip K W.a).hom ≫ (seq P).map (convenientSuspendedMap W.w) := by
  let := P.derived
  let := P.braiding
  have hn : T ◁ (seq P).map W.w ≫ K.compare.hom.app W.V =
      K.compare.hom.app W.U ≫ (seq P).map (convenientSuspendedMap W.w) :=
    K.compare.hom.naturality W.w
  change f ▷ T ≫ (β_ B T).hom ≫ T ◁ W.b.hom ≫ K.compare.hom.app W.V =
    (_ ≫ _ ≫ _) ≫ _
  erw [braiding_naturality_left_assoc,← whiskerLeft_comp_assoc,W.left,
    whiskerLeft_comp,Category.assoc,hn]
  simp only [Category.assoc]
  rfl

def edge (K : Calibration P T) (W : TowerSpec.Cone P f g) : C ⟶ smash P A T :=
  W.c.hom ≫ (seq P).map (convenientBoundary W.w) ≫ (tip K W.a).inv

lemma outTriangle [Preadditive Ho.{u}] (law : TriangleSpec.exactness.{u})
    (pr : Preadditive stableCategory.{u}) (K : Calibration P T) (W : TowerSpec.Cone P f g) :
    Out f g ∧ Out g (edge K W) ∧ Out (edge K W) (right P f T) := by
  let := pr
  obtain ⟨h,k,l⟩ := law pr W.w
  have a : Out (TriangleSpec.L.map W.w) (TriangleSpec.L.map (convenientCofiberInclusion W.w)) :=
    fun X => (h X).1
  have b : Out (TriangleSpec.L.map (convenientCofiberInclusion W.w))
      (TriangleSpec.L.map (convenientBoundary W.w)) := fun X => (k X).1
  have c : Out (TriangleSpec.L.map (convenientBoundary W.w))
      (TriangleSpec.L.map (convenientSuspendedMap W.w)) := fun X => (l X).1
  have he : edge K W ≫ (tip K W.a).hom = W.c.hom ≫ (seq P).map (convenientBoundary W.w) := by
    rw [edge,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact ⟨(a.map P.comparison.functor).iso W.a W.b W.c W.left W.right,
    (b.map P.comparison.functor).iso W.b W.c (tip K W.a) W.right he,
    (c.map P.comparison.functor).iso W.c (tip K W.a) (tip K W.b)
      he (tipNat K W)⟩

lemma edgeSplit [Preadditive Ho.{u}] {E : Ho.{u}} (R : StableRing P E)
    (K : Calibration P T) (W : TowerSpec.Cone P f (insert P R B))
    (law : TriangleSpec.exactness.{u}) (pr : Preadditive stableCategory.{u})
    (adj : letI := P.derived; ∀ X : Ho.{u}, (tensorLeft X).IsLeftAdjoint)
    (adj' : letI := P.derived; ∀ X : Ho.{u}, (tensorRight X).IsLeftAdjoint) :
    Nonempty (Complement (face P E R B 1 (Fin.last 1)) (foldAt P E R B 0 (Fin.last 0))
      (peel (edge K W) 1)) := by
  let := P.derived
  let : MonObj E := R
  obtain ⟨i,b,c⟩ := outTriangle law pr K W
  let L := tensorLeft E
  have r : L.map (insert P R B) ≫ contract E B = 𝟙 _ := lastFace P E R B 0
  have z : E ◁ f = 0 := by
    have a := (i.map L).zero
    change L.map f = 0
    rw [← Category.comp_id (L.map f),← r,← Category.assoc,a,zero_comp]
  have q : L.map (right P f T) = 0 := by
    change E ◁ (f ▷ T) = 0
    apply (cancel_mono (α_ E B T).inv).mp
    rw [associator_inv_naturality_middle,z,zero_comp]
    have hz : (0 : E ⊗ A ⟶ E ⊗ B) ▷ T = 0 := (tensorRight T).map_zero _ _
    rw [hz,comp_zero]
  obtain ⟨w⟩ := (b.map L).split (c.map L) (contract E B) r q
  exact ⟨w.move (α_ E A T).symm⟩
end

section
variable {P : Presentation.{u}} {T : Ho.{u}} (K : Calibration P T)

def lowerShift (l j : ℤ) (h : l = j+1) : ShiftDown P T l j := by
  subst l
  letI := P.derived
  letI := P.braiding
  refine ⟨fun X => ((homotopy (j+1)).mapIso (β_ X T) ≪≫
    (K.shift j).symm.app X).addCommGroupIsoToAddEquiv,?_⟩
  intro X Y f x
  have h : (homotopy (j+1)).map (f ▷ T) ≫ (homotopy (j+1)).map (β_ Y T).hom ≫
      (K.shift j).inv.app Y =
      ((homotopy (j+1)).map (β_ X T).hom ≫ (K.shift j).inv.app X) ≫ (homotopy j).map f := by
    rw [← Functor.map_comp_assoc,braiding_naturality_left,Functor.map_comp,Category.assoc,
      Category.assoc]
    exact congrArg ((homotopy (j+1)).map (β_ X T).hom ≫ ·) ((K.shift j).inv.naturality f)
  exact ConcreteCategory.congr_hom h x

lemma piAdd [Preadditive Ho.{u}] (S : SphereSystem P)
    (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
    (he : ∀ j X f, e j X f = (homotopy j).map f (S.a j)) (j : ℤ) :
    (homotopy.{u} j).Additive := by
  constructor
  intro A B f g
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨a,ha⟩ := (S.universal j A).surjective x
  subst x
  change (homotopy j).map (f+g) ((homotopy j).map a (S.a j)) =
    (homotopy j).map f ((homotopy j).map a (S.a j)) +
    (homotopy j).map g ((homotopy j).map a (S.a j))
  simp only [← ConcreteCategory.comp_apply,← Functor.map_comp]
  simp only [← he,
    Preadditive.comp_add,map_add]
end

lemma realizes {P : Presentation.{u}} {A B C T : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (K : Calibration P T) (W : TowerSpec.Cone P f g) (l j : ℤ) (h : l = j+1) (x : group C l) :
    (lowerShift K l j h).e _ ((homotopy l).map (edge K W) x) =
      delta W K.hs K.e l j h x := by
  subst l
  let := P.derived
  let := P.braiding
  have m : edge K W ≫ (β_ A T).hom = TowerSpheres.connecting K W := by
    simp only [edge,tip,TowerSpheres.connecting,Iso.trans_inv,Functor.mapIso_inv,
      Iso.app_inv,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have e : (homotopy (j+1)).map (edge K W) ≫ (homotopy (j+1)).map (β_ A T).hom ≫
      (K.shift j).inv.app A = delta W K.hs K.e (j+1) j rfl := by
    erw [← Functor.map_comp_assoc,m,← TowerSpheres.readDelta,Category.assoc,
      Iso.hom_inv_id_app,Category.comp_id]
  exact ConcreteCategory.congr_hom e x

open Multiplication in
lemma comparison {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} (V : Data D) :
    Nonempty (Identification V) := by
  let := P.derived
  let := P.braiding
  obtain ⟨pre,S,e,he,ar,al,_⟩ := algebraCore.{u} P
  let := pre
  let := piAdd S e he
  let K := TowerSpheres.calibrate P (S.S 1) V.model.hs V.model.e S.cal.compare
  obtain ⟨pr,_⟩ := Triangles.additive.{u}
  let adj := RightBasis.leftAdjoints P
  have left (Y : Ho.{u}) : (tensorLeft Y).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (tensorLeftIsoTensorRight Y).symm
  let B : Boundaries V (S.S 1) :=
    { a := fun r => edge K (V.model.cone r)
      split := fun r => (edgeSplit R K (V.model.cone r) Triangles.exactness pr left adj).some
      down := lowerShift K
      realizes := fun r => realizes K (V.model.cone r) }
  exact ⟨identification (descend (al E) B)⟩

theorem resolutionCore : CobarSpec.resolution.{u} := by
  intro P E R F X D
  obtain ⟨M,h,⟨S⟩⟩ := Tower.construction D
  obtain ⟨q⟩ := Tower.quotients D
  obtain ⟨c⟩ := Tower.completion q
  exact ⟨⟨M,h,S,q,c⟩,comparison _⟩

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  (F : Fiber P R)

theorem attachIso (p : ℕ) : IsIso (attach F p) := by
  let := P.derived
  let := P.braiding
  induction p with
  | zero =>
    let : IsIso (F.loc ▷ E) := F.localE
    have h : E ◁ F.loc = (β_ E (AdamsSpec.sphere P)).hom ≫ F.loc ▷ E ≫ (β_ E F.U).inv := by
      rw [← braiding_naturality_right_assoc,Iso.hom_inv_id,Category.comp_id]
    change IsIso ((ρ_ E).inv ≫ E ◁ F.loc)
    rw [h]
    infer_instance
  | succ p ih =>
    change IsIso ((tensorLeft E).map (attach F p))
    infer_instance

open Multiplication in
theorem wordRepresentative {D : Resolution F F.U} {V : Data D}
    (I : Identification V) (J : Degrees P) (p : ℕ) (n : ℤ) (x : V.cpl.E p n) :
    ∃! f : J.S (p-n) ⟶ power P E E p,
      (I.iso p n x).val = (homotopy _).map (f ≫ attach F p) (J.a _) := by
  let := attachIso F p
  obtain ⟨g,hg⟩ := (J.universal (p-n) _).surjective (I.iso p n x).val
  refine ⟨g ≫ inv (attach F p),?_,?_⟩
  · dsimp only; rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]; exact hg.symm
  · intro f hf
    apply (cancel_mono (attach F p)).mp
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
    exact (J.universal (p-n) _).injective (hf.symm.trans hg.symm)
end

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  (F : Fiber P R)

def localMul : smash P F.U F.U ⟶ F.U :=
  letI := P.derived
  letI := F.idempotent
  inv (right P F.loc F.U) ≫ (λ_ F.U).hom

lemma localUnit : letI := P.derived
    (F.loc ⊗ₘ F.loc) ≫ localMul F = (λ_ (AdamsSpec.sphere P)).hom ≫ F.loc := by
  let := P.derived
  let := F.idempotent
  unfold localMul
  erw [MonoidalCategory.tensorHom_def',Category.assoc,IsIso.hom_inv_id_assoc,
    leftUnitor_naturality]

lemma productZero : letI := P.derived
    (attach F 0 ⊗ₘ attach F 0) ≫
       multiplyLayers R (A := F.U) (B := F.U) (C := F.U) (localMul F) =
      concatenate P E R 0 0 ≫ attach F 0 := by
  let := P.derived
  let := P.braiding
  let : MonObj E := R
  change (((ρ_ E).inv ≫ E ◁ F.loc) ⊗ₘ ((ρ_ E).inv ≫ E ◁ F.loc)) ≫
    tensorμ E F.U E F.U ≫ (MonObj.mul ⊗ₘ localMul F) =
      MonObj.mul ≫ (ρ_ E).inv ≫ E ◁ F.loc
  apply (cancel_epi ((ρ_ E).hom ⊗ₘ (ρ_ E).hom)).mp
  erw [← Category.assoc,tensorHom_comp_tensorHom,Iso.hom_inv_id_assoc,
    ← id_tensorHom, tensorμ_natural_assoc,tensorHom_comp_tensorHom,id_tensorHom_id,
    Category.id_comp,localUnit,rightUnitor_monoidal]
  simp only [Category.assoc,← rightUnitor_naturality_assoc,Iso.hom_inv_id_assoc,id_tensorHom]
  rw [MonoidalCategory.tensorHom_def',whiskerLeft_comp,Category.assoc,whisker_exchange]
  rfl
end

section
open Multiplication
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
  (I : Identification V) {J : Degrees P} {U : Symbols V}
  (B : Pairing V V V J (localMul F) U U U)

def viaUnit (J : Degrees P) (F : Fiber P R) (n i : ℤ)
    (f : J.S i ⟶ power P E E 0) (h : i = -n) : group (layer F F.U 0) (-n) := by
  subst i
  exact (homotopy _).map (f ≫ attach F 0) (J.a _)

lemma symbolZero (n : ℤ) (x : V.cpl.E 0 n) (f : J.S (0-n) ⟶ power P E E 0)
    (h : (I.iso 0 n x).val = (homotopy _).map (f ≫ attach F 0) (J.a _)) :
    viaUnit J F n (0-n) f (zero_sub n) = x := by
  rw [I.initial,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at h
  have k (i : ℤ) (w : i = -n) (a : J.S i ⟶ power P E E 0)
      (ha : (show group (layer F F.U 0) i from by rw [w]; exact x) =
        (homotopy i).map (a ≫ attach F 0) (J.a i)) :
      viaUnit J F n i a w = x := by
    subst i
    exact ha.symm
  exact k _ (zero_sub n) f h

lemma productAtOrigin : letI := P.derived
    ∀ (n l : ℤ) x y (f : J.S (0-n) ⟶ power P E E 0) (g : J.S (0-l) ⟶ power P E E 0),
      (I.iso 0 n x).val = (homotopy _).map (f ≫ attach F 0) (J.a _) →
      (I.iso 0 l y).val = (homotopy _).map (g ≫ attach F 0) (J.a _) →
      (I.iso 0 (n+l) (B.raw 0 0 n l 0 (n+l) (by omega) rfl x y)).val =
        (homotopy _).map ((J.split (0-n) (0-l) (0-(n+l)) (by omega)).hom ≫
          (f ⊗ₘ g) ≫ concatenate P E R 0 0 ≫ attach F 0) (J.a _) := by
  let := P.derived
  intro n l x y f g hx hy
  have k (i j m : ℤ) (hi : i = -n) (hj : j = -l) (hm : m = -(n+l))
      (u : J.S i ⟶ power P E E 0) (v : J.S j ⟶ power P E E 0) :
      (show group (layer F F.U 0) m from by
        rw [hm]
        exact B.raw 0 0 n l 0 (n+l) (by omega) rfl
          (viaUnit J F n i u hi) (viaUnit J F l j v hj)) =
        (homotopy m).map ((J.split i j m (by omega)).hom ≫
          (u ⊗ₘ v) ≫ concatenate P E R 0 0 ≫ attach F 0) (J.a m) := by
    subst i j m
    have a := B.onLayers 0 0 n l (u ≫ attach F 0) (v ≫ attach F 0)
    erw [B.first,← tensorHom_comp_tensorHom_assoc,productZero] at a
    erw [Functor.map_comp,ConcreteCategory.comp_apply]
    exact a
  have ex := k (0-n) (0-l) (0-(n+l)) (zero_sub n) (zero_sub l) (zero_sub _) f g
  erw [symbolZero I n x f hx,symbolZero I l y g hy] at ex
  rw [I.initial,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
  exact ex
end

open Multiplication in
theorem sphereOrigin {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    (F : Fiber P R) : letI := P.derived
    ∃ (D : Resolution F F.U) (V : Data D) (I : Identification V)
      (J : Degrees P) (U : Symbols V) (B : Pairing V V V J (localMul F) U U U),
      ∀ (n l : ℤ) x y (f : J.S (0-n) ⟶ power P E E 0) (g : J.S (0-l) ⟶ power P E E 0),
        (I.iso 0 n x).val = (homotopy _).map (f ≫ attach F 0) (J.a _) →
        (I.iso 0 l y).val = (homotopy _).map (g ≫ attach F 0) (J.a _) →
        (I.iso 0 (n+l) (B.raw 0 0 n l 0 (n+l) (by omega) rfl x y)).val =
          (homotopy _).map ((J.split (0-n) (0-l) (0-(n+l)) (by omega)).hom ≫
            (f ⊗ₘ g) ≫ concatenate P E R 0 0 ≫ attach F 0) (J.a _) := by
  let := P.derived
  obtain ⟨D,J,V,U,⟨B⟩⟩ := Tower.localSphereMultiplication F
  obtain ⟨I⟩ := comparison V
  exact ⟨D,V,I,J,U,B,productAtOrigin I B⟩

section
variable (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E)
abbrev vertices (p : ℕ) := power P E E p

def action : (p : ℕ) → (vertices P E (p+1) ⟶ vertices P E p)
  | 0 => by
    letI := P.derived
    letI : MonObj E := R
    exact MonObj.mul (X := E)
  | p+1 => by
    letI := P.derived
    letI : MonObj E := R
    exact contract E (vertices P E p)

def fuse : (p : ℕ) → Fin (p+1) → (vertices P E (p+1) ⟶ vertices P E p)
  | p, ⟨0,_⟩ => action P E R p
  | p+1, ⟨i+1,h⟩ => by
    letI := P.derived
    exact E ◁ fuse p ⟨i, Nat.lt_of_succ_lt_succ h⟩

lemma fuseZero (p : ℕ) : fuse P E R p 0 = action P E R p := by cases p <;> rfl

def joinAt (p q s : ℕ) (h : p+q = s) :
    smash P (vertices P E p) (vertices P E q) ⟶ vertices P E s :=
  concatenate P E R p q ≫ eqToHom (congrArg (vertices P E) h)

lemma cancelTransport {X : Ho.{u}} {m n : ℕ} (h : m = n) (f : X ⟶ vertices P E n) :
    (congrArg (fun k => X ⟶ vertices P E k) h).mpr f ≫ eqToHom (congrArg (vertices P E) h) = f := by
  subst n; exact Category.comp_id _

lemma joinZero (q : ℕ) : joinAt P E R 0 q q (zero_add q) = action P E R q := by
  cases q with
  | zero => exact Category.comp_id _
  | succ q =>
    unfold joinAt
    rw [concatenate]
    exact cancelTransport P E (zero_add (q+1)) (action P E R (q+1))

lemma joinSucc (p q s : ℕ) (h : p+q = s) : letI := P.derived
    joinAt P E R (p+1) q (s+1) (by omega) =
    (α_ E (vertices P E p) (vertices P E q)).hom ≫ E ◁ joinAt P E R p q s h := by
  let := P.derived
  subst s
  unfold joinAt
  rw [concatenate]
  simp only [eqToHom_refl,Category.comp_id]
  exact cancelTransport P E (Nat.succ_add p q) _

lemma actAssoc (q : ℕ) : letI := P.derived
    (α_ E E (vertices P E q)).hom ≫ E ◁ action P E R q ≫ action P E R q =
      action P E R 0 ▷ vertices P E q ≫ action P E R q := by
  let := P.derived
  let : MonObj E := R
  cases q with
  | zero => exact (MonObj.mul_assoc E).symm
  | succ q =>
    let Z := vertices P E q
    have h := adjacentFold P E R Z 0 0
    change contract E (E ⊗ Z) ≫ contract E Z = E ◁ contract E Z ≫ contract E Z at h
    change (α_ E E (E ⊗ Z)).hom ≫ E ◁ contract E Z ≫ contract E Z =
      (MonObj.mul (X := E)) ▷ (E ⊗ Z) ≫ contract E Z
    rw [← h,contract,Category.assoc,Iso.hom_inv_id_assoc]

lemma joinLinear (p q s : ℕ) (h : p+q = s) : letI := P.derived
    (α_ E (vertices P E p) (vertices P E q)).hom ≫ E ◁ joinAt P E R p q s h ≫
      action P E R s = action P E R p ▷ vertices P E q ≫ joinAt P E R p q s h := by
  let := P.derived
  let : MonObj E := R
  cases p with
  | zero =>
    have hs : s = q := by omega
    subst hs
    rw [joinZero]
    exact actAssoc P E R _
  | succ p =>
    have hs : s = p+q+1 := by omega
    subst hs
    erw [joinSucc P E R p q (p+q) rfl]
    let A := vertices P E p
    let B := vertices P E q
    let f := joinAt P E R p q (p+q) rfl
    change (α_ E (E ⊗ A) B).hom ≫ E ◁ ((α_ E A B).hom ≫ E ◁ f) ≫ contract E _ =
      contract E A ▷ B ≫ (α_ E A B).hom ≫ E ◁ f
    rw [whiskerLeft_comp,Category.assoc _ (E ◁ _),← contractNat,contract,contract,
      comp_whiskerRight,Category.assoc,Category.assoc _ _ ((α_ E A B).hom ≫ _),associator_naturality_left_assoc]
    simp only [pentagon_hom_hom_inv_inv_hom_assoc]

lemma fuseLinear (p : ℕ) (i : Fin (p+1)) : letI := P.derived
    action P E R (p+1) ≫ fuse P E R p i =
      E ◁ fuse P E R p i ≫ action P E R p := by
  let := P.derived
  let : MonObj E := R
  have first (q : ℕ) : action P E R (q+1) ≫ fuse P E R q 0 =
      E ◁ fuse P E R q 0 ≫ action P E R q := by
    rw [fuseZero]
    change ((α_ E E (vertices P E q)).inv ≫ action P E R 0 ▷ vertices P E q) ≫ _ = _
    rw [Category.assoc,← actAssoc,Iso.inv_hom_id_assoc]
  cases p with
  | zero => rw [show i = 0 by apply Fin.ext; simp]; exact first _
  | succ p =>
    refine Fin.cases (first _) (fun j => ?_) i
    exact contractNat E (fuse P E R p j)

def collapseAt : (p : ℕ) → Fin p → (vertices P E p ⟶ vertices P E (p-1))
  | 0,i => Fin.elim0 i
  | p+1,i => fuse P E R p i

lemma joinFold (p q s : ℕ) (h : p+q = s+1) (i : Fin (s+1)) :
    letI := P.derived
    (∃ (j : Fin p) (u : vertices P E (p-1) ⊗ vertices P E q ⟶ vertices P E s),
      joinAt P E R p q (s+1) h ≫ fuse P E R s i = collapseAt P E R p j ▷ vertices P E q ≫ u) ∨
    (∃ (j : Fin q) (v : vertices P E p ⊗ vertices P E (q-1) ⟶ vertices P E s),
      joinAt P E R p q (s+1) h ≫ fuse P E R s i = vertices P E p ◁ collapseAt P E R q j ≫ v) := by
  let := P.derived
  induction p generalizing s with
  | zero =>
    have he : q = s+1 := by omega
    subst he
    refine Or.inr ⟨i,action P E R s,?_⟩
    rw [joinZero]
    exact fuseLinear P E R s i
  | succ p ih =>
    have k : p+q = s := by omega
    erw [joinSucc P E R p q s k]
    have z : (α_ E (vertices P E p) (vertices P E q)).hom ≫ E ◁ joinAt P E R p q s k ≫
        fuse P E R s 0 = collapseAt P E R (p+1) 0 ▷ vertices P E q ≫ joinAt P E R p q s k := by
      rw [collapseAt,fuseZero,fuseZero,joinLinear]
    rw [Category.assoc]
    cases s with
    | zero =>
      rw [show i = 0 by apply Fin.ext; simp]
      exact Or.inl ⟨0,_,z⟩
    | succ s =>
      refine Fin.cases (Or.inl ⟨0,_,z⟩) (fun j => ?_) i
      rcases ih s k j with ⟨l,u,w⟩ | ⟨l,v,w⟩
      · left
        cases p with
        | zero => exact Fin.elim0 l
        | succ p =>
          refine ⟨l.succ,(α_ E (vertices P E p) (vertices P E q)).hom ≫ E ◁ u,?_⟩
          erw [← whiskerLeft_comp,w,whiskerLeft_comp,
            ← associator_naturality_middle_assoc]
          rfl
      · refine Or.inr ⟨l,(α_ E (vertices P E p) (vertices P E (q-1))).hom ≫ E ◁ v,?_⟩
        erw [← whiskerLeft_comp,w,whiskerLeft_comp,← associator_naturality_right_assoc]
        rfl
end

section
open CategoryTheory.Limits
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} (F : Fiber P R)

lemma attachLinear (p : ℕ) : letI := P.derived
    action P E R p ≫ attach F p =
      attach F (p+1) ≫ degeneracy P E R F.U p 0 := by
  let := P.derived
  let : MonObj E := R
  cases p with
  | zero =>
    change MonObj.mul ≫ (ρ_ E).inv ≫ E ◁ F.loc =
      E ◁ ((ρ_ E).inv ≫ E ◁ F.loc) ≫ contract E F.U
    rw [whiskerLeft_comp,Category.assoc,← contractNat,contract,Category.assoc,
      ← rightUnitor_tensor_inv_assoc,rightUnitor_inv_naturality_assoc]
  | succ p => exact contractNat E (attach F p)

lemma attachFold (p : ℕ) (i : Fin (p+1)) :
    fuse P E R p i ≫ attach F p = attach F (p+1) ≫ degeneracy P E R F.U p i := by
  let := P.derived
  induction p with
  | zero =>
    rw [show i = 0 by apply Fin.ext; simp, fuseZero]
    exact attachLinear F 0
  | succ p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [fuseZero]; exact attachLinear F _
    · exact (whiskerLeft_comp E _ _).symm.trans
        ((congrArg (fun f => E ◁ f) (ih j)).trans (whiskerLeft_comp E _ _))

variable [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive]
lemma normalizedOnSphere {p : ℕ} {j : ℤ} {A : Ho.{u}} {x : group A j}
    (h : Universal A j x) (f : A ⟶ vertices P E p) :
    (homotopy j).map (f ≫ attach F p) x ∈ normalized P E R F.U p j ↔
    ∀ i : Fin p, f ≫ collapseAt P E R p i = 0 := by
  cases p with
  | zero => simp [normalized]
  | succ p =>
    simp only [normalized,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]
    apply forall_congr'
    intro i
    have := attachIso F p
    change (homotopy j).map (degeneracy P E R F.U p i) ((homotopy j).map _ _) = 0 ↔ _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Category.assoc,← attachFold,
      ← Category.assoc]
    constructor
    · intro w
      apply (cancel_mono (attach F p)).mp
      rw [zero_comp]
      apply (h _).injective
      dsimp only
      rw [Functor.map_zero]
      exact w
    · intro w
      rw [collapseAt] at w
      rw [w,zero_comp,Functor.map_zero]
      rfl

omit [∀ i : ℤ, (homotopy.{u} i).Additive] in
lemma joinNormalized
    (ar : letI := P.derived; ∀ A : Ho.{u}, (tensorRight A).Additive)
    (al : letI := P.derived; ∀ A : Ho.{u}, (tensorLeft A).Additive)
    {A B : Ho.{u}} {p q : ℕ} (f : A ⟶ vertices P E p) (g : B ⟶ vertices P E q)
    (hf : ∀ i : Fin p, f ≫ collapseAt P E R p i = 0)
    (hg : ∀ i : Fin q, g ≫ collapseAt P E R q i = 0) :
    letI := P.derived
    ∀ i : Fin (p+q), (f ⊗ₘ g) ≫ concatenate P E R p q ≫ collapseAt P E R (p+q) i = 0 := by
  let := P.derived
  have gen (n : ℕ) (h : p+q = n) (i : Fin n) :
      (f ⊗ₘ g) ≫ joinAt P E R p q n h ≫ collapseAt P E R n i = 0 := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      rw [collapseAt]
      rcases joinFold P E R p q n h i with ⟨j,u,w⟩ | ⟨j,v,w⟩
      · rw [w,MonoidalCategory.tensorHom_def',Category.assoc,← comp_whiskerRight_assoc,hf]
        rw [show (0 : A ⟶ vertices P E (p-1)) ▷ vertices P E q = 0 from (tensorRight _).map_zero _ _,zero_comp,comp_zero]
      · rw [w,MonoidalCategory.tensorHom_def,Category.assoc,← whiskerLeft_comp_assoc,hg]
        rw [show vertices P E p ◁ (0 : B ⟶ vertices P E (q-1)) = 0 from (tensorLeft _).map_zero _ _,zero_comp,comp_zero]
  simpa only [joinAt,eqToHom_refl,Category.comp_id] using gen (p+q) rfl
end

open Multiplication in
theorem normalizedConcatenation {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
    (I : Identification V) (J : Degrees P) : letI := P.derived
    ∀ (p q : ℕ) (n l : ℤ) x y (f : J.S (p-n) ⟶ vertices P E p)
      (g : J.S (q-l) ⟶ vertices P E q),
      (I.iso p n x).val = (homotopy _).map (f ≫ attach F p) (J.a _) →
      (I.iso q l y).val = (homotopy _).map (g ≫ attach F q) (J.a _) →
      ∃! z, (I.iso (p+q) (n+l) z).val =
        Products.sign ((p-n)*q) ((homotopy _).map
          ((J.split (p-n) (q-l) ((p+q:ℕ)-(n+l):ℤ) (by omega)).hom ≫
           (f ⊗ₘ g) ≫ concatenate P E R p q ≫ attach F (p+q)) (J.a _)) := by
  let := P.derived
  let := P.braiding
  intro p q n l x y f g hx hy
  obtain ⟨pre,S,e,he,ar,al,_⟩ := algebraCore.{u} P
  let := pre
  let := piAdd S e he
  have hf := (normalizedOnSphere F (J.universal _) f).mp (hx ▸ (I.iso p n x).property)
  have hg := (normalizedOnSphere F (J.universal _) g).mp (hy ▸ (I.iso q l y).property)
  let m : ℤ := ((p+q:ℕ)-(n+l):ℤ)
  let u := (J.split (p-n) (q-l) m (by unfold m; omega)).hom
  have h := (normalizedOnSphere F (J.universal m)
    (u ≫ (f ⊗ₘ g) ≫ concatenate P E R p q)).mpr (by
      intro i
      rw [Category.assoc,Category.assoc,joinNormalized ar al f g hf hg,comp_zero])
  rw [Category.assoc,Category.assoc] at h
  let b := Products.sign ((p-n)*q) ((homotopy m).map
    (u ≫ (f ⊗ₘ g) ≫ concatenate P E R p q ≫ attach F (p+q)) (J.a m))
  have hb : b ∈ normalized P E R F.U (p+q) m := by
    unfold b Products.sign
    split
    · exact h
    · exact (normalized P E R F.U (p+q) m).neg_mem h
  let v := I.iso (p+q) (n+l)
  refine ⟨v.symm ⟨b,hb⟩,?_,?_⟩
  · exact congrArg Subtype.val (v.apply_symm_apply ⟨b,hb⟩)
  · intro z hz
    exact v.injective ((Subtype.ext hz).trans (v.apply_symm_apply ⟨b,hb⟩).symm)

namespace WordProduct
open Multiplication Products Couples

lemma liftBilinear {A B C T : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup T] (i : C →+ T) (hi : Function.Injective i)
    (f : A → B → C) (g : A → B → T) (e : ∀ x y, i (f x y) = g x y)
    (l : ∀ x z y, g (x+z) y = g x y + g z y)
    (r : ∀ x y z, g x (y+z) = g x y + g x z) :
    ∃ μ : A →+ B →+ C, ∀ x y, i (μ x y) = g x y := by
  let b := fun x => AddMonoidHom.mk' (f x) (by
    intro y z
    apply hi
    rw [map_add,e,e,e,r])
  refine ⟨AddMonoidHom.mk' b ?_, e⟩
  intro x z
  ext y
  apply hi
  change i (f (x+z) y) = i (f x y + f z y)
  rw [map_add,e,e,e,l]

lemma signAdd {A : Type u} [AddCommGroup A] (t : ℤ) (x y : A) :
    sign t (x+y) = sign t x + sign t y := by
  unfold sign
  split <;> simp [add_comm]

def extend {C : Couple.{u}}
    (f : ∀ (p q : ℕ) (n l : ℤ), C.E p n →+ C.E q l →+ C.E (p+q:ℕ) (n+l)) :
    Layers C C C := by
  intro p q n l a b ha hb
  subst b
  cases p with
  | negSucc => exact 0
  | ofNat p =>
    cases q with
    | negSucc => exact 0
    | ofNat q =>
      have e : a = ((p+q:ℕ):ℤ) := ha.trans (Nat.cast_add p q).symm
      subst a
      exact f p q n l

lemma extend_apply {C : Couple.{u}}
    (f : ∀ (p q : ℕ) (n l : ℤ), C.E p n →+ C.E q l →+ C.E (p+q:ℕ) (n+l))
    (p q : ℕ) (n l : ℤ) :
    extend f p q n l (p+q:ℕ) (n+l) (by omega) rfl = f p q n l := rfl

lemma pageZero {C : Couple.{u}} (S : Sequence C) (M : Layers C C C)
    (e : ∀ p n, C.E p n ≃+ (S.page 0 p n).G)
    (he : ∀ p n x hx, e p n x = (S.page 0 p n).cls x hx) :
    Nonempty (Product S S S M 0) := by
  let b := fun p q n l a c ha hc x =>
    (e a c).toAddMonoidHom.comp
      ((M p q n l a c ha hc ((e p n).symm x)).comp (e q l).symm.toAddMonoidHom)
  have hb : ∀ p q n l a c ha hc x y, b p q n l a c ha hc (x+y) =
      b p q n l a c ha hc x + b p q n l a c ha hc y := by
    intros
    ext
    simp [b]
  refine ⟨⟨fun p q n l a c ha hc => AddMonoidHom.mk' _ (hb p q n l a c ha hc),?_⟩⟩
  intro p q n l a c ha hc x y hx hy
  refine ⟨(S.initial _ _ _).1,?_⟩
  rw [← he,← he,← he]
  change e a c (M p q n l a c ha hc ((e p n).symm (e p n x)) ((e q l).symm (e q l y))) = _
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]


variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
  (I : Identification V) (J : Degrees P)

def coord (p : ℕ) (n : ℤ) : V.cpl.E p n →+ group (cobarObject P E F.U p) (p-n) :=
  (normalized P E R F.U p (p-n)).subtype.comp (I.iso p n).toAddMonoidHom

lemma coord_inj (p : ℕ) (n : ℤ) : Function.Injective (coord I p n) :=
  fun _ _ h => (I.iso p n).injective (Subtype.ext h)

lemma piece (p q : ℕ) (n l : ℤ) : ∃ μ, Formula I J p q n l μ := by
  let := P.derived
  let := attachIso F p
  let := attachIso F q
  let m := ((p+q:ℕ)-(n+l):ℤ)
  let s := (J.split (p-n) (q-l) m (by unfold m; omega)).hom
  let a := ((inv (attach F p)) ⊗ₘ (inv (attach F q))) ≫
    concatenate P E R p q ≫ attach F (p+q)
  obtain ⟨b,hb⟩ := Tower.smashPairings P (J.universal (p-n)) (J.universal (q-l)) a
    ((homotopy m).map s (J.a m))
  let z := fun x y => sign ((p-n)*q) (b (coord I p n x) (coord I q l y))
  have eval : ∀ x y (f : J.S (p-n) ⟶ vertices P E p) (g : J.S (q-l) ⟶ vertices P E q),
      (I.iso p n x).val = (homotopy _).map (f ≫ attach F p) (J.a _) →
      (I.iso q l y).val = (homotopy _).map (g ≫ attach F q) (J.a _) →
      z x y = sign ((p-n)*q) ((homotopy m).map
        (s ≫ (f ⊗ₘ g) ≫ concatenate P E R p q ≫ attach F (p+q)) (J.a m)) := by
    intro x y f g hx hy
    change coord I p n x = _ at hx
    change coord I q l y = _ at hy
    unfold z
    erw [hx,hy,hb,← ConcreteCategory.comp_apply,← Functor.map_comp]
    unfold a
    erw [MonoidalCategory.tensorHom_comp_tensorHom_assoc,Category.assoc,Category.assoc,
      IsIso.hom_inv_id,IsIso.hom_inv_id,Category.comp_id,Category.comp_id]
  have into : ∀ x y, ∃ w, coord I (p+q) (n+l) w = z x y := by
    intro x y
    obtain ⟨f,hf,_⟩ := wordRepresentative F I J p n x
    obtain ⟨g,hg,_⟩ := wordRepresentative F I J q l y
    obtain ⟨w,hw,_⟩ := normalizedConcatenation I J p q n l x y f g hf hg
    exact ⟨w,hw.trans (eval x y f g hf hg).symm⟩
  choose w hw using into
  obtain ⟨μ,hμ⟩ := liftBilinear _ (coord_inj I (p+q) (n+l)) w z hw
    (by intros; simp only [z,map_add,AddMonoidHom.add_apply,signAdd])
    (by intros; simp only [z,map_add,signAdd])
  exact ⟨μ, fun x y f g hx hy => (hμ x y).trans (eval x y f g hx hy)⟩

open private initial from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Tower

theorem firstPage : ∃ M, Realizes I J M ∧ Nonempty (Product V.pages V.pages V.pages M 0) := by
  choose f hf using piece I J
  refine ⟨extend f,?_,pageZero V.pages _ (initial V.pages) (fun _ _ _ _ => rfl)⟩
  intro p q n l
  rw [extend_apply]
  exact hf p q n l

end WordProduct
end IndexGeometry.TOP05.Cobar
