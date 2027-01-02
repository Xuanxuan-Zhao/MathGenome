import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomWords
noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open JointTopology.Bundles
open scoped DirectSum OnePoint Classical
namespace IndexGeometry.TOP05.OrientedThomWords
open ThomSpectra ThomLevels OrthogonalSpec ThomHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided]

open OrientedBasisSpec
variable {B : Presentation} {G : Grading} {E : H}
open BraidedCategory OrientedThomWordsSpec
section
variable {X Y : H}

lemma unitComm (f g : 𝟙_ H ⟶ 𝟙_ H) : f ≫ g = g ≫ f := by
  apply (cancel_epi (ρ_ (𝟙_ H)).hom).1
  have h := whisker_exchange f g
  have t := congrArg (fun k => k ≫ (ρ_ (𝟙_ H)).hom) h.symm
  rw [Category.assoc, Category.assoc, ← unitors_equal, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, rightUnitor_naturality, ← unitors_equal, leftUnitor_naturality_assoc] at t
  rwa [unitors_equal] at t

lemma endComm (e : X ⊗ Y ≅ 𝟙_ H) (f g : X ⟶ X) : f ≫ g = g ≫ f := by
  have h := unitComm (e.inv ≫ f ▷ Y ≫ e.hom) (e.inv ≫ g ▷ Y ≫ e.hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi] at h
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at h
  let u := (β_ Y X) ≪≫ e
  have hh := congrArg (fun k => k ▷ X ≫ (α_ X Y X).hom ≫ X ◁ u.hom ≫ (ρ_ X).hom) h
  simpa only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality, rightUnitor_naturality_assoc, cancel_epi] using hh

/-- The two adjacent swaps on a triple are conjugate, hence equal since the
triple is invertible. Their composite is the identity by symmetry. -/
lemma doubleSwap (e : ((X ⊗ X) ⊗ X) ⊗ Y ≅ 𝟙_ H) :
    (β_ (X ⊗ X) X).hom = (α_ X X X).hom := by
  have h := endComm e ((β_ X X).hom ▷ X)
    ((β_ (X ⊗ X) X).hom ≫ (α_ X X X).inv)
  rw [braiding_naturality_left_assoc, Category.assoc, cancel_epi] at h
  rw [braiding_tensor_left_hom, reassoc_of% h,
    ← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id]
end

def Swaps (G : Grading) (i j : ℤ) : Prop :=
  (G.add i j).hom ≫ (β_ (G.S i) (G.S j)).hom =
    eqToHom (congrArg G.S (add_comm i j)) ≫ (G.add j i).hom

lemma swapsTwo (G : Grading) : Swaps G (1+1) 1 := by
  let e := (G.add (1+1) 1) ≪≫ whiskerRightIso (G.add 1 1) (G.S 1)
  let u := (whiskerRightIso e.symm (G.S (-3))) ≪≫ (G.add 3 (-3)).symm ≪≫ G.zero
  unfold Swaps
  apply (cancel_mono (G.S 1 ◁ (G.add 1 1).hom)).1
  rw [Category.assoc, ← braiding_naturality_left, doubleSwap u, Category.assoc, G.assoc]

@[reassoc] lemma shiftL (G : Grading) {a b : ℤ} (h : a = b) (c : ℤ) :
    (G.add a c).hom ≫ eqToHom (congrArg G.S h) ▷ G.S c =
    eqToHom (congrArg G.S (congrArg (· + c) h)) ≫ (G.add b c).hom := by
  subst b; simp

@[reassoc] lemma shiftR (G : Grading) {a b : ℤ} (h : a = b) (c : ℤ) :
    (G.add c a).hom ≫ G.S c ◁ eqToHom (congrArg G.S h) =
    eqToHom (congrArg G.S (congrArg (c + ·) h)) ≫ (G.add c b).hom := by
  subst b; simp

@[reassoc] lemma revAssoc (G : Grading) (i j k : ℤ) :
    (G.add i (j+k)).hom ≫ G.S i ◁ (G.add j k).hom ≫ (α_ _ _ _).inv =
    eqToHom (congrArg G.S (add_assoc i j k).symm) ≫
      (G.add (i+j) k).hom ≫ (G.add i j).hom ▷ G.S k := by
  apply (cancel_mono (α_ _ _ _).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, G.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma Swaps.add {i j k : ℤ} (a : Swaps G i k) (b : Swaps G j k) : Swaps G (i+j) k := by
  unfold Swaps at *
  apply (cancel_mono (G.S k ◁ (G.add i j).hom)).1
  rw [Category.assoc, ← braiding_naturality_left, braiding_tensor_left_hom,
    reassoc_of% (G.assoc i j k), ← whiskerLeft_comp_assoc, b, whiskerLeft_comp_assoc,
    shiftR_assoc G (add_comm j k), revAssoc_assoc, ← comp_whiskerRight_assoc, a, comp_whiskerRight_assoc,
    shiftL_assoc G (add_comm i k), G.assoc]
  simp only [Category.assoc, eqToHom_trans_assoc]

lemma Swaps.symm {i j : ℤ} (a : Swaps G i j) : Swaps G j i := by
  unfold Swaps at *
  apply (cancel_epi (eqToHom (congrArg G.S (add_comm i j)))).1
  rw [← Category.assoc, ← a, Category.assoc, SymmetricCategory.symmetry]
  simp

lemma swapsZero (G : Grading) (i : ℤ) : Swaps G 0 i := by
  unfold Swaps
  apply (cancel_mono (G.S i ◁ G.zero.hom ≫ (ρ_ _).hom)).1
  rw [Category.assoc, ← braiding_naturality_left_assoc, braiding_rightUnitor,
    G.left, Category.assoc, G.right, eqToHom_trans]

lemma evenSwap (G : Grading) (n : ℕ) (i : ℕ) : Swaps G (d n) i := by
  have t : Swaps G 2 1 := swapsTwo G
  have p (m : ℕ) : Swaps G m 2 := by
    induction m with
    | zero => simpa using swapsZero G 2
    | succ m ih => rw [Nat.cast_succ]; exact ih.add t.symm
  induction n with
  | zero => simpa [d] using swapsZero G i
  | succ n ih =>
    rw [show d (n+1) = d n + 2 by unfold d; omega]
    exact ih.add (p i).symm

/-- An even homogeneous class with its degree. Addition here represents
multiplication of classes, so the degree projection is additive. -/
structure Element (G : Grading) (A : H) where
  idx : ℤ
  even : ∃ n, idx = d n
  val : G.S idx ⟶ A

namespace Element
variable {A : H}
lemma equal {x y : Element G A} (h : x.idx = y.idx)
    (e : x.val = eqToHom (congrArg G.S h) ≫ y.val) : x = y := by
  cases x; cases y; dsimp at h; subst_vars; simpa using e

variable [MonObj A]
open scoped MonObj
instance : Zero (Element G A) := ⟨⟨0, ⟨0, by simp [d]⟩, G.zero.hom ≫ η⟩⟩
instance : Add (Element G A) where
  add x y := ⟨x.idx + y.idx, by
    obtain ⟨n,h⟩ := x.even
    obtain ⟨m,k⟩ := y.even
    exact ⟨n+m, by simp [h,k,d,mul_add]⟩,
    (G.add _ _).hom ≫ (x.val ⊗ₘ y.val) ≫ μ⟩

lemma assoc (x y z : Element G A) : x+y+z = x+(y+z) := by
  apply equal (add_assoc x.idx y.idx z.idx)
  dsimp only [HAdd.hAdd, Add.add]
  rw [← whiskerRight_comp_tensorHom_assoc, ← tensorHom_comp_whiskerRight_assoc,
    ← whiskerLeft_comp_tensorHom_assoc, ← tensorHom_comp_whiskerLeft_assoc,
    MonObj.mul_assoc, associator_naturality_assoc]
  erw [reassoc_of% (G.assoc x.idx y.idx z.idx)]
  rfl

lemma left (x : Element G A) : 0+x = x := by
  apply equal (zero_add x.idx)
  dsimp only [HAdd.hAdd, Add.add, OfNat.ofNat, Zero.zero]
  rw [← whiskerRight_comp_tensorHom_assoc, tensorHom_def', Category.assoc,
    MonObj.one_mul, leftUnitor_naturality, ← G.left]
  simp only [Category.assoc]
  rfl

lemma right (x : Element G A) : x+0 = x := by
  apply equal (add_zero x.idx)
  dsimp only [HAdd.hAdd, Add.add, OfNat.ofNat, Zero.zero]
  rw [← whiskerLeft_comp_tensorHom_assoc, tensorHom_def, Category.assoc,
    MonObj.mul_one, rightUnitor_naturality, ← G.right]
  simp only [Category.assoc]
  rfl

variable [IsCommMonObj A]
lemma comm (x y : Element G A) : x+y = y+x := by
  have s : Swaps G x.idx y.idx := by
    obtain ⟨n,h⟩ := x.even
    obtain ⟨m,k⟩ := y.even
    rw [h,k,show d m = ((2*m : ℕ) : ℤ) by simp [d]]
    exact evenSwap G n _
  unfold Swaps at s
  apply equal (add_comm x.idx y.idx)
  dsimp only [HAdd.hAdd, Add.add]
  rw [← IsCommMonObj.mul_comm A, braiding_naturality_assoc, reassoc_of% s,
    IsCommMonObj.mul_comm]

instance : AddCommMonoid (Element G A) where
  add_assoc := assoc
  zero_add := left
  add_zero := right
  add_comm := comm
  nsmul := nsmulRec
end Element

def degreeHom : Exp →+ ℤ where
  toFun := degree
  map_zero' := by simp [degree, d, weight]
  map_add' a b := by
    unfold degree weight
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp [mul_add])]
    simp [d,mul_add]

namespace Element
variable {A : H}
def pack {i : ℤ} (h : ∃ n, i = d n) (x : pi G A i) : Element G A :=
  ⟨i,h,G.rep i A x⟩

lemma unpack (x : Element G A) (i : ℤ) (hi : ∃ n, i = d n) (e : x.idx = i) :
    ∃ v : pi G A i, pack (G := G) hi v = x := by
  subst i
  exact ⟨(G.rep _ _).symm x.val, equal rfl (by simp [pack])⟩

lemma same {i j : ℤ} {hi : ∃ n, i = d n} {hj : ∃ n, j = d n}
    {x : pi G A i} {y : pi G A j} (e : pack (G := G) hi x = pack (G := G) hj y) :
    HEq x y := by
  have h : i = j := congrArg idx e
  subst j
  apply heq_of_eq
  apply (G.rep _ _).injective
  simpa [pack] using e

lemma formula {x y : Element G A} (e : x = y) (h : x.idx = y.idx) :
    x.val = eqToHom (congrArg G.S h) ≫ y.val := by
  subst y; simp

variable [MonObj A] [IsCommMonObj A]
def indexHom : Element G A →+ ℤ where
  toFun := idx
  map_zero' := rfl
  map_add' _ _ := rfl

lemma lift (g : ∀ j : ℕ, pi G A (d (j+1))) :
    ∃ f : Exp →+ Element G A, (∀ a, (f a).idx = degree a) ∧
      ∀ j, f (Finsupp.single j 1) = pack (G := G) ⟨j+1,rfl⟩ (g j) := by
  let v := fun j => pack (G := G) (A := A) (i := d (j+1)) ⟨j+1,rfl⟩ (g j)
  let f : Exp →+ Element G A := Finsupp.liftAddHom fun j => multiplesHom _ (v j)
  have hf (j) : f (Finsupp.single j 1) = v j := by simp [f]
  refine ⟨f, ?_, hf⟩
  have h : indexHom.comp f = degreeHom := by
    apply Finsupp.addHom_ext'
    intro j
    apply AddMonoidHom.ext_nat
    change (f (Finsupp.single j 1)).idx = degree (Finsupp.single j 1)
    rw [hf]
    change d (j+1) = _
    simp [degree, weight]
  exact fun a => DFunLike.congr_fun h a
end Element

end

open OrientedBasisSpec
theorem exists_words : OrientedThomWordsSpec.existence := by
  intro _ _ _ _ _ _ _ B G W _ _ E r hr g
  let : MonObj E := r
  let : IsCommMonObj E := ⟨hr⟩
  let : MonObj W.M := W.m
  let : IsCommMonObj W.M := ⟨W.comm⟩
  obtain ⟨f,hf,hs⟩ := Element.lift (G := G) (A := E ⊗ W.M) g
  choose z hz using fun a => Element.unpack (f a) (degree a) ⟨weight a,rfl⟩ (hf a)
  refine ⟨z, ?_, fun j => Element.same ((hz _).trans (hs j)), ?_⟩
  · exact Element.formula ((hz 0).trans (map_zero f)) (map_zero degreeHom)
  · intro a c
    have h := (hz (a+c)).trans (map_add f a c)
    rw [← hz a, ← hz c] at h
    refine ⟨map_add degreeHom a c, ?_⟩
    exact Element.formula h (map_add degreeHom a c)

end IndexGeometry.TOP05.OrientedThomWords
