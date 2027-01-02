import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarChainPage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarCore

noncomputable section
open CategoryTheory MonoidalCategory
universe u
namespace IndexGeometry.TOP05.CobarChainPage
open TheoriesSpec AdamsSpec TowerSpec CobarSpec Multiplication Products Cobar
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open BraidedCategory Preadditive CobarWindowSpec Tower.Completed
section
variable {P : Presentation.{u}} {T : Ho.{u}} (S : ℕ → Ho.{u})
  (e : ∀ n, smash P T (S n) ≅ S (n+1))

def pack (r : ℕ) (A : Ho.{u}) : smash P (smash P A T) (S r) ≅ smash P A (S (r+1)) :=
  letI := P.derived
  (α_ A T (S r)) ≪≫ (tensorLeft A).mapIso (e r)
end
section
variable {P : Presentation.{u}} (J : Degrees P)

def shifts (n : ℕ) := J.S n
def nextShift (n : ℕ) : smash P (J.S 1) (shifts J n) ≅ shifts J (n+1) :=
  (J.split 1 n (n+1:ℕ) (by omega)).symm

lemma invertible (n : ℕ) : letI := P.derived
    (tensorRight (shifts J n)).IsEquivalence := by
  let := P.derived
  let pair (j k : ℤ) (h : 0 = j+k) : tensorRight (J.S j) ⋙ tensorRight (J.S k) ≅ 𝟭 Ho.{u} :=
    (tensorRightTensor _ _).symm ≪≫ (curriedTensor Ho.{u}).flip.mapIso
      ((J.split j k 0 h).symm ≪≫ J.zero) ≪≫ rightUnitorNatIso Ho.{u}
  let eqv := CategoryTheory.Equivalence.mk (tensorRight (J.S n)) (tensorRight (J.S (-n)))
    (pair _ _ (by omega)).symm (pair _ _ (by omega))
  exact eqv.isEquivalence_functor

def shiftIso (p r : ℕ) (A B : Ho.{u}) :
    smash P (smash P A (shifts J p)) (smash P B (shifts J r)) ≅
      smash P (smash P A B) (shifts J (p+r)) := by
  letI := P.derived
  letI := P.braiding
  exact Iso.trans
    (show (A ⊗ shifts J p) ⊗ B ⊗ shifts J r ≅ (A ⊗ B) ⊗ shifts J p ⊗ shifts J r from
      ⟨tensorμ _ _ _ _,tensorδ _ _ _ _,tensorμ_tensorδ _ _ _ _,tensorδ_tensorμ _ _ _ _⟩)
    ((tensorLeft (A ⊗ B)).mapIso (J.split p r (p+r:ℕ) (by omega)).symm)
@[reassoc] lemma three (i j k m t d : ℤ) (hm : m = i+j) (ht : t = j+k)
    (hd : d = i+j+k) :
    letI := P.derived
    (J.split m k d (by omega)).hom ≫ (J.split i j m hm).hom ▷ J.S k ≫
        (α_ (J.S i) (J.S j) (J.S k)).hom =
    (J.split i t d (by omega)).hom ≫ J.S i ◁ (J.split j k t ht).hom := by
  subst m t d
  exact J.assoc i j k

variable [Preadditive Ho.{u}]
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
  (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
  (sgn : letI := P.derived; letI := P.braiding
    ∀ i j, (J.split i j (i+j) rfl).hom ≫ (β_ (J.S i) (J.S j)).hom =
      sign (i*j) (J.split j i (i+j) (by omega)).hom)

include al ar sgn in
lemma shuffle (a b c d i j k l m : ℤ) (hi : i = a+b) (hj : j = c+d)
    (hk : k = a+c) (hl : l = b+d) (hm : m = i+j) :
    letI := P.derived
    letI := P.braiding
    (J.split i j m hm).hom ≫ ((J.split a b i hi).hom ⊗ₘ (J.split c d j hj).hom) ≫
      tensorμ (J.S a) (J.S b) (J.S c) (J.S d) =
    sign (b*c) ((J.split k l m (by omega)).hom ≫ ((J.split a c k hk).hom ⊗ₘ (J.split b d l hl).hom)) := by
  let := P.derived
  let := P.braiding
  erw [tensorμ,MonoidalCategory.tensorHom_def,Category.assoc,associator_naturality_right_assoc,
    three_assoc J a b j i (b+j) m hi rfl (by omega),
    ← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,← three J b c d (b+c) j (b+j) rfl hj (by omega)]
  erw [Category.assoc (J.split (b+c) d _ _).hom,Category.assoc ((J.split b c _ _).hom ▷ _),Iso.hom_inv_id,Category.comp_id,← whiskerLeft_comp_assoc,Category.assoc (J.split (b+c) d _ _).hom,← comp_whiskerRight,sgn]
  have ml {A B : Ho.{u}} (f : A ⟶ B) : J.S a ◁ (-f) = -(J.S a ◁ f) :=
    (tensorLeft (J.S a)).map_neg
  have mr {A B : Ho.{u}} (f : A ⟶ B) : (-f) ▷ J.S d = -(f ▷ J.S d) :=
    (tensorRight (J.S d)).map_neg
  unfold sign
  split
  rotate_left
  erw [mr,comp_neg,ml,neg_comp,comp_neg,neg_inj]
  all_goals
    erw [← whiskerLeft_comp_assoc,Category.assoc (J.split (b+c) d _ _).hom,
      three J c b d (b+c) l (b+j) (by omega) hl (by omega),whiskerLeft_comp,Category.assoc,
      ← three_assoc J a c l k (b+j) m hk (by omega) (by omega),← associator_naturality_right_assoc,
      Iso.hom_inv_id,Category.comp_id,MonoidalCategory.tensorHom_def]
    rfl

def raise (p : ℕ) (n : ℤ) {A : Ho.{u}} (f : J.S (-n) ⟶ A) :
    J.S (p-n) ⟶ smash P A (shifts J p) :=
  (J.split (-n) p (p-n) (by omega)).hom ≫ right P f (shifts J p)

omit [Preadditive Ho.{u}] in
lemma raise_inj (p : ℕ) (n : ℤ) {A : Ho.{u}} :
    Function.Injective (raise J p n (A := A)) := by
  let := P.derived
  let := invertible J p
  intro f g h
  apply (tensorRight (shifts J p)).map_injective
  exact (cancel_epi (J.split (-n) p (p-n) (by omega)).hom).mp h

omit [Preadditive Ho.{u}] in
lemma raise_nat {A B : Ho.{u}} (p : ℕ) (n : ℤ) (f : J.S (-n) ⟶ A) (g : A ⟶ B) :
    raise J p n (f ≫ g) = raise J p n f ≫ right P g (shifts J p) := by
  rw [raise,raise,Category.assoc,rcomp]

include al ar sgn in
lemma raise_pair (p r : ℕ) (n l : ℤ) {A B : Ho.{u}} (f : J.S (-n) ⟶ A)
    (g : J.S (-l) ⟶ B) :
    letI := P.derived
    (J.split (p-n) (r-l) ((p+r:ℕ)-(n+l)) (by omega)).hom ≫
      (raise J p n f ⊗ₘ raise J r l g) ≫ (shiftIso J p r A B).hom =
    sign ((p:ℤ)*(-l)) (raise J (p+r) (n+l)
      ((J.split (-n) (-l) (-(n+l)) (by omega)).hom ≫ (f ⊗ₘ g))) := by
  let := P.derived
  let := P.braiding
  have w := shuffle J al ar sgn (-n) p (-l) r (p-n) (r-l) (-(n+l)) (p+r:ℕ)
    ((p+r:ℕ)-(n+l)) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold raise shiftIso
  dsimp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
  unfold right shifts
  erw [← tensorHom_comp_tensorHom,Category.assoc,← tensorHom_id f,← tensorHom_id g,
    tensorμ_natural_assoc,id_tensorHom_id,tensorHom_id,← Category.assoc _ (tensorμ _ _ _ _),
    ← Category.assoc,w]
  have H {A B D : Ho.{u}} (i : ℤ) (a : A ⟶ B) (b : B ⟶ D) :
      sign i a ≫ b = sign i (a ≫ b) := by unfold sign; split <;> simp
  erw [H,Category.assoc,← tensorHom_id (f ⊗ₘ g),tensorHom_comp_tensorHom_assoc,
    Category.comp_id,show (tensorLeft (A ⊗ B)).map (J.split p r (p+r:ℕ) (by omega)).inv =
      𝟙 (A ⊗ B) ⊗ₘ (J.split p r (p+r:ℕ) (by omega)).inv from (id_tensorHom _ _).symm,
    tensorHom_comp_tensorHom,Category.comp_id,Iso.hom_inv_id,tensorHom_id]
omit [Preadditive Ho.{u}] in
lemma signAdd {G : Type*} [AddCommGroup G] (i j : ℤ) (x : G) :
    sign i (sign j x) = sign (i+j) x := by
  unfold sign
  simp only [Int.even_add]
  by_cases h : Even i <;> by_cases k : Even j <;> simp [h,k]

lemma postSign {A B Z : Ho.{u}} (i : ℤ) (f : A ⟶ B) (g : B ⟶ Z) :
    sign i f ≫ g = sign i (f ≫ g) := by unfold sign; split <;> simp

lemma preSign {A B Z : Ho.{u}} (i : ℤ) (f : A ⟶ B) (g : B ⟶ Z) :
    f ≫ sign i g = sign i (f ≫ g) := by unfold sign; split <;> simp

omit [Preadditive Ho.{u}] in
lemma sign_inj {G : Type*} [AddCommGroup G] (i : ℤ) : Function.Injective (sign i (G := G)) := by
  intro x y
  unfold sign
  split <;> simp

include al ar in
lemma tensorSign {A B U V : Ho.{u}} (i j : ℤ) (f : A ⟶ U) (g : B ⟶ V) :
    letI := P.derived
    sign i f ⊗ₘ sign j g = sign i (sign j (f ⊗ₘ g)) := by
  let := P.derived
  have l : sign i f ▷ B = sign i (f ▷ B) := by
    unfold sign
    split
    · rfl
    · exact (tensorRight B).map_neg
  have r : U ◁ sign j g = sign j (U ◁ g) := by
    unfold sign
    split
    · rfl
    · exact (tensorLeft U).map_neg
  rw [MonoidalCategory.tensorHom_def,l,r,postSign,preSign,MonoidalCategory.tensorHom_def]
end
section
variable {P : Presentation.{u}} (J : Degrees P)

def liftTest (r : ℕ) (t j : ℤ) (h : t = j+r) {A : Ho.{u}} (f : J.S j ⟶ A) :
    J.S t ⟶ smash P A (shifts J r) :=
  (J.split j r t h).hom ≫ right P f (shifts J r)

lemma liftTest_nat (r : ℕ) (t j : ℤ) (h : t = j+r) {A B : Ho.{u}}
    (f : J.S j ⟶ A) (g : A ⟶ B) :
    liftTest J r t j h f ≫ right P g (shifts J r) = liftTest J r t j h (f ≫ g) := by
  rw [liftTest,Category.assoc,rcomp,liftTest]

lemma liftTest_one (r : ℕ) (t j l : ℤ) (h : t = l+r) (a : l = j+1)
    {A : Ho.{u}} (g : J.S j ⟶ A) :
    liftTest J r t l h ((J.split j 1 l a).hom ≫ right P g (J.S 1)) ≫
      (pack (shifts J) (nextShift J) r A).hom =
      liftTest J (r+1) t j (by omega) g := by
  let := P.derived
  change ((J.split l r t h).hom ≫ ((J.split j 1 l a).hom ≫ g ▷ J.S 1) ▷ J.S r) ≫
    (α_ A (J.S 1) (J.S r)).hom ≫ A ◁ (J.split 1 r (r+1:ℕ) (by omega)).inv =
    (J.split j (r+1:ℕ) t (by omega)).hom ≫ g ▷ J.S (r+1:ℕ)
  erw [comp_whiskerRight,Category.assoc,Category.assoc,associator_naturality_left_assoc,
    three_assoc J j 1 r l (r+1:ℕ) t a (by omega) (by omega),
    ← whisker_exchange,← whiskerLeft_comp_assoc,Iso.hom_inv_id,whiskerLeft_id,Category.id_comp]

variable [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive]
    {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R} {D : Resolution F F.U}
    {V : Data D} (W : Boundaries V (J.S 1))
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

def Oriented : Prop :=
  ∀ (l j : ℤ) (h : l = j+1) (A : Ho.{u}) (f : J.S j ⟶ A),
    (W.down l j h).e A ((homotopy l).map
      (sign j ((J.split j 1 l h).hom ≫ right P f (J.S 1))) (J.a l)) =
      (homotopy j).map f (J.a j)

include ar in
omit [∀ i : ℤ, (homotopy.{u} i).Additive] in
lemma liftSign (r : ℕ) (t j : ℤ) (h : t = j+r) {A : Ho.{u}}
    (a : ℤ) (f : J.S j ⟶ A) :
    liftTest J r t j h (sign a f) = sign a (liftTest J r t j h f) := by
  let := P.derived
  unfold sign
  split
  · rfl
  · have b : right P (-f) (shifts J r) = -right P f (shifts J r) :=
      (tensorRight (shifts J r)).map_neg
    rw [liftTest,liftTest,b,comp_neg]
end
section
variable {P : Presentation.{u}} [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive]
    {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R} {D : Resolution F F.U}
    {V : Data D} (S : SphereSystem P) (W : Boundaries V (S.S 1))

lemma orientation (hw : W.down = lowerShift S.cal) : Oriented (degrees S) W := by
  intro l j h A f
  subst l
  let := P.derived
  let := P.braiding
  have eq : (homotopy (j+1)).map (sign j (S.split j 1 (j+1) rfl).hom) (S.a (j+1)) =
      (homotopy (j+1)).map (β_ (S.S 1) (S.S j)).hom ((S.cal.shift j).hom.app _ (S.a j)) := by
    rw [S.interchange]
    unfold sign
    split <;> simp
  have a : (W.down (j+1) j rfl).e _ ((homotopy (j+1)).map
      (sign j (S.split j 1 (j+1) rfl).hom) (S.a (j+1))) = S.a j := by
    rw [eq,hw]
    change (S.cal.shift j).inv.app _ ((homotopy (j+1)).map (β_ (S.S j) (S.S 1)).hom
      ((homotopy (j+1)).map (β_ (S.S 1) (S.S j)).hom _)) = _
    erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp_assoc,SymmetricCategory.symmetry,
      CategoryTheory.Functor.map_id,Category.id_comp,← ConcreteCategory.comp_apply,
      Iso.hom_inv_id_app,ConcreteCategory.id_apply]
  change (W.down (j+1) j rfl).e A ((homotopy (j+1)).map
    (sign j ((S.split j 1 (j+1) rfl).hom ≫ right P f (S.S 1))) (S.a (j+1))) = _
  erw [← postSign,Functor.map_comp,ConcreteCategory.comp_apply,(W.down _ _ rfl).natural f,a]
  rfl
def evaluation (j : ℤ) (X : Ho.{u}) : (S.S j ⟶ X) ≃+ group X j :=
  AddEquiv.ofBijective
    (show (S.S j ⟶ X) →+ group X j from
      ⟨⟨fun f => (homotopy j).map f (S.a j), by rw [Functor.map_zero]; rfl⟩,
        fun f g => by dsimp only; rw [Functor.map_add]; rfl⟩)
    (S.universal j X)

open Couples
variable (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

def encode (F : Fiber P R) (p : ℕ) (n t : ℤ) (h : t = -n+p)
    (x : group (layer F F.U p) (-n)) : S.S t ⟶ A S F p :=
  liftTest (degrees S) p t (-n) h ((evaluation S _ _).symm x)

lemma encode_inj (F : Fiber P R) (p : ℕ) (n t : ℤ) (h : t = -n+p) :
    Function.Injective (encode S F p n t h) := by
  have ht : t = p-n := by omega
  subst ht
  intro x y e
  exact (evaluation S _ _).symm.injective (raise_inj (degrees S) p n e)

include ar in
lemma encode_sum (F : Fiber P R) (p : ℕ) (n t : ℤ) (h : t = -n+p)
    (i : ℤ) (x y : group (layer F F.U p) (-n)) :
    encode S F p n t h (x + sign i y) =
      encode S F p n t h x + sign i (encode S F p n t h y) := by
  let := P.derived
  have a {B C : Ho.{u}} (f g : B ⟶ C) (Y : Ho.{u}) :
      right P (f+g) Y = right P f Y + right P g Y := (tensorRight Y).map_add
  have b : (evaluation S _ _).symm (sign i y) = sign i ((evaluation S _ _).symm y) := by
    unfold sign
    split <;> simp
  unfold encode
  rw [map_add,b,← liftSign (degrees S) ar]
  unfold liftTest
  rw [a,comp_add]

def first (V : Data D) (p : ℤ) (n : ℤ) : V.cpl.E p n →+ V.cpl.E (p+1) (n+1) :=
  (j V.cpl (p+1) (n+1)).comp (k V.cpl p n)

include ar in
lemma encode_d (hw : W.down = lowerShift S.cal) (p : ℕ) (n t : ℤ)
    (h : t = -n+p) (x : group (layer F F.U p) (-n)) :
    encode S F p n t h x ≫ differential S W.a p =
    sign (-(n+1)) (encode S F (p+1) (n+1) t (by omega) (first V p n x)) := by
  let J := degrees S
  let f := (evaluation S _ _).symm x
  let g := (evaluation S (-(n+1)) (stage F F.U (p+1))).symm (k V.cpl p n x)
  let u := insert P R (stage F F.U (p+1))
  have hf : (homotopy _).map f (S.a _) = x := (evaluation S _ _).apply_symm_apply x
  have hg : (homotopy _).map g (S.a _) = k V.cpl p n x :=
    (evaluation S _ _).apply_symm_apply _
  have e : f ≫ W.a p = sign (-(n+1))
      ((J.split (-(n+1)) 1 (-n) (by omega)).hom ≫ right P g (S.S 1)) := by
    apply (S.universal (-n) _).injective
    apply ((W.down (-n) (-(n+1)) (by omega)).e _).injective
    dsimp only
    rw [Functor.map_comp,ConcreteCategory.comp_apply,hf,W.realizes]
    exact hg.symm.trans (orientation S W hw _ _ (by omega) _ g).symm
  have eg : (evaluation S (-(n+1)) (layer F F.U (p+1))).symm (first V p n x) = g ≫ u := by
    apply (evaluation S _ _).injective
    rw [AddEquiv.apply_symm_apply]
    change _ = (homotopy _).map (g ≫ u) (S.a _)
    rw [Functor.map_comp,ConcreteCategory.comp_apply,hg]
    rfl
  unfold encode
  rw [eg]
  change liftTest J p t (-n) h f ≫
    (right P (W.a p) (shifts J p) ≫ (pack (shifts J) (nextShift J) p _).hom) ≫
      right P u (shifts J (p+1)) = _
  erw [← Category.assoc,← Category.assoc,liftTest_nat,e,liftSign J ar,postSign,
    liftTest_one,postSign,liftTest_nat]

omit [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive] in
lemma powSign {G : Type*} [AddCommGroup G] (p : ℕ) (x : G) :
    (-1:ℤ)^p • x = sign p x := by
  unfold sign
  simp only [Int.even_coe_nat]
  split
  · rename_i h
    rw [h.neg_one_pow,one_smul]
  · rename_i h
    rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_smul,one_smul]

abbrev Maps (F : Fiber P R) :=
  ∀ p r, smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U (p+r)

def OnLayers (q : Maps F) (M : Layers V.cpl V.cpl V.cpl) : Prop :=
  letI := P.derived
  ∀ (p r : ℕ) (n l : ℤ) (f : S.S (-n) ⟶ layer F F.U p) (g : S.S (-l) ⟶ layer F F.U r),
    M p r n l (p+r : ℕ) (n+l) (by omega) rfl
      ((homotopy _).map f (S.a _)) ((homotopy _).map g (S.a _)) =
    (homotopy _).map ((f ⊗ₘ g) ≫ q p r) ((degrees S).test n l)

abbrev Grid (F : Fiber P R) := ∀ k p r : ℕ,
  smash P (A S F p) (A S F r) ⟶ A S F k

def Diagonal (q : Maps F) (b : Grid S F) : Prop :=
  ∀ p r, b (p+r) p r = (-1:ℤ)^(p*r) •
    ((shiftIso (degrees S) p r (layer F F.U p) (layer F F.U r)).hom ≫
      right P (q p r) (S.S (p+r:ℕ)))

include ar al in
lemma encode_mul {q : Maps F} {M : Layers V.cpl V.cpl V.cpl} {b : Grid S F}
    (ev : OnLayers S q M) (diag : Diagonal S q b)
    (p r k : ℕ) (n l m i j t : ℤ) (hk : p+r = k) (hm : m = n+l)
    (hi : i = -n+p) (hj : j = -l+r) (ht : t = i+j)
    (x : group (layer F F.U p) (-n)) (y : group (layer F F.U r) (-l)) :
    letI := P.derived
    (S.split i j t ht).hom ≫ (encode S F p n i hi x ⊗ₘ encode S F r l j hj y) ≫ b k p r =
    sign ((p:ℤ)*r+p*(-l)) (encode S F k m t (by omega)
      (M p r n l k m (by omega) hm x y)) := by
  let := P.derived
  let := P.braiding
  have ei : i = p-n := by omega
  have ej : j = r-l := by omega
  have et : t = ((p+r:ℕ):ℤ)-(n+l) := by omega
  subst et ei ej k m
  let J := degrees S
  let f := (evaluation S _ _).symm x
  let g := (evaluation S _ _).symm y
  have hf : (homotopy _).map f (S.a _) = x := (evaluation S _ _).apply_symm_apply x
  have hg : (homotopy _).map g (S.a _) = y := (evaluation S _ _).apply_symm_apply y
  have e := ev p r n l f g
  rw [hf,hg] at e
  have eq : (evaluation S (-(n+l)) (layer F F.U (p+r))).symm
      (M p r n l (p+r:ℕ) (n+l) (by omega) rfl x y) =
      ((J.split (-n) (-l) (-(n+l)) (by omega)).hom ≫ (f ⊗ₘ g)) ≫ q p r := by
    apply (evaluation S _ _).injective
    rw [AddEquiv.apply_symm_apply,e]
    change _ = (homotopy _).map _ (S.a _)
    rw [Category.assoc]
    conv_rhs => rw [Functor.map_comp,ConcreteCategory.comp_apply]
    rfl
  have sg := Cobar.signs S (evaluation S) (fun _ _ _ => rfl) ar al
  unfold encode
  erw [eq,diag p r,powSign,preSign,preSign,← Category.assoc _ _ (right P (q p r) _),
    ← Category.assoc,raise_pair J al ar sg p r n l f g,postSign,← raise_nat,
    Nat.cast_mul,signAdd]
  rfl

include al ar in
omit [∀ i : ℤ, (homotopy.{u} i).Additive] in
lemma leftSign {A B U V : Ho.{u}} (i : ℤ) (f : A ⟶ U) (g : B ⟶ V) :
    letI := P.derived
    sign i f ⊗ₘ g = sign i (f ⊗ₘ g) := by
  simpa [sign] using tensorSign al ar i 0 f g

include al ar in
omit [∀ i : ℤ, (homotopy.{u} i).Additive] in
lemma rightSign {A B U V : Ho.{u}} (i : ℤ) (f : A ⟶ U) (g : B ⟶ V) :
    letI := P.derived
    f ⊗ₘ sign i g = sign i (f ⊗ₘ g) := by
  simpa [sign] using tensorSign al ar 0 i f g

omit [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive] in
lemma parity {G : Type*} [AddCommGroup G] (p r n l : ℤ) (x y z : G)
    (h : sign r (sign (-(n+1)) (sign ((p+1)*r+(p+1)*(-l)) x)) +
      sign (-(l+1)) (sign (p*(r+1)+p*(-(l+1))) y) =
      sign (p*r+p*(-l)) (sign (-(n+l+1)) z)) :
    z = x + sign n y := by
  let a := p*r+p*(-l)+ -(n+l+1)
  have e : r + (-(n+1) + ((p+1)*r+(p+1)*(-l))) = 2*r+a := by unfold a; ring
  have d : -(l+1) + (p*(r+1)+p*(-(l+1))) = a+n := by unfold a; ring
  rw [signAdd (-(n+1)),signAdd r,e,← signAdd,show sign (2*r) (sign a x) = sign a x
    from ite_eq_left (even_two_mul _),signAdd (-(l+1)),d,← signAdd a n,signAdd (p*r+p*(-l))] at h
  apply sign_inj a
  rw [← h]
  unfold sign
  split <;> simp [add_comm]

include al ar in
lemma rawRule (hw : W.down = lowerShift S.cal) {q : Maps F}
    {M : Layers V.cpl V.cpl V.cpl} (chain : ChainPair S W.a q) (ev : OnLayers S q M)
    (p r : ℕ) (n l : ℤ) (x : group (layer F F.U p) (-n)) (y : group (layer F F.U r) (-l)) :
    first V (p+r:ℕ) (n+l) (M p r n l (p+r:ℕ) (n+l) (by omega) rfl x y) =
      M (p+1:ℕ) r (n+1) l (p+r+1:ℕ) (n+l+1) (by omega) (by omega) (first V p n x) y +
      sign n (M p (r+1:ℕ) n (l+1) (p+r+1:ℕ) (n+l+1) (by omega) (by omega) x (first V r l y)) := by
  let := P.derived
  let := P.braiding
  obtain ⟨b,hb,hq⟩ := chain
  have diag : Diagonal S q b := hq
  let i := (p:ℤ)-n
  let j := (r:ℤ)-l
  let t := i+j
  have hi : i = -n+p := by unfold i; omega
  have hj : j = -l+r := by unfold j; omega
  have ht : t = i+j := rfl
  apply encode_inj S F (p+r+1) (n+l+1) t (by omega)
  rw [encode_sum S ar]
  apply parity p r n l
  have e := congrArg (fun w => (S.split i j t ht).hom ≫
    (encode S F p n i hi x ⊗ₘ encode S F r l j hj y) ≫ w) (hb (p+r) p r rfl)
  have m := encode_mul S al ar ev diag p r (p+r) n l (n+l) i j t rfl rfl hi hj ht x y
  have ml := encode_mul S al ar ev diag (p+1) r (p+r+1) (n+1) l (n+l+1) i j t
    (by omega) (by omega) (by omega) hj ht (first V p n x) y
  have mr := encode_mul S al ar ev diag p (r+1) (p+r+1) n (l+1) (n+l+1) i j t
    (by omega) (by omega) hi (by omega) ht x (first V r l y)
  erw [comp_add,comp_add,powSign,postSign,preSign,preSign,
    tensorHom_comp_whiskerRight_assoc,tensorHom_comp_whiskerLeft_assoc,
    encode_d S W ar hw,encode_d S W ar hw,leftSign al ar,rightSign al ar,
    postSign,preSign,postSign,preSign,ml,mr,← Category.assoc _ (b _ _ _),
    ← Category.assoc,m,postSign,encode_d S W ar hw] at e
  simpa only [Nat.cast_add,Nat.cast_one] using e

include al ar in
theorem withBoundaries (hw : W.down = lowerShift S.cal) {q : Maps F}
    (chain : ChainPair S W.a q) {M : Layers V.cpl V.cpl V.cpl}
    (page : Product V.pages V.pages V.pages M 0) (ev : OnLayers S q M) : Leibniz page := by
  intro p r n l a m i₁ i₂ c ha hm hi hj hc g h
  have ei : i₁ = p+1 := by omega
  have ej : i₂ = r+1 := by omega
  have ec : c = a+1 := by omega
  subst ei ej ec m
  obtain ⟨x,hx,rfl⟩ := (V.pages.page 0 p n).onto g
  obtain ⟨y,hy,rfl⟩ := (V.pages.page 0 r l).onto h
  have e : first V a (n+l) (M p r n l a (n+l) ha rfl x y) =
      M (p+1) r (n+1) l (a+1) (n+l+1) (by omega) (by omega) (first V p n x) y +
      sign n (M p (r+1) n (l+1) (a+1) (n+l+1) (by omega) (by omega) x (first V r l y)) := by
    cases p with
    | negSucc p =>
      have z : x = 0 := @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _
      simp [z,sign]
    | ofNat p =>
      cases r with
      | negSucc r =>
        have z : y = 0 := @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _
        simp [z,sign]
      | ofNat r =>
        have ea : a = ((p+r:ℕ):ℤ) := ha.trans (Nat.cast_add p r).symm
        subst a
        exact rawRule S W al ar hw chain ev p r n l x y
  obtain ⟨hu,eu⟩ := page.reps p r n l a (n+l) ha rfl x y hx hy
  have z (p n : ℤ) (v : V.cpl.E p n) : Z V.cpl 0 (p+1) (n+1) (first V p n v) :=
    (V.pages.initial _ _ _).1
  have d (p n : ℤ) (v : V.cpl.E p n) (hv : Z V.cpl 0 p n v) :=
    V.pages.formula 0 p (p+1) n (by omega) v hv _ (z p n v)
      ⟨_,Down.refl _ _,rfl⟩
  rw [eu,d,d,d]
  obtain ⟨hl,el⟩ := page.reps (p+1) r (n+1) l (a+1) (n+l+1) (by omega) (by omega)
    _ y (z p n x) hy
  obtain ⟨hr,er⟩ := page.reps p (r+1) n (l+1) (a+1) (n+l+1) (by omega) (by omega)
    x _ hx (z r l y)
  rw [el,er]
  by_cases hn : Even n
  · simp only [sign,ite_eq_left hn] at e ⊢
    obtain ⟨_,u⟩ := (V.pages.page 0 (a+1) (n+l+1)).plus _ _ hl hr
    rw [← u, Page.eq,e,sub_self]
    exact Bzero
  · simp only [sign,ite_eq_right hn,← sub_eq_add_neg] at e ⊢
    rw [← Page.minus,Page.eq,e,sub_self]
    exact Bzero

end

theorem derivation : CobarChainPageSpec.derivationType.{u} := by
  intro P E R F D V
  let := P.derived
  let := P.braiding
  intro pre pi al ar S a h q chain M page ev
  obtain ⟨split,readout⟩ := h
  let W : Boundaries V (S.S 1) := {
    a := a
    split := fun p => ⟨(split p).choose,(split p).choose_spec.1,(split p).choose_spec.2.1,
      (split p).choose_spec.2.2.1,(split p).choose_spec.2.2.2.1,(split p).choose_spec.2.2.2.2⟩
    down := lowerShift S.cal
    realizes := by
      intro p l j h x
      subst l
      exact readout p j x }
  exact withBoundaries S W al ar rfl chain page ev

end IndexGeometry.TOP05.CobarChainPage
