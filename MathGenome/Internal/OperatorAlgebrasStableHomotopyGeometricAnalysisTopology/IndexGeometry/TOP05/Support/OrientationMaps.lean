import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientationMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RightBasis

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra
open JointGeometry.Spectra.Specs
open scoped DirectSum Classical
namespace IndexGeometry.TOP05.OrientationMaps
open ThomSpectra OrientedBasisSpec ThomHomologySpec OrientedThomWordsSpec OrientationMapsSpec
open OrientedThomRealizationSpec (act)
open OrientedThomBasis.Projective
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
section Helpers
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} {E Y Z U V : H} (r : MonObj E)
  {I : Type} {A : I → H} {z : ∀ i, A i ⟶ E ⊗ Y}

section
variable [Preadditive H] [HasBinaryBiproducts H]
def reps (G : Grading) (n : ℤ) (Y : H) : (G.S n ⟶ Y) ≃+ (G.pi n).obj Y :=
  AddEquiv.symm { toEquiv := G.rep n Y, map_add' := rep_add G n Y }

lemma compact (B : Presentation) (G : Grading) :
    RightBasis.CompactFamily G.S ∧ RightBasis.Detects G.S := by
  let e n X := (reps G n X).trans
    (((OrientedThomContinuity.grades B G n).app X).symm.addCommGroupIsoToAddEquiv)
  have he n X Y (f : X ⟶ Y) a :
      e n Y (a ≫ f) = (Triangles.P n).map (B.res.functor.map f) (e n X a) := by
    obtain ⟨x,rfl⟩ := (G.rep n X).surjective a
    rw [← G.natural]
    simp only [e,AddEquiv.trans_apply]
    have inv (Z : H) (v : (G.pi n).obj Z) : reps G n Z (G.rep n Z v) = v := (G.rep n Z).symm_apply_apply v
    rw [inv,inv]
    exact ConcreteCategory.congr_hom ((OrientedThomContinuity.grades B G n).inv.naturality f) x
  exact ⟨RightBasis.compactTransfer B.res.functor Triangles.P G.S e he Compactness.piCoproduct,
    RightBasis.detectTransfer B.res.functor Triangles.P G.S e he RightBasis.whitehead⟩

/-- The action extensions exhibit the coproduct. The degree shifts identify
the given basis comparison with the map on homotopy groups of the wedge. -/
lemma freeWedge (B : Presentation) (w : I → ℤ)
    (b : ∀ i, OrientedBasisSpec.pi G (E ⊗ Y) (w i)) (hb : ∀ n, BasisAt (G := G) r w Y b n) :
    Nonempty (IsColimit (Cofan.mk (E ⊗ Y) (fun i => act r (G.rep _ _ (b i))))) := by
  let _ := RightBasis.coproducts.{0}
  let _ : HasCoproducts.{0} H := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence B.res.functor
  let D i := E ⊗ G.S (w i)
  let u i := act r (G.rep _ _ (b i))
  let f : ∐ D ⟶ E ⊗ Y := Sigma.desc u
  have hf i : Sigma.ι D i ≫ f = u i := Sigma.ι_comp_desc _ _
  have hi : IsIso f := by
    apply (compact B G).2
    intro n
    obtain ⟨e,he⟩ := hb n
    let s i := (OrientedThomBasis.Ranks.shift G E n (w i)).choose.trans (reps G n (D i)).symm
    let l := DirectSum.map fun i => (s i).toAddMonoidHom
    have bl : Function.Bijective l :=
      ⟨(DirectSum.map_injective _).mpr (fun i => (s i).injective),
       (DirectSum.map_surjective _).mpr (fun i => (s i).surjective)⟩
    let m := DirectSum.toAddMonoid fun i => RightBasisSpec.post (G.S n) (Sigma.ι D i)
    have bm : Function.Bijective m := (compact B G).1 _ (coproductIsCoproduct D) n
    have eq : (RightBasisSpec.post (G.S n) f).comp (m.comp l) =
        ((reps G n _).symm.toAddMonoidHom.comp e.toAddMonoidHom) := by
      apply DirectSum.addHom_ext
      intro i a
      simp only [AddMonoidHom.comp_apply,l,m,DirectSum.map_of,DirectSum.toAddMonoid_of]
      change (G.rep _ _ ((OrientedThomBasis.Ranks.shift G E n (w i)).choose a) ≫ Sigma.ι D i) ≫ f =
        G.rep _ _ (e (DirectSum.of _ i a))
      rw [Category.assoc,hf,he,(OrientedThomBasis.Ranks.shift G E n (w i)).choose_spec]
      simp only [OrientedThomBasis.Ranks.sphereShift,Iso.trans_hom,eqToIso.hom,Category.assoc]
      rfl
    have h : Function.Bijective ((RightBasisSpec.post (G.S n) f).comp (m.comp l)) := by
      rw [eq]
      exact (reps G n _).symm.bijective.comp e.bijective
    constructor
    · intro x y hxy
      obtain ⟨a,rfl⟩ := (bm.comp bl).2 x
      obtain ⟨b,rfl⟩ := (bm.comp bl).2 y
      exact congrArg (m.comp l) (h.1 hxy)
    · intro x
      obtain ⟨a,ha⟩ := h.2 x
      exact ⟨_,ha⟩
  exact ⟨IsColimit.ofIsoColimit (coproductIsCoproduct D) (Cofan.ext (asIso f) hf)⟩
end

lemma act_func (u : U ⟶ E ⊗ Y) (f : Y ⟶ E) :
    act r u ≫ functional r f = functional r (u ≫ functional r f) := by
  unfold functional
  rw [← Category.assoc,act_map]
  simp only [act,MonoidalCategory.whiskerLeft_comp,Category.assoc]
  rw [r.mul_assoc,Iso.inv_hom_id_assoc]

def gen (Y : H) := (λ_ Y).inv ≫ r.one ▷ Y
lemma gen_func (f : Y ⟶ E) : gen r Y ≫ functional r f = f := by
  rw [gen,functional,Category.assoc,← whisker_exchange_assoc,r.one_mul,leftUnitor_naturality,
    Iso.inv_hom_id_assoc]
lemma gen_act (u : U ⟶ E ⊗ Y) : gen r U ≫ act r u = u := by
  rw [gen,act,Category.assoc,← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight,r.one_mul,← leftUnitor_tensor_hom, leftUnitor_naturality,
    Iso.inv_hom_id_assoc]

lemma func_inj : Function.Injective (@functional _ E r Y) := by
  intro f g h
  rw [← gen_func r f,← gen_func r g,h]

abbrev Wedge (z : ∀ i, A i ⟶ E ⊗ Y) :=
  IsColimit (Cofan.mk (E ⊗ Y) (fun i => act r (z i)))

lemma func_ext (h : Wedge r z) {f g : Y ⟶ E}
    (e : ∀ i, z i ≫ functional r f = z i ≫ functional r g) : f = g := by
  apply func_inj r
  apply Cofan.IsColimit.hom_ext h
  intro i
  change act r (z i) ≫ _ = act r (z i) ≫ _
  rw [act_func,act_func,e]

lemma act_gen (Y : H) : act r (gen r Y) = 𝟙 _ := by
  simp only [gen,act,MonoidalCategory.whiskerLeft_comp,Category.assoc]
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight,r.mul_one]
  monoidal

/-- Descend prescribed values on the wedge. Tensoring the coproduct with E
shows that the descended arrow respects the action, so restriction along
the unit recovers the stable map. -/
lemma func_bij [(tensorLeft E).IsLeftAdjoint] (h : Wedge r z) :
    Function.Bijective (fun f : Y ⟶ E => fun i => z i ≫ functional r f) := by
  refine ⟨fun f g e => func_ext r h (congrFun e),?_⟩
  intro a
  let F : E ⊗ Y ⟶ E := Cofan.IsColimit.desc h (fun i => functional r (a i))
  have eq i : act r (z i) ≫ F = functional r (a i) := Cofan.IsColimit.fac h _ i
  have lin : act r (𝟙 (E ⊗ Y)) ≫ F = functional r F := by
    have hh := isColimitCofanMkObjOfIsColimit (tensorLeft E) _ _ h
    apply Cofan.IsColimit.hom_ext hh
    intro i
    change E ◁ act r (z i) ≫ _ = E ◁ act r (z i) ≫ _
    have h₁ := act_comp r (𝟙 _) (z i)
    rw [Category.id_comp] at h₁
    rw [← Category.assoc,← act_pre,Category.comp_id,← h₁,Category.assoc]
    change _ = E ◁ act r (z i) ≫ E ◁ F ≫ r.mul
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,eq,act_func,Category.id_comp]
    simp only [functional,MonoidalCategory.whiskerLeft_comp,Category.assoc]
  have unit := act_gen r Y
  have hf : functional r (gen r Y ≫ F) = F := by
    change E ◁ (gen r Y ≫ F) ≫ r.mul = _
    rw [MonoidalCategory.whiskerLeft_comp,Category.assoc]
    change E ◁ gen r Y ≫ functional r F = _
    rw [← lin,← Category.assoc,← act_pre,Category.comp_id,unit,Category.id_comp]
  refine ⟨gen r Y ≫ F, funext fun i => ?_⟩
  change z i ≫ functional r _ = _
  rw [hf,← gen_act r (z i),Category.assoc,eq,gen_func]

def switch (Y : H) (v : V ⟶ E ⊗ Y) :=
  Y ◁ v ≫ (α_ Y E Y).inv ≫ (β_ Y E).hom ▷ Y ≫ (α_ E Y Y).hom

lemma pair_eq (u : U ⟶ E ⊗ Y) (v : V ⟶ E ⊗ Y) :
    pair r u v = u ▷ V ≫ (α_ _ _ _).hom ≫ act r (switch Y v) := by
  rw [OrientationMapsSpec.pair,MonoidalCategory.tensorHom_def,tensorμ,Category.assoc,Category.assoc,associator_naturality_right_assoc]
  simp only [switch,act,MonoidalCategory.whiskerLeft_comp,Category.assoc]

lemma pair_swap (hr : (β_ E E).hom ≫ r.mul = r.mul) (u : U ⟶ E ⊗ Y) (v : V ⟶ E ⊗ Y) :
    pair r u v ≫ E ◁ (β_ Y Y).hom = (β_ U V).hom ≫ pair r v u := by
  unfold OrientationMapsSpec.pair
  rw [Category.assoc,Category.assoc,← MonoidalCategory.tensorHom_def,← BraidedCategory.braiding_naturality_assoc,
    ← reassoc_of% (interchange_swap E Y Y),← tensorHom_id,
    tensorHom_comp_tensorHom,hr,Category.comp_id]

/-- Smashing the wedge with the domain of a second class extends a test
on pairs from the first basis to every first argument. -/
lemma extend_pair [(tensorRight V).IsLeftAdjoint] (h : Wedge r z) (v : V ⟶ E ⊗ Y)
    {f g : Y ⊗ Y ⟶ E} (e : ∀ i, pair r (z i) v ≫ functional r f =
      pair r (z i) v ≫ functional r g) (u : U ⟶ E ⊗ Y) :
    pair r u v ≫ functional r f = pair r u v ≫ functional r g := by
  have hh := isColimitCofanMkObjOfIsColimit (tensorRight V) _ _ h
  let k := (α_ E Y V).hom ≫ act r (switch Y v)
  have eq : k ≫ functional r f = k ≫ functional r g := by
    apply Cofan.IsColimit.hom_ext hh
    intro i
    change act r (z i) ▷ V ≫ _ = act r (z i) ▷ V ≫ _
    simp only [k,Category.assoc]
    rw [← Category.assoc,← Category.assoc (act r (z i) ▷ V) (α_ _ _ _).hom,
      act_shift,Category.assoc,Category.assoc,← Category.assoc (act r _),act_comp,
      act_func,← Category.assoc (act r _),act_comp,act_func]
    have t := e i
    rw [pair_eq,← Category.assoc (z i ▷ V) (α_ _ _ _).hom] at t
    rw [t]
  rw [pair_eq,Category.assoc,Category.assoc (u ▷ V)]
  exact congrArg (u ▷ V ≫ ·) eq

lemma pair_gen (v : V ⟶ E ⊗ Y) :
    pair r (gen r Y) v = switch Y v := by
  rw [pair_eq,← Category.assoc]
  have eq : gen r Y ▷ V ≫ (α_ E Y V).hom = gen r (Y ⊗ V) := by
    rw [gen,comp_whiskerRight,Category.assoc,associator_naturality_left,gen,
      leftUnitor_tensor_inv,Category.assoc]
  rw [eq,gen_act]

lemma switch_gen : switch Y (gen r Y) = gen r (Y ⊗ Y) := by
  unfold switch gen
  rw [MonoidalCategory.whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,BraidedCategory.braiding_naturality_right,
    comp_whiskerRight,Category.assoc,associator_naturality_left,braiding_tensorUnit_right]
  monoidal

/-- Extend in one variable, interchange the factors, then extend again.
Evaluation on both units recovers the original map. -/
lemma pair_inj [∀ X : H, (tensorRight X).IsLeftAdjoint]
    (hr : (β_ E E).hom ≫ r.mul = r.mul) (h : Wedge r z) :
    Function.Injective (fun f : Y ⊗ Y ⟶ E => fun i j => pair r (z i) (z j) ≫ functional r f) := by
  intro f g e
  have a j := extend_pair r h (z j) (f := f) (g := g)
    (fun i => congrFun (congrFun e i) j) (gen r Y)
  have b : ∀ i, pair r (z i) (gen r Y) ≫ functional r ((β_ Y Y).hom ≫ f) =
      pair r (z i) (gen r Y) ≫ functional r ((β_ Y Y).hom ≫ g) := by
    intro i
    simp only [functional,MonoidalCategory.whiskerLeft_comp,Category.assoc]
    rw [← Category.assoc,← Category.assoc (pair r _ _) (Y := E ⊗ Y ⊗ Y), pair_swap r hr]
    simpa only [functional,Category.assoc] using congrArg ((β_ (A i) Y).hom ≫ ·) (a i)
  have t := extend_pair r h _ b (gen r Y)
  rw [pair_gen,switch_gen,gen_func,gen_func,cancel_epi] at t
  exact t

lemma pair_func (hr : (β_ E E).hom ≫ r.mul = r.mul) (u : U ⟶ E ⊗ Y) (v : V ⟶ E ⊗ Y)
    (f : Y ⟶ E) :
    pair r u v ≫ functional r ((f ⊗ₘ f) ≫ r.mul) =
      ((u ≫ functional r f) ⊗ₘ (v ≫ functional r f)) ≫ r.mul := by
  let := r
  let : IsCommMonObj E := ⟨hr⟩
  simp only [OrientationMapsSpec.pair,functional,MonoidalCategory.whiskerLeft_comp,
    Category.assoc,← tensorHom_comp_tensorHom]
  rw [← id_tensorHom E f,← MonObj.mul_mul_mul_comm E,tensorμ_natural_assoc]
  simp only [← id_tensorHom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,id_tensorHom_id,Category.id_comp,Category.comp_id]

section
variable (W : MU B) (G : Grading)
  (b : ∀ i, OrientedBasisSpec.pi G (E ⊗ W.M) (d (i+1)))
  (q : ∀ a, OrientedBasisSpec.pi G (E ⊗ W.M) (degree a))

def unitCoeff := eqToHom (congrArg G.S (show degree 0 = 0 by simp [degree,d,weight])) ≫
  G.zero.hom ≫ r.one

lemma test_unit (hw : Words (G := G) r W b q) (f : W.M ⟶ E) :
    W.m.one ≫ f = r.one ↔ G.rep _ _ (q 0) ≫ functional r f = unitCoeff r G := by
  have eq : (λ_ (𝟙_ H)).inv ≫ (r.one ⊗ₘ W.m.one) = W.m.one ≫ gen r W.M := by
    rw [gen,MonoidalCategory.tensorHom_def',← Category.assoc,← leftUnitor_inv_naturality,Category.assoc]
  rw [hw.1,unitCoeff,Category.assoc,Category.assoc,eq,
    Category.assoc,gen_func,cancel_epi,cancel_epi]

lemma tests (hB : B.coherent) (hr : (β_ E E).hom ≫ r.mul = r.mul)
    (hw : Words (G := G) r W b q) (hb : ∀ n, BasisAt (G := G) r degree W.M q n) :
    Tests r G W (fun a => G.rep _ _ (q a)) := by
  obtain ⟨p,bip,_⟩ := additiveCategory
  let adj := Exactness.tensorAdjoint (OrientedCapLayers.presentation B hB)
  let adj' := RightBasis.leftAdjoints (OrientedCapLayers.presentation B hB)
  obtain ⟨h⟩ := freeWedge r B degree q hb
  have inj := pair_inj r hr h
  refine ⟨⟨h⟩,func_bij r h,inj,fun f => ⟨test_unit r W G b q hw f,?_,?_⟩⟩
  · intro e a c
    rw [e,pair_func r hr]
  · intro e
    apply inj
    funext a c
    dsimp only
    rw [pair_func r hr,e]
end

section
variable {W : MU B}
  (b : ∀ i, OrientedBasisSpec.pi G (E ⊗ W.M) (d (i+1)))
  (q : ∀ a, OrientedBasisSpec.pi G (E ⊗ W.M) (degree a))

def value (G : Grading) (q : ∀ a, OrientedBasisSpec.pi G (E ⊗ Y) (degree a))
    (f : Y ⟶ E) (a : Exp) := G.rep _ _ (q a) ≫ functional r f

def splitDeg (G : Grading) (a c : Exp) :
    G.S (degree (a+c)) ≅ G.S (degree a) ⊗ G.S (degree c) :=
  eqToIso (congrArg G.S (show degree (a+c) = degree a + degree c from map_add OrientedThomWords.degreeHom a c)) ≪≫ G.add _ _

lemma product_eval (hw : Words (G := G) r W b q) (a c : Exp) (f : W.M ⟶ E) :
    value r G q f (a+c) = (splitDeg G a c).hom ≫ pair r (G.rep _ _ (q a)) (G.rep _ _ (q c)) ≫
        functional r (W.m.mul ≫ f) := by
  obtain ⟨h,he⟩ := hw.2.2 a c
  rw [value,he]
  simp only [splitDeg,Iso.trans_hom,eqToIso.hom,OrientationMapsSpec.pair,functional,
    MonoidalCategory.whiskerLeft_comp,Category.assoc,MonoidalCategory.tensorHom_def]

lemma criterion (hw : Words (G := G) r W b q)
    (t : Tests r G W (fun a => G.rep _ _ (q a))) (f : W.M ⟶ E) :
    RingMap r W f ↔ value r G q f 0 = unitCoeff r G ∧
      ∀ a c, value r G q f (a+c) = (splitDeg G a c).hom ≫
        ((value r G q f a) ⊗ₘ (value r G q f c)) ≫ r.mul := by
  rw [RingMap,(t.2.2.2 f).1,(t.2.2.2 f).2]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro c
  rw [product_eval r b q hw,cancel_epi]
  rfl

lemma empty_product (G : Grading) :
    unitCoeff r G = (splitDeg G 0 0).hom ≫ (unitCoeff r G ⊗ₘ unitCoeff r G) ≫ r.mul := by
  have h : degree 0 = 0 := by simp [degree,d,weight]
  simp only [unitCoeff,splitDeg,Iso.trans_hom,eqToIso.hom,MonoidalCategory.tensorHom_def,
    comp_whiskerRight,MonoidalCategory.whiskerLeft_comp,Category.assoc]
  rw [← whisker_exchange_assoc r.one,← whisker_exchange_assoc r.one,← whisker_exchange_assoc r.one,
    r.one_mul,leftUnitor_naturality,leftUnitor_naturality_assoc,leftUnitor_naturality_assoc,
    OrientedThomWords.shiftL_assoc,reassoc_of% (G.left _)]
  simp
  exact h

variable [Preadditive H] [MonoidalPreadditive H]
/-- Send the empty word to the unit and every nonempty word to zero.
The pair criterion checks multiplicativity. Induction on exponents gives uniqueness. -/
lemma augmentationMap (hw : Words (G := G) r W b q)
    (t : Tests r G W (fun a => G.rep _ _ (q a))) :
    ∃! f : W.M ⟶ E, RingMap r W f ∧ ∀ j, value r G q f (Finsupp.single j 1) = 0 := by
  let a : ∀ m, G.S (degree m) ⟶ E := fun m =>
    if h : m = 0 then eqToHom (congrArg (fun x => G.S (degree x)) h) ≫ unitCoeff r G else 0
  obtain ⟨f,hf⟩ := t.2.1.2 a
  have eq m : value r G q f m = a m := congrFun hf m
  have h0 : value r G q f 0 = unitCoeff r G := by rw [eq]; simp [a]
  have hs j : value r G q f (Finsupp.single j 1) = 0 := by rw [eq]; simp [a]
  have hfr : RingMap r W f := by
    refine (criterion r b q hw t f).mpr ⟨h0,?_⟩
    intro i j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        have e : value r G q f (0+0) = unitCoeff r G := h0
        rw [e,h0]
        exact empty_product r G
      · simp [eq,a,hj]
    · simp [eq,a,hi]
  refine ⟨f,⟨hfr,hs⟩,?_⟩
  intro g hg
  obtain ⟨hg0,hgm⟩ := (criterion r b q hw t g).mp hg.1
  have hfm := ((criterion r b q hw t f).mp hfr).2
  apply t.2.1.1
  funext m
  change value r G q g m = value r G q f m
  have plus (i j : Exp) (hi : value r G q g i = value r G q f i)
      (hj : value r G q g j = value r G q f j) :
      value r G q g (i+j) = value r G q f (i+j) := by rw [hgm,hfm,hi,hj]
  refine Finsupp.induction_linear (motive := fun i => value r G q g i = value r G q f i) m (hg0.trans h0.symm) plus ?_
  intro i n
  induction n with
  | zero => rw [Finsupp.single_zero]; exact hg0.trans h0.symm
  | succ n ih =>
    rw [Finsupp.single_add]
    exact plus _ _ ih ((hg.2 i).trans (hs i).symm)
end

section Split
variable [Preadditive H] [HasBinaryBiproducts H]
/-- The retraction and quotient together give an equivalence, detected on
all sphere maps. This supplies an actual section, needed to detect cohomology. -/
lemma splitting (B : Presentation) (G : Grading) (i : U ⟶ Y) (p : Y ⟶ U) (q : Y ⟶ Z)
    (hp : i ≫ p = 𝟙 _) (sur : ∀ n, Function.Surjective ((G.pi n).map q))
    (ker : ∀ n (a : (G.pi n).obj Y), (G.pi n).map q a = 0 ↔
      ∃ v, (G.pi n).map i v = a) : ∃ s, s ≫ q = 𝟙 Z := by
  let l := biprod.lift p q
  have exact' (n : ℤ) (a : G.S n ⟶ Y) :
      a ≫ q = 0 ↔ ∃ v, v ≫ i = a := by
    obtain ⟨x,rfl⟩ := (G.rep n _).surjective a
    rw [← G.natural,← rep_zero G n Z,Equiv.apply_eq_iff_eq,ker]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,(G.natural _ _ v).symm⟩
    · rintro ⟨v,hv⟩
      obtain ⟨y,rfl⟩ := (G.rep n _).surjective v
      exact ⟨y,(G.rep _ _).injective ((G.natural _ _ _).trans hv)⟩
  have : IsIso l := by
    apply (compact B G).2
    intro n
    constructor
    · intro a b h
      change a ≫ l = b ≫ l at h
      have e : (a-b) ≫ l = 0 := by rw [Preadditive.sub_comp,h,sub_self]
      have e₁ := congrArg (· ≫ biprod.fst) e
      have e₂ := congrArg (· ≫ biprod.snd) e
      simp only [l,Category.assoc,biprod.lift_fst,biprod.lift_snd,zero_comp] at e₁ e₂
      obtain ⟨v,hv⟩ := (exact' n _).mp e₂
      rw [← hv,Category.assoc,hp,Category.comp_id] at e₁
      exact sub_eq_zero.mp (hv.symm.trans (by rw [e₁,zero_comp]))
    · intro a
      obtain ⟨x,hx⟩ := (G.rep n _).surjective (a ≫ biprod.snd)
      obtain ⟨y,rfl⟩ := sur n x
      rw [G.natural] at hx
      let u := a ≫ biprod.fst - G.rep _ _ y ≫ p
      have hu := (exact' n (u ≫ i)).mpr ⟨u,rfl⟩
      refine ⟨u ≫ i + G.rep _ _ y,?_⟩
      change (_ + _) ≫ biprod.lift p q = a
      apply biprod.hom_ext
      · rw [Category.assoc,biprod.lift_fst,Preadditive.add_comp,Category.assoc,hp,
          Category.comp_id,sub_add_cancel]
      · rw [Category.assoc,biprod.lift_snd,Preadditive.add_comp,hu,zero_add,hx]
  exact ⟨biprod.inr ≫ inv l,by
    have e : l ≫ biprod.snd = q := biprod.lift_snd _ _
    rw [← e,Category.assoc,IsIso.inv_hom_id_assoc,biprod.inr_snd]⟩
end Split

section Reduction
open Cohomology OrientedThomContinuitySpec OrientedCapLayersSpec
open OrientedThomRealization JointTopology.Bundles Projective OrthogonalSpec
def pointed (W : MU B) : CW.{0} :=
  ⟨based RankOneSpec.P W.coord.p, Incidence.transferObj (X := W.A.level 1)
    W.coord.h.symm (W.coord.h.symm_apply_eq.mpr W.coord.point.symm) (rankCW W.A 1).property⟩

/-- The projective zero-cell and the chosen basepoint have the same image
in homology by path connectedness of the rank-one Thom space. -/
lemma stage_kernel (W : MU B) (M : Homology.Theory.{0}) (n : ℤ)
    (a : Plus ComplexProjectiveSpec.limitSpace) (c : Plus (TopCat.of (Lines ℂ 0))) :
    (M.push n (X := obj a) (Y := pointed W) (forget (pointed W).val)).ker =
      (M.push n (X := obj c) (Y := obj a) (OrientedCapLayersSpec.inclusion 0)).range := by
  let : Unique (Lines ℂ 0) := ((Grass.Schubert.start ℂ).2 1).some
  let p := Incidence.pointObj.{0}
  let x := ComplexProjectiveSpec.stage 0 default
  have j : Joined W.coord.p x := by
    have h := (levelJoined W.A (i := 1) (by decide) (W.coord.h x)).map W.coord.h.symm.continuous
    change Joined (W.coord.h.symm (W.A.pt 1)) (W.coord.h.symm (W.coord.h x)) at h
    rw [← W.coord.point,W.coord.h.symm_apply_apply,W.coord.h.symm_apply_apply] at h
    exact h
  have k := (reducedExact M (pointed W) a p n).2
  rw [k]
  change (send M n p a (ContinuousMap.const _ W.coord.p)).range = _
  rw [pointSend M n _ a p j]
  let t := TheoriesSpec.plusMap (A := pointSpace) (X := TopCat.of (Lines ℂ 0))
    (ContinuousMap.const _ default)
  let u := TheoriesSpec.plusMap (A := TopCat.of (Lines ℂ 0)) (X := pointSpace)
    (ContinuousMap.const _ PUnit.unit)
  let g := TheoriesSpec.plusMap (A := pointSpace) (X := ComplexProjectiveSpec.limitSpace)
    (ContinuousMap.const _ x)
  have ht : (OrientedCapLayersSpec.inclusion 0).comp t = g := by
    apply BasedMap.ext
    rintro (⟨⟩|⟨⟩) <;> rfl
  have hu : g.comp u = OrientedCapLayersSpec.inclusion 0 := by
    apply BasedMap.ext
    rintro (y|⟨⟩)
    · have : y = (default : Lines ℂ 0) := Subsingleton.elim (α := Lines ℂ 0) _ _
      subst y
      rfl
    · rfl
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine ⟨M.push n (X := obj p) (Y := obj c) t v,?_⟩
    rw [← AddMonoidHom.comp_apply,← M.composition,ht]
  · rintro _ ⟨v,rfl⟩
    refine ⟨M.push n (X := obj c) (Y := obj p) u v,?_⟩
    change M.push n (X := obj p) (Y := obj a) g _ = _
    rw [← AddMonoidHom.comp_apply,← M.composition,hu]

variable (T : Charts B G W) (S : StageSystem T)
lemma split_free (hB : B.coherent) (E : H) (P : Free 0 (pointed W).val)
    (v : T.P.F.obj ⟶ P.F.obj)
    (hv : ∀ z, (show Map _ _ from v).level 0 (T.P.gen z) = P.gen (forget (pointed W).val z)) :
    (∃ s, s ≫ E ◁ Q.map v = 𝟙 _) ∧
    ∀ n (y : OrientedBasisSpec.pi G (E ⊗ X T) n), y ∈ filtration S E n 1 →
      (G.pi n).map (E ◁ Q.map v) y = 0 := by
  have a : Plus ComplexProjectiveSpec.limitSpace := @Incidence.plusObj _ _ LineClasses.classification.1.some
  have c : Plus (TopCat.of (Lines ℂ 0)) := OrientedCapLayers.cw_mem 0
  obtain ⟨M,t,ht⟩ := OrientedCapLayers.freeTheory B G E hB
  have nat n := ht n (K := obj a) (J := pointed W) T.P P (forget (pointed W).val) v hv
  have ker n (y : OrientedBasisSpec.pi G (E ⊗ X T) n) :
      (G.pi n).map (E ◁ Q.map v) y = 0 ↔
        ∃ z, (G.pi n).map (E ◁ Q.map (S.u 0)) z = y := by
    obtain ⟨x,rfl⟩ := (t n (obj a) T.P).surjective y
    rw [← nat,AddEquiv.map_eq_zero_iff,← AddMonoidHom.mem_ker,stage_kernel W M n a c]
    have u := ht n (K := obj c) (J := obj a) (S.U 0) T.P (OrientedCapLayersSpec.inclusion 0) (S.u 0) (S.gen 0)
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,(u z).symm⟩
    · rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := (t n (obj c) (S.U 0)).surjective z
      exact ⟨w,(t n (obj a) T.P).injective ((u w).trans hz)⟩
  refine ⟨?_,fun n y h => (ker n y).mpr h⟩
  obtain ⟨pre,bip,_⟩ := additiveCategory
  let j := OrientedBasis.baseIso T S
  let p := E ◁ (epsilon T ≫ inv (Q.map (S.u 0) ≫ epsilon T))
  apply splitting B G (E ◁ Q.map (S.u 0)) p _ _ _ ker
  · unfold p
    rw [← MonoidalCategory.whiskerLeft_comp,← Category.assoc,IsIso.hom_inv_id,whiskerLeft_id]
  · intro n y
    obtain ⟨x,rfl⟩ := (t n (pointed W) P).surjective y
    obtain ⟨w,rfl⟩ := (reducedExact M (pointed W) a Incidence.pointObj n).1 x
    exact ⟨_,(nat n w).symm⟩

open OrientedCapLayers.Words
/-- Identify the strict projection with the shifted collapse of the
extra basepoint, using the dualized rank-one chart on generators. -/
lemma projection_iso (P : Free 0 (pointed W).val)
    (v : T.P.F ⟶ P.F)
    (hv : ∀ z, eval v 0 (T.P.gen z) = P.gen (forget (pointed W).val z)) :
    ∃ e : P.F ⊗ T.N.F ≅ (W.g 1).F, projection T = v ▷ T.N.F ≫ e.hom := by
  obtain ⟨R,u,hu⟩ := generatorChart (W.g 1) (W.A.level 1) (W.h 1).1 (m := 2) rfl
  let L : Free 2 (pointed W).val :=
    { F := R.F
      gen := R.gen.comp ⟨⟨W.coord.h,W.coord.h.continuous⟩,W.coord.point⟩
      universal := by
        intro Z f
        let g : BasedMap (W.A.level 1) (Z.val.level 2) :=
          f.comp ⟨⟨W.coord.h.symm,W.coord.h.symm.continuous⟩,
            W.coord.h.symm_apply_eq.mpr W.coord.point.symm⟩
        obtain ⟨k,hk,uniq⟩ := R.universal Z g
        refine ⟨k,fun x => ?_,fun l hl => uniq l (fun y => ?_)⟩
        · change (show Map _ _ from k).level 2 (R.gen (W.coord.h x)) = _
          rw [hk]
          exact congrArg f (W.coord.h.symm_apply_apply x)
        · obtain ⟨x,rfl⟩ := W.coord.h.surjective y
          exact (hl x).trans (congrArg f (W.coord.h.symm_apply_apply x).symm) }
  obtain ⟨i,hi⟩ := shiftedFree T (pointed W) 1 0 P L
  refine ⟨i ≪≫ u,?_⟩
  have cg : IsCGWH CP := (@Incidence.plusObj _ _ LineClasses.classification.1.some).1
  apply spans_ext (tensor_spans B (free_spans cg T.P) (mark_spans (T := T)))
  rintro (p|⟨⟩)
  · erw [comp _ (i ≪≫ u).hom,← tensorHom_id,induced B v,hv]
    change eval (projection T) 2 _ =
      eval u.hom 2 (eval i.hom 2 (vec B (mark T) 1 P.F 0 (P.gen p)))
    erw [hi p]
    exact (T.project p).trans (eq_of_heq (hu (W.coord.h p))).symm
  · have e := T.P.gen.point_eq
    change T.P.gen (.inr PUnit.unit) = _ at e
    erw [e,pair_left]
    exact (eval (projection T) _).point_eq.trans (OrientedCapLayers.Words.eval (v ▷ T.N.F ≫ (i ≪≫ u).hom) _).point_eq.symm

def red (E : H) := (α_ E (X T) (G.S (-2))).hom ≫ E ◁ reduce T

lemma red_factor (E : H) (P : Free 0 (pointed W).val)
    (v : T.P.F ⟶ P.F)
    (hv : ∀ z, eval v 0 (T.P.gen z) = P.gen (forget (pointed W).val z)) :
    ∃ e : (E ⊗ D.obj P.F) ⊗ G.S (-2) ≅ E ⊗ Rank W,
      red T E = (E ◁ D.map v) ▷ G.S (-2) ≫ e.hom := by
  obtain ⟨e,he⟩ := projection_iso T P v hv
  refine ⟨OrientedCapLayers.Words.shift T E P.F ≪≫ E ◁ᵢ D.mapIso e,?_⟩
  rw [Iso.trans_hom,← Category.assoc,OrientedCapLayers.Words.shift_nat,Category.assoc]
  unfold red reduce
  rw [← Category.assoc _ (Functor.LaxMonoidal.μ D _ _)]
  change (α_ _ _ _).hom ≫ E ◁ ((attach T T.P.F).hom ≫ D.map (projection T)) =
    ((α_ _ _ _).hom ≫ E ◁ (attach T T.P.F).hom) ≫ E ◁ D.map (v ▷ T.N.F) ≫ E ◁ D.map e.hom
  rw [he,D.map_comp]
  simp only [MonoidalCategory.whiskerLeft_comp,Category.assoc]

lemma red_split [Preadditive H] [MonoidalPreadditive H] (hB : B.coherent) (E : H) :
    Epi (red T E) ∧ ∀ n (y : OrientedBasisSpec.pi G (E ⊗ X T) n), y ∈ filtration S E n 1 →
      G.rep _ _ y ▷ G.S (-2) ≫ red T E = 0 := by
  obtain ⟨P⟩ := freeAtLevel B (pointed W) 0
  obtain ⟨v,hv⟩ := (T.P.universal _ (P.gen.comp (forget (pointed W).val))).exists
  let w : T.P.F ⟶ P.F := ObjectProperty.homMk v
  obtain ⟨e,he⟩ := red_factor T E P w hv
  obtain ⟨⟨s,hs⟩,hk⟩ := split_free T S hB E P v hv
  change s ≫ E ◁ D.map w = 𝟙 _ at hs
  rw [he]
  constructor
  · have l : (e.inv ≫ s ▷ G.S (-2)) ≫ (E ◁ D.map w) ▷ G.S (-2) ≫ e.hom = 𝟙 _ := by
      rw [Category.assoc,← comp_whiskerRight_assoc,hs,id_whiskerRight,Category.id_comp,Iso.inv_hom_id]
    constructor
    intro Z f g a
    rw [← Category.id_comp f,← Category.id_comp g,← l,Category.assoc,Category.assoc,a]
    simp only [Category.assoc]
  · intro n y hy
    have eq := G.natural n (E ◁ D.map w) y
    have k : (G.pi n).map (E ◁ D.map w) y = 0 := hk n y hy
    rw [k,rep_zero] at eq
    erw [← comp_whiskerRight_assoc,← eq]
    simp
end Reduction

section Coordinates
open OrientedCapLayersSpec
variable (T : Charts B G W) (S : StageSystem T)
  (b : ∀ i, OrientedBasisSpec.pi G (E ⊗ X T) (d i))

lemma coeff_formula {Y : H} (f : E ⊗ Rank W ⟶ Y) (i : ℕ) :
    coeff T b f i =
      eqToHom (congrArg G.S (show d i = d (i+1) + -2 by unfold d; omega)) ≫
      (G.add _ _).hom ≫ G.rep _ _ (b (i+1)) ▷ G.S (-2) ≫ red T E ≫ f := by
  rw [coeff,lower,Equiv.apply_symm_apply,red]
  simp only [Category.assoc]

/-- Two classes with the same reduced coefficients agree on the shifted
projective wedge. The constant summand dies under reduction, and the
reduction is epic. This works for both E and E smashed with MU. -/
lemma coeff_inj (hB : B.coherent) (hs : Supported S b)
    (hb : ∀ n, BasisAt (G := G) r d (X T) b n)
    (L : ∀ {U : H}, (U ⟶ Z) → (E ⊗ U ⟶ Z))
    (hL : Function.Injective (L (U := Rank W)))
    (lin : ∀ {U : H} (u : U ⟶ E ⊗ Rank W) (f : Rank W ⟶ Z),
      act r u ≫ L f = L (u ≫ L f)) :
    Function.Injective (fun y : Rank W ⟶ Z => coeff T b (L y)) := by
  obtain ⟨p,bip,_⟩ := additiveCategory
  have mp : MonoidalPreadditive H := additiveSmash (Exactness.tensorAdjoint (OrientedCapLayers.presentation B hB))
  obtain ⟨ep,k⟩ := red_split T S hB E
  obtain ⟨w⟩ := freeWedge r B d b hb
  let F := tensorRight (G.S (-2))
  have adj : F.IsLeftAdjoint := RightBasis.leftAdjoints (OrientedCapLayers.presentation B hB) _
  have h := isColimitCofanMkObjOfIsColimit F _ _ w
  intro f g e
  have same (i : ℕ) :
      G.rep _ _ (b i) ▷ G.S (-2) ≫ red T E ≫ L f =
      G.rep _ _ (b i) ▷ G.S (-2) ≫ red T E ≫ L g := by
    cases i with
    | zero =>
      rw [← Category.assoc,← Category.assoc _ (red T E) (L g),k _ _ (hs 0),
        zero_comp,zero_comp]
    | succ i =>
      have eq : coeff T b (L f) i = coeff T b (L g) i := congrFun e i
      rwa [coeff_formula,coeff_formula,cancel_epi,cancel_epi] at eq
  apply hL
  apply (cancel_epi (red T E)).mp
  apply Cofan.IsColimit.hom_ext h
  intro i
  let u := G.rep _ _ (b i)
  change act r u ▷ G.S (-2) ≫ red T E ≫ L f =
    act r u ▷ G.S (-2) ≫ red T E ≫ L g
  have eq (y : Rank W ⟶ Z) :
      act r u ▷ G.S (-2) ≫ red T E ≫ L y =
        (α_ _ _ _).hom ≫ L (u ▷ G.S (-2) ≫ red T E ≫ L y) := by
    unfold red
    rw [Category.assoc (α_ _ _ _).hom,← Category.assoc,act_shift,
      Category.assoc,← Category.assoc (act r _),act_map,lin]
    simp only [Category.assoc]
  rw [eq,eq]
  exact congrArg (fun a => (α_ E (G.S (d i)) (G.S (-2))).hom ≫ L a) (same i)

lemma self_coeff (hB : B.coherent) (x : Rank W ⟶ E) (hb : DualPowers T r x b) (i : ℕ) :
    coeff T b (functional r x) i = G.rep _ _ (b i) ≫ E ◁ epsilon T ≫ (ρ_ E).hom := by
  have k : red T E ≫ functional r x = capMap T r x ≫ E ◁ epsilon T ≫ (ρ_ E).hom := by
    rw [OrientedBottomImage.cap_pair r x hB]
    simp only [red,functional,MonoidalCategory.whiskerLeft_comp,Category.assoc]
  rw [coeff_formula,k]
  slice_lhs 2 4 => rw [hb.2.2 i]
  simp

lemma universal_coeff (i : ℕ) :
    coeff T b (E ◁ W.a 1) i = G.rep _ _ (lower T (reduce T ≫ W.a 1) i (b (i+1))) := by
  simp only [coeff,lower,Equiv.apply_symm_apply,MonoidalCategory.whiskerLeft_comp,Category.assoc]

lemma natural_coeff (f : W.M ⟶ E) (i : ℕ) :
    coeff T b (functional r (W.a 1 ≫ f)) i = coeff T b (E ◁ W.a 1) i ≫ functional r f := by
  simp only [coeff,functional,MonoidalCategory.whiskerLeft_comp,Category.assoc]
end Coordinates

lemma rep_heq {i j : ℤ} (h : i = j) (x : OrientedBasisSpec.pi G Y i)
    (y : OrientedBasisSpec.pi G Y j) (e : HEq x y) : HEq (G.rep _ _ x) (G.rep _ _ y) := by
  subst j
  rw [eq_of_heq e]

lemma zero_iff [Preadditive H] {i j : ℤ} (h : i = j) (x : G.S i ⟶ Y) (y : G.S j ⟶ Y)
    (e : HEq x y) (f : Y ⟶ E) : x ≫ f = 0 ↔ y ≫ f = 0 := by
  subst j
  rw [eq_of_heq e]

lemma act_left (x : U ⟶ E) (v : 𝟙_ H ⟶ Y) :
    act r (x ≫ (ρ_ E).inv ≫ E ◁ v) = functional r x ≫ (ρ_ E).inv ≫ E ◁ v := by
  rw [act_pre,← act_map,act,← Category.assoc (E ◁ (ρ_ E).inv),← rightUnitor_tensor_inv,
    ← rightUnitor_inv_naturality,functional,Category.assoc,Category.assoc]

end Helpers

theorem result : OrientationMapsSpec.result := by
  intro _ _ _ _ _ _ _ B G W T hB
  have unit := OrientedBottomImage.unit_restriction T
  refine ⟨unit,?_⟩
  intro E r hr
  constructor
  · intro f hf
    unfold Normalized
    rw [← Category.assoc,unit,Category.assoc,Category.assoc,hf.1]
  intro x hx
  obtain ⟨S⟩ := OrientedBasis.stageSystem T
  have layers := OrientedBasis.layersOfOrientation T r x S hB hr hx
  obtain ⟨b,hb,hs⟩ := OrientedBasis.dualOfLayers T r x S layers
  have basis := OrientedBasis.basisOfDual T r x S b hB layers hb
  have inj := coeff_inj r T S b hB hs basis (Z := E) (fun f => functional r f)
    (func_inj r) (fun u f => act_func r u f)
  have self0 : coeff T b (functional r x) 0 = G.zero.hom ≫ r.one := by
    rw [self_coeff r T b hB x hb]
    have h := hb.1 0
    rw [dite_eq_left rfl] at h
    exact h.trans (by exact Category.id_comp _)
  have selfS (j : ℕ) : coeff T b (functional r x) (j+1) = G.rep _ E 0 := by
    rw [self_coeff r T b hB x hb]
    simpa only [dite_eq_right (Nat.succ_ne_zero j)] using hb.1 (j+1)
  let g := fun j : ℕ => lower T (reduce T ≫ W.a 1) (j+1) (b (j+2))
  obtain ⟨q,hw⟩ := OrientedThomWords.exists_words B G W T hB E r hr g
  have hq := OrientedThomBasis.calculation B G W T hB E r hr x hx S b hs hb basis q hw
  have t := tests r W G g q hB hr hw hq
  have c0 : coeff T b (E ◁ W.a 1) 0 = G.rep _ _ (q 0) := by
    rw [universal_coeff,hw.1]
    exact OrientedBottomImage.calculation T hB S E r hr x hx b hs hb
  have cS (j : ℕ) : HEq (coeff T b (E ◁ W.a 1) (j+1))
      (G.rep _ _ (q (Finsupp.single j 1))) := by
    rw [universal_coeff]
    exact (rep_heq (G := G) (Y := E ⊗ W.M) (i := degree (Finsupp.single j 1))
      (j := d (j+1)) (by simp [degree,weight]) _ _ (hw.2.1 j)).symm
  have classify (f : W.M ⟶ E) (hf : RingMap r W f) :
      W.a 1 ≫ f = x ↔ ∀ j, coeff T b (E ◁ W.a 1) (j+1) ≫ functional r f = G.rep _ E 0 := by
    constructor
    · intro e j
      rw [← natural_coeff,e,selfS]
    · intro h
      apply inj
      funext i
      change coeff T b (functional r (W.a 1 ≫ f)) i = coeff T b (functional r x) i
      rw [natural_coeff]
      cases i with
      | zero =>
        rw [c0,self0]
        exact ((t.2.2.2 f).1.mp hf.1).trans (by exact Category.id_comp _)
      | succ j => rw [selfS,h]
  refine ⟨?_,b,hb,basis,inj,self0,selfS,q,hw,hq,t,?_,c0,cS,classify⟩
  · obtain ⟨p,bip,_⟩ := additiveCategory
    have mp : MonoidalPreadditive H := additiveSmash (Exactness.tensorAdjoint (OrientedCapLayers.presentation B hB))
    have iff' (f : W.M ⟶ E) (hf : RingMap r W f) :
        W.a 1 ≫ f = x ↔ ∀ j, value r G q f (Finsupp.single j 1) = 0 := by
      rw [classify f hf]
      apply forall_congr'
      intro j
      rw [rep_zero]
      exact zero_iff (G := G) (i := d (j+1)) (j := degree (Finsupp.single j 1))
        (by simp [degree,weight]) _ _ (cS j) (functional r f)
    obtain ⟨f,⟨hf,ef⟩,unique⟩ := augmentationMap r g q hw t
    exact ⟨f,⟨hf,(iff' f hf).mpr ef⟩,fun l hl => unique l ⟨hl.1,(iff' l hl.1).mp hl.2⟩⟩
  · let := r
    let := W.m
    have el : r.one ≫ (ρ_ E).inv ≫ E ◁ W.m.one =
        (λ_ (𝟙_ H)).inv ≫ (r.one ⊗ₘ W.m.one) := by
      rw [MonoidalCategory.tensorHom_def,← Category.assoc,← Category.assoc,rightUnitor_inv_naturality]
      simp [unitors_inv_equal]
    have eu : W.m.one ≫ gen r W.M = (λ_ (𝟙_ H)).inv ≫ (r.one ⊗ₘ W.m.one) := by
      symm
      rw [gen,MonoidalCategory.tensorHom_def',← Category.assoc,← leftUnitor_inv_naturality,Category.assoc]
    let l := x ≫ (ρ_ E).inv ≫ E ◁ W.m.one
    let u := W.a 1 ≫ gen r W.M
    have hl : Normalized T (inferInstance : MonObj (E ⊗ W.M)) l := by
      unfold Normalized l
      rw [← Category.assoc,hx,Category.assoc,Category.assoc,el]
      rfl
    have hu : Normalized T (inferInstance : MonObj (E ⊗ W.M)) u := by
      unfold Normalized u
      rw [← Category.assoc,unit,Category.assoc,Category.assoc,eu]
      rfl
    have hi : Function.Injective (fun y : Rank W ⟶ E ⊗ W.M => act r y) := by
      intro y y' e
      change act r y = act r y' at e
      rw [← gen_act r y,← gen_act r y',e]
    have hi' := coeff_inj r T S b hB hs basis (Z := E ⊗ W.M) (fun f => act r f)
      hi (fun v f => act_comp r v f)
    have left i : coeff T b (act r l) i =
        coeff T b (functional r x) i ≫ (ρ_ E).inv ≫ E ◁ W.m.one := by
      unfold l
      rw [act_left,coeff,coeff,Category.assoc]
    have right : act r u = E ◁ W.a 1 := by unfold u; rw [act_pre,act_gen,Category.comp_id]
    refine ⟨hl,hu,hi',?_,?_,?_,?_⟩
    · change coeff T b (act r l) 0 = _
      rw [left,self0,Category.assoc,el]
      exact (hw.1.trans (Category.id_comp _)).symm
    · intro j
      obtain ⟨p,bip,_⟩ := additiveCategory
      change coeff T b (act r l) (j+1) = _
      rw [left,selfS,rep_zero,zero_comp,rep_zero]
    · change coeff T b (act r u) 0 = _
      rw [right,c0]
    · intro j
      change HEq (coeff T b (act r u) (j+1)) _
      rw [right]
      exact cS j

end IndexGeometry.TOP05.OrientationMaps
