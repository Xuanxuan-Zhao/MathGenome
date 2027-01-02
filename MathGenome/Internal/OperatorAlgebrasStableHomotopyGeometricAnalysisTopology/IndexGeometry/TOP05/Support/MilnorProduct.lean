import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ModOperations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorConvolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalHomology

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorProduct
open UniversalHomologySpec EMRepresentSpec ModOperationsSpec MilnorSpec
open MilnorDetectionSpec MilnorExpansionSpec MilnorConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev wordPair : MilnorProductSpec.wordPairType := @MilnorProductSpec.wordPair

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ}
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : CoordinatesOnWords a)

lemma supported {d : ℕ} (x : HH E S d) : Supported p d (wordPair ex coord x) := by
  intro W hw
  unfold wordPair MilnorProductSpec.wordPair at hw
  split at hw
  · split at hw
    · exact ⟨by assumption,by assumption⟩
    · contradiction
  · contradiction

lemma stablePair {d : ℕ} (x : HH E S d) (v : StableWord p d) :
    wordPair ex coord x v.val = (coord d).choose (x ≫ evalMap E (a d v)) := by
  classical
  rcases v with ⟨W,hW,hd⟩
  subst d
  have hv : p = 2 → 0 ∉ W := by
    intro he
    subst p
    clear x coord a ex A
    induction W with
    | nil => simp
    | cons i W ih =>
      rw [admissible] at hW
      have hi : i ≠ 0 := by intro h; simp [h] at hW
      simp [hi.symm, ih hW.2]
  unfold wordPair MilnorProductSpec.wordPair
  dsimp only
  rw [dite_eq_left hv,dite_eq_left rfl]
  have eq : (ex W hv).choose =
      Finsupp.single (⟨W,hW,rfl⟩ : StableWord p (weight p W)) 1 := by
    ext v
    rw [(ex W hv).choose_spec.2.1 v hW,Finsupp.single_apply]
    simp only [Subtype.ext_iff,eq_comm]
  rw [eq,Finsupp.sum_single_index (by simp)]
  simp [castGrade]

variable [Fact p.Prime]

lemma empty_of_weight {W : Word} (hw : weight p W = 0) (hv : p = 2 → 0 ∉ W) :
    W = [] := by
  have hp := (Fact.out : p.Prime).two_le
  cases W with
  | nil => rfl
  | cons i W =>
    have hi : 0 < shift p i := by
      unfold shift
      split
      · have h := hv (by assumption)
        simp at h
        omega
      · split
        · decide
        · exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    rw [weight] at hw
    omega

theorem unitLaw : MilnorProductSpec.unitLaw := by
  intro C cat mon sym pre E inst S p add hp ι A a ex coord u
  let v : StableWord p 0 := ⟨[],trivial,rfl⟩
  obtain ⟨d,hc,hd⟩ := (coord 0).choose_spec
  have hu : unit E S u ≠ 0 := by
    intro h
    have e : u.hom ≫ MonObj.one (X := E) = 0 := by
      have hh := congrArg (fun f : HH E S 0 => f ≫ MonObj.mul) h
      simpa [unit,RightBasisSpec.etaL,Category.assoc,MonObj.mul_one] using hh
    have hz : MonObj.one (X := E) = 0 := by
      apply (cancel_epi u.hom).mp
      rw [e,Limits.comp_zero]
    have hv : S (↑(0 : ℕ)) ◁ MonObj.one (X := E) = 0 := by
      rw [hz]; exact (tensorLeft _).map_zero _ _
    have hzgen : (ρ_ (S (↑(0 : ℕ)))).inv ≫ S (↑(0 : ℕ)) ◁ MonObj.one (X := E) = 0 := by
      rw [hv,Limits.comp_zero]
    exact zero_ne_one (((map_zero (coord 0).choose).symm.trans
      (congrArg (coord 0).choose hzgen.symm)).trans hc)
  refine ⟨d (unit E S u) v,?_,?_⟩
  · intro h
    apply hu
    apply d.injective
    rw [map_zero]
    funext z
    rw [show z = v from Subtype.ext (UniversalHomology.zero_word
      (Fact.out : p.Prime).two_le z)]
    exact h
  intro W
  by_cases he : W = []
  · subst W
    rw [delta,ite_eq_left rfl,mul_one,hd]
    exact stablePair ex coord _ v
  · rw [delta,ite_eq_right he,mul_zero]
    by_contra hn
    have h := supported ex coord (unit E S u) W hn
    exact he (empty_of_weight h.1 h.2)

open ModOperations.Pairings

/-- Spectral representative obtained by the fixed expansion in stable words. -/
def expanded (a : Words E S p) (W : Word) (hv : p = 2 → 0 ∉ W) :
    E ⟶ S (weight p W) ⊗ E :=
  (ex W hv).choose.sum fun v r => r.val • a _ v

lemma offDegree (hd : Duality E S (field.{0} p)) {d : ℕ}
    (x : HH E S d) (W : Word) (hv : p = 2 → 0 ∉ W) (hne : weight p W ≠ d) :
    x ≫ evalMap E (expanded ex a W hv) = 0 := by
  obtain ⟨_,h,_⟩ := hd.2 (weight p W)
  exact (h d (by omega)).elim _ _

variable [∀ Z : C, (tensorRight Z).Additive]

lemma expandedPair {W : Word} (x : HH E S (weight p W)) (hv : p = 2 → 0 ∉ W) :
    (coord _).choose (x ≫ evalMap E (expanded ex a W hv)) = wordPair ex coord x W := by
  classical
  unfold wordPair MilnorProductSpec.wordPair
  rw [dite_eq_left hv,dite_eq_left rfl]
  let L := value (x ≫ (β_ E E).hom) (S (weight p W))
  have he (f : E ⟶ S (weight p W) ⊗ E) : x ≫ evalMap E f = L f := by
    simp only [evalMap,L,value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Category.assoc]
  simp only [expanded,Finsupp.sum,castGrade,he,map_sum,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

lemma evaluated {W : Word} (x : HH E S (weight p W)) (hv : p = 2 → 0 ∉ W) :
    x ≫ evalMap E (expanded ex a W hv) =
      (wordPair ex coord x W).val • gen (S (weight p W)) E := by
  obtain ⟨_,hc,_⟩ := (coord (weight p W)).choose_spec
  apply (coord (weight p W)).choose.injective
  rw [expandedPair,map_nsmul]
  unfold gen
  rw [hc,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

lemma splitScale (W : Word) (r : ZMod p) (f : Word → Word → ZMod p) :
    splitSum p W (fun U V => r * f U V) = r * splitSum p W f := by
  induction W generalizing f with
  | nil => rfl
  | cons i W ih =>
    cases i with
    | zero =>
      rw [splitSum,splitSum]
      split
      · simp
      simp only [mul_add,← ih]
      congr 1
      apply congrArg (splitSum p W)
      funext U V
      exact mul_left_comm _ _ _
    | succ i =>
      rw [splitSum,splitSum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => ih _

/-- A homogeneous additive test of the operated class. -/
def readAt (a : Words E S p) {d : ℕ} (x : HH E S d) (L : (S d ⟶ S d ⊗ E) →+ ZMod p)
    (W : Word) : ZMod p := by
  classical
  exact if hv : p = 2 → 0 ∉ W then
    if h : weight p W = d then
      L (x ≫ evalMap E (h ▸ expanded ex a W hv))
    else 0
  else 0

lemma readAt_eq {d : ℕ} (x : HH E S d) (L : (S d ⟶ S d ⊗ E) →+ ZMod p)
    (W : Word) : readAt ex a x L W = L (gen (S d) E) * wordPair ex coord x W := by
  classical
  by_cases hv : p = 2 → 0 ∉ W
  · by_cases h : weight p W = d
    · subst d
      unfold readAt
      rw [dite_eq_left hv,dite_eq_left rfl]
      rw [evaluated ex coord x hv,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
    · simp [readAt,wordPair,MilnorProductSpec.wordPair,h]
  · simp [readAt,wordPair,MilnorProductSpec.wordPair,hv]

/-- It suffices to compare additive tests in a fixed bidegree on valid words.
The tests may use different sphere coordinates on the three factors. -/
lemma ofTests {i j : ℕ} (m : Join S) (x : HH E S i) (y : HH E S j)
    (L : (S (↑(i+j : ℕ)) ⟶ S (↑(i+j : ℕ)) ⊗ E) →+ ZMod p)
    (F : (S i ⟶ S i ⊗ E) →+ ZMod p) (G : (S j ⟶ S j ⊗ E) →+ ZMod p)
    (hl : L (gen _ E) ≠ 0) (hf : F (gen _ E) ≠ 0) (hg : G (gen _ E) ≠ 0)
    (test : ∀ W, weight p W = i+j → (p = 2 → 0 ∉ W) →
      readAt ex a (mul E S m x y) L W =
        convolution p (readAt ex a x F) (readAt ex a y G) W) :
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ W, wordPair ex coord (mul E S m x y) W =
      r * convolution p (wordPair ex coord x) (wordPair ex coord y) W := by
  refine ⟨(F (gen _ E) * G (gen _ E)) / L (gen _ E),div_ne_zero (mul_ne_zero hf hg) hl,?_⟩
  intro W
  by_cases hw : weight p W = i+j ∧ (p = 2 → 0 ∉ W)
  · have h := test W hw.1 hw.2
    rw [readAt_eq ex coord] at h
    have hh : ∀ U V, readAt ex a x F U * readAt ex a y G V =
        F (gen _ E) * G (gen _ E) * (wordPair ex coord x U * wordPair ex coord y V) := by
      intro U V
      rw [readAt_eq ex coord,readAt_eq ex coord,mul_mul_mul_comm]
    unfold convolution at *
    simp only [hh,splitScale] at h
    rw [div_mul_eq_mul_div,eq_div_iff hl,mul_comm]
    exact h
  · have h := (MilnorConvolution.closure p Fact.out i j _ _
      (supported ex coord x) (supported ex coord y)).1
    rw [not_ne_iff.mp (mt (supported ex coord (mul E S m x y) W) hw),
      not_ne_iff.mp (mt (h W) hw),mul_zero]

/-- Extend the universal comparison from stable basis elements to all words,
with the same join, using additivity in the operation slot. -/
lemma compareExpanded [∀ Z : C, (tensorLeft Z).Additive] {X : C} {n : ℕ}
    (x : X ⟶ S n ⊗ E) (t : Join S)
    (L : ∀ j : ℕ, UniversalHomologySpec.Group p n (n+j) →+ (X ⟶ S (↑(n+j : ℕ)) ⊗ E))
    (cmp : ∀ j (v : StableWord p j),
      L j (stableValue (A n) (ι (ZMod p) n) v) =
        composeOp E (a j v) x ≫ (t n j).inv ▷ E)
    (W : Word) (hv : p = 2 → 0 ∉ W) :
    L (weight p W) (act (A n) (ι (ZMod p) n) W) =
      composeOp E (expanded ex a W hv) x ≫ (t n (weight p W)).inv ▷ E := by
  let j := weight p W
  let T : (E ⟶ S j ⊗ E) →+ (X ⟶ S (↑(n+j : ℕ)) ⊗ E) :=
    { toFun := fun f => composeOp E f x ≫ (t n j).inv ▷ E
      map_zero' := by
        have hz : S n ◁ (0 : E ⟶ S j ⊗ E) = 0 := (tensorLeft _).map_zero _ _
        simp [composeOp,hz]
      map_add' := by
        intro f g
        have he : S n ◁ (f+g) = S n ◁ f + S n ◁ g := (tensorLeft _).map_add
        simp only [composeOp,he,Preadditive.add_comp,Preadditive.comp_add] }
  change _ = T (expanded ex a W hv)
  rw [(ex W hv).choose_spec.1 n]
  simp only [expanded,Finsupp.sum,map_sum,map_nsmul,cmp]
  rfl

open JointGeometry.Spectra.Specs HomologicalComplex EMNormalization
open ProductSpec SmashSpec Cohomology

def upCoeff (p : ℕ) : ZMod p →ₗ[ℤ] field.{0} p :=
  AddEquiv.ulift.symm.toAddMonoidHom.toIntLinearMap

lemma lift_eq {X : BasedSpace.{0}} {n : ℕ} {x : H X (ZMod p) n}
    {y : H X (field.{0} p) n} (h : liftClass x y) :
    changeH (upCoeff p) X n x = y := by
  obtain ⟨b,c,rfl,rfl,hv⟩ := h
  have e : cyclesMap (coeffCochains (upCoeff p) X) (n : ℤ) b = c := by
    apply (ModuleCat.mono_iff_injective
      ((RC (pt X) (field.{0} p)).iCycles (n : ℤ))).mp inferInstance
    apply LinearMap.ext
    intro u
    obtain ⟨z,rfl⟩ := (RelativeLaws.coordinates (pt X) n).1 u
    change rVal _ _ n (cyclesMap (coeffCochains (upCoeff p) X) (n : ℤ) b) z =
      rVal _ _ n c z
    rw [coeff_val]
    exact congrArg ULift.up (hv z).symm
  subst c
  exact congrArg (fun f => f b) (homologyπ_naturality (coeffCochains (upCoeff p) X) (n : ℤ))

lemma universalExpanded [∀ Z : C, (tensorLeft Z).Additive] {X : C} {n : ℕ}
    (e : ∀ j : ℕ, H (K (ZMod p) n) (field.{0} p) (n+j) ≃+ (X ⟶ S (↑(n+j : ℕ)) ⊗ E))
    (x : X ⟶ S n ⊗ E) (t : Join S)
    (cmp : ∀ j (v : StableWord p j), ∃ y : H (K (ZMod p) n) (field.{0} p) (n+j),
      liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
      e j y = composeOp E (a j v) x ≫ (t n j).inv ▷ E)
    (W : Word) (hv : p = 2 → 0 ∉ W) :
    e (weight p W) (changeH (upCoeff p) _ _ (act (A n) (ι (ZMod p) n) W)) =
      composeOp E (expanded ex a W hv) x ≫ (t n (weight p W)).inv ▷ E := by
  let L (j : ℕ) := (e j).toAddMonoidHom.comp
    (changeH (upCoeff p) (K (ZMod p) n) (n+j)).hom.toAddMonoidHom
  apply compareExpanded ex x t L _ W hv
  intro j v
  obtain ⟨y,hy,he⟩ := cmp j v
  exact (congrArg (e j) (lift_eq hy)).trans he

open RightBasisSpec

lemma extendAlong {T U : C} (f : T ⟶ U) :
    RightBasisSpec.extend E (f ≫ gen U E) = f ▷ E := by
  have h : RightBasisSpec.extend E (gen U E) = 𝟙 _ := RightBasis.extendGenerator U E
  calc
    _ = f ▷ E ≫ RightBasisSpec.extend E (gen U E) := by
      simp only [RightBasisSpec.extend,comp_whiskerRight,Category.assoc]
    _ = _ := by rw [h,Category.comp_id]

/-- Changing the identification of an output sphere acts by one unit on
all maps into that suspension, independently of the source and the word. -/
lemma joinScale (hd : Duality E S (field.{0} p)) {T : C} {r : ℤ}
    (f g : T ≅ S r) :
    ∃ z : ℤ, (z : ZMod p) ≠ 0 ∧ ∀ (X : C) (x : X ⟶ T ⊗ E),
      x ≫ f.hom ▷ E = z • (x ≫ g.hom ▷ E) := by
  obtain ⟨c,_⟩ := hd.2 r
  obtain ⟨d,hd'⟩ := ModOperations.normalize (c.trans AddEquiv.ulift)
  have hn : f.hom ≫ gen (S r) E ≠ 0 := by
    intro h
    have he : gen (S r) E = 0 := (cancel_epi f.hom).mp (h.trans (Limits.comp_zero).symm)
    exact one_ne_zero (hd'.symm.trans ((congrArg d he).trans (map_zero d)))
  obtain ⟨z,hz,he⟩ := unitCoordinates hd g _ hn
  have hh := congrArg (RightBasisSpec.extend E) he
  rw [extendScalar,extendAlong,extendAlong] at hh
  refine ⟨z,hz,fun X x => ?_⟩
  rw [hh,Preadditive.comp_zsmul]

def moveOp {i j : ℤ} (h : i = j) (b : E ⟶ S i ⊗ E) : E ⟶ S j ⊗ E := h ▸ b

lemma shiftComparison (hd : Duality E S (field.{0} p))
    (t : Join S) (n d : ℕ) {k : ℤ} (hk : (d : ℤ) = k)
    (f : S n ⊗ S k ≅ S (↑(n+d : ℕ))) :
    ∃ z : ℤ, (z : ZMod p) ≠ 0 ∧ ∀ (X : C) (x : X ⟶ S n ⊗ E)
      (b : E ⟶ S d ⊗ E),
      composeOp E (moveOp (S := S) hk b) x ≫ f.hom ▷ E =
        z • (composeOp E b x ≫ (t n d).inv ▷ E) := by
  subst k
  obtain ⟨z,hz,h⟩ := joinScale hd f (t n d).symm
  exact ⟨z,hz,fun X x b => h X (composeOp E b x)⟩

open TheoriesSpec ExactSpec

lemma actionAt (hd : Duality E S (field.{0} p)) {D : CW.{0} → C}
    (g : Grades S) (w : Operations E S (field.{0} p))
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
    (ha : ∀ k l b n (X : CW.{0}) x,
      e (l+n) X ((w k l b).val n X.val X.property.2 x) =
        composeOp E b (e (k+n) X x) ≫ (g (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E)
    (t : Join S) (n d : ℕ) :
    ∃ z : ℤ, (z : ZMod p) ≠ 0 ∧ ∀ (X : CW.{0}) (x : H X.val (field.{0} p) n)
      (b : E ⟶ S d ⊗ E),
      e (n+d) X ((w n (n+d) (moveOp (S := S) (by omega) b)).val 0 X.val X.property.2 x) =
        z • (composeOp E b (e n X x) ≫ (t n d).inv ▷ E) := by
  obtain ⟨z,hz,h⟩ := shiftComparison hd t n d (by omega) (ModOperationsSpec.plus S g n (n+d))
  refine ⟨z,hz,fun X x b => ?_⟩
  exact (ha n (n+d) _ 0 X x).trans (h (D X) (e n X x) b)

/-- One factor for every word of degree d, on the lifted universal input. -/
lemma universalActionAt [∀ Z : C, (tensorLeft Z).Additive]
    (hd : Duality E S (field.{0} p)) {D : CW.{0} → C}
    (g : Grades S) (w : Operations E S (field.{0} p))
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
    (ha : ∀ k l b n (X : CW.{0}) x,
      e (l+n) X ((w k l b).val n X.val X.property.2 x) =
        composeOp E b (e (k+n) X x) ≫ (g (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E)
    (t : Join S) (n : ℕ) (hx : IsObject (K (ZMod p) n))
    (x : H (K (ZMod p) n) (field.{0} p) n) (hl : liftClass (ι (ZMod p) n) x)
    (cmp : ∀ j (v : StableWord p j), ∃ y : H (K (ZMod p) n) (field.{0} p) (n+j),
      liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
      e (n+j) ⟨_,hx⟩ y = composeOp E (a j v) (e n ⟨_,hx⟩ x) ≫ (t n j).inv ▷ E) (d : ℕ) :
    ∃ z : ℤ, (z : ZMod p) ≠ 0 ∧ ∀ (W : Word) (hv : p = 2 → 0 ∉ W),
      weight p W = d →
      (w n (n+weight p W) (moveOp (S := S) (by omega) (expanded ex a W hv))).val
        0 _ hx.2 (changeH (upCoeff p) _ n (ι (ZMod p) n)) =
      z • changeH (upCoeff p) _ _ (act (A n) (ι (ZMod p) n) W) := by
  obtain ⟨z,hz,h⟩ := actionAt hd g w e ha t n d
  refine ⟨z,hz,?_⟩
  intro W hv hw
  subst d
  let X : CW.{0} := ⟨_,hx⟩
  apply (e (n+weight p W) X).injective
  erw [lift_eq hl,map_zsmul]
  exact (h X x (expanded ex a W hv)).trans
    (congrArg (z • ·) (universalExpanded ex (fun j => e (n+j) X) (e n X x) t cmp W hv).symm)

def downCoeff (p : ℕ) : field.{0} p →ₗ[ℤ] ZMod p :=
  AddEquiv.ulift.toAddMonoidHom.toIntLinearMap

lemma up_down {X : BasedSpace.{0}} {n : ℕ} (x : H X (field.{0} p) n) :
    changeH (upCoeff p) X n (changeH (downCoeff p) X n x) = x := by
  have h : coeffCochains (downCoeff p) X ≫ coeffCochains (upCoeff p) X =
      𝟙 (RC (pt X) (field.{0} p)) := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro v
    rfl
  change (homologyMap (coeffCochains (downCoeff p) X) (n : ℤ) ≫
    homologyMap (coeffCochains (upCoeff p) X) _) x = _
  rw [← homologyMap_comp,h,homologyMap_id]
  rfl

abbrev WordAction (p : ℕ) := ∀ {X : BasedSpace.{0}} {n : ℕ},
  H X (ZMod p) n → (W : Word) → H X (ZMod p) (degree p n W)

def PullsWords (A : ∀ n, Action p n) (T : WordAction p) : Prop :=
  ∀ {X : BasedSpace.{0}} {n : ℕ} (f : BasedMap X (K (ZMod p) n))
    (x : Group p n n) W, T (pullH f (ZMod p) n x) W =
      pullH f (ZMod p) _ (act (A n) x W)

open OddPowerSpec UniversalOddIndependence

lemma pullsOdd (hp : p ≠ 2) {P : Powers.{0} p} {B : Beta.{0} p}
    (hP : Laws P) (hB : IsBeta B) :
    PullsWords (fun n => powers P B n hp)
      (fun {X n} x => testAct (X := pt X) (m := n) P B hp x) :=
  fun f x W => testAct_pull hp hP hB (pointed f) x W

open UniversalSquareStep (square square_nat)

def sqWord (Q : SteenrodSpec.Squares) {X : BasedSpace.{0}} {n : ℕ}
    (x : H X (ZMod 2) n) : (W : Word) → H X (ZMod 2) (degree 2 n W)
  | [] => x
  | i :: W => regrade (by unfold degree; rw [weight]; unfold UniversalHomologySpec.shift; simp; omega)
      (square Q i _ X (sqWord Q x W))

lemma pullsTwo (Q : SteenrodSpec.Squares) : PullsWords (squares Q) (@sqWord Q) := by
  intro X n f x W
  induction W with
  | nil => rfl
  | cons i W ih =>
    rw [sqWord,act,ih,← square_nat,OddPower.pull_grade]
    rfl

def liftedWord (T : WordAction p) {X : BasedSpace.{0}} {n : ℕ}
    (x : H X (field.{0} p) n) (W : Word) :=
  changeH (upCoeff p) X _ (T (changeH (downCoeff p) X n x) W)

lemma orient_ne (p : ℕ) [Fact p.Prime] (n : ℕ) : (orient n : ZMod p) ≠ 0 := by
  intro h
  have e := congrArg (fun z : ℤ => (z : ZMod p)) (ModOperations.twiceOrient n)
  simp [h] at e
lemma rightActionAt [∀ Z : C, (tensorLeft Z).Additive]
    (hd : Duality E S (field.{0} p)) {D : CW.{0} → C}
    (g : Grades S) (w : Operations E S (field.{0} p))
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
    (ha : ∀ k l b n (X : CW.{0}) x,
      e (l+n) X ((w k l b).val n X.val X.property.2 x) =
        composeOp E b (e (k+n) X x) ≫ (g (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E)
    (t : Join S) (n : ℕ) (hx : IsObject (K (ZMod p) n))
    (x : H (K (ZMod p) n) (field.{0} p) n) (hl : liftClass (ι (ZMod p) n) x)
    (cmp : ∀ j (v : StableWord p j), ∃ y : H (K (ZMod p) n) (field.{0} p) (n+j),
      liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
      e (n+j) ⟨_,hx⟩ y = composeOp E (a j v) (e n ⟨_,hx⟩ x) ≫ (t n j).inv ▷ E) (d : ℕ) (hr : Represents ι) {T : WordAction p} (ht : PullsWords A T) :
    ∃ z : ℤ, (z : ZMod p) ≠ 0 ∧ ∀ (W : Word) (hv : p = 2 → 0 ∉ W),
      weight p W = d → ∀ (Y : BasedSpace.{0}) (hy : Nonempty (Spaces.basedCells Y))
      (y : H Y (field.{0} p) n),
      applyRight E S p w n (n+weight p W)
        (moveOp (S := S) (by omega) (expanded ex a W hv)) Y hy (orient n • y) =
      z • liftedWord T y W := by
  obtain ⟨z,hz,h⟩ := universalActionAt ex hd g w e ha t n hx x hl cmp d
  refine ⟨orient (n+d) * z,by rw [Int.cast_mul]; exact mul_ne_zero (orient_ne p _) hz,?_⟩
  intro W hv hw Y hy y
  subst d
  obtain ⟨b,hb,_⟩ := hr (ZMod p) n Y hy
  obtain ⟨q,hq⟩ := b.surjective (changeH (downCoeff p) Y n y)
  obtain ⟨f,rfl⟩ := Quotient.mk_surjective q
  have hf : pullH f (ZMod p) n (ι (ZMod p) n) = changeH (downCoeff p) Y n y :=
    (hb f).symm.trans hq
  have hu : y = pullH f (field.{0} p) n (changeH (upCoeff p) _ n (ι (ZMod p) n)) :=
    (up_down y).symm.trans ((congrArg (changeH (upCoeff p) Y n) hf.symm).trans
      (coeff_natural _ f _))
  let op := w n (n+weight p W) (moveOp (S := S) (by omega) (expanded ex a W hv))
  change orient (n+weight p W) • op.val 0 Y hy (orient n • orient n • y) = _
  rw [ModOperations.orient_cancel,mul_smul]
  apply congrArg (orient (n+weight p W) • ·)
  unfold liftedWord
  rw [← hf,ht f]
  conv_lhs => rw [hu]
  have hn := op.property.1 0 Y _ hy hx.2 f (changeH (upCoeff p) _ n (ι (ZMod p) n))
  refine hn.trans ?_
  rw [h W hv rfl,map_zsmul]
  exact congrArg (z • ·) (coeff_natural _ f _).symm

open Finset.HasAntidiagonal

lemma splitAdd (W : Word) (f g : Word → Word → ZMod p) :
    splitSum p W (fun U V => f U V + g U V) = splitSum p W f + splitSum p W g := by
  induction W generalizing f g with
  | nil => rfl
  | cons i W ih =>
    cases i with
    | zero =>
      simp only [splitSum,mul_add,ih]
      split <;> abel
    | succ i => simp only [splitSum,ih,Finset.sum_add_distrib]

lemma splitFinite {I : Type} (s : Finset I) (W : Word) (f : I → Word → Word → ZMod p) :
    splitSum p W (fun U V => ∑ i ∈ s, f i U V) =
      ∑ i ∈ s, splitSum p W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MilnorConvolution.cz]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,splitAdd,ih]

/-- The first argument consists of the operations still to be applied to
the external product. The other two record the words on its factors. -/
def LetterCartan (p n : ℕ) (F : Word → Word → Word → ZMod p) : Prop :=
  (∀ R U V, p ≠ 2 → F (R ++ [0]) U V =
    F R (0::U) V + (-1)^(n + weight p U) * F R U (0::V)) ∧
  ∀ R U V i, F (R ++ [i+1]) U V =
    ∑ t ∈ antidiagonal (i+1), F R (takePower t.1 U) (takePower t.2 V)

def signRight (p n : ℕ) (V : Word) : ZMod p := (-1)^(n * weight p V)

lemma signPower (p n i : ℕ) (V : Word) :
    signRight p n (takePower i V) = signRight p n V := by
  unfold signRight
  rw [MilnorConvolution.wt,Nat.mul_add,pow_add]
  by_cases hp : p = 2
  · subst p
    have h : (-1 : ZMod 2) = 1 := by decide
    simp [h]
  rw [ite_eq_right hp,show n * (2*i*(p-1)) = 2*(n*i*(p-1)) by ring,pow_mul]
  simp

lemma iterateCartan {n : ℕ} {F : Word → Word → Word → ZMod p}
    (h : LetterCartan p n F) (W : Word) (hv : p = 2 → 0 ∉ W) (R : Word) :
    F (R ++ W) [] [] = splitSum p W (fun U V => signRight p n V * F R U V) := by
  induction W generalizing R with
  | nil => simp [splitSum,signRight,weight]
  | cons i W ih =>
    have ht : p = 2 → 0 ∉ W := fun e he => hv e (List.mem_cons_of_mem _ he)
    rw [show R ++ i :: W = (R ++ [i]) ++ W by simp,ih ht]
    cases i with
    | zero =>
      have hp : p ≠ 2 := fun e => hv e (by simp)
      rw [splitSum,ite_eq_right hp,← splitAdd]
      apply congrArg (splitSum p W)
      funext U V
      rw [h.1 R U V hp,signRight,signRight,weight,UniversalHomologySpec.shift,
        ite_eq_right hp,ite_eq_left rfl,Nat.mul_add,mul_one,pow_add,pow_add]
      ring
    | succ i =>
      rw [splitSum,← splitFinite (antidiagonal (i+1)) W (fun t U V =>
        signRight p n (takePower t.2 V) * F R (takePower t.1 U) (takePower t.2 V))]
      apply congrArg (splitSum p W)
      funext U V
      rw [h.2,Finset.mul_sum]
      simp only [signPower]

/-- The sign depending on the initial left degree becomes constant
on the surviving right degree. -/
lemma pairedOfCartan {n i j : ℕ} (m : Join S) (x : HH E S i) (y : HH E S j)
    (F : Word → Word → Word → ZMod p) (h : LetterCartan p n F)
    (r s : ZMod p) (hr : r ≠ 0) (hs : s ≠ 0)
    (hout : ∀ W, weight p W = i+j → (p = 2 → 0 ∉ W) →
      F W [] [] = r * wordPair ex coord (mul E S m x y) W)
    (hin : ∀ U V, F [] U V = s * (wordPair ex coord x U * wordPair ex coord y V)) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∀ W,
      wordPair ex coord (mul E S m x y) W =
        z * convolution p (wordPair ex coord x) (wordPair ex coord y) W := by
  let t := (-1 : ZMod p)^(n*j) * s
  have ht : t ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs
  refine ⟨t/r,div_ne_zero ht hr,?_⟩
  intro W
  by_cases hw : weight p W = i+j ∧ (p = 2 → 0 ∉ W)
  · have he := iterateCartan h W hw.2 []
    have eq (U V : Word) : signRight p n V * F [] U V =
        t * (wordPair ex coord x U * wordPair ex coord y V) := by
      rw [hin]
      by_cases hv : wordPair ex coord y V = 0
      · simp [hv]
      rw [signRight,(supported ex coord y V hv).1,← mul_assoc]
    simp only [List.nil_append,hout W hw.1 hw.2,eq,splitScale] at he
    rw [div_mul_eq_mul_div,eq_div_iff hr,mul_comm]
    exact he
  · have hcl := (MilnorConvolution.closure p Fact.out i j _ _
      (supported ex coord x) (supported ex coord y)).1
    rw [not_ne_iff.mp (mt (supported ex coord (mul E S m x y) W) hw),
      not_ne_iff.mp (mt (hcl W) hw),mul_zero]

variable [∀ Z : C, (tensorLeft Z).Additive]

lemma shiftGen {T U V : C} (m : T ⊗ U ≅ V) :
    shifted m (gen U E) = m.hom ≫ gen V E := by
  rw [← genNat,shifted,gen,gen,rightUnitor_tensor_inv]
  simp only [whiskerLeft_comp,Category.assoc,associator_inv_naturality_right_assoc]

lemma shiftScalar {T X U V : C} (m : T ⊗ U ≅ V) (k : ℤ) (f : X ⟶ U ⊗ E) :
    shifted m (k • f) = k • shifted m f := by
  have h : T ◁ (k • f) = k • T ◁ f := (tensorLeft _).map_zsmul
  rw [shifted,shifted,h,Preadditive.zsmul_comp]

lemma shiftAlong {T X U V : C} (m : T ⊗ U ≅ V) (f : X ⟶ U) :
    shifted m (f ≫ gen U E) = T ◁ f ≫ m.hom ≫ gen V E := by
  rw [← shiftGen,shifted,shifted,whiskerLeft_comp,Category.assoc]

def moveIso {d : ℕ} {k : ℤ} (hk : (d : ℤ) = k) {X : C} (f : X ≅ S d) : X ≅ S k := hk ▸ f

lemma shiftedEval {d : ℕ} {k : ℤ} (hk : (d : ℤ) = k)
    {T X V : C} (m : T ⊗ S k ≅ V) (f : X ≅ S d) (x : HH E S d)
    (b : E ⟶ S d ⊗ E) (r : ZMod p)
    (h : x ≫ evalMap E b = r.val • gen (S d) E) :
    shifted m (f.hom ≫ x ≫ evalMap E (moveOp (S := S) hk b)) =
      (r.val : ℤ) • ((((tensorLeft T).mapIso (moveIso (S := S) hk f)) ≪≫ m).hom ≫ gen V E) := by
  subst k
  unfold moveOp
  simp only [h,Preadditive.comp_nsmul]
  rw [← natCast_zsmul,shiftScalar,shiftAlong]
  exact congrArg ((r.val : ℤ) • ·) (Category.assoc _ _ _).symm

lemma sphereTest (hd : Duality E S (field.{0} p)) {X : C} {d : ℤ} (u : X ≅ S d) :
    ∃ L : (X ⟶ S d ⊗ E) →+ ZMod p, ∀ v : X ≅ S d, L (v.hom ≫ gen (S d) E) ≠ 0 := by
  obtain ⟨c,_⟩ := hd.2 d
  obtain ⟨b,hb⟩ := ModOperations.normalize (c.trans AddEquiv.ulift)
  let L : (X ⟶ S d ⊗ E) →+ ZMod p :=
    { toFun := fun x => b (u.inv ≫ x)
      map_zero' := by simp
      map_add' := by intros; rw [Preadditive.comp_add,map_add] }
  refine ⟨L,fun v h => ?_⟩
  have hz : u.inv ≫ v.hom ≫ gen (S d) E = 0 := b.injective (h.trans (map_zero b).symm)
  rw [← Category.assoc] at hz
  have he : gen (S d) E = 0 := (cancel_epi (u.inv ≫ v.hom)).mp (hz.trans (Limits.comp_zero).symm)
  exact one_ne_zero (hb.symm.trans ((congrArg b he).trans (map_zero b)))

lemma testCross {T U X Y V : C} (f : X ≅ T) (g : Y ≅ U) (m : T ⊗ U ≅ V)
    (r s : ZMod p) (L : (X ⊗ Y ⟶ V ⊗ E) →+ ZMod p) :
    L (cross E ((r.val : ℤ) • (f.hom ≫ gen T E)) ((s.val : ℤ) • (g.hom ≫ gen U E)) ≫
      m.hom ▷ E) = L (((f ⊗ᵢ g) ≪≫ m).hom ≫ gen V E) * (r*s) := by
  have h : cross E (f.hom ≫ gen T E) (g.hom ≫ gen U E) =
      (f.hom ⊗ₘ g.hom) ≫ cross E (gen T E) (gen U E) := by
    simp only [ModOperationsSpec.cross,← tensorHom_comp_tensorHom,Category.assoc]
  rw [crossScalars,Preadditive.zsmul_comp,h,genCross,Category.assoc,genNat,
    ← Category.assoc,map_zsmul,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_comm]
  rfl

def operated (a : Words E S p) (W : Word) (hv : p = 2 → 0 ∉ W) (n : ℕ) :=
  moveOp (S := S) (j := (↑(n + weight p W : ℕ) : ℤ) - n)
    (by omega) (expanded ex a W hv)

def slotIso (S : ℤ → C) (g : Grades S) (n i : ℕ) :=
  (tensorLeft (S n)).mapIso (moveIso (S := S) (d := i)
    (k := (↑(n+i : ℕ) : ℤ) - n) (by omega) (Iso.refl _)) ≪≫
      ModOperationsSpec.plus S g n (n+i)

lemma slotEval (g : Grades S) (n : ℕ) (W : Word) (hv : p = 2 → 0 ∉ W)
    (x : HH E S (weight p W)) :
    shifted (ModOperationsSpec.plus S g n (n+weight p W))
      (x ≫ evalMap E (operated ex a W hv n)) =
    ((wordPair ex coord x W).val : ℤ) •
      ((slotIso S g n (weight p W)).hom ≫ gen _ E) := by
  simpa only [slotIso,operated,Iso.refl_hom,Category.id_comp] using
    shiftedEval (S := S) (by omega) (ModOperationsSpec.plus S g n (n+weight p W))
      (Iso.refl _) x _ _ (evaluated ex coord x hv)

lemma slotZero (hd : Duality E S (field.{0} p)) (g : Grades S) (n : ℕ)
    (W : Word) (hv : p = 2 → 0 ∉ W) {d : ℕ} (x : HH E S d) (hw : weight p W ≠ d) :
    shifted (ModOperationsSpec.plus S g n (n+weight p W))
      (x ≫ evalMap E (operated ex a W hv n)) = 0 := by
  obtain ⟨_,h,_⟩ := hd.2 ((↑(n+weight p W : ℕ) : ℤ) - n)
  have he : x ≫ evalMap E (operated ex a W hv n) = 0 := (h d (by omega)).elim _ _
  rw [he,shifted]
  have hz : S n ◁ (0 : S d ⟶ S ((↑(n+weight p W : ℕ) : ℤ) - n) ⊗ E) = 0 :=
    (tensorLeft _).map_zero _ _
  rw [hz,Limits.zero_comp]

def totalSlotIso (S : ℤ → C) (g : Grades S) (m : Join S) (n l i j : ℕ) :=
  (tensorLeft (S n ⊗ S l)).mapIso (moveIso (S := S) (d := i+j)
    (k := (↑(n+l+(i+j) : ℕ) : ℤ) - ↑(n+l : ℕ)) (by omega) (m i j).symm) ≪≫
      totalIso S g n l (n+l+(i+j))

lemma totalSlotEval (g : Grades S) (m : Join S) (n l : ℕ) {i j : ℕ}
    (x : HH E S i) (y : HH E S j) (b : E ⟶ S (↑(i+j : ℕ)) ⊗ E) (r : ZMod p)
    (h : mul E S m x y ≫ evalMap E b = r.val • gen _ E) :
    shifted (totalIso S g n l (n+l+(i+j)))
      ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ MonObj.mul ≫
        evalMap E (moveOp (S := S) (by omega) b)) =
      (r.val : ℤ) • ((totalSlotIso S g m n l i j).hom ≫ gen _ E) := by
  have he := shiftedEval (S := S) (by omega) (totalIso S g n l (n+l+(i+j)))
    (m i j).symm (mul E S m x y) b r h
  simpa only [totalSlotIso,MilnorSpec.mul,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc] using he

open SpaceBridge P202Specs.RelativeSingularChains Top03.Products.Expected
set_option backward.defeqAttrib.useBackward true

/-- Identify smash cohomology with the relative group for the two open
thickenings. In these coordinates an exterior class is the ordinary cross. -/
lemma thickCoordinates {X Y : BasedSpace.{0}} (hx : Nonempty (Spaces.basedCells X))
    (hy : Nonempty (Spaces.basedCells Y)) (B : Type) [AddCommGroup B] :
    ∃ L : ∀ d : ℕ, H (smash X Y) B d ≃+
      Chains.relativeCohomology (productSubspaces (thick X) (thick Y)).unionPair B d,
      (∀ (d : ℕ) (w : Chains.relativeCohomology (fat X Y) B d) (z : H (smash X Y) B d), hPull (forgetK X Y) B d w = hPull (collapse X Y) B d z →
        L d z = hPull (downProd X Y) B d w) ∧
      ∀ (b : B →ₗ[ℤ] B →ₗ[ℤ] B) (i j : ℕ) (x : H X B i) (y : H Y B j)
        (z : H (smash X Y) B (i+j)) (μ : CrossOp (thick X) (thick Y) B B B i j),
        RepresentsCross _ _ b i j μ → Exterior b x y z →
        L (i+j) z = μ (hPull (down X) B i x) (hPull (down Y) B j y) := by
  obtain ⟨o,r,h⟩ := EMSmashDetection.comparison X Y hx hy
  obtain ⟨_,_,hd,hf,hc⟩ := h B
  let D (d : ℕ) := AddEquiv.ofBijective (hPull (downProd X Y) B d) (EMExternal.bijective _ d hd)
  let F (d : ℕ) := AddEquiv.ofBijective (hPull (forgetK X Y) B d) (EMExternal.bijective _ d hf)
  let G (d : ℕ) := AddEquiv.ofBijective (hPull (collapse X Y) B d) (EMExternal.bijective _ d hc)
  let L (d : ℕ) := ((G d).trans (F d).symm).trans (D d)
  have eq (d : ℕ) (w : Chains.relativeCohomology (fat X Y) B d) (z : H (smash X Y) B d) (e : hPull (forgetK X Y) B d w = hPull (collapse X Y) B d z) :
      L d z = hPull (downProd X Y) B d w := by
    change D d ((F d).symm (G d z)) = D d w
    exact congrArg (D d) ((F d).symm_apply_eq.mpr e.symm)
  refine ⟨L,eq,?_⟩
  rintro b i j x y z μ hμ ⟨w,ν,hν,hw,hz⟩
  have e : μ = ν := (OrdinaryProducts.crossClasses _ _ B B B b i j
    (.inl ⟨o,r⟩)).unique hμ hν
  subst ν
  exact (eq _ w z hz).trans hw

/-- Degreewise tests can be chosen before any word is specified. -/
lemma allTests (hd : Duality E S (field.{0} p)) (X : C) :
    ∃ L : ∀ d : ℕ, (X ⟶ S d ⊗ E) →+ ZMod p,
      ∀ d : ℕ, ∀ v : X ≅ S d, L d (v.hom ≫ gen (S d) E) ≠ 0 := by
  classical
  have h (d : ℕ) : ∃ L : (X ⟶ S d ⊗ E) →+ ZMod p,
      ∀ v : X ≅ S d, L (v.hom ≫ gen (S d) E) ≠ 0 := by
    by_cases hv : Nonempty (X ≅ S d)
    · exact sphereTest hd hv.some
    exact ⟨0,fun v => (hv ⟨v⟩).elim⟩
  exact ⟨fun d => (h d).choose,fun d => (h d).choose_spec⟩

abbrev Slots (S : ℤ → C) (n l i j : ℕ) := (S n ⊗ S i) ⊗ S l ⊗ S j

def outerIso (S : ℤ → C) (g : Grades S) (m : Join S) (n l i j : ℕ) :
    Slots S n l i j ≅ S (↑(n+l+(i+j) : ℕ)) := by
  haveI : IsIso (tensorμ (S n) (S i) (S l) (S j)) := by unfold tensorμ; infer_instance
  exact asIso (tensorμ (S n) (S i) (S l) (S j)) ≪≫ totalSlotIso S g m n l i j

def innerIso (S : ℤ → C) (g : Grades S) (n l i j : ℕ) :=
  (slotIso S g n i ⊗ᵢ slotIso S g l j) ≪≫ sumIso S g (n+i) (l+j)

lemma evalAtDegree {d : ℕ} (x : HH E S d) (W : Word) (hv : p = 2 → 0 ∉ W)
    (hw : weight p W = d) :
    x ≫ evalMap E (moveOp (S := S) (congrArg Nat.cast hw) (expanded ex a W hv)) =
      (wordPair ex coord x W).val • gen (S d) E := by
  subst d
  exact evaluated ex coord x hv

lemma outerTest (g : Grades S) (m : Join S) (n l : ℕ) {i j : ℕ}
    (x : HH E S i) (y : HH E S j)
    (L : ∀ d : ℕ, (Slots S n l i j ⟶ S d ⊗ E) →+ ZMod p)
    (W : Word) (hv : p = 2 → 0 ∉ W) (hw : weight p W = i+j) :
    L (n+l+weight p W) (tensorμ (S n) (S i) (S l) (S j) ≫
      shifted (totalIso S g n l (n+l+weight p W))
        ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ MonObj.mul ≫ evalMap E (operated ex a W hv (n+l)))) =
    L (n+l+(i+j)) ((outerIso S g m n l i j).hom ≫ gen _ E) *
      wordPair ex coord (mul E S m x y) W := by
  have aux (d : ℕ) (h : d = i+j) (b : E ⟶ S d ⊗ E) (r : ZMod p)
      (he : mul E S m x y ≫ evalMap E (moveOp (S := S) (congrArg Nat.cast h) b) =
        r.val • gen _ E) :
      L (n+l+d) (tensorμ (S n) (S i) (S l) (S j) ≫
        shifted (totalIso S g n l (n+l+d))
          ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ MonObj.mul ≫
            evalMap E (moveOp (S := S) (by omega) b))) =
      L (n+l+(i+j)) ((outerIso S g m n l i j).hom ≫ gen _ E) * r := by
    subst d
    rw [totalSlotEval g m n l x y b r he,Preadditive.comp_zsmul,map_zsmul,
      zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm]
    simp only [outerIso,Iso.trans_hom,asIso_hom,Category.assoc]
  exact aux _ hw _ _ (evalAtDegree ex coord (mul E S m x y) W hv hw)

lemma crossLeftZero {X Y T U : C} (b : Y ⟶ U ⊗ E) :
    ModOperationsSpec.cross E (0 : X ⟶ T ⊗ E) b = 0 := by
  have he : (0 : X ⟶ T ⊗ E) ▷ Y = 0 := (tensorRight _).map_zero _ _
  rw [ModOperationsSpec.cross,MonoidalCategory.tensorHom_def,he,Limits.zero_comp,Limits.zero_comp]

lemma crossRightZero {X Y T U : C} (b : X ⟶ T ⊗ E) :
    ModOperationsSpec.cross E b (0 : Y ⟶ U ⊗ E) = 0 := by
  have he : (T ⊗ E) ◁ (0 : Y ⟶ U ⊗ E) = 0 := (tensorLeft _).map_zero _ _
  rw [ModOperationsSpec.cross,MonoidalCategory.tensorHom_def,he,Limits.comp_zero,Limits.zero_comp]

lemma innerTest (hd : Duality E S (field.{0} p)) (g : Grades S) (n l : ℕ) {i j : ℕ}
    (x : HH E S i) (y : HH E S j)
    (L : ∀ d : ℕ, (Slots S n l i j ⟶ S d ⊗ E) →+ ZMod p)
    (U V : Word) (hu : p = 2 → 0 ∉ U) (hv : p = 2 → 0 ∉ V) :
    L (n+weight p U+(l+weight p V)) (ModOperationsSpec.cross E
      (shifted (ModOperationsSpec.plus S g n (n+weight p U)) (x ≫ evalMap E (operated ex a U hu n)))
      (shifted (ModOperationsSpec.plus S g l (l+weight p V)) (y ≫ evalMap E (operated ex a V hv l))) ≫
        (sumIso S g (n+weight p U) (l+weight p V)).hom ▷ E) =
    L (n+i+(l+j)) ((innerIso S g n l i j).hom ≫ gen _ E) *
      (wordPair ex coord x U * wordPair ex coord y V) := by
  by_cases hi : weight p U = i
  · by_cases hj : weight p V = j
    · subst i j
      rw [slotEval ex coord,slotEval ex coord]
      exact testCross _ _ _ _ _ _
    · have hz := not_ne_iff.mp (mt (fun h => (supported ex coord y V h).1) hj)
      rw [slotZero ex hd g l V hv y hj,crossRightZero,Limits.zero_comp,map_zero,hz,mul_zero,mul_zero]
  · have hz := not_ne_iff.mp (mt (fun h => (supported ex coord x U h).1) hi)
    rw [slotZero ex hd g n U hu x hi,crossLeftZero,Limits.zero_comp,map_zero,hz,zero_mul,mul_zero]

def WordAdd (T : WordAction p) : Prop :=
  ∀ {X : BasedSpace.{0}} {n : ℕ} (x y : H X (ZMod p) n) W, T (x+y) W = T x W + T y W

lemma sqAdd (Q : SteenrodSpec.Squares) : WordAdd (@sqWord Q) := by
  intro X n x y W
  have add {i j : ℕ} (h : i=j) (a b : H X (ZMod 2) i) :
      regrade h (a+b) = regrade h a + regrade h b := by subst j; rfl
  induction W with
  | nil => rfl
  | cons i W ih => simp only [sqWord,ih,square,map_add,add]

lemma liftedSmul {T : WordAction p} (ha : WordAdd T) {X : BasedSpace.{0}} {n : ℕ}
    (x : H X (field.{0} p) n) (W : Word) (z : ℤ) :
    liftedWord T (z • x) W = z • liftedWord T x W := by
  let L : H X (ZMod p) n →+ H X (ZMod p) (degree p n W) :=
    AddMonoidHom.mk' (fun a => T a W) (fun a b => ha a b W)
  unfold liftedWord
  change changeH (upCoeff p) X _ (L (changeH (downCoeff p) X n (z • x))) =
    z • changeH (upCoeff p) X _ (L (changeH (downCoeff p) X n x))
  rw [map_zsmul,map_zsmul,map_zsmul]

def Compared (a : Words E S p) (w : Operations E S (field.{0} p))
    (T : WordAction p) (k : ℕ → ℕ → ℤ) : Prop :=
  ∀ (n : ℕ) (W : Word) (hv : p = 2 → 0 ∉ W)
    (X : BasedSpace.{0}) (hx : Nonempty (Spaces.basedCells X)) (x : H X (field.{0} p) n),
    applyRight E S p w n (n+weight p W) (operated ex a W hv n) X hx x =
      k n (weight p W) • liftedWord T x W

lemma compareWords (hd : Duality E S (field.{0} p)) {D : CW.{0} → C}
    (g : Grades S) (w : Operations E S (field.{0} p))
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
    (ha : ∀ k l b n (X : CW.{0}) x,
      e (l+n) X ((w k l b).val n X.val X.property.2 x) =
        composeOp E b (e (k+n) X x) ≫ (g (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E)
    (t : Join S) (cmp : ∀ n, ∃ hx : IsObject (K (ZMod p) n),
        let X : CW.{0} := ⟨K (ZMod p) n,hx⟩
        ∃ x : H X.val (field.{0} p) n, liftClass (ι (ZMod p) n) x ∧
          ∀ j (v : StableWord p j), ∃ y : H X.val (field.{0} p) (n+j),
            liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
            e (n+j) X y = composeOp E (a j v) (e n X x) ≫ (t n j).inv ▷ E)
    (hr : Represents ι) {T : WordAction p} (ht : PullsWords A T) (haT : WordAdd T) :
    ∃ k : ℕ → ℕ → ℤ, (∀ n d, (k n d : ZMod p) ≠ 0) ∧ Compared ex a w T k := by
  choose hx h using cmp
  choose x hl hc using h
  choose z hz he using fun n d => rightActionAt ex hd g w e ha t n (hx n) (x n) (hl n) (hc n) d hr ht
  refine ⟨fun n d => z n d * orient n,fun n d => ?_,?_⟩
  · rw [Int.cast_mul]
    exact mul_ne_zero (hz n d) (orient_ne p n)
  intro n W hv X hX u
  have hu := he n _ W hv rfl X hX (orient n • u)
  rw [ModOperations.orient_cancel,liftedSmul haT,← mul_smul] at hu
  exact hu

section
variable {X Y : BasedSpace.{0}} {n l : ℕ}
  (hx : Nonempty (Spaces.basedCells X)) (hy : Nonempty (Spaces.basedCells Y))

abbrev fieldMul (p : ℕ) := LinearMap.mul ℤ (field.{0} p)

def exteriorClass (u : H X (field.{0} p) n) (v : H Y (field.{0} p) l) :=
  (EMExternal.exists_ext hx hy (fieldMul p) u v).choose

lemma exteriorClass_spec (u : H X (field.{0} p) n) (v : H Y (field.{0} p) l) :
    Exterior (fieldMul p) u v (exteriorClass hx hy u v) :=
  (EMExternal.exists_ext hx hy (fieldMul p) u v).choose_spec

def probe (T : WordAction p) (u : H X (field.{0} p) n) (v : H Y (field.{0} p) l)
    (L : ∀ d, H (smash X Y) (field.{0} p) d →+ ZMod p) (R U V : Word) : ZMod p :=
  L _ (liftedWord T (exteriorClass hx hy (liftedWord T u U) (liftedWord T v V)) R)

def WordId (T : WordAction p) : Prop :=
  ∀ {Z : BasedSpace.{0}} {d : ℕ} (x : H Z (ZMod p) d), T x [] = x

lemma liftedNil {T : WordAction p} (h : WordId T) (x : H X (field.{0} p) n) :
    liftedWord T x [] = x := by
  unfold liftedWord
  rw [h]
  exact up_down x

def ExteriorCartan (T : WordAction p) : Prop :=
  ∀ {X Y : BasedSpace.{0}} (hx : Nonempty (Spaces.basedCells X))
    (hy : Nonempty (Spaces.basedCells Y)) {n l : ℕ} (u : H X (field.{0} p) n)
    (v : H Y (field.{0} p) l) (L : ∀ d, H (smash X Y) (field.{0} p) d →+ ZMod p),
    LetterCartan p n (probe hx hy T u v L)
end

open scoped Classical in
def validProbe (p : ℕ) (F : Word → Word → Word → ZMod p) (R U V : Word) : ZMod p :=
  if (p = 2 → 0 ∉ U) ∧ (p = 2 → 0 ∉ V) then F R U V else 0

lemma validPower (p i : ℕ) (U : Word) :
    (p = 2 → 0 ∉ takePower i U) ↔ (p = 2 → 0 ∉ U) := by
  cases i <;> simp [takePower]

lemma validity {F : Word → Word → Word → ZMod p} {n : ℕ} (h : LetterCartan p n F) :
    LetterCartan p n (validProbe p F) := by
  constructor
  · intro R U V hp
    simp [validProbe,hp,h.1 R U V hp]
  intro R U V i
  simp only [validProbe,validPower]
  split
  · exact h.2 R U V i
  · simp

lemma cancelScale {b c z f r : ZMod p} (hb : b ≠ 0)
    (h : b * f = c * (z * r)) : f = (c*z/b) * r := by
  rw [div_mul_eq_mul_div,eq_div_iff hb,mul_comm,h,mul_assoc]

set_option maxHeartbeats 4000000 in
lemma spectralProduct (hd : Duality E S (field.{0} p))
    (g : Grades S) (w : Operations E S (field.{0} p))
    (hc : Cartan E S g p ι w) {T : WordAction p}
    (hi : WordId T) (he : ExteriorCartan T)
    (k : ℕ → ℕ → ℤ) (hk : ∀ n d, (k n d : ZMod p) ≠ 0)
    (hw : Compared ex a w T k)
    (m : Join S) (i j : ℕ) (x : HH E S i) (y : HH E S j) :
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ W,
      wordPair ex coord (mul E S m x y) W =
        r * convolution p (wordPair ex coord x) (wordPair ex coord y) W := by
  obtain ⟨c,hc,ht⟩ := hc
  obtain ⟨n,l,_,_,hn,hl,hz,Φ,_,hout,hin⟩ := ht i j x y 1
  obtain ⟨L,hL⟩ := allTests hd (Slots S n l i j)
  let u := orient n • ι (field.{0} p) n
  let v := orient l • ι (field.{0} p) l
  let f := probe hn hl T u v (fun d => (L d).comp (Φ d))
  let r := L (n+l+(i+j)) ((outerIso S g m n l i j).hom ≫ gen _ E)
  let s := L (n+i+(l+j)) ((innerIso S g n l i j).hom ≫ gen _ E)
  have hr : r ≠ 0 := hL _ _
  have hs : s ≠ 0 := hL _ _
  refine pairedOfCartan ex coord m x y (validProbe p f) (validity (he hn hl u v _))
    ((c n l : ZMod p)*r / k (n+l) (i+j))
    ((c (n+i) (l+j) : ZMod p)*s / ((k n i : ZMod p) * k l j))
    (div_ne_zero (mul_ne_zero (hc _ _) hr) (hk _ _))
    (div_ne_zero (mul_ne_zero (hc _ _) hs) (mul_ne_zero (hk _ _) (hk _ _))) ?_ ?_
  · intro W hdW hv
    let z := exteriorClass hn hl u v
    have hz' : Exterior (fieldMul p) u v z := exteriorClass_spec hn hl u v
    have e := congrArg (L (n+l+weight p W))
      (hout z hz' _ (operated ex a W hv (n+l)))
    rw [hw _ W hv,map_zsmul,map_zsmul,map_zsmul,outerTest ex coord g m n l x y L W hv hdW,
      zsmul_eq_mul,zsmul_eq_mul,congrArg (k (n+l)) hdW] at e
    simp only [validProbe, List.not_mem_nil,not_false_eq_true,imp_true_iff,and_self,ite_true,f,probe,
      liftedNil hi,AddMonoidHom.comp_apply]
    exact cancelScale (hk _ _) e
  · intro U V
    unfold validProbe
    split
    · next huv =>
      obtain ⟨hu,hv⟩ := huv
      let z := exteriorClass hn hl (liftedWord T u U) (liftedWord T v V)
      have hz' := exteriorScale (k n (weight p U)) (k l (weight p V))
        (exteriorClass_spec hn hl (liftedWord T u U) (liftedWord T v V))
      have e := (hin _ _ (operated ex a U hu n) (operated ex a V hv l)).2
      rw [hw _ U hu,hw _ V hv] at e
      have t := congrArg (L (n+weight p U+(l+weight p V))) (e _ hz')
      rw [map_zsmul,map_zsmul,map_zsmul,innerTest ex coord hd g n l x y L U V hu hv,
        zsmul_eq_mul,zsmul_eq_mul,Int.cast_mul] at t
      have eq := cancelScale (mul_ne_zero (hk _ _) (hk _ _)) t
      simp only [f,probe,liftedNil hi,AddMonoidHom.comp_apply]
      refine eq.trans ?_
      by_cases h : wordPair ex coord x U * wordPair ex coord y V = 0
      · rw [h,mul_zero,mul_zero]
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
      rw [(supported ex coord x U h₁).1,(supported ex coord y V h₂).1]
    · next h =>
      have hz' : wordPair ex coord x U * wordPair ex coord y V = 0 := by
        by_contra hh
        obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hh
        exact h ⟨(supported ex coord x U h₁).2,(supported ex coord y V h₂).2⟩
      rw [hz',mul_zero]

lemma productOfExterior (hr : Represents ι) {T : WordAction p}
    (ht : PullsWords A T) (haT : WordAdd T) (hi : WordId T)
    (he : ExteriorCartan T) : MilnorProductSpec.ProductLaw ι A := by
  intro ex P pre h R E D right left M comm S π u a s e g w t
    hπ hS hprod hd hev ha hc cmp coord m i j x y
  letI := P.derived
  letI := P.braiding
  obtain ⟨k,hk,hw⟩ := compareWords ex hd g w e ha t cmp hr ht haT
  exact spectralProduct ex coord hd g w hc hi he k hk hw m i j x y

abbrev oddWord {p : ℕ} (P : Powers.{0} p) (B : Beta.{0} p) (hp : p ≠ 2) : WordAction p :=
  fun {X n} x => testAct (X := pt X) (m := n) P B hp x

theorem ofExterior
    (two : ∀ Q : SteenrodSpec.Squares, ExteriorCartan (@sqWord Q))
    (odd : ∀ (p : ℕ) [Fact p.Prime], p.Prime → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
        ExteriorCartan (oddWord P B hp)) :
    MilnorProductSpec.result := by
  intro ι _ hr _ _
  constructor
  · intro Q
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact productOfExterior hr (pullsTwo Q) (sqAdd Q) (fun _ => rfl) (two Q)
  · intro p hp ho hn P B hP hB
    haveI : Fact p.Prime := ⟨hp⟩
    exact productOfExterior hr (pullsOdd hn hP hB)
      (fun x y W => testAct_add hn x y W) (fun _ => rfl) (odd p hp ho hn P B hP hB)

lemma down_up {X : BasedSpace.{0}} {n : ℕ} (x : H X (ZMod p) n) :
    changeH (downCoeff p) X n (changeH (upCoeff p) X n x) = x := by
  have h : coeffCochains (upCoeff p) X ≫ coeffCochains (downCoeff p) X =
      𝟙 (RC (pt X) (ZMod p)) := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro v
    rfl
  change (homologyMap (coeffCochains (upCoeff p) X) (n : ℤ) ≫
    homologyMap (coeffCochains (downCoeff p) X) _) x = _
  rw [← homologyMap_comp,h,homologyMap_id]
  rfl

def WordCons (T : WordAction p) : Prop :=
  ∀ {X : BasedSpace.{0}} {n : ℕ} (x : H X (ZMod p) n) (i : ℕ) (W : Word)
    (L : ∀ d, H X (ZMod p) d → ZMod p),
    L _ (T x (i::W)) = L _ (T (T x W) [i])

lemma ignoreGrade {X : BasedSpace.{0}} {n m : ℕ} (e : n=m) (x : H X (ZMod p) n)
    (L : ∀ d, H X (ZMod p) d → ZMod p) :
    L _ (regrade e x) = L _ x := by subst m; rfl

lemma sqCons (Q : SteenrodSpec.Squares) : WordCons (@sqWord Q) := by
  intro X n x i W L
  simp only [sqWord,ignoreGrade]; rfl

lemma oddCons (P : Powers.{0} p) (B : Beta.{0} p) (hp : p ≠ 2) :
    WordCons (oddWord P B hp) := by
  intro X n x i W L
  by_cases h : i = 0
  · simp only [oddWord,testAct,dite_eq_left h,ignoreGrade]; rfl
  · simp only [oddWord,testAct,dite_eq_right h,ignoreGrade]; rfl

lemma chainWord {T : WordAction p} (hi : WordId T) (hc : WordCons T)
    {X : BasedSpace.{0}} {n : ℕ} (x : H X (ZMod p) n) (R W : Word)
    (L : ∀ d, H X (ZMod p) d → ZMod p) :
    L _ (T x (R ++ W)) = L _ (T (T x W) R) := by
  induction R generalizing L with
  | nil => exact congrArg (L _) (hi (T x W)).symm
  | cons i R ih =>
    exact (hc x i (R ++ W) L).trans ((ih (fun d y => L _ (T y [i]))).trans
      (hc (T x W) i R L).symm)

lemma chainLift {T : WordAction p} (hi : WordId T) (hc : WordCons T)
    {X : BasedSpace.{0}} {n : ℕ} (x : H X (field.{0} p) n) (R W : Word)
    (L : ∀ d, H X (field.{0} p) d → ZMod p) :
    L _ (liftedWord T x (R ++ W)) = L _ (liftedWord T (liftedWord T x W) R) := by
  unfold liftedWord
  rw [down_up]
  exact chainWord hi hc (changeH (downCoeff p) X n x) R W
    (fun d y => L _ (changeH (upCoeff p) X d y))

def SingleCartan (T : WordAction p) : Prop :=
  ∀ {X Y : BasedSpace.{0}} (hx : Nonempty (Spaces.basedCells X))
    (hy : Nonempty (Spaces.basedCells Y)) {n l : ℕ} (u : H X (field.{0} p) n)
    (v : H Y (field.{0} p) l) (L : ∀ d, H (smash X Y) (field.{0} p) d →+ ZMod p),
    (p ≠ 2 →
      L _ (liftedWord T (exteriorClass hx hy u v) [0]) =
      L _ (exteriorClass hx hy (liftedWord T u [0]) v) +
        (-1)^n * L _ (exteriorClass hx hy u (liftedWord T v [0]))) ∧
    ∀ i : ℕ,
      L _ (liftedWord T (exteriorClass hx hy u v) [i+1]) =
      ∑ t ∈ antidiagonal (i+1),
        L _ (exteriorClass hx hy (liftedWord T u (takePower t.1 []))
          (liftedWord T v (takePower t.2 [])))

lemma chainPower {T : WordAction p} (hi : WordId T) (hc : WordCons T)
    {X : BasedSpace.{0}} {n : ℕ} (x : H X (field.{0} p) n) (i : ℕ) (W : Word)
    (L : ∀ d, H X (field.{0} p) d → ZMod p) :
    L _ (liftedWord T x (takePower i W)) =
      L _ (liftedWord T (liftedWord T x W) (takePower i [])) := by
  cases i with
  | zero => exact congrArg (L _) (liftedNil hi (liftedWord T x W)).symm
  | succ i => exact chainLift hi hc x [i+1] W L

lemma exteriorOfSingle {T : WordAction p} (hi : WordId T) (hc : WordCons T)
    (ha : WordAdd T) (hs : SingleCartan T) : ExteriorCartan T := by
  intro X Y hx hy n l u v L
  unfold WordAdd at ha
  let M (R : Word) (d : ℕ) : H (smash X Y) (field.{0} p) d →+ ZMod p :=
    AddMonoidHom.mk' (fun x => L _ (liftedWord T x R)) (by
      intro x y
      simp only [liftedWord,map_add,ha])
  have eq (R U V : Word) (i : ℕ) :
      probe hx hy T u v L (R ++ [i]) U V =
        M R _ (liftedWord T (exteriorClass hx hy (liftedWord T u U) (liftedWord T v V)) [i]) :=
    chainLift hi hc _ R [i] (fun d => L d)
  constructor
  · intro R U V hp
    rw [eq,(hs hx hy _ _ (M R)).1 hp]
    congr 1
    · exact (chainLift hi hc u [0] U (fun d a =>
        M R _ (exteriorClass hx hy a (liftedWord T v V)))).symm
    · apply congrArg ((-1 : ZMod p)^(n + weight p U) * ·)
      exact (chainLift hi hc v [0] V (fun d b =>
        M R _ (exteriorClass hx hy (liftedWord T u U) b))).symm
  · intro R U V i
    rw [eq,(hs hx hy _ _ (M R)).2 i]
    apply Finset.sum_congr rfl
    intro t _
    symm
    exact (chainPower hi hc u t.1 U (fun d a =>
      M R _ (exteriorClass hx hy a (liftedWord T v (takePower t.2 V))))).trans
        (chainPower hi hc v t.2 V (fun d b =>
          M R _ (exteriorClass hx hy (liftedWord T (liftedWord T u U) (takePower t.1 [])) b)))

theorem ofSingle
    (two : ∀ Q : SteenrodSpec.Squares, SingleCartan (@sqWord Q))
    (odd : ∀ (p : ℕ) [Fact p.Prime], p.Prime → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
        SingleCartan (oddWord P B hp)) :
    MilnorProductSpec.result := by
  apply ofExterior
  · intro Q
    exact exteriorOfSingle (fun _ => rfl) (sqCons Q) (sqAdd Q) (two Q)
  intro p inst hp ho hn P B hP hB
  exact exteriorOfSingle (fun _ => rfl) (oddCons P B hn)
    (fun x y W => testAct_add hn x y W) (odd p hp ho hn P B hP hB)

namespace Detection
open P202Specs.SingularChains OrdinarySpec EMSmashDetection Opposite
open P202.ThomClass
open private totalTensorMap_comp from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.TensorQuotient

def fromAbs (X : BasedSpace.{0}) : absPair X.space ⟶ pt X :=
  ⟨𝟙 _,by intro x h; exact False.elim h⟩

abbrev reducedMap (X : BasedSpace.{0}) :=
  relativeMap (chainFunctor ℤ ℤ) (fromAbs X)

lemma splitAbs (X : BasedSpace.{0}) : ∃ s, s ≫ reducedMap X = 𝟙 _ := by
  obtain ⟨s,hs⟩ := splitπ X
  refine ⟨s ≫ projection (chainFunctor ℤ ℤ) (absPair X.space),?_⟩
  rw [Category.assoc,reducedMap,projection_map]
  change s ≫ (chainFunctor ℤ ℤ).map (𝟙 X.space) ≫ πn X = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp,hs]

lemma splitTensorAbs (X Y : BasedSpace.{0}) :
    ∃ s, s ≫ extN.map (tm (reducedMap X) (reducedMap Y)) = 𝟙 _ := by
  obtain ⟨s,hs⟩ := splitAbs X
  obtain ⟨t,ht⟩ := splitAbs Y
  refine ⟨extN.map (tm s t),?_⟩
  unfold tm
  rw [← extN.map_comp,totalTensorMap_comp,hs,ht,totalTensorMap_id,extN.map_id]

open P202Specs.RelativeCupProduct (sumToUnion)
open P202.RelativeCupProduct (sumChainMap sumChainMap_union)
open Top03Specs.QuotientEZ (Comparison)
open SmashComparison
attribute [local instance] forgetIso

abbrev fromProduct (X Y : BasedSpace.{0}) :=
  (productPairMap (fromAbs X) (fromAbs Y)).unionMap

lemma factorAbs (e : Top03Specs.QuotientEZ.Comparison.{0,0} ℤ) (X Y : BasedSpace.{0}) :
    extN.map (tm (reducedMap X) (reducedMap Y)) ≫
      e.shuffle (pt X) (pt Y) ≫ sumToUnion ℤ (axis X Y) =
    (e.shuffle (absPair X.space) (absPair Y.space) ≫
      sumToUnion ℤ (productSubspaces (absPair X.space) (absPair Y.space))) ≫
      F.map (fromProduct X Y) := by
  let f := productPairMap (fromAbs X) (fromAbs Y)
  have a : extN.map (tm (reducedMap X) (reducedMap Y)) ≫ e.shuffle (pt X) (pt Y) =
      e.shuffle (absPair X.space) (absPair Y.space) ≫ sumChainMap ℤ f :=
    e.shuffle_natural (fromAbs X) (fromAbs Y)
  have b : sumChainMap ℤ f ≫ sumToUnion ℤ (axis X Y) =
      sumToUnion ℤ (productSubspaces (absPair X.space) (absPair Y.space)) ≫
        F.map (fromProduct X Y) := sumChainMap_union ℤ f
  rw [← Category.assoc,a,Category.assoc,b,Category.assoc]

lemma removeIso {A B D : ModuleCat.{0} ℤ} (a : A ⟶ B) (b : B ⟶ D)
    [IsIso a] (h : Mono (a ≫ b)) : Mono b := by
  have he : b = inv a ≫ a ≫ b := by simp
  rw [he]
  infer_instance

lemma injectAbs {X Y : BasedSpace.{0}} (hx : Nonempty (Spaces.basedCells X))
    (hy : Nonempty (Spaces.basedCells Y)) (B : Type) [AddCommGroup B] (d : ℕ) :
    Function.Injective (hPull (fromProduct X Y) B d) := by
  obtain ⟨e⟩ := Top03.Products.quotientEZ_exists.{0,0} ℤ
  let G := co B (d : ℤ)
  let q := inv (F.map (forgetK X Y)) ≫ F.map (collapse X Y)
  let r := e.shuffle (pt X) (pt Y) ≫ sumToUnion ℤ (axis X Y)
  let s := e.shuffle (absPair X.space) (absPair Y.space) ≫
    sumToUnion ℤ (productSubspaces (absPair X.space) (absPair Y.space))
  let t := extN.map (tm (reducedMap X) (reducedMap Y))
  obtain ⟨_,_,h⟩ := EMSmashDetection.comparison X Y hx hy
  have hc := (h B).2.2.2.2
  have hi : IsIso (G.map (F.map (collapse X Y)).op) := coIso _ _ hc
  have hq : IsIso (G.map q.op) := by
    unfold q
    rw [op_comp,G.map_comp]
    infer_instance
  have hr : Mono (G.map r.op) := by
    apply removeIso (G.map q.op)
    rw [← G.map_comp,← op_comp]
    unfold r q
    rw [Category.assoc]
    exact crossMono e X Y hx hy B d
  have ht : Mono (G.map t.op) := by
    obtain ⟨a,ha⟩ := splitTensorAbs X Y
    have he : G.map t.op ≫ G.map a.op = 𝟙 _ := by
      unfold t
      rw [← G.map_comp,← op_comp,ha,op_id,G.map_id]
    exact mono_of_mono_fac he
  have he : G.map (F.map (fromProduct X Y)).op ≫ G.map s.op = G.map r.op ≫ G.map t.op := by
    rw [← G.map_comp,← G.map_comp,← op_comp,← op_comp]
    rw [show t ≫ r = s ≫ F.map (fromProduct X Y) from factorAbs e X Y]
  exact (ModuleCat.mono_iff_injective (G.map (F.map (fromProduct X Y)).op)).mp
    (mono_of_mono_fac he)

variable {X Y : BasedSpace.{0}}
  (hx : Nonempty (Spaces.basedCells X)) (hy : Nonempty (Spaces.basedCells Y))

def fatEquiv (B : Type) [AddCommGroup B] (d : ℕ) :
    H (smash X Y) B d ≃+ Chains.relativeCohomology (fat X Y) B d := by
  have h := (EMSmashDetection.comparison X Y hx hy).2.2 B
  exact (AddEquiv.ofBijective (hPull (collapse X Y) B d)
    (EMExternal.bijective _ d h.2.2.2.2)).trans
    (AddEquiv.ofBijective (hPull (forgetK X Y) B d)
      (EMExternal.bijective _ d h.2.2.2.1)).symm

lemma fatEquiv_eq (B : Type) [AddCommGroup B] (d : ℕ) (z : H (smash X Y) B d) :
    hPull (forgetK X Y) B d (fatEquiv hx hy B d z) = hPull (collapse X Y) B d z := by
  have h := (EMSmashDetection.comparison X Y hx hy).2.2 B
  let f := AddEquiv.ofBijective (hPull (forgetK X Y) B d) (EMExternal.bijective _ d h.2.2.2.1)
  exact f.apply_symm_apply (hPull (collapse X Y) B d z)

abbrev absProd (X Y : BasedSpace.{0}) :=
  SmashSpec.prod (absPair X.space) (absPair Y.space)

def restrictAbs (B : Type) [AddCommGroup B] (d : ℕ) :
    H (smash X Y) B d →+ Chains.relativeCohomology (absProd X Y) B d :=
  (hPull (fromProduct X Y) B d).toAddMonoidHom.comp (fatEquiv hx hy B d).toAddMonoidHom

lemma restrict_injective (B : Type) [AddCommGroup B] (d : ℕ) :
    Function.Injective (restrictAbs hx hy B d) :=
  (injectAbs hx hy B d).comp (fatEquiv hx hy B d).injective

def baseIn (X : BasedSpace.{0}) : absPair X.space ⟶ thick X :=
  ⟨TopCat.ofHom ⟨fun x => ⟨(0,x),Or.inl rfl⟩,by fun_prop⟩,
    by intro x h; exact False.elim h⟩

lemma restrict_cross {B : Type} [AddCommGroup B] {n l : ℕ}
    {b : B →ₗ[ℤ] B →ₗ[ℤ] B} {x : H X B n} {y : H Y B l}
    {z : H (smash X Y) B (n+l)}
    (μ : CrossOp (absPair X.space) (absPair Y.space) B B B n l)
    (hm : RepresentsCross _ _ b n l μ) (hz : Exterior b x y z) :
    restrictAbs hx hy B (n+l) z =
      μ (hPull (fromAbs X) B n x) (hPull (fromAbs Y) B l y) := by
  obtain ⟨w,ν,hν,hw,he⟩ := hz
  have hf : fatEquiv hx hy B (n+l) z = w :=
    (EMExternal.bijective _ _ ((EMSmashDetection.comparison X Y hx hy).2.2 B).2.2.2.1).1
      ((fatEquiv_eq hx hy B _ z).trans he.symm)
  change hPull (fromProduct X Y) B _ (fatEquiv hx hy B _ z) = _
  rw [hf]
  have hc := OrdinaryProducts.crossClassNatural (baseIn X) (baseIn Y) B B B b n l μ ν
    (.inl ⟨isOpen_empty,isOpen_empty⟩) hm hν
    (hPull (down X) B n x) (hPull (down Y) B l y)
  rw [← hw,← EMExternal.comp_pull,← EMExternal.comp_pull,← EMExternal.comp_pull] at hc
  exact hc

lemma restrict_natural {B D : Type} [AddCommGroup B] [AddCommGroup D] {i j : ℕ}
    (op : ∀ P : Pair.{0}, Chains.relativeCohomology P B i → Chains.relativeCohomology P D j)
    (hn : ∀ {P Q : Pair.{0}} (f : P ⟶ Q) x, op P (hPull f B i x) = hPull f D j (op Q x))
    (z : H (smash X Y) B i) :
    restrictAbs hx hy D j (op _ z) = op _ (restrictAbs hx hy B i z) := by
  have he : fatEquiv hx hy D j (op _ z) = op _ (fatEquiv hx hy B i z) := by
    apply (EMExternal.bijective _ _ ((EMSmashDetection.comparison X Y hx hy).2.2 D).2.2.2.1).1
    rw [fatEquiv_eq,← hn (forgetK X Y),fatEquiv_eq,hn]
  change hPull (fromProduct X Y) D j (fatEquiv hx hy D j (op _ z)) =
    op _ (hPull (fromProduct X Y) B i (fatEquiv hx hy B i z))
  rw [he,hn]

section Coefficients
open EMLetters (dual)
open P202Specs.RelativeCupProduct (TwoSubspaces sumQuotient)

def lower (p : ℕ) (D : Ch.{0}) : dual D (field.{0} p) ⟶ dual D (ZMod p) where
  f i := ModuleCat.ofHom (show ((D.X i →ₗ[ℤ] field.{0} p) →ₗ[ℤ] (D.X i →ₗ[ℤ] ZMod p)) from
    { toFun := fun z => (downCoeff p).comp z
      map_add' := fun _ _ => LinearMap.comp_add _ _ _
      map_smul' := by intro r f; ext x; exact map_smul (downCoeff p) r (f x) })
  comm' _ _ _ := rfl

abbrev lowerH (p : ℕ) (D : Ch.{0}) (n : ℕ) := homologyMap (lower p D) (n : ℤ)

lemma lowerNat {D E : Ch.{0}} (f : D ⟶ E) (n : ℕ) (x : (dual E (field.{0} p)).homology (n : ℤ)) :
    lowerH p D n ((co (field.{0} p) (n : ℤ)).map f.op x) =
      (co (ZMod p) (n : ℤ)).map f.op (lowerH p E n x) := by
  have h : (contra (field.{0} p)).map f.op ≫ lower p D =
      lower p E ≫ (contra (ZMod p)).map f.op := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  exact ConcreteCategory.congr_hom
    ((homologyMap_comp _ _ (n : ℤ)).symm.trans
      ((congrArg (fun k => homologyMap k (n : ℤ)) h).trans (homologyMap_comp _ _ _))) x

abbrev lowerPair (p : ℕ) (P : Pair.{0}) (n : ℕ) :=
  lowerH p (Chains.integralChains P) n

lemma lowerPull {P Q : Pair.{0}} (f : P ⟶ Q) (n : ℕ)
    (x : Chains.relativeCohomology Q (field.{0} p) n) :
    lowerPair p P n (hPull f (field.{0} p) n x) =
      hPull f (ZMod p) n (lowerPair p Q n x) :=
  lowerNat (p := p) (F.map f) n x

lemma lowerClass (D : Ch.{0}) (n : ℕ) (x : (dual D (field.{0} p)).cycles (n : ℤ)) :
    lowerH p D n ((dual D (field.{0} p)).homologyπ (n : ℤ) x) =
      (dual D (ZMod p)).homologyπ (n : ℤ) (cyclesMap (lower p D) (n : ℤ) x) :=
  (ConcreteCategory.congr_hom (homologyπ_naturality (lower p D) (n : ℤ)) x)

lemma lowerR (P : Pair.{0}) (n : ℕ) (x : (RC P (field.{0} p)).cycles (n : ℤ)) :
    rVal P (ZMod p) n (cyclesMap (lower p (Chains.integralChains P)) (n : ℤ) x) =
      (downCoeff p).comp (rVal P (field.{0} p) n x) := by
  change relVal _ _ _ ((RC P (ZMod p)).iCycles _ _) = _
  have h := ConcreteCategory.congr_hom (cyclesMap_i (lower p (Chains.integralChains P)) (n : ℤ)) x
  change (RC P (ZMod p)).iCycles _ _ = _ at h
  erw [h]
  rfl

lemma lowerS (P : TwoSubspaces.{0}) (n : ℕ) (x : (SC P (field.{0} p)).cycles (n : ℤ)) :
    sVal P (ZMod p) n (cyclesMap (lower p (sumQuotient ℤ P)) (n : ℤ) x) =
      (downCoeff p).comp (sVal P (field.{0} p) n x) := by
  have h := ConcreteCategory.congr_hom (cyclesMap_i (lower p (sumQuotient ℤ P)) (n : ℤ)) x
  change (SC P (ZMod p)).iCycles _ _ = _ at h
  change ((sumCoord P n).lcomp ℤ (ZMod p)) ((SC P (ZMod p)).iCycles _ _) = _
  erw [h]
  rfl

open private UniversalOddIndependence.cup_coeff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalOddIndependence

lemma lowerRawCross {X Y : TopCat.{0}} {n l : ℕ} (x : Co X n (field.{0} p))
    (y : Co Y l (field.{0} p)) :
    (downCoeff p).comp (ProductSpec.cross (fieldMul p) rfl x y) =
      ProductSpec.cross (LinearMap.mul ℤ (ZMod p)) rfl ((downCoeff p).comp x)
        ((downCoeff p).comp y) := by
  rw [RelativeLaws.cross_cup,RelativeLaws.cross_cup]
  exact UniversalOddIndependence.cup_coeff (downCoeff p) (downCoeff p) (downCoeff p) (fieldMul p)
    (LinearMap.mul ℤ (ZMod p)) (fun _ _ => rfl) _ _ _

lemma lowerCross {P Q : Pair.{0}} {n l : ℕ} (ho : IsOpen P.subspace) (hr : IsOpen Q.subspace)
    {μ : CrossOp P Q (field.{0} p) (field.{0} p) (field.{0} p) n l}
    {ν : CrossOp P Q (ZMod p) (ZMod p) (ZMod p) n l}
    (hm : RepresentsCross P Q (fieldMul p) n l μ)
    (hn : RepresentsCross P Q (LinearMap.mul ℤ (ZMod p)) n l ν)
    (x : Chains.relativeCohomology P (field.{0} p) n)
    (y : Chains.relativeCohomology Q (field.{0} p) l) :
    lowerPair p _ _ (μ x y) = ν (lowerPair p P n x) (lowerPair p Q l y) := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P _ n x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps Q _ l y
  obtain ⟨z,hz,ez⟩ := hm a b
  let T := productSubspaces P Q
  let c := cyclesMap (lower p (Chains.integralChains P)) (n : ℤ) a
  let d := cyclesMap (lower p (Chains.integralChains Q)) (l : ℤ) b
  obtain ⟨u,hu,eu⟩ := hn c d
  have he : lowerPair p P n (rClass P _ n a) = rClass P _ n c := lowerClass _ _ a
  have hf : lowerPair p Q l (rClass Q _ l b) = rClass Q _ l d := lowerClass _ _ b
  rw [he,hf]
  have hi := OrdinaryProducts.toSum_iso T (ZMod p) (n+l)
    (.inl ⟨ho.preimage continuous_fst,hr.preimage continuous_snd⟩)
  apply (ModuleCat.mono_iff_injective (toSum T (ZMod p) (n+l))).mp inferInstance
  have ht (w : Chains.relativeCohomology T.unionPair (field.{0} p) (n+l : ℕ)) :
      toSum T (ZMod p) (n+l) (lowerPair p _ _ w) =
        lowerH p (sumQuotient ℤ T) (n+l) (toSum T _ _ w) :=
    (lowerNat (p := p) (sumToUnion ℤ T) _ w).symm
  rw [ht,ez,eu]
  refine (lowerClass (p := p) (sumQuotient ℤ T) (n+l) z).trans
    (congrArg (sClass T (ZMod p) (n+l)) (OrdinaryProducts.sVal_inj T _ _ ?_))
  unfold c d at hu
  rw [lowerS,hz,lowerRawCross,hu,lowerR,lowerR]

lemma lowerExterior {n l : ℕ} {x : H X (field.{0} p) n} {y : H Y (field.{0} p) l}
    {z : H (smash X Y) (field.{0} p) (n+l)} (he : Exterior (fieldMul p) x y z) :
    Exterior (LinearMap.mul ℤ (ZMod p)) (changeH (downCoeff p) X n x)
      (changeH (downCoeff p) Y l y) (changeH (downCoeff p) (smash X Y) (n+l) z) := by
  obtain ⟨w,μ,hm,hw,hz⟩ := he
  have ho := SmashComparison.thick_open X
  have hr := SmashComparison.thick_open Y
  obtain ⟨ν,hn,_⟩ := OrdinaryProducts.crossClasses (thick X) (thick Y)
    (ZMod p) (ZMod p) (ZMod p) (LinearMap.mul ℤ (ZMod p)) n l (.inl ⟨ho,hr⟩)
  refine ⟨lowerPair p (fat X Y) (n+l) w,ν,hn,?_,?_⟩
  · rw [← lowerPull,hw,lowerCross ho hr hm hn,lowerPull,lowerPull]
    rfl
  · rw [← lowerPull,hz,lowerPull]
    rfl
end Coefficients

abbrev zMul (p : ℕ) := LinearMap.mul ℤ (ZMod p)

def exteriorZ {n l : ℕ} (x : H X (ZMod p) n) (y : H Y (ZMod p) l) :=
  (EMExternal.exists_ext hx hy (zMul p) x y).choose

lemma exteriorZ_spec {n l : ℕ} (x : H X (ZMod p) n) (y : H Y (ZMod p) l) :
    Exterior (zMul p) x y (exteriorZ hx hy x y) :=
  (EMExternal.exists_ext hx hy (zMul p) x y).choose_spec

lemma lowerExteriorClass {n l : ℕ} (x : H X (field.{0} p) n) (y : H Y (field.{0} p) l) :
    changeH (downCoeff p) _ _ (exteriorClass hx hy x y) =
      exteriorZ hx hy (changeH (downCoeff p) X n x) (changeH (downCoeff p) Y l y) :=
  EMExternal.unique_ext hx hy (lowerExterior (exteriorClass_spec hx hy x y))
    (exteriorZ_spec hx hy _ _)

lemma upperExteriorClass {n l : ℕ} (x : H X (ZMod p) n) (y : H Y (ZMod p) l) :
    changeH (upCoeff p) _ _ (exteriorZ hx hy x y) =
      exteriorClass hx hy (changeH (upCoeff p) X n x) (changeH (upCoeff p) Y l y) := by
  have eq := lowerExteriorClass hx hy (changeH (upCoeff p) X n x) (changeH (upCoeff p) Y l y)
  rw [down_up,down_up] at eq
  rw [← eq,up_down]
def BaseCartan (T : WordAction p) : Prop :=
  ∀ {X Y : BasedSpace.{0}} (hx : Nonempty (Spaces.basedCells X))
    (hy : Nonempty (Spaces.basedCells Y)) {n l : ℕ} (u : H X (ZMod p) n)
    (v : H Y (ZMod p) l) (L : ∀ d, H (smash X Y) (ZMod p) d →+ ZMod p),
    (p ≠ 2 →
      L _ (T (exteriorZ hx hy u v) [0]) =
      L _ (exteriorZ hx hy (T u [0]) v) +
        (-1)^n * L _ (exteriorZ hx hy u (T v [0]))) ∧
    ∀ i : ℕ,
      L _ (T (exteriorZ hx hy u v) [i+1]) =
      ∑ t ∈ antidiagonal (i+1),
        L _ (exteriorZ hx hy (T u (takePower t.1 []))
          (T v (takePower t.2 [])))

lemma singleOfBase {T : WordAction p} (h : BaseCartan T) : SingleCartan T := by
  intro X Y hx hy n l u v L
  let M (d : ℕ) := (L d).comp (changeH (upCoeff p) (smash X Y) d).hom.toAddMonoidHom
  obtain ⟨a,b⟩ := h hx hy (changeH (downCoeff p) X n u) (changeH (downCoeff p) Y l v) M
  have eq {r s : ℕ} (x : H X (ZMod p) r) (y : H Y (ZMod p) s) :
      M _ (exteriorZ hx hy x y) =
        L _ (exteriorClass hx hy (changeH (upCoeff p) X r x) (changeH (upCoeff p) Y s y)) :=
    congrArg (L _) (upperExteriorClass hx hy x y)
  constructor
  · intro hp
    have e := a hp
    rw [eq,eq,up_down,up_down] at e
    unfold liftedWord
    rw [lowerExteriorClass]
    exact e
  intro i
  have e := b i
  simp only [eq] at e
  unfold liftedWord
  rw [lowerExteriorClass]
  exact e

open P202Specs.AlexanderWhitney (firstProjection secondProjection)

def first (X Y : BasedSpace.{0}) : absProd X Y ⟶ absPair X.space :=
  ⟨firstProjection X.space Y.space,fun _ h => h.elim (fun h => h) (fun h => h)⟩

def second (X Y : BasedSpace.{0}) : absProd X Y ⟶ absPair Y.space :=
  ⟨secondProjection X.space Y.space,fun _ h => h.elim (fun h => h) (fun h => h)⟩

lemma crossAsCup {n l : ℕ} {c : Cups p (absProd X Y)} (hc : IsCup c)
    {μ : CrossOp (absPair X.space) (absPair Y.space) (ZMod p) (ZMod p) (ZMod p) n l}
    (hm : RepresentsCross _ _ (zMul p) n l μ)
    (x : Coh p (absPair X.space) n) (y : Coh p (absPair Y.space) l) :
    μ x y = c n l (hPull (first X Y) (ZMod p) n x) (hPull (second X Y) (ZMod p) l y) := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps _ _ n x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps _ _ l y
  obtain ⟨z,hz,ez⟩ := hm a b
  obtain ⟨w,hw,ew⟩ := hc n l (cyclesMap (relPull (first X Y) (ZMod p)) _ a)
    (cyclesMap (relPull (second X Y) (ZMod p)) _ b)
  let T := productSubspaces (absPair X.space) (absPair Y.space)
  obtain ⟨u,hu,eu⟩ := OddCartan.union_rep (T := T) (p := p) (n := n+l) w
  have hi := OrdinaryProducts.toSum_iso T (ZMod p) (n+l)
    (.inl ⟨isOpen_empty.preimage continuous_fst,isOpen_empty.preimage continuous_snd⟩)
  rw [RelativeLaws.rClass_pull,RelativeLaws.rClass_pull,← ew]
  apply (ModuleCat.mono_iff_injective (toSum T (ZMod p) (n+l))).mp inferInstance
  rw [ez,eu]
  apply congrArg (sClass T (ZMod p) (n+l))
  apply OrdinaryProducts.sVal_inj T _ _
  rw [hz,hu,hw,RelativeLaws.rVal_pull,RelativeLaws.rVal_pull,RelativeLaws.cross_cup]
  rfl

lemma restrictCup {n l : ℕ} {c : Cups p (absProd X Y)} (hc : IsCup c)
    (x : H X (ZMod p) n) (y : H Y (ZMod p) l) :
    restrictAbs hx hy (ZMod p) (n+l) (exteriorZ hx hy x y) =
      c n l (hPull (first X Y ≫ fromAbs X) (ZMod p) n x)
        (hPull (second X Y ≫ fromAbs Y) (ZMod p) l y) := by
  obtain ⟨μ,hm,_⟩ := OrdinaryProducts.crossClasses (absPair X.space) (absPair Y.space)
    (ZMod p) (ZMod p) (ZMod p) (zMul p) n l (.inl ⟨isOpen_empty,isOpen_empty⟩)
  rw [restrict_cross hx hy μ hm (exteriorZ_spec hx hy x y),crossAsCup hc hm,
    EMExternal.comp_pull,EMExternal.comp_pull]

lemma restrictGrade {n m : ℕ} (e : n=m) (x : H (smash X Y) (ZMod p) n) :
    restrictAbs hx hy (ZMod p) m (regrade e x) =
      regrade e (restrictAbs hx hy (ZMod p) n x) := by subst m; rfl

lemma betaExterior {n l : ℕ} {B : Beta.{0} p} (hB : IsBeta B)
    (x : H X (ZMod p) n) (y : H Y (ZMod p) l) :
    B _ (n+l) (exteriorZ hx hy x y) =
      regrade (by omega) (exteriorZ hx hy (B _ n x) y) +
        (-1 : ℤ)^n • regrade (by omega) (exteriorZ hx hy x (B _ l y)) := by
  have hc := OddPower.cups_spec p (absProd X Y)
  apply restrict_injective hx hy (ZMod p) (n+l+1)
  rw [restrict_natural hx hy (fun P => B P (n+l)) (fun f => (betaBoundary_of_formula hB).1 f _),
    map_add,map_zsmul,restrictGrade,restrictGrade,restrictCup hx hy hc,
    restrictCup hx hy hc,restrictCup hx hy hc,beta_cup hB hc,(betaBoundary_of_formula hB).1,(betaBoundary_of_formula hB).1]

lemma powerExterior {n l : ℕ} {P : Powers.{0} p} (hP : Laws P)
    (x : H X (ZMod p) n) (y : H Y (ZMod p) l) (i : ℕ) :
    P _ i (n+l) (exteriorZ hx hy x y) =
      ∑ j ∈ antidiagonal i, if h : j.1+j.2=i then
        regrade (by unfold deg; rw [← h]; ring)
          (exteriorZ hx hy (P _ j.1 n x) (P _ j.2 l y)) else 0 := by
  obtain ⟨c,hc,_,cart⟩ := hP.2.2.2.2.2.1 (absProd X Y)
  apply restrict_injective hx hy (ZMod p) _
  rw [restrict_natural hx hy (fun U => P U i (n+l)) (fun f => hP.1 f i _),
    restrictCup hx hy hc,cart,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (mem_antidiagonal.mp hj),dite_eq_left (mem_antidiagonal.mp hj),
    restrictGrade,restrictCup hx hy hc,hP.1,hP.1]

section
variable {P : Powers.{0} p} {B : Beta.{0} p} (hp : p ≠ 2)

lemma testBeta {n : ℕ} (x : H X (ZMod p) n) (L : ∀ d, H X (ZMod p) d → ZMod p) :
    L _ (oddWord P B hp x [0]) = L _ (B _ n x) := by
  change L _ (testAct P B hp x [0]) = _
  rw [testAct,dite_eq_left rfl]
  exact ignoreGrade _ _ L

lemma testPower {n : ℕ} (hP : Laws P) (x : H X (ZMod p) n) (i : ℕ)
    (L : ∀ d, H X (ZMod p) d → ZMod p) :
    L _ (oddWord P B hp x (takePower i [])) = L _ (P _ i n x) := by
  cases i with
  | zero =>
    change L n x = _
    exact (congrArg (L n) (hP.2.1 _ n x)).symm.trans (ignoreGrade _ _ L)
  | succ i =>
    change L _ (testAct P B hp x [i+1]) = _
    simp only [testAct,dite_eq_right (Nat.succ_ne_zero _),ignoreGrade]
    rfl

lemma baseOdd (hP : Laws P) (hB : IsBeta B) : BaseCartan (oddWord P B hp) := by
  intro X Y hx hy n l x y L
  let M := fun d => ⇑(L d)
  constructor
  · intro _
    refine (testBeta (P := P) (B := B) hp (exteriorZ hx hy x y) M).trans ?_
    have e := congrArg (L (n+l+1)) (betaExterior hx hy hB x y)
    rw [map_add,map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at e
    refine e.trans ?_
    congr 1
    · exact (ignoreGrade _ _ M).trans (testBeta (P := P) (B := B) hp x
        (fun d a => L _ (exteriorZ hx hy a y))).symm
    · apply congrArg ((-1 : ZMod p)^n * ·)
      exact (ignoreGrade _ _ M).trans (testBeta (P := P) (B := B) hp y
        (fun d b => L _ (exteriorZ hx hy x b))).symm
  intro i
  refine (testPower (B := B) hp hP (exteriorZ hx hy x y) (i+1) M).trans ?_
  have e := congrArg (L _) (powerExterior hx hy hP x y (i+1))
  rw [map_sum] at e
  refine e.trans ?_
  apply Finset.sum_congr rfl
  intro t ht
  rw [dite_eq_left (mem_antidiagonal.mp ht)]
  refine (ignoreGrade _ _ M).trans ?_
  symm
  exact (testPower (B := B) hp hP x t.1 (fun d a =>
    L _ (exteriorZ hx hy a (oddWord P B hp y (takePower t.2 []))))).trans
      (testPower (B := B) hp hP y t.2 (fun d b =>
        L _ (exteriorZ hx hy (P _ t.1 n x) b)))
end

section Squares
open OddProductTests (toStar forgetClass inc toStar_cup toStar_cast inc_mul cupGrading)
attribute [local instance] cupGrading
variable (Q : SteenrodSpec.Squares)

def sqRel (P : Pair.{0}) (i n : ℕ) (x : Coh 2 P n) : Coh 2 P (n+i) :=
  ((Q.M.rel P).coh ((n+i : ℕ) : ℤ)).symm (Q.relative P n i ((Q.M.rel P).coh n x))

lemma sqRelNat {P R : Pair.{0}} (f : P ⟶ R) (i n : ℕ) (x : Coh 2 R n) :
    sqRel Q P i n (hPull f (ZMod 2) n x) = hPull f (ZMod 2) _ (sqRel Q R i n x) := by
  have nat (a : ℕ) (z : Coh 2 R a) :
      (Q.M.rel P).coh a (hPull f (ZMod 2) a z) =
      (JointGeometry.Homology.Specs.relativeCohomologyFunctor (ZMod 2) a).map f.op
        ((Q.M.rel R).coh a z) := (Q.M.pair f a).2.2 z
  apply ((Q.M.rel P).coh ((n+i : ℕ) : ℤ)).injective
  rw [nat]
  unfold sqRel
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,nat,Q.laws.relative_natural]

lemma sqForget {P : Pair.{0}} (i n : ℕ) (x : Coh 2 P n) :
    forgetClass Q.M P (n+i) (sqRel Q P i n x) =
      Q.Sq P.space n i (forgetClass Q.M P n x) := by
  have e (d : ℕ) (y : Coh 2 P d) : forgetClass Q.M P d y =
      homologyMap (P202Specs.CohomologyPairs.relativeToAbsolute (ZMod 2) (ZMod 2) P) (d : ℤ)
        ((Q.M.rel P).coh d y) := (Q.M.quotient P d).2.2 y
  rw [e,e,Q.consistent.2.2.2.1,sqRel,AddEquiv.apply_symm_apply]

lemma forgetCup {P : Pair.{0}} {c : Cups 2 P} (hc : IsCup c) {n l : ℕ}
    (x : Coh 2 P n) (y : Coh 2 P l) :
    forgetClass Q.M P (n+l) (c n l x y) =
    JointGeometry.Homology.Specs.cup (ZMod 2) P.space n l
      (forgetClass Q.M P n x) (forgetClass Q.M P l y) := by
  have he := toStar_cup Q.M hc x y
  unfold toStar at he
  simp only [AddMonoidHom.comp_apply,inc_mul] at he
  exact DirectSum.of_injective (β := P202Specs.CupProduct.H (ZMod 2) P.space) (n+l) he

lemma forgetInj (P : Pair.{0}) [IsEmpty P.sub] (d : ℕ) :
    Function.Injective (forgetClass Q.M P d) := by
  haveI : IsIso (projection sing P) := by
    apply Limits.cokernel.π_of_zero
    apply HomologicalComplex.Hom.ext
    funext k
    exact (P202.SingularDegreeZero.emptyOrdinaryX ℤ ℤ P.sub k).eq_of_src _ _
  exact ((Q.M.abs P.space).coh d).injective.comp
    ((ModuleCat.mono_iff_injective ((co (ZMod 2) (d : ℤ)).map (projection sing P).op)).mp
      inferInstance)

lemma forgetGrade {P : Pair.{0}} {n m : ℕ} (e : n=m) (x : Coh 2 P n) :
    forgetClass Q.M P m (regrade e x) =
    JointGeometry.Cartan.Specs.regrade (fun j => JointGeometry.Homology.Specs.HC
      (ZMod 2) P.space j) e (forgetClass Q.M P n x) := by subst m; rfl

lemma squareCup {P : Pair.{0}} [IsEmpty P.sub] {c : Cups 2 P} (hc : IsCup c) {n l : ℕ}
    (x : Coh 2 P n) (y : Coh 2 P l) (i : ℕ) :
    sqRel Q P i (n+l) (c n l x y) =
      ∑ t ∈ antidiagonal i, if h : t.1+t.2=i then
        regrade (by omega) (c _ _ (sqRel Q P t.1 n x) (sqRel Q P t.2 l y)) else 0 := by
  apply forgetInj Q P _
  rw [sqForget,forgetCup Q hc,Q.internal,map_sum,← Finset.sum_attach (antidiagonal i)]
  apply Finset.sum_congr rfl
  intro t _
  rw [dite_eq_left (mem_antidiagonal.mp t.property),forgetGrade,forgetCup Q hc,sqForget,sqForget]

lemma squareExterior {n l : ℕ} (x : H X (ZMod 2) n) (y : H Y (ZMod 2) l) (i : ℕ) :
    square Q i (n+l) _ (exteriorZ hx hy x y) =
      ∑ t ∈ antidiagonal i, if h : t.1+t.2=i then
        regrade (by omega) (exteriorZ hx hy (square Q t.1 n X x) (square Q t.2 l Y y)) else 0 := by
  haveI : IsEmpty (absProd X Y).sub :=
    ⟨fun a => a.property.elim (fun h => h) (fun h => h)⟩
  have hc := OddPower.cups_spec 2 (absProd X Y)
  apply restrict_injective hx hy (ZMod 2) _
  change restrictAbs hx hy (ZMod 2) _ (sqRel Q (pt (smash X Y)) i (n+l) (exteriorZ hx hy x y)) = _
  rw [restrict_natural hx hy (fun U => sqRel Q U i (n+l)) (fun f => sqRelNat Q f i _),
    restrictCup hx hy hc,squareCup Q hc,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (mem_antidiagonal.mp hj),dite_eq_left (mem_antidiagonal.mp hj),
    restrictGrade,restrictCup hx hy hc,sqRelNat,sqRelNat]
  rfl

lemma testSquare {n : ℕ} (x : H X (ZMod 2) n) (i : ℕ)
    (L : ∀ d, H X (ZMod 2) d → ZMod 2) :
    L _ (sqWord Q x (takePower i [])) = L _ (square Q i n X x) := by
  cases i with
  | zero =>
    change L n x = L n (square Q 0 n X x)
    rw [square,Q.laws.relative_zero]
    exact congrArg (L n) (((Q.M.rel (pt X)).coh n).symm_apply_apply x).symm
  | succ i =>
    change L _ (sqWord Q x [i+1]) = _
    rw [sqWord]
    exact ignoreGrade _ _ L

lemma baseTwo : BaseCartan (@sqWord Q) := by
  intro X Y hx hy n l x y L
  let M := fun d => ⇑(L d)
  refine ⟨fun h => (h rfl).elim,?_⟩
  intro i
  refine (testSquare Q (exteriorZ hx hy x y) (i+1) M).trans ?_
  have e := congrArg (L _) (squareExterior hx hy Q x y (i+1))
  rw [map_sum] at e
  refine e.trans ?_
  apply Finset.sum_congr rfl
  intro t ht
  rw [dite_eq_left (mem_antidiagonal.mp ht)]
  refine (ignoreGrade _ _ M).trans ?_
  symm
  exact (testSquare Q x t.1 (fun d a =>
    L _ (exteriorZ hx hy a (sqWord Q y (takePower t.2 []))))).trans
      (testSquare Q y t.2 (fun d b => L _ (exteriorZ hx hy (square Q t.1 n X x) b)))
end Squares
end Detection

theorem result : MilnorProductSpec.result := by
  apply ofSingle
  · intro Q
    exact Detection.singleOfBase (Detection.baseTwo Q)
  intro p inst pr ho hp P B hP hB
  exact Detection.singleOfBase (Detection.baseOdd hp hP hB)
end
end IndexGeometry.TOP05.MilnorProduct
