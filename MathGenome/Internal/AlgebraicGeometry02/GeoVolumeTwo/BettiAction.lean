import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiAction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCorr
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOTA01
import Batteries.Tactic.OpenPrivate

/-!
The cap formulation of the action allows all pushforwards to be taken in
homology. The comparison with the cup formula uses the even degree of the
cycle class. All homology and cohomology indices remain signed, including
when a class vanishes for degree reasons.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open P202Specs P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open scoped TensorProduct
namespace GeoVolumeTwo.Betti.Action
open MotCorr Fundamental GeoVolumeTwo.Betti.Dual Rational Comparison

/-! ### Cap operations and the formal action identities -/

section
variable {X Y Z : Obj} {P Q : Pair.{0}} {i j k l : ℤ}
abbrev CapData := CapProducts.PairProducts.{0,0} ℚ
variable (A : CapData) (R : RingData)

lemma zeroCo (h : i < 0) (x : Co P i) : x = 0 :=
  (ModuleCat.subsingleton_of_isZero ((P202.CohomologyPairs.negative ℚ ℚ).1 P.space i h).2).elim _ _

lemma zeroH (h : i < 0) (x : H P i) : x = 0 :=
  (ModuleCat.subsingleton_of_isZero (P202.RelativeSingularChains.ordinary_negative ℚ ℚ P i h).2).elim _ _

lemma shiftH (e : i = j) (x : H P i) : HEq (shift P e x) x := by subst j; rfl

def capZ (P : Pair.{0}) (i j : ℤ) (a : Co P i) (x : H P j) : H P (j-i) :=
  if h : 0 ≤ i then
    shift P (show j - (i.toNat : ℤ) = j-i by omega)
      (A.absolute P i.toNat j (Comparison.regrade P (by omega : i = (i.toNat : ℤ)) a ⊗ₜ[ℚ] x))
  else 0

lemma capNat (p : ℕ) (a : Co P p) (x : H P j) :
    capZ A P p j a x = A.absolute P p j (a ⊗ₜ[ℚ] x) := by
  simp [capZ, Comparison.regrade, shift]

lemma capHEq (ei : i = k) (ej : j = l) {a : Co P i} {b : Co P k}
    {x : H P j} {y : H P l} (ha : HEq a b) (hx : HEq x y) :
    HEq (capZ A P i j a x) (capZ A P k l b y) := by
  subst k l
  rw [eq_of_heq ha, eq_of_heq hx]

lemma pushHEq (f : P ⟶ Q) (e : i = j) {x : H P i} {y : H P j} (h : HEq x y) :
    HEq (Betti.push f i x) (Betti.push f j y) := by subst j; rw [eq_of_heq h]

lemma dualHEq (D : Data X) (e : i = j) {x : B X i} {y : B X j} (h : HEq x y) :
    HEq (D.pd.dual i x) (D.pd.dual j y) := by subst j; rw [eq_of_heq h]

lemma cupNat (p q : ℕ) (a : Co P p) (b : Co P q) :
    HEq (cupZ R P p q a b) ((R.ring P.space).product p q a b) := by
  have aux {s t : ℤ} (e : s = t) (x : Co P s) : HEq (Comparison.regrade P e x) x := by subst t; rfl
  simp only [cupZ, Nat.cast_nonneg, and_self, dite_true, Int.toNat_natCast,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe]
  exact aux _ _

def Exchange : Prop := ∀ (P : Pair.{0}) (p q : ℕ), Even q → ∀ (k : ℤ)
    (a : Co P p) (b : Co P q) (x : H P k),
    HEq (A.absolute P q (k-p) (b ⊗ₜ[ℚ] A.absolute P p k (a ⊗ₜ[ℚ] x)))
      (A.absolute P p (k-q) (a ⊗ₜ[ℚ] A.absolute P q k (b ⊗ₜ[ℚ] x)))

lemma dualCup (hc : capCup.{0}) (he : Exchange A) (D : Data X) (hk : Even k)
    (a : B X i) (b : B X k) :
    HEq (D.pd.dual (i+k) (cupZ R (space X) i k a b))
      (capZ A (space X) i _ a (D.pd.dual k b)) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [capNat]
    by_cases h : 0 ≤ k
    · obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le h
      refine (dualHEq D (show (p : ℤ)+q = ↑(p+q : ℕ) by omega) (cupNat R p q a b)).trans ?_
      rw [D.pd.cap A, D.pd.cap A]
      exact (hc A R (space X) p q _ a b D.pd.top).trans
        (he _ p q (by exact_mod_cast hk) _ a b D.pd.top)
    · rw [zeroCo (by omega : k < 0) b, map_zero, map_zero, map_zero, TensorProduct.tmul_zero, map_zero]
      exact (shiftH (P := space X) (show ((2*X.dim : ℕ) : ℤ)-(↑p+k) =
        ((2*X.dim : ℕ) : ℤ)-k-p by omega) 0).symm.trans (heq_of_eq (map_zero _))
  · simp only [capZ, dite_eq_right hi, cupZ, dite_eq_right (not_and_of_not_left _ hi), LinearMap.zero_apply, map_zero]
    exact (shiftH (P := space X) (show ((2*X.dim : ℕ) : ℤ)-(i+k) =
      ((2*X.dim : ℕ) : ℤ)-k-i by omega) 0).symm.trans (heq_of_eq (map_zero _))

def NaturalCap : Prop :=
  ∀ {P Q : Pair.{0}} (f : P ⟶ Q) (p n : ℕ) (a : Co Q p) (x : H P n),
    Betti.push f ((n : ℤ)-p) (A.absolute P p n (CupProduct.hPullback ℚ f.map p a ⊗ₜ[ℚ] x)) =
      A.absolute Q p n (a ⊗ₜ[ℚ] Betti.push f n x)

variable (F : Maps) (D : ∀ X, Data X)

lemma projectionZ (hp : NaturalCap A) (f : Mor X Y) (a : B Y i) (x : H (space X) k) :
    Betti.push (F.map f) (k-i) (capZ A _ i k (back F f i a) x) =
      capZ A _ i k a (Betti.push (F.map f) k x) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    by_cases hk : 0 ≤ k
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [capNat,capNat]
      exact hp _ p n a x
    · have := ModuleCat.subsingleton_of_isZero
        (P202.RelativeSingularChains.ordinary_negative ℚ ℚ (space Y) (k-p) (by omega)).2
      exact this.elim _ _
  · simp only [capZ, dite_eq_right hi, map_zero]

lemma maps_comp (f : Mor X Y) (g : Mor Y Z) (h : Mor X Z) (e : f.val ≫ g.val = h.val) :
    F.map f ≫ F.map g = F.map h := by
  apply PairMap.ext
  ext t
  change (F.map g).map ((F.map f).map t) = _
  rw [F.points, F.points, F.points]
  have eq : overMap f ≫ overMap g = overMap h := Over.OverMorphism.ext e
  change ((t : Analytification.origin ⟶ alg X) ≫ overMap f) ≫ overMap g = _
  rw [Category.assoc,eq]
  rfl

lemma maps_id (X : Obj) : F.map (ident X) = 𝟙 _ := by
  apply PairMap.ext
  ext t
  rw [F.points]
  have e : overMap (ident X) = 𝟙 _ := Over.OverMorphism.ext rfl
  rw [e]
  exact Category.comp_id _

lemma back_comp (f : Mor X Y) (g : Mor Y Z) (h : Mor X Z) (e : f.val ≫ g.val = h.val)
    (a : B Z i) : back F f i (back F g i a) = back F h i a := by
  have E := (ordinaryCohomologyFunctor ℚ ℚ i).map_comp (F.map g).map.op (F.map f).map.op
  have em : (F.map f).map ≫ (F.map g).map = (F.map h).map :=
    congrArg PairMap.map (maps_comp F f g h e)
  rw [← op_comp,em] at E
  exact CategoryTheory.congr_fun E.symm a

lemma back_id (a : B X i) : back F (ident X) i a = a := by
  unfold back
  rw [maps_id]
  exact CategoryTheory.congr_fun ((ordinaryCohomologyFunctor ℚ ℚ i).map_id (Opposite.op (space X).space)) a

lemma send_comp (f : Mor X Y) (g : Mor Y Z) (h : Mor X Z) (e : f.val ≫ g.val = h.val)
    (x : H (space X) k) :
    Betti.push (F.map g) k (Betti.push (F.map f) k x) = Betti.push (F.map h) k x := by
  unfold Betti.push
  rw [← maps_comp F f g h e,Functor.map_comp]
  rfl

lemma send_id (x : H (space X) k) : Betti.push (F.map (ident X)) k x = x := by
  unfold Betti.push
  rw [maps_id,CategoryTheory.Functor.map_id]
  rfl

open SchemeFoundations.ChowCycleSpecs
abbrev homClass (X : Obj) (r : ℤ) (a : ChowQ X.space r) :=
  (D X).pd.atDegree (2*r) ((D X).cl r a)

variable (S : Products ℂ)
lemma action_cap (hc : capCup.{0}) (he : Exchange A) (j m n : ℤ)
    (x : Arrow X Y m n) (a : grade X j m) :
    HEq ((D Y).pd.dual _ (act S D F R X Y j m n x a))
      (Betti.push (F.map (snd S X Y)) _
        (capZ A _ _ _ (back F (fst S X Y) _ a)
          (homClass D (prod S X Y) (Y.dim - (n-m)) x))) := by
  let W := prod S X Y
  let r := (Y.dim : ℤ)-(n-m)
  let i := j+2*m
  let k := Rational.degree W.dim r
  let t := ((2*Y.dim : ℕ) : ℤ)-(j+2*n)
  have e : ((2*W.dim : ℕ) : ℤ)-(i+k) = t := by dsimp [k,i,t,Rational.degree]; omega
  let u := back F (fst S X Y) i a
  let b := (D W).cl r x
  change HEq ((D Y).pd.dual _ (((D Y).pd.dual _).symm
    (Betti.push (F.map (snd S X Y)) t
      (shift (space W) e ((D W).pd.dual _ (cupZ R _ i k u b)))))) _
  rw [LinearEquiv.apply_symm_apply]
  refine pushHEq _ (by dsimp [t]; omega) ((shiftH e _).trans ?_)
  have even : Even k := by
    refine ⟨(W.dim : ℤ)-r, ?_⟩
    dsimp [k,Rational.degree]
    omega
  refine (dualCup A R hc he (D W) even u b).trans ?_
  exact capHEq A rfl (by dsimp [k,Rational.degree,r]; omega) HEq.rfl (shiftH _ _).symm

abbrev graphMor (f : Mor X Y) : Mor X (prod S Y X) :=
  ⟨graph f, by change graph f ≫ pullback.fst Y.p X.p ≫ Y.p = X.p
               rw [← Category.assoc,MotCorr.graph,pullback.lift_fst,f.property]⟩

def GraphClass (C : Operations ℂ) : Prop :=
  ∀ {X Y : Obj} (f : Mor X Y) (m : ℤ),
    HEq (homClass D (prod S Y X) (X.dim - (m-m)) (C.trans f m))
      (Betti.push (F.map (graphMor S f)) _ (D X).pd.top)

variable {C : Operations ℂ}
lemma dualTop (X : Obj) (i : ℤ) (v : B X i) :
      capZ A (space X) i _ v (D X).pd.top = (D X).pd.dual i v := by
  by_cases hi : 0 ≤ i
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [capNat,(D X).pd.cap A]
  · rw [zeroCo (by omega : i < 0) v,map_zero]
    simp only [capZ,dite_eq_right hi]

lemma graph_action (hc : capCup.{0}) (he : Exchange A) (hp : NaturalCap A)
    (hg : GraphClass F D S C) (f : Mor X Y) (j m : ℤ) (a : grade Y j m) :
    act S D F R Y X j m m (C.trans f m) a = back F f _ a := by
  apply ((D X).pd.dual _).injective
  apply eq_of_heq
  refine (action_cap A R F D S hc he j m m (C.trans f m) a).trans ?_
  let g := graphMor S f
  have h1 : g.val ≫ (fst S Y X).val = f.val := pullback.lift_fst _ _ _
  have h2 : g.val ≫ (snd S Y X).val = (ident X).val := pullback.lift_snd _ _ _
  have h := capHEq A (P := space (prod S Y X)) (i := j+2*m) rfl
    (show 2*((X.dim : ℤ)-(m-m)) = ↑(2*X.dim : ℕ) by omega)
    (HEq.rfl (a := back F (fst S Y X) _ a)) (hg f m)
  refine (pushHEq (F.map (snd S Y X)) (by omega) h).trans ?_
  rw [← projectionZ A F hp,send_comp F g _ _ h2,send_id,back_comp F g _ _ h1]
  exact heq_of_eq (dualTop A D X _ _)


lemma diagonal_action (hc : capCup.{0}) (he : Exchange A) (hp : NaturalCap A)
    (hg : GraphClass F D S C) (X : Obj) (j m : ℤ) (a : grade X j m) :
    act S D F R X X j m m (C.trans (ident X) m) a = a :=
  (graph_action A R F D S hc he hp hg _ _ _ _).trans (back_id F _)

lemma backHEq (f : Mor X Y) (e : i = j) {a : B Y i} {b : B Y j} (h : HEq a b) :
    HEq (back F f i a) (back F f j b) := by subst j; rw [eq_of_heq h]

lemma backCup (f : Mor X Y) (a : B Y i) (b : B Y j) :
    back F f _ (cupZ R _ _ _ a b) = cupZ R _ _ _ (back F f _ a) (back F f _ b) := by
  by_cases h : 0 ≤ i ∧ 0 ≤ j
  · obtain ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩ := And.intro (Int.eq_ofNat_of_zero_le h.1)
      (Int.eq_ofNat_of_zero_le h.2)
    apply eq_of_heq
    refine (backHEq F f (show (p : ℤ)+q = ↑(p+q : ℕ) by omega)
      (cupNat R p q a b)).trans ?_
    exact (heq_of_eq (P202.CupProduct.represented_product_natural ℚ (fun T => (R.ring T).product)
      (fun T => (R.ring T).represents) (F.map f).map p q a b)).trans (cupNat R p q _ _).symm
  · simp only [cupZ,dite_eq_right h,LinearMap.zero_apply,map_zero]

lemma exchangeZ (he : Exchange A) (a : Co P i) (b : Co P j) (x : H P k) (hj : Even j) :
    HEq (capZ A P j _ b (capZ A P i _ a x)) (capZ A P i _ a (capZ A P j _ b x)) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    by_cases h : 0 ≤ j
    · obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le h
      simp only [capNat]
      exact he _ p q (by exact_mod_cast hj) k a b x
    · simp only [capZ,dite_eq_right h,TensorProduct.tmul_zero,map_zero]
      exact (shiftH (P := P) (show k-↑p-j = k-j-p by omega) 0).symm.trans (heq_of_eq (map_zero _))
  · have hz (t : ℤ) : capZ A P j t b 0 = 0 := by
      unfold capZ
      split <;> simp
    have hi' (t : ℤ) (z : H P t) : capZ A P i t a z = 0 := by simp [capZ,hi]
    rw [hi',hz,hi']
    exact (shiftH (P := P) (show k-i-j = k-j-i by omega) 0).symm.trans (heq_of_eq (map_zero _))

open Specs.SchemeFoundations.ChowIntersectionRing
open SchemeFoundations.SmoothDimensionStrata
open private dimensionAtIntegral smoothOfConstantRank from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata

lemma smoothDim (X : Obj) : SmoothOfRelativeDimension X.dim X.p := by
  apply smoothOfConstantRank
  obtain ⟨I,_,⟨E⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents X.p X.projective
  intro x
  have hx : x ∈ ⋃ t, Set.range (E.inclusion t) := E.cover.symm ▸ Set.mem_univ _
  obtain ⟨t,y,rfl⟩ := Set.mem_iUnion.mp hx
  have := E.isOpen t
  refine (rankOpenImmersion (E.inclusion t) X.p y).symm.trans ?_
  have := E.integral t
  have := E.smooth t
  have h := (neighbourhoodDimension (E.inclusion t ≫ X.p) y)
  rw [← MotProduct.component_dim E t]
  exact_mod_cast (h.symm.trans (dimensionAtIntegral (E.inclusion t ≫ X.p) y)).trans (E.dimension t)

abbrev triple (X Y Z : Obj) := prod S X (prod S Y Z)
abbrev m12 (X Y Z : Obj) : Mor (triple S X Y Z) (prod S X Y) :=
  ⟨p12 X Y Z, by change _ ≫ pullback.fst X.p Y.p ≫ X.p = _
                 rw [p12,pullback.lift_fst_assoc]⟩
abbrev m13 (X Y Z : Obj) : Mor (triple S X Y Z) (prod S X Z) :=
  ⟨p13 X Y Z, by change _ ≫ pullback.fst X.p Z.p ≫ X.p = _
                 rw [p13,pullback.lift_fst_assoc]⟩
abbrev m23 (X Y Z : Obj) := snd S X (prod S Y Z)

abbrev cl (X : Obj) (r : ℤ) (x : ChowQ X.space r) := (D X).cl r x
abbrev pd (X : Obj) {i : ℤ} (a : B X i) := (D X).pd.dual i a
abbrev send (f : Mor X Y) {i : ℤ} (x : H (space X) i) := Betti.push (F.map f) i x
abbrev cap (a : B X i) (x : H (space X) j) := capZ A (space X) i j a x
abbrev degreeH (X : Obj) (i : ℤ) := ((2*X.dim : ℕ) : ℤ)-i

def BaseChange : Prop :=
  ∀ {X Y Z : Obj} {i j : ℤ} (a : B (prod S X Y) i) (b : B Y j),
    degreeH (prod S X Y) i = degreeH Y j →
    HEq (send F (snd S X Y) (pd D _ a)) (pd D Y b) →
    HEq (send F (m23 S X Y Z) (pd D _ (back F (m12 S X Y Z) _ a)))
      (pd D _ (back F (fst S Y Z) _ b))

def CompositeClass (C : Operations ℂ) : Prop :=
  ∀ {X Y Z : Obj} {m n l : ℤ} (x : Arrow X Y m n) (y : Arrow Y Z n l),
    HEq (homClass D (prod S X Z) (Z.dim - (l-m)) (C.comp x y))
      (send F (m13 S X Y Z)
        (cap A (back F (m23 S X Y Z) _ (cl D (prod S Y Z) (Z.dim - (l-n)) y))
          (pd D _ (back F (m12 S X Y Z) _ (cl D (prod S X Y) (Y.dim - (n-m)) x)))))

lemma act_dual (j m n : ℤ) (x : Arrow X Y m n) (a : grade X j m) :
    HEq (send F (snd S X Y) (pd D _ (cupZ R _ _ _ (back F (fst S X Y) _ a)
      (cl D (prod S X Y) (Y.dim - (n-m)) x))))
      (pd D _ (act S D F R X Y j m n x a)) := by
  let W := prod S X Y
  let r := (Y.dim : ℤ)-(n-m)
  let i := j+2*m
  let k := Rational.degree W.dim r
  let t := degreeH Y (j+2*n)
  have e : degreeH W (i+k) = t := by dsimp [k,i,t,Rational.degree,degreeH]; omega
  let u := back F (fst S X Y) i a
  let b := (D W).cl r x
  change HEq _ ((D Y).pd.dual _ (((D Y).pd.dual _).symm
    (Betti.push (F.map (snd S X Y)) t (shift (space W) e (pd D W (cupZ R _ i k u b))))))
  rw [LinearEquiv.apply_symm_apply]
  exact pushHEq _ e (shiftH e _).symm

lemma evenDeg (d : ℕ) (r : ℤ) : Even (Rational.degree d r) := by
  refine ⟨(d : ℤ)-r,?_⟩
  unfold Rational.degree
  omega

lemma dualRight (hc : capCup.{0}) (he : Exchange A) (a : B X i) (b : B X k)
    (hk : Even k) :
    HEq (pd D X (cupZ R _ i k a b)) (cap A b (pd D X a)) := by
  refine (dualCup A R hc he (D X) hk a b).trans ?_
  unfold cap pd
  rw [← dualTop A D X,← dualTop A D X]
  exact (exchangeZ A he a b (D X).pd.top hk).symm

lemma composition_action (hc : capCup.{0}) (he : Exchange A) (hp : NaturalCap A)
    (hb : BaseChange F D S) (hC : CompositeClass A F D S C)
    (j m n l : ℤ) (x : Arrow X Y m n) (y : Arrow Y Z n l) (a : grade X j m) :
    act S D F R X Z j m l (C.comp x y) a =
      act S D F R Y Z j n l y (act S D F R X Y j m n x a) := by
  let U := prod S X Y
  let V := prod S Y Z
  let T := triple S X Y Z
  let α := cl D U (Y.dim - (n-m)) x
  let β := cl D V (Z.dim - (l-n)) y
  let v := act S D F R X Y j m n x a
  let u := back F (fst S X Y) _ a
  let p := m12 S X Y Z
  let q := m23 S X Y Z
  let r := m13 S X Y Z
  have hx : back F r _ (back F (fst S X Z) _ a) = back F p _ u := by
    rw [back_comp F r _ (fst S X V) (pullback.lift_fst _ _ _)]
    exact (back_comp F p _ (fst S X V) (pullback.lift_fst _ _ _) a).symm
  have hz : r.val ≫ (snd S X Z).val = (seq q (snd S Y Z)).val := pullback.lift_snd _ _ _
  have hbase := hb (Z := Z) (cupZ R _ _ _ u α) v
    (by dsimp [degreeH,Rational.degree,U,MotCorr.prod]; omega) (act_dual R F D S j m n x a)
  rw [backCup] at hbase
  have ha : HEq (send F q (cap A (back F p _ u) (pd D T (back F p _ α))))
      (pd D V (back F (fst S Y Z) _ v)) :=
    (pushHEq (F.map q) (by omega)
      (dualCup A R hc he (D T) (evenDeg _ _) (back F p _ u) (back F p _ α)).symm).trans hbase
  apply ((D Z).pd.dual _).injective
  apply eq_of_heq
  refine (action_cap A R F D S hc he j m l (C.comp x y) a).trans ?_
  have e := capHEq A (P := space (prod S X Z)) (i := j+2*m) rfl
    (by dsimp [Rational.degree,triple,MotCorr.prod]; omega)
    (HEq.rfl (a := back F (fst S X Z) _ a)) (hC x y)
  refine (pushHEq (F.map (snd S X Z)) (by dsimp [Rational.degree,triple,MotCorr.prod]; omega) e).trans ?_
  unfold send cap
  rw [← projectionZ A F hp, hx, send_comp F r _ _ hz,
    ← send_comp F q (snd S Y Z) _ rfl]
  refine (pushHEq (F.map (snd S Y Z)) (by omega)
    (pushHEq (F.map q) (by omega)
      (exchangeZ A he (back F p _ u) (back F q _ β) (pd D T (back F p _ α))
        (evenDeg _ _)).symm)).trans ?_
  rw [projectionZ A F hp]
  refine (pushHEq (F.map (snd S Y Z)) (by dsimp [T,V,U,triple,MotCorr.prod,Rational.degree]; omega)
    (capHEq A rfl (by dsimp [T,V,U,triple,MotCorr.prod,Rational.degree]; omega) HEq.rfl ha)).trans ?_
  exact (pushHEq (F.map (snd S Y Z)) (by omega)
    (dualRight A R D hc he (back F (fst S Y Z) _ v) β (evenDeg _ _)).symm).trans
      (act_dual R F D S j n l y v)
end

/-! ### Excision separates the summands from disjoint open and closed components -/

section
variable {X Y Z : Obj} {P Q : Pair.{0}} {i j k l : ℤ}
variable (A : CapData) (R : RingData) (F : Maps) (D : ∀ X, Data X) (S : Products ℂ)
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing
open Topology Set HomologicalComplex
open P202Specs.SingularChains
section Components
variable {I : Type} (E : ComponentPresentation X.p I)
attribute [local instance] ComponentPresentation.isOpen ComponentPresentation.isClosed
  ComponentPresentation.noetherian ComponentPresentation.integral ComponentPresentation.smooth

abbrev pieceObj (t : I) : Obj :=
  ⟨E.scheme t,E.inclusion t ≫ X.p,E.smooth t,E.projective t,inferInstance,
    E.noetherian t,X.dim,MotProduct.component_pure E X.pure t⟩

abbrev into (t : I) : Mor (pieceObj E t) X := ⟨E.inclusion t,rfl⟩

lemma partOpen (t : I) : IsOpenEmbedding (F.map (into E t)).map := by
  have h : ⇑(F.map (into E t)).map = Analytification.push (overMap (into E t)) :=
    funext (F.points _)
  rw [h]
  exact ComplexPoints.openMaps _ (E.isOpen t)

lemma partRange (t : I) (x : Analytification.Points (alg X)) :
    x ∈ range (F.map (into E t)).map ↔ Analytification.underlying x ∈ range (E.inclusion t) := by
  have h : ⇑(F.map (into E t)).map = Analytification.push (overMap (into E t)) :=
    funext (F.points _)
  rw [h]
  have : IsOpenImmersion (overMap (into E t)).left := E.isOpen t
  exact ComplexPoints.mem_range _ x

lemma partClosed (t : I) : IsClosed (range (F.map (into E t)).map) := by
  rw [← isOpen_compl_iff]
  have h : (range (F.map (into E t)).map)ᶜ =
      ⋃ s, ⋃ (_ : s ≠ t), range (F.map (into E s)).map := by
    ext x
    rw [mem_compl_iff,partRange,mem_iUnion]
    constructor
    · intro hn
      have hx : Analytification.underlying (X := alg X) x ∈ ⋃ s, range (E.inclusion s) :=
        E.cover.symm ▸ mem_univ _
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      exact ⟨s,mem_iUnion.mpr ⟨by rintro rfl; contradiction,(partRange F E s x).mpr hs⟩⟩
    · rintro ⟨s,hs⟩ ht
      obtain ⟨ne,hs⟩ := mem_iUnion.mp hs
      exact disjoint_left.mp (E.disjoint ne) ((partRange F E s x).mp hs) ht
  rw [h]
  exact isOpen_iUnion fun s => isOpen_iUnion fun _ => (partOpen F E s).isOpen_range

def cutPart (t : I) : Excision.Data where
  pair := ⟨(space X).space,(range (F.map (into E t)).map)ᶜ⟩
  removed := (range (F.map (into E t)).map)ᶜ
  subset := Set.Subset.rfl
  closure_subset := by
    change closure (range (F.map (into E t)).map)ᶜ ⊆ interior (range (F.map (into E t)).map)ᶜ
    rw [(partOpen F E t).isOpen_range.isClosed_compl.closure_eq,(partClosed F E t).isOpen_compl.interior_eq]

def cutMap (t : I) : space X ⟶ (cutPart F E t).pair :=
  ⟨𝟙 _,fun _ h => (h trivial).elim⟩

def cutEquiv (t : I) : (space (pieceObj E t)).space ≃ₜ (cutPart F E t).excised.space :=
  ((partOpen F E t).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr (compl_compl _).symm)

def cutIso (t : I) : space (pieceObj E t) ≅ (cutPart F E t).excised where
  hom := ⟨TopCat.ofHom ⟨cutEquiv F E t,(cutEquiv F E t).continuous⟩,fun _ h => (h trivial).elim⟩
  inv := ⟨TopCat.ofHom ⟨(cutEquiv F E t).symm,(cutEquiv F E t).symm.continuous⟩,fun x h => (x.property h).elim⟩
  hom_inv_id := by apply PairMap.ext; ext x; exact (cutEquiv F E t).symm_apply_apply x
  inv_hom_id := by apply PairMap.ext; ext x; exact (cutEquiv F E t).apply_symm_apply x

lemma cut_inj (t : I) (i : ℤ) :
    Function.Injective (Betti.push (F.map (into E t) ≫ cutMap F E t) i) := by
  let L := cutPart F E t
  have := (excisionThm L).1
  have : IsIso ((relativeHomologyFunctor ℚ ℚ i).map L.inclusion) :=
    inferInstanceAs (IsIso (homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) L.inclusion) i))
  have e : F.map (into E t) ≫ cutMap F E t = (cutIso F E t).hom ≫ L.inclusion := by
    apply PairMap.ext
    rfl
  rw [e]
  unfold Betti.push
  rw [Functor.map_comp]
  exact (ConcreteCategory.bijective_of_isIso _).1

variable [Fintype I]
lemma cut_sum (t : I) (z : ∀ s, H (space (pieceObj E s)) i) :
    Betti.push (cutMap F E t) i (∑ s, send F (into E s) (z s)) =
      Betti.push (F.map (into E t) ≫ cutMap F E t) i (z t) := by
  classical
  have e (s : I) : Betti.push (cutMap F E t) i (send F (into E s) (z s)) =
      Betti.push (F.map (into E s) ≫ cutMap F E t) i (z s) := by
    unfold send Betti.push
    rw [Functor.map_comp]
    rfl
  rw [map_sum,Finset.sum_eq_single t]
  · exact e t
  · intro s _ h
    rw [e]
    have hr : ∀ x, (F.map (into E s) ≫ cutMap F E t).map x ∈ (cutPart F E t).pair.subspace := by
      intro x
      change (F.map (into E s)).map x ∉ range (F.map (into E t)).map
      intro hy
      exact disjoint_left.mp (E.disjoint h) ((partRange F E s _).mp ⟨x,rfl⟩)
        ((partRange F E t _).mp hy)
    unfold Betti.push
    rw [P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset ℚ ℚ _ hr]
    rfl
  · simp

lemma sum_unique (t : I) (z : ∀ s, H (space (pieceObj E s)) i)
    (w : ∀ s, H (space (pieceObj E s)) j) (e : i = j)
    (h : HEq (∑ s, send F (into E s) (z s)) (∑ s, send F (into E s) (w s))) :
    HEq (z t) (w t) := by
  subst j
  apply heq_of_eq
  apply cut_inj F E t i
  rw [← cut_sum F E t z,← cut_sum F E t w,eq_of_heq h]

def TopParts : Prop :=
  (∑ s, send F (into E s) (D (pieceObj E s)).pd.top) = (D X).pd.top

lemma cap_sum (a : B X i) (x : I → H (space X) j) :
    cap A a (∑ s, x s) = ∑ s, cap A a (x s) := by
  unfold cap capZ
  split <;> simp [TensorProduct.tmul_sum]

lemma pdParts (hp : NaturalCap A) (ht : TopParts F D E) (a : B X i) :
    pd D X a = ∑ t, send F (into E t) (pd D (pieceObj E t) (back F (into E t) _ a)) := by
  unfold TopParts at ht
  unfold pd
  rw [← dualTop A D X,← ht]
  refine (cap_sum A a _).trans ?_
  apply Finset.sum_congr rfl
  intro t _
  rw [← dualTop A D (pieceObj E t)]
  exact (projectionZ A F hp _ _ _).symm

end Components
end

/-! ### Comparison of codimension and dimension gradings on each integral component -/

section
variable {X Y Z : Obj} {P Q : Pair.{0}} {i j k l : ℤ}
variable (A : CapData) (R : RingData) (F : Maps) (D : ∀ X, Data X) (S : Products ℂ)
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing

lemma cupCompare (n : ℕ) (a : Co P (Rational.degree n (n-i))) (b : Co P (Rational.degree n (n-j))) :
    HEq (Comparison.cup R P n i j a b) (cupZ R P _ _ a b) := by
  have eq : (0 ≤ i ∧ 0 ≤ j) ↔
      (0 ≤ Rational.degree n (n-i) ∧ 0 ≤ Rational.degree n (n-j)) := by
    unfold Rational.degree; omega
  by_cases h : 0 ≤ i ∧ 0 ≤ j
  · have ei : (Rational.degree n (n-i)).toNat = 2*i.toNat := by unfold Rational.degree; omega
    have ej : (Rational.degree n (n-j)).toNat = 2*j.toNat := by unfold Rational.degree; omega
    simp only [Comparison.cup,cupZ,dite_eq_left h,dite_eq_left (eq.mp h),
      LinearMap.compl₁₂_apply,LinearMap.compr₂_apply,LinearEquiv.coe_coe]
    have aux {s t : ℤ} (e : s = t) (x : Co P s) : HEq (Comparison.regrade P e x) x := by subst t; rfl
    have same {p q s t : ℕ} (ep : p = s) (eq : q = t)
        {x : Co P p} {y : Co P q} {z : Co P s} {w : Co P t} (ex : HEq x z) (ey : HEq y w) :
        HEq ((R.ring P.space).product p q x y) ((R.ring P.space).product s t z w) := by
      subst s t; rw [eq_of_heq ex,eq_of_heq ey]
    refine (aux _ _).trans (HEq.trans ?_ (aux _ _).symm)
    exact same ei.symm ej.symm ((aux _ _).trans (aux _ _).symm) ((aux _ _).trans (aux _ _).symm)
  · simp only [Comparison.cup,cupZ,dite_eq_right h,dite_eq_right (mt eq.mpr h),LinearMap.zero_apply]
    have hz {s t : ℤ} (e : s = t) : HEq (0 : Co P s) (0 : Co P t) := by subst t; rfl
    exact hz (by unfold Rational.degree; omega)

variable {M : MotProduct.Family.{0}}
def graded (M : MotProduct.Family.{0}) (X : Obj) (i j : ℤ) :
    Comparison.Multiplication (alg X) X.dim i j :=
  (M X _ _).compr₂ (MotCorr.regrade X.space (by omega))

lemma graded_law (hM : Good M) (X : Obj) (i j : ℤ) :
    ChowLaw (graded M X i j) := by
  intro a b h
  unfold graded
  rw [LinearMap.compr₂_apply]
  change MotCorr.regrade X.space _ (M X _ _ (1 ⊗ₜ[ℤ] _) (1 ⊗ₜ[ℤ] _)) = _
  erw [(hM X).1.proper _ _ _ _ h]
  apply eq_of_heq
  refine (MotCorr.regrade_heq (S := X.space) _ _).trans ?_
  have aux {u v : ℤ} (e : u = v) (c : Cycles X.space u) :
      HEq (ofCycle (alg X) u c) (ofCycle (alg X) v (cast (congrArg (Cycles X.space) e) c)) := by
    subst v; rfl
  exact aux (by omega) _

lemma homHEq (X : Obj) (e : i = j) {x : ChowQ X.space i} {y : ChowQ X.space j} (h : HEq x y) :
    HEq (homClass D X i x) (homClass D X j y) := by subst j; rw [eq_of_heq h]

lemma classCup [AlgebraicGeometry.IsIntegral X.space] (hp : Comparison.product) (hM : Good M)
    (a : ChowQ X.space i) (b : ChowQ X.space j) :
    HEq (homClass D X _ (M X i j a b))
      (pd D X (cupZ R _ _ _ (cl D X i a) (cl D X j b))) := by
  obtain ⟨u,rfl⟩ : ∃ u : ℤ, i = X.dim-u := ⟨X.dim-i, by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℤ, j = X.dim-v := ⟨X.dim-j, by omega⟩
  have : AlgebraicGeometry.IsIntegral (alg X).left := inferInstanceAs (AlgebraicGeometry.IsIntegral X.space)
  have h := (hp (alg X) X.dim X.projective (smoothDim X) _ (D X).incl (D X).pd u v).2
    _ (graded_law hM X u v) R _ _ _ ((D X).represents _) ((D X).represents _) ((D X).represents _) a b
  refine (homHEq D X (show _ = (X.dim : ℤ)-(u+v) by omega)
    (y := graded M X u v a b) (MotCorr.regrade_heq (S := X.space) _ _).symm).trans ?_
  unfold homClass
  rw [h]
  exact (shiftH _ _).trans (dualHEq (D X) (by unfold Rational.degree; omega) (cupCompare R X.dim _ _))
end

/-! ### Restriction of cycle classes and Chow products to the components -/

section
variable {X Y Z : Obj} {P Q : Pair.{0}} {i j k l : ℤ}
variable (A : CapData) (R : RingData) (F : Maps) (D : ∀ X, Data X) (S : Products ℂ)
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing
section Components
variable {I : Type} [Fintype I] (E : ComponentPresentation X.p I)
attribute [local instance] ComponentPresentation.isOpen ComponentPresentation.isClosed
  ComponentPresentation.noetherian ComponentPresentation.integral ComponentPresentation.smooth
open private closedChowPush_lifts from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
abbrev restr (t : I) (a : ChowQ X.space i) := (MotProduct.res E t i).map a
lemma classParts (hp : Rational.proper) (a : ChowQ X.space i) :
    homClass D X i a = ∑ t, send F (into E t)
      (homClass D (pieceObj E t) i (restr E t a)) := by
  conv_lhs => rw [← MotProduct.assemble E i a]
  unfold homClass
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  let W := pieceObj E t
  let f := into E t
  have : IsProper (overMap f).left := inferInstanceAs (IsProper (E.inclusion t))
  exact @hp (alg W) (alg X) (algNoeth W) (algNoeth X) W.dim X.dim W.projective X.projective
    (smoothDim W) (smoothDim X) _ _ (D W).incl (D X).incl (D W).pd (D X).pd
    (overMap f) this (F.map f) (F.points f) i _ _ ((D W).represents i) ((D X).represents i)
    _ (closedChowPush_lifts (E.inclusion t) i) (restr E t a)

lemma classRestrict (hp : NaturalCap A) (ht : TopParts F D E) (h : Rational.proper)
    (t : I) (a : ChowQ X.space i) :
    back F (into E t) _ (cl D X i a) = cl D (pieceObj E t) i (restr E t a) := by
  apply ((D (pieceObj E t)).pd.dual _).injective
  apply eq_of_heq
  refine (sum_unique (i := degreeH X (Rational.degree X.dim i)) F E t (fun s => pd D (pieceObj E s) (back F (into E s) _ (cl D X i a)))
    (fun s => homClass D (pieceObj E s) i (restr E s a)) (by unfold degreeH Rational.degree; omega)
    ?_).trans (shiftH _ _)
  rw [← pdParts A F D E hp ht,← classParts F D E h]
  exact (shiftH _ _).symm

open private pointDim_closed_image from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
omit [Fintype I] in
lemma restrictMul {M : MotProduct.Family.{0}} (hM : Good M) (t : I)
    (a : ChowQ X.space i) (b : ChowQ X.space j) :
    restr E t (M X i j a b) = M (pieceObj E t) i j (restr E t a) (restr E t b) := by
  let W := pieceObj E t
  have c := MotProduct.comparison X W (E.inclusion t)
    (fun z => (pointDim_closed_image _ z).symm.le) rfl
  exact MotProduct.compatible_of_move (MotProduct.move_closed X) (hM X).1.proper
    (hM W).1.proper c i j (MotProduct.res E t i) (MotProduct.res E t j)
      (MotProduct.res E t _) a b
end Components
end

/-! ### The graph carries the pushforward of the source orientation -/

section
variable {X Y Z : Obj} {P Q : Pair.{0}} {i j k l : ℤ}
variable (A : CapData) (R : RingData) (F : Maps) (D : ∀ X, Data X) (S : Products ℂ)
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing

lemma data_nonempty (X : Obj) : Nonempty (Data X) := by
  obtain ⟨N,hn,⟨E⟩⟩ := projectiveDuality (X := alg X) X.projective (smoothDim X)
  choose c hc using fun r => (@descentThm (alg X) (algNoeth X) X.dim X.projective
    (smoothDim X) N hn E r).exists
  exact ⟨⟨N,hn,E,c,hc⟩⟩

def maps : Maps where
  map f := onPoints (overMap f)
  points _ _ := rfl

open private closedCycle_iso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

section Components
variable {I : Type} [Fintype I] (E : ComponentPresentation X.p I)
attribute [local instance] ComponentPresentation.isOpen ComponentPresentation.isClosed
  ComponentPresentation.noetherian ComponentPresentation.integral ComponentPresentation.smooth

lemma topPartsThm : TopParts maps D E :=
  top_parts (Y := alg X) E X.projective (smoothDim X) _ (D X).incl (D X).pd
    (fun t => (D (pieceObj E t)).model) (fun t => (D (pieceObj E t)).incl)
    (fun t => (D (pieceObj E t)).pd.top) (fun t => (D (pieceObj E t)).pd.positive)

lemma splitCycle (f : Mor X Y) [IsClosedImmersion f.val] (i : ℤ) :
    closedCycle i f.val = ∑ t, closedCycle i (E.inclusion t ≫ f.val) := by
  have : IsClosedImmersion (overMap f).left := inferInstanceAs (IsClosedImmersion f.val)
  have h := split_closed (Z := alg Y) (W := alg X) (Y := alg X)
    (overMap f) (𝟙 (alg X)) E i
  refine h.trans (Finset.sum_congr rfl ?_)
  intro t _
  let g := E.inclusion t
  have e : pullback.fst (𝟙 X.space) g = pullback.snd _ _ ≫ g := by
    rw [← pullback.condition,Category.comp_id]
  exact closedCycle_iso (g ≫ f.val) (pullback.fst (𝟙 X.space) g ≫ f.val)
    (asIso (pullback.snd (𝟙 X.space) g)) (by rw [e,Category.assoc]; rfl) i

include E in
lemma closedClassPart (f : Mor X Y) [IsClosedImmersion f.val] :
    HEq (homClass D Y X.dim (ofCycle (alg Y) _ (closedCycle X.dim f.val)))
      (send maps f (D X).pd.top) := by
  unfold homClass
  rw [class_on_cycles (D Y).pd Y.projective ((D Y).represents _),splitCycle E f,
    map_sum,← show _ = (D X).pd.top from topPartsThm D E]
  unfold send
  rw [map_sum]
  apply Rational.sum_heq (by omega)
  intro t
  let U := pieceObj E t
  let g := seq (into E t) f
  have : IsClosedImmersion (overMap g).left :=
    inferInstanceAs (IsClosedImmersion (E.inclusion t ≫ f.val))
  rw [send_comp maps (into E t) f g rfl]
  exact closed_raw (X := alg Y) (W := alg U) Y.projective U.projective
    (part_dim (Y := alg X) E t (smoothDim X)) (overMap g) _ (D U).incl _
    (D U).pd.positive rfl
end Components

lemma graphClassThm {C : Operations ℂ} (hc : GraphFormula C) : GraphClass maps D S C := by
  intro X Y f m
  obtain ⟨I,hI,⟨E⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents X.p X.projective
  let _ := Fintype.ofFinite I
  obtain ⟨hg,h⟩ := hc X Y f
  have : IsClosedImmersion (graphMor S f).val := hg
  exact (homHEq D (prod S Y X) (by omega) (h m)).trans (closedClassPart D E (graphMor S f))
end

/-! ### The product comparison on the entire pure-dimensional scheme -/

section
variable {X Y Z : Obj} {P Q : Pair.{0}} {i j k l : ℤ}
variable (A : CapData) (R : RingData) (F : Maps) (D : ∀ X, Data X) (S : Products ℂ)
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing

lemma natural : NaturalCap capOp := @projection_law
lemma exchange : Exchange capOp := cap_exchange capOp ringOp

lemma multCap {M : MotProduct.Family.{0}} (hM : Good M)
    (a : ChowQ X.space i) (b : ChowQ X.space j) :
    HEq (homClass D X _ (M X i j a b))
      (cap capOp (cl D X j b) (pd D X (cl D X i a))) := by
  obtain ⟨I,hI,⟨E⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents X.p X.projective
  let _ := Fintype.ofFinite I
  have ht := topPartsThm D E
  rw [classParts maps D E properThm, pdParts capOp maps D E natural ht]
  rw [cap_sum]
  apply Rational.sum_heq (by unfold Rational.degree; omega)
  intro t
  unfold send cap
  rw [← projectionZ capOp maps natural, classRestrict capOp maps D E natural ht properThm,
    classRestrict capOp maps D E natural ht properThm,restrictMul E hM]
  let U := pieceObj E t
  have : AlgebraicGeometry.IsIntegral U.space := E.integral t
  exact pushHEq _ (by dsimp [pieceObj,Rational.degree]; omega)
    ((classCup (X := U) ringOp D productThm hM (restr E t a) (restr E t b)).trans
      (dualRight capOp ringOp D capCupThm exchange _ _ (evenDeg _ _)))

open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)
lemma properClass (f : Mor X Y) [IsProper f.val] (g : Chow X.space i →+ Chow Y.space i)
    (hg : LiftsProperPush f.val i g) (x : ChowQ X.space i) :
    homClass D Y i (rationalMap g x) = send maps f (homClass D X i x) :=
  @properThm (alg X) (alg Y) (algNoeth X) (algNoeth Y) X.dim Y.dim X.projective Y.projective
    (smoothDim X) (smoothDim Y) _ _ (D X).incl (D Y).incl (D X).pd (D Y).pd
    (overMap f) (by assumption) _ (maps.points f) i _ _ ((D X).represents i) ((D Y).represents i)
    g hg x

lemma projectClass (p : Mor Z X) (q : Mor Z Y) [Flat p.val]
    (e : Z.dim = X.dim + Y.dim) (sq : IsPullback p.val q.val X.p Y.p)
    (r : PureRelativeDimension p.val Y.dim) (h : PreservesRelations p.val i Y.dim r)
    (x : ChowQ X.space i) :
    HEq (cl D Z (i+Y.dim) (rationalMap (quotientPull p.val _ _ r h) x))
      (back maps p _ (cl D X i x)) := by
  have aux (n : ℕ) (hn : n = Z.dim) (d : PD (D Z).model n)
      (a : ClassMap (alg Z) n (i+Y.dim)) (ha : RepresentsClass d (i+Y.dim) a)
      (en : n = X.dim + Y.dim) :
      HEq (a (rationalMap (quotientPull p.val _ _ r h) x)) (back maps p _ (cl D X i x)) := by
    subst n
    have ss : SmoothOfRelativeDimension (X.dim+Y.dim) (alg Z).hom := en ▸ smoothDim Z
    revert ha a d
    generalize Z.dim = z at en
    subst z
    intro d a ha
    exact @projectionThm (alg X) (alg Y) (alg Z) (algNoeth X) (algNoeth Z) X.dim Y.dim
      X.projective Y.projective Z.projective (smoothDim X) (smoothDim Y) ss
      (overMap p) (overMap q) sq _ _ (D X).incl (D Z).incl (D X).pd d _ (maps.points p)
      (by assumption) r i h _ a ((D X).represents _) ha x
  exact aux _ rfl (D Z).pd _ ((D Z).represents _) e
end

/-! ### The homology class of the threefold-product formula -/

section
variable {X Y Z : Obj} {P Q : Pair.{0}} {i j k l : ℤ}
variable (A : CapData) (R : RingData) (F : Maps) (D : ∀ X, Data X) (S : Products ℂ)
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing

abbrev last (X Y Z : Obj) := seq (m23 S X Y Z) (snd S Y Z)
lemma square12 (X Y Z : Obj) :
    IsPullback (m12 S X Y Z).val (last S X Y Z).val (prod S X Y).p Z.p := by
  have h := ((sq12 X Y Z).paste_horiz (IsPullback.of_hasPullback Y.p Z.p).flip).flip
  rw [← pullback.condition] at h
  exact h

lemma compositeThm {M : MotProduct.Family.{0}} (hM : Good M) {C : Operations ℂ}
    (hc : Formula C S M) : CompositeClass capOp maps D S C := by
  intro X Y Z m n l x y
  obtain ⟨ha,hc',r,s,H,K,L,hL,h⟩ := hc X Y Z
  let T := triple S X Y Z
  let U := prod S X Y
  let V := prod S Y Z
  let p := m12 S X Y Z
  let q := m23 S X Y Z
  let g := m13 S X Y Z
  let i := (Y.dim : ℤ)-(n-m)
  let j := (Z.dim : ℤ)-(l-n)
  let : IsNoetherian (triple S X Y Z).space := T.noeth
  let : IsNoetherian (prod S X (prod S Y Z)).space := T.noeth
  let : Flat p.val := ha
  let : Flat q.val := inferInstanceAs (Flat (pullback.snd X.p (base Y Z)))
  let a := rationalMap (Specs.SchemeFoundations.FlatPullbackOnChow.quotientPull p.val i Z.dim r (H i)) x
  let b := rationalMap (Specs.SchemeFoundations.FlatPullbackOnChow.quotientPull q.val j X.dim s (K j)) y
  let k := i+Z.dim+(j+X.dim)-T.dim
  have e : (Z.dim : ℤ)-(l-m) = k := by dsimp [k,i,j,T,triple,MotCorr.prod]; omega
  refine (homHEq D (prod S X Z) e (h m n l x y)).trans ?_
  have : IsProper g.val := hc'
  have ea := projectClass D p (last S X Y Z) (by dsimp [p,m12,triple,MotCorr.prod]; omega)
    (square12 S X Y Z) r (H i) x
  have eb := projectClass D q (fst S X V) (Nat.add_comm _ _)
    (IsPullback.of_hasPullback _ _).flip s (K j) y
  refine (heq_of_eq (properClass D g (L k) (hL k) (M T _ _ a b))).trans ?_
  refine pushHEq _ (by dsimp [k,i,j,T,triple,MotCorr.prod,Rational.degree]; omega)
    ((multCap D hM (X := T) a b).trans ?_)
  exact capHEq capOp (by dsimp [j,T,triple,MotCorr.prod,Rational.degree]; omega)
    (by dsimp [i,T,triple,MotCorr.prod,Rational.degree]; omega) eb
    (dualHEq (D T) (by dsimp [i,T,triple,MotCorr.prod,Rational.degree]; omega) ea)
end

/-! ### Base change by exterior product with the last fundamental class -/

section
variable {X Y Z : Obj} {P Q : Pair.{0}} {i j k l : ℤ}
variable (A : CapData) (R : RingData) (F : Maps) (D : ∀ X, Data X) (S : Products ℂ)
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing

abbrev cmp (p : Mor Z X) (q : Mor Z Y) := Rational.compare (overMap p) (overMap q)

lemma zeroHEq (P : Pair.{0}) (h : i = j) : HEq (0 : H P i) (0 : H P j) := by subst j; rfl

lemma external (p : Mor Z X) (q : Mor Z Y) (sq : IsPullback p.val q.val X.p Y.p)
    (e : Z.dim = X.dim + Y.dim) (a : B X i) {d : ℕ} (hd : degreeH X i = d) :
    HEq (Betti.push (cmp p q) _ (pd D Z (back maps p i a)))
      (cross crossOp (space X) (space Y) d (2*Y.dim) (shift _ hd (pd D X a)) (D Y).pd.top) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have h : k+d = 2*X.dim := by unfold degreeH at hd; omega
    have aux (n : ℕ) (E : PD (D Z).model n) (hs : SmoothOfRelativeDimension n (alg Z).hom)
        (hn : n = X.dim + Y.dim) :
        HEq (Betti.push (cmp p q) _ (E.dual k (back maps p k a)))
          (cross crossOp (space X) (space Y) d (2*Y.dim) (shift _ hd (pd D X a)) (D Y).pd.top) := by
      subst n
      have ht := top_compare (overMap p) (overMap q) X.projective Y.projective Z.projective
        (smoothDim X) (smoothDim Y) hs sq (D X).incl (D Y).incl (D Z).incl (D X).pd (D Y).pd E
      exact external_dual _ _ (D X).pd (D Y).pd E ht h a
    exact aux Z.dim (D Z).pd (smoothDim Z) e
  · rw [zeroCo (by omega : i < 0) a]
    simp only [pd,map_zero,cross,TensorProduct.zero_tmul]
    exact zeroHEq _ (by unfold degreeH at hd; omega)

lemma cmp_square (X Y Z : Obj) :
    maps.map (m23 S X Y Z) ≫ cmp (fst S Y Z) (snd S Y Z) =
      cmp (m12 S X Y Z) (last S X Y Z) ≫ boxMap (maps.map (snd S X Y)) (𝟙 (space Z)) := by
  have h := maps_comp maps (m23 S X Y Z) (fst S Y Z)
    (seq (m12 S X Y Z) (snd S X Y)) (pullback.lift_snd _ _ _).symm
  rw [← maps_comp maps (m12 S X Y Z) (snd S X Y) _ rfl] at h
  have k := maps_comp maps (m23 S X Y Z) (snd S Y Z) (last S X Y Z) rfl
  apply PairMap.ext
  ext t
  exact Prod.ext (CategoryTheory.congr_fun (congrArg PairMap.map h) t)
    (CategoryTheory.congr_fun (congrArg PairMap.map k) t)

lemma push_detect (f : P ⟶ Q) (e : i = j) (hf : Function.Injective (Betti.push f j))
    {x : H P i} {y : H P j} (h : HEq (Betti.push f i x) (Betti.push f j y)) : HEq x y := by
  subst i
  exact heq_of_eq (hf (eq_of_heq h))

lemma baseChangeThm : BaseChange maps D S := by
  intro X Y Z i j a b e h
  let U := prod S X Y
  let V := prod S Y Z
  let T := triple S X Y Z
  let p := m12 S X Y Z
  let q := m23 S X Y Z
  let r := last S X Y Z
  let f := snd S X Y
  let g := fst S Y Z
  let w := snd S Y Z
  have dim : T.dim = U.dim+Z.dim := (Nat.add_assoc _ _ _).symm
  have et : degreeH T i = degreeH V j := by
    dsimp [degreeH,T,triple,V,MotCorr.prod] at e ⊢
    omega
  by_cases hn : 0 ≤ degreeH Y j
  · obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le hn
    have ha := external D p r (square12 S X Y Z) dim a (e.trans hd)
    have hb := external D g w (IsPullback.of_hasPullback _ _) rfl b hd
    have hs : Betti.push (maps.map f) d (shift _ (e.trans hd) (pd D U a)) =
        shift _ hd (pd D Y b) := by
      rw [push_shift]
      exact eq_of_heq ((shiftH _ _).trans (h.trans (shiftH _ _).symm))
    apply push_detect (cmp g w) et (compare_bij (overMap g) (overMap w) V.projective
      Z.projective Y.projective (IsPullback.of_hasPullback _ _) _).injective
    unfold send
    rw [Cap.push_comp,cmp_square,← Cap.push_comp]
    refine (pushHEq (boxMap (maps.map f) (𝟙 (space Z))) (by
      dsimp [degreeH,T,U,triple,MotCorr.prod] at hd e ⊢
      omega) ha).trans (HEq.trans ?_ hb.symm)
    apply heq_of_eq
    have hid : Betti.push (𝟙 (space Z)) (2*Z.dim : ℕ) (D Z).pd.top = (D Z).pd.top := by
      unfold Betti.push
      rw [CategoryTheory.Functor.map_id]
      rfl
    unfold cross
    rw [crossOp.natural]
    erw [DirectSum.lmap_lof,TensorProduct.map_tmul,hs,hid]
    rfl
  · have ha : a = 0 := ((D U).pd.dual i).injective
      ((zeroH (show degreeH U i < 0 by change degreeH U i = _ at e; omega) (pd D U a)).trans (map_zero _).symm)
    have hb : b = 0 := ((D Y).pd.dual j).injective
      ((zeroH (show degreeH Y j < 0 by omega) (pd D Y b)).trans (map_zero _).symm)
    rw [ha,hb]
    simp only [send,pd,map_zero]
    exact zeroHEq _ et
end

theorem realizationThm : realization := by
  let D : ∀ X, Data X := fun X => Classical.choice (data_nonempty X)
  refine ⟨D,maps,ringOp,?_⟩
  intro M hM S C hc hg
  have graph : GraphClass maps D S C := graphClassThm D S hg
  constructor
  · intro X Y Z j m n l x y a
    exact composition_action capOp ringOp maps D S capCupThm exchange natural
      (baseChangeThm D S) (compositeThm D S hM hc) j m n l x y a
  · exact diagonal_action capOp ringOp maps D S capCupThm exchange natural graph
  · intro X Y f
    exact graph_action capOp ringOp maps D S capCupThm exchange natural graph f

end GeoVolumeTwo.Betti.Action
