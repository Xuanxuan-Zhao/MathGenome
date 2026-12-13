import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiRational
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiThom
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiLength
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiDual
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCap
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiAffineCuts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiDiagonalGerm
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiChains
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOTA01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Moving
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open P202Specs P202Specs.RelativeSingularChains
open GeoVolumeTwo.Analytification
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open scoped TensorProduct
open private moveAgainstTwo from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
namespace GeoVolumeTwo.Betti.Comparison
open Fundamental GeoVolumeTwo.Betti.Dual Rational
variable {X U V : Variety} {i j r : ℤ} {n : ℕ}

section Moving
variable [AlgebraicGeometry.IsNoetherian X.left]
variable {W : Type} [AddCommGroup W] [Module ℚ W]

lemma fraction (x : ChowQ X.left r) :
    ∃ q : ℚ, ∃ a : Cycles X.left r, x = q • ofCycle X r a := by
  obtain ⟨q,c,rfl⟩ := Moving.singleFraction x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X.left r) c
  refine ⟨q,a,?_⟩
  unfold ofCycle
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

lemma ofCycle_sum (a : Cycles X.left r) :
    ofCycle X r a = ∑ x ∈ a.support, a x • ofCycle X r (Finsupp.single x 1) := by
  let f : Cycles X.left r →+ ChowQ X.left r :=
    (TensorProduct.mk ℤ ℚ (Chow X.left r) 1).toAddMonoidHom.comp
      (QuotientAddGroup.mk' (RationalEquivalence X.left r))
  change f a = ∑ x ∈ a.support, a x • f (Finsupp.single x 1)
  have h : a = ∑ x ∈ a.support, a x • Finsupp.single x (1 : ℤ) := by
    refine (Finsupp.sum_single a).symm.trans (Finset.sum_congr rfl ?_)
    intro x _
    change (Finsupp.singleAddHom x) (a x) = a x • (Finsupp.singleAddHom x) (1 : ℤ)
    rw [← map_zsmul,smul_eq_mul,mul_one]
  conv => lhs; rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_zsmul _ _ _

lemma extend_proper [AlgebraicGeometry.IsIntegral X.left]
    (hx : projective X) (sx : SmoothOfRelativeDimension n X.hom)
    (hd : topologicalKrullDim X.left = (n : WithBot ℕ∞))
    (f g : ChowQ X.left (n-i) →ₗ[ℚ] ChowQ X.left (n-j) →ₗ[ℚ] W)
    (h : ∀ (x : CyclePoint X.left (n-i)) (y : CyclePoint X.left (n-j)),
      CyclesMeetProperly n (Finsupp.single x 1) (Finsupp.single y 1) →
      f (ofCycle X _ (Finsupp.single x 1)) (ofCycle X _ (Finsupp.single y 1)) =
      g (ofCycle X _ (Finsupp.single x 1)) (ofCycle X _ (Finsupp.single y 1))) :
    f = g := by
  classical
  have : Smooth X.hom := sx.smooth
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨q,a,rfl⟩ := fraction (X := X) x
  obtain ⟨t,b,rfl⟩ := fraction (X := X) y
  obtain ⟨a',hab,_,he⟩ := moveAgainstTwo SchemeFoundations.ChowMovingLemma.movingLemma
    X.hom hx hd a b b
  have eq : ofCycle X _ a' = ofCycle X _ a :=
    congrArg (fun z : Chow X.left _ => (1 : ℚ) ⊗ₜ[ℤ] z) he
  rw [← eq,ofCycle_sum a',ofCycle_sum b]
  simp only [map_smul,map_sum,map_zsmul,LinearMap.smul_apply,LinearMap.sum_apply]
  apply congrArg (t • ·)
  apply Finset.sum_congr rfl
  intro v hv
  apply congrArg (b v • ·)
  apply congrArg (q • ·)
  apply Finset.sum_congr rfl
  intro u hu
  apply congrArg (a' u • ·)
  apply h
  intro s hs t ht
  simp only [Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hs ht
  subst s t
  exact hab u hu v hv

lemma chow_exists [AlgebraicGeometry.IsIntegral X.left]
    (hx : projective X) (sx : SmoothOfRelativeDimension n X.hom)
    (hd : topologicalKrullDim X.left = (n : WithBot ℕ∞)) (i j : ℤ) :
    ∃ m : Multiplication X n i j, ChowLaw m := by
  have : Smooth X.hom := sx.smooth
  obtain ⟨_,H⟩ := Moving.invarianceQ X.hom hx n hd
  obtain ⟨m,hm⟩ := H i j
  refine ⟨m,fun a b hab => ?_⟩
  have e := hm 1 1 a b hab
  rw [one_mul] at e
  exact e

end Moving

variable {M : Model X (full X)}

lemma same_dual (D E : PD M n) (ht : D.top = E.top) (k : ℤ) :
    D.dual k = E.dual k := by
  ext a
  by_cases h : k < 0
  · have := ModuleCat.subsingleton_of_isZero
      ((P202.CohomologyPairs.negative ℚ ℚ).1 (full X).space k h).2
    rw [Subsingleton.elim a 0, map_zero, map_zero]
  lift k to ℕ using le_of_not_gt h
  let A := P202.CapProducts.pairProductsData.{0,0} ℚ
  rw [D.cap A,E.cap A,ht]

lemma same_at (D E : PD M n) (ht : D.top = E.top) (k : ℤ) :
    D.atDegree k = E.atDegree k := by
  unfold PD.atDegree
  rw [same_dual D E ht]

lemma change_dual [AlgebraicGeometry.IsNoetherian X.left] (D E : PD M n)
    (ht : D.top = E.top) (a : ClassMap X n r) (ha : RepresentsClass D r a) :
    RepresentsClass E r a := by
  intro x
  obtain ⟨T,f,z,ht',hf,hz,h⟩ := ha x
  exact ⟨T,f,z,ht',hf,hz,by rw [← same_at D E ht]; exact h⟩

lemma supported_empty {f : full U ⟶ full X} {g : full V ⟶ full X} :
    SupportedCycle (r := r) f g 0 0 := by
  classical
  refine ⟨fun _ => 0,?_,by simp⟩
  intro t
  have h := t.property
  exact (Finsupp.mem_support_iff.mp h rfl).elim


section Push
variable [AlgebraicGeometry.IsNoetherian X.left]

def GeneratorLaw (D : PD M n) : Prop :=
  ∀ (r : ℤ) (a : ClassMap X n r), RepresentsClass D r a →
  ∀ (x : CyclePoint X.left r) f z, FundamentalImage x f z →
    HEq (D.atDegree (2*r) (a (ofCycle X r (Finsupp.single x 1)))) (Betti.push f _ z)

omit [AlgebraicGeometry.IsNoetherian X.left] in
lemma project_term {P Q : Pair.{0}} (l : P ⟶ Q) (g : Q ⟶ full X)
    {p q : ℤ} (e : p = q) (z : H P q) (v : H Q p) (w : H (full X) p)
    (hv : HEq v (Betti.push l q z)) (hw : HEq w (Betti.push (l ≫ g) q z)) :
    Betti.push g p v = w := by
  subst q
  rw [eq_of_heq hv,eq_of_heq hw]
  unfold Betti.push
  rw [Functor.map_comp]
  rfl

lemma project_cycle (D : PD M n) (hg : GeneratorLaw D)
    {f : full U ⟶ full X} {g : full V ⟶ full X}
    {a : Cycles X.left r} {w : H (Cap.out (locus f g)) (2*r)}
    (hw : SupportedCycle f g a w) (c : ClassMap X n r) (hc : RepresentsClass D r c) :
    Betti.push (intoX f g) _ w = D.atDegree (2*r) (c (ofCycle X r a)) := by
  obtain ⟨v,hv,rfl⟩ := hw
  rw [ofCycle_sum,map_sum,map_sum,map_sum,← Finset.sum_attach a.support]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_zsmul,map_zsmul,map_zsmul]
  apply congrArg (a t.val • ·)
  obtain ⟨k,z,l,hk,rfl,he⟩ := hv t
  have := t.val.property.1
  exact project_term l (intoX f g) (by omega) z _ _ he (hg _ c hc t.val _ z hk)

lemma multiplication_of_supported [AlgebraicGeometry.IsIntegral X.left]
    (hx : projective X) (sx : SmoothOfRelativeDimension n X.hom)
    (hd : topologicalKrullDim X.left = (n : WithBot ℕ∞))
    (D E : PD M n) (ht : D.top = E.top) (hg : GeneratorLaw E)
    (m : Multiplication X n i j) (hm : ChowLaw m)
    (h : ∀ (R : RingData) (x : CyclePoint X.left (n-i)) (y : CyclePoint X.left (n-j)),
      let A := Finsupp.single x (1 : ℤ)
      let B := Finsupp.single y (1 : ℤ)
      CyclesMeetProperly n A B →
      ∀ f z g t, FundamentalImage x f z → FundamentalImage y g t →
      ∃ w : H (Cap.out (locus f g)) (2*((n : ℤ)-(i+j))),
        SupportedCycle f g (gradedCycleProduct n A B) w ∧
        ∀ (α : ClassMap X n (n-i)) (β : ClassMap X n (n-j)),
          RepresentsClass E _ α → RepresentsClass E _ β →
          Betti.push (intoX f g) _ w = E.atDegree _
            (cup R (full X) n i j (α (ofCycle X _ A)) (β (ofCycle X _ B)))) :
    CompatibleProduct D m := by
  intro R a b c ha hb hc
  let L := m.compr₂ c
  let K := (cup R (full X) n i j).compl₁₂ a b
  suffices L = K from fun x y => DFunLike.congr_fun (DFunLike.congr_fun this x) y
  apply extend_proper (X := X) hx sx hd
  intro x y hp
  obtain ⟨T,f,z,ht₁,hf,hz,_⟩ := ha x
  obtain ⟨S,g,t,ht₂,hg',ht',_⟩ := hb y
  obtain ⟨w,hw,eq⟩ := h R x y hp f z g t ⟨hf,T,ht₁,hz⟩ ⟨hg',S,ht₂,ht'⟩
  dsimp only [L,K,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply]
  rw [hm _ _ hp]
  apply (E.atDegree (2*((n : ℤ)-(i+j)))).injective
  exact (project_cycle E hg hw c (change_dual D E ht c hc)).symm.trans
    (eq a b (change_dual D E ht a ha) (change_dual D E ht b hb))

end Push

open private dim_rank from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiRegularOpen
open SchemeFoundations.SmoothDimensionStrata
lemma ambient_dim [AlgebraicGeometry.IsIntegral X.left] (hx : projective X)
    (sx : SmoothOfRelativeDimension n X.hom) :
    topologicalKrullDim X.left = (n : WithBot ℕ∞) := by
  have : Smooth X.hom := sx.smooth
  let x := genericPoint X.left
  exact (dim_rank (modelsThm X hx).1 x).trans
    (congrArg (fun k : ℕ => (k : WithBot ℕ∞)) (rankOfRelativeDimension X.hom n x))

lemma nonnegative (hd : topologicalKrullDim X.left = (n : WithBot ℕ∞))
    (x : CyclePoint X.left (n-i)) : 0 ≤ i := by
  have h : pointDim x.val ≤ topologicalKrullDim X.left :=
    Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le
  rw [hd,x.property.2] at h
  have : ((n : ℤ)-i).toNat ≤ n := by exact_mod_cast h
  omega

lemma product_reduction
    (gen : ∀ (X : Variety) [AlgebraicGeometry.IsNoetherian X.left] (n : ℕ), projective X →
      ∀ (M : Model X (full X)) (D : PD M n), GeneratorLaw D)
    (h : supported) : product := by
  intro X _ _ n hx sx M hM D i j
  have hd := ambient_dim hx sx
  refine ⟨chow_exists hx sx hd i j,?_⟩
  intro m hm
  obtain ⟨a,_,H⟩ := h
  obtain ⟨N,hN,E,u,_,_,_,H⟩ := H X n hx sx
  have e : M = N := by
    have e : M.incl = N.incl := funext fun t => (hM t).trans (hN t).symm
    cases M
    cases N
    cases e
    rfl
  subst N
  have ht := (smoothThm X _ M n (modelsThm X hx).1 sx).unique D.positive E.positive
  apply multiplication_of_supported hx sx hd D E ht (gen X n hx M E) m hm
  intro R x y A B hp f z g t hf hg
  obtain ⟨L⟩ := mixedProductsThm.{0}
  obtain ⟨C⟩ := relativeKunnethThm.{0}.1
  obtain ⟨_,w,_,hw,eq⟩ := H L (Cap.supported L) (Cap.supported_formula L)
    C R i j x y hp f z g t hf hg
  exact ⟨w,hw,eq⟩

open P202Specs.AlexanderWhitney P202Specs.RelativeCupProduct
open P202Specs.CupProduct (hPullback)
open Thom.Projection

abbrev CapOp := CapProducts.PairProducts.{0,0} ℚ
def ProjectionLaw (A : CapOp) : Prop :=
  ∀ {P Q : Pair.{0}} (f : P ⟶ Q) (p k : ℕ) (a : Co Q p) (x : H P k),
    Betti.push f ((k : ℤ)-p) (A.absolute P p k (hPullback ℚ f.map p a ⊗ₜ[ℚ] x)) =
      A.absolute Q p k (a ⊗ₜ[ℚ] Betti.push f k x)

lemma cap_exchange (A : CapOp) (R : RingData) (P : Pair.{0}) (p q : ℕ)
    (hq : Even q) (k : ℤ) (a : Co P p) (b : Co P q) (x : H P k) :
    HEq (A.absolute P q (k-p) (b ⊗ₜ[ℚ] A.absolute P p k (a ⊗ₜ[ℚ] x)))
      (A.absolute P p (k-q) (a ⊗ₜ[ℚ] A.absolute P q k (b ⊗ₜ[ℚ] x))) := by
  refine (capCupThm A R P p q k a b x).symm.trans (HEq.trans ?_ (capCupThm A R P q p k b a x))
  have h := (R.ring P.space).graded_commutative p q a b
  rw [(hq.mul_left p).neg_one_pow,one_smul] at h
  exact (Sigma.mk.inj (congrArg (fun z : GradedMonoid (CupProduct.H ℚ P.space) =>
    Sigma.mk (k-(z.1 : ℤ)) (A.absolute P z.1 k (z.2 ⊗ₜ[ℚ] x)) :
      GradedMonoid (CupProduct.H ℚ P.space) → Σ t : ℤ, H P t) h)).2

abbrev exterior (R : RingData) (X : Variety) (p q : ℕ) (a : Co (full X) p) (b : Co (full X) q) :=
  (R.ring (ambient X).space).product p q
    (hPullback ℚ (firstProjection _ _) p a) (hPullback ℚ (secondProjection _ _) q b)

lemma diagonal_pull (R : RingData) (X : Variety) (p q : ℕ)
    (a : Co (full X) p) (b : Co (full X) q) :
    hPullback ℚ (Thom.diagonal X).map (p+q) (exterior R X p q a b) =
      (R.ring (full X).space).product p q a b := by
  unfold exterior
  rw [P202.CupProduct.represented_product_natural ℚ (fun T => (R.ring T).product)
    (fun T => (R.ring T).represents)]
  have aux (f : (ambient X).space ⟶ (full X).space)
      (e : (Thom.diagonal X).map ≫ f = 𝟙 _) (m : ℕ) (v : Co (full X) m) :
      hPullback ℚ (Thom.diagonal X).map m (hPullback ℚ f m v) = v := by
    unfold hPullback
    have h := (CohomologyPairs.ordinaryCohomologyFunctor ℚ ℚ (m : ℤ)).map_comp
      f.op (Thom.diagonal X).map.op
    rw [← op_comp,e,op_id,CategoryTheory.Functor.map_id] at h
    exact CategoryTheory.congr_fun h.symm v
  exact congrArg₂ (fun v w => (R.ring (full X).space).product p q v w) (aux (firstProjection _ _) rfl p a) (aux (secondProjection _ _) rfl q b)

lemma cap_transport (A : CapOp) (P : Pair.{0}) (p : ℕ) (a : Co P p)
    {k l : ℤ} (e : k = l) {x : H P k} {y : H P l} (h : HEq x y) :
    HEq (A.absolute P p k (a ⊗ₜ[ℚ] x)) (A.absolute P p l (a ⊗ₜ[ℚ] y)) := by
  subst l
  rw [eq_of_heq h]

lemma cap_diagonal (A : CapOp) (hp : ProjectionLaw A) (R : RingData) (C : Cross.{0})
    (D : PD M n) (u : HC (Thom.diag (Points X)) (2*n)) (hu : Thom.capIdentity D u)
    (p q : ℕ) (a : Co (full X) p) (b : Co (full X) q) :
    HEq (A.absolute (ambient X) (2*n) (↑(2*n+2*n : ℕ)-↑(p+q : ℕ))
      (RelativeCupProduct.forget ℚ (Thom.diag (Points X)) (2*n) u ⊗ₜ[ℚ] A.absolute (ambient X) (p+q) (2*n+2*n : ℕ)
        (exterior R X p q a b ⊗ₜ[ℚ] cross C (full X) (full X) (2*n) (2*n) D.top D.top)))
      (Betti.push (Thom.diagonal X) (↑(2*n : ℕ)-↑(p+q : ℕ))
        (D.dual (p+q : ℕ) ((R.ring (full X).space).product p q a b))) := by
  rw [D.cap A,← diagonal_pull R X p q a b,hp]
  refine (cap_exchange A R _ _ _ (even_two_mul n) _ _ _ _).trans ?_
  exact cap_transport A _ _ _ (by omega) (hu A C)

lemma natural_cross (C : Cross.{0}) (f : full U ⟶ full X) (g : full V ⟶ full X)
    (k l : ℕ) (z : H (full U) k) (t : H (full V) l) :
    Betti.push (boxMap f g) (k+l : ℕ) (cross C _ _ k l z t) =
      cross C (full X) (full X) k l (Betti.push f k z) (Betti.push g l t) := by
  unfold cross
  rw [C.natural]
  erw [DirectSum.lmap_lof,TensorProduct.map_tmul]
  rfl

lemma include_cap (A : CapOp) (hp : ProjectionLaw A)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (f : full U ⟶ full X) (g : full V ⟶ full X) (h : Cap.Good (locus f g))
    (C : Cross.{0}) (k l : ℕ) (z : H (full U) k) (t : H (full V) l)
    (u : HC (Thom.diag (Points X)) (2*n)) :
    Betti.push (intoX f g ≫ Thom.diagonal X) (↑(k+l : ℕ)-↑(2*n : ℕ))
      (c _ h (2*n) _ (pull (back f g) _ u) (cross C _ _ k l z t)) =
    A.absolute (ambient X) (2*n) (k+l : ℕ)
      (RelativeCupProduct.forget ℚ (Thom.diag (Points X)) (2*n) u ⊗ₜ[ℚ]
        cross C (full X) (full X) k l (Betti.push f k z) (Betti.push g l t)) := by
  have sq : intoX f g ≫ Thom.diagonal X = Cap.includeSupport (locus f g) ≫ boxMap f g := by
    apply PairMap.ext
    ext x
    exact Prod.ext rfl x.property.symm
  have e : RelativeCupProduct.forget ℚ (Cap.co (locus f g)) (2*n) (pull (back f g) _ u) =
      hPullback ℚ (boxMap f g).map (2*n)
        (RelativeCupProduct.forget ℚ (Thom.diag (Points X)) (2*n) u) :=
    CategoryTheory.congr_fun
      (P202.AlexanderDuality.relativeToAbsolute_naturality ℚ _ _ (back f g) _) u
  rw [sq,← Cap.push_comp,Cap.forget_of_formula hc A,e]
  erw [hp (boxMap f g),natural_cross]

lemma diagonal_injective (X : Variety) (r : ℤ) :
    Function.Injective (Betti.push (Thom.diagonal X) r) := by
  have e : Thom.diagonal X ≫ fstMap X = 𝟙 _ := by apply PairMap.ext; rfl
  have hi (x : H (full X) r) : Betti.push (𝟙 (full X)) r x = x := by
    unfold Betti.push
    rw [CategoryTheory.Functor.map_id]
    rfl
  intro x y he
  have h := congrArg (Betti.push (fstMap X) r) he
  rwa [Cap.push_comp,Cap.push_comp,e,hi,hi] at h

lemma regrade_heq (P : Pair.{0}) {i j : ℤ} (e : i = j) (v : Co P i) :
    HEq (regrade P e v) v := by subst j; rfl

lemma external_duality (A : CapOp) (R : RingData) (C : Cross.{0}) (D : PD M n)
    (p q k l : ℕ) (e : p+k = 2*n) (d : q+l = 2*n) (hq : Even q)
    (a : Co (full X) p) (b : Co (full X) q)
    (z : H (full X) k) (t : H (full X) l)
    (hz : HEq (D.dual p a) z) (ht : HEq (D.dual q b) t) :
    HEq (A.absolute (ambient X) (p+q) (2*n+2*n : ℕ)
        (exterior R X p q a b ⊗ₜ[ℚ] cross C (full X) (full X) (2*n) (2*n) D.top D.top))
      (cross C (full X) (full X) k l z t) := by
  have h := cap_product A R C (full X) (full X) _ _ _ p q k l e d rfl D.top D.top
    (cross C (full X) (full X) (2*n) (2*n) D.top D.top) HEq.rfl a b
  rw [(hq.mul_right k).neg_one_pow,one_smul,← D.cap A,← D.cap A] at h
  have aux {P : Pair.{0}} {i j : ℤ} (e : i = j) (x : H P i) (y : H P j)
      (h : HEq x y) : shift P e x = y := by subst j; exact eq_of_heq h
  rw [aux _ _ _ hz,aux _ _ _ ht] at h
  exact h

lemma projection_law : ProjectionLaw capOp := by
  intro P Q f p k a x
  by_cases h : p ≤ k
  · exact cap_push f (show p+(k-p)=k by omega) a x
  rw [capOp.absolute_zero_above P p k (by omega),
    capOp.absolute_zero_above Q p k (by omega),LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

lemma generator_law [AlgebraicGeometry.IsNoetherian X.left] (hx : projective X)
    (D : PD M n) : GeneratorLaw D := by
  intro r a ha x f z hf
  obtain ⟨T,g,w,hT,hg,hw,e⟩ := ha x
  obtain ⟨hf,S,hS,hz⟩ := hf
  cases model_unique hT hS
  cases full_ext (i := f) (j := g) (fun t => (hf t).trans (hg t).symm)
  cases (integralThm _ _ T _ (support_dim modelsThm hx x)).unique hz hw
  rw [e]
  exact shift_heq _ _ _

theorem operationsThm : operations := ⟨descentThm,properThm,projectionThm⟩

theorem product_of_supported (h : supported) : product :=
  product_reduction (fun _ _ _ hx _ D => generator_law hx D) h

theorem comparison_of_supported (h : supported) : comparison :=
  ⟨operationsThm,h,BettiLength.comparison,product_of_supported h⟩

lemma diagonal_value [AlgebraicGeometry.IsNoetherian X.left]
    (D : PD M n) (u : HC (Thom.diag (Points X)) (2*n)) (hu : Thom.capIdentity D u)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (C : Cross.{0}) (R : RingData) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hi' : i ≤ n) (hj' : j ≤ n)
    (f : full U ⟶ full X) (g : full V ⟶ full X) (h : Cap.Good (locus f g))
    (z : H (full U) (2*((n : ℤ)-i).toNat : ℕ))
    (t : H (full V) (2*((n : ℤ)-j).toNat : ℕ))
    (w : H (Cap.out (locus f g)) (2*((n : ℤ)-(i+j))))
    (hw : HEq w (c _ h (2*n) _ (pull (back f g) _ u) (cross C _ _ _ _ z t)))
    (a : Co (full X) (Rational.degree n (n-i))) (b : Co (full X) (Rational.degree n (n-j)))
    (ha : HEq (D.atDegree (2*((n : ℤ)-i)) a) (Betti.push f _ z))
    (hb : HEq (D.atDegree (2*((n : ℤ)-j)) b) (Betti.push g _ t)) :
    Betti.push (intoX f g) _ w = D.atDegree _ (cup R (full X) n i j a b) := by
  let p := 2*i.toNat
  let q := 2*j.toNat
  let k := 2*((n : ℤ)-i).toNat
  let l := 2*((n : ℤ)-j).toNat
  have e : Rational.degree n (n-i) = p := by unfold Rational.degree; omega
  have d : Rational.degree n (n-j) = q := by unfold Rational.degree; omega
  let a' := regrade (full X) e a
  let b' := regrade (full X) d b
  have h₁ := (dual_heq D (j := 2*((n : ℤ)-i)) e (regrade_heq _ e a)).trans ha
  have h₂ := (dual_heq D (j := 2*((n : ℤ)-j)) d (regrade_heq _ d b)).trans hb
  have he := external_duality capOp R C D p q k l (by omega) (by omega)
    (even_two_mul _) a' b' _ _ h₁ h₂
  have hs := include_cap capOp projection_law hc f g h C k l z t u
  have hc' := cap_diagonal capOp projection_law R C D u hu p q a' b'
  let r := 2*((n : ℤ)-(i+j))
  have ec : Rational.degree n (n-(i+j)) = ↑(p+q : ℕ) := by unfold Rational.degree; omega
  have hh : HEq ((R.ring (full X).space).product p q a' b') (cup R (full X) n i j a b) := by
    unfold cup
    rw [dite_eq_left ⟨hi,hj⟩]
    exact (regrade_heq _ ec.symm ((R.ring (full X).space).product p q a' b')).symm
  apply diagonal_injective X r
  rw [Cap.push_comp]
  refine eq_of_heq ((push_heq _ (by omega) hw).trans ((heq_of_eq hs).trans ?_))
  refine (cap_transport capOp (ambient X) (2*n) _ (by omega) he.symm).trans (hc'.trans ?_)
  exact push_heq (Thom.diagonal X) (by omega) (dual_heq D (j := r) ec hh)

section Geometry
open CategoryTheory.Limits SchemeFoundations.ProjectiveMorphismCalculus
open BettiTriangulation (closed_point_lift)
open Set

lemma locus_good (hx : projective U) (hy : projective V)
    (a : U ⟶ X) (b : V ⟶ X) [IsClosedImmersion b.left]
    (f : full U ⟶ full X) (g : full V ⟶ full X)
    (hf : ∀ t, f.map t = Analytification.push a t)
    (hg : ∀ t, g.map t = Analytification.push b t) :
    Cap.Good (locus f g) := by
  let p := pullback.fst U.hom V.hom
  let q := pullback.snd U.hom V.hom
  let Z : Variety := Over.mk (q ≫ V.hom)
  let P : Z ⟶ U := Over.homMk p pullback.condition
  let Q : Z ⟶ V := Over.homMk q
  have sq : IsPullback P.left Q.left U.hom V.hom := IsPullback.of_hasPullback _ _
  have hz : projective Z := classicallyProjective_comp q V.hom
    (classicallyProjective_baseChange sq hx) hy
  let s := pullback.fst a.left b.left
  let t := pullback.snd a.left b.left
  let W : Variety := Over.mk (s ≫ U.hom)
  have st : s ≫ a.left = t ≫ b.left := pullback.condition
  have eq : s ≫ U.hom = t ≫ V.hom := by
    rw [← Over.w a,← Over.w b,← Category.assoc,st,Category.assoc]
  let j : W ⟶ Z := Over.homMk (pullback.lift s t eq) (by
    change pullback.lift s t eq ≫ pullback.snd _ _ ≫ V.hom = _
    rw [pullback.lift_snd_assoc]; exact eq.symm)
  have jp : j.left ≫ P.left = s := pullback.lift_fst _ _ _
  have jq : j.left ≫ Q.left = t := pullback.lift_snd _ _ _
  have : IsSeparated P.left := by
    have := (modelsThm Z hz).1.2.2
    have : IsSeparated (P.left ≫ U.hom) := by rwa [Over.w]
    exact IsSeparated.of_comp P.left U.hom
  have : IsClosedImmersion (j.left ≫ P.left) := by rw [jp]; dsimp [s]; infer_instance
  have : IsClosedImmersion j.left := IsClosedImmersion.of_comp j.left P.left
  have H := good_closed hz (range j.left.base) j.left.isClosedEmbedding.isClosed_range
  obtain ⟨T,_⟩ := (modelsThm Z hz).2
  obtain ⟨A,_⟩ := (modelsThm U hx).2
  obtain ⟨B,_⟩ := (modelsThm V hy).2
  have : CompactSpace (Points Z) := T.compact
  have : T2Space (Points U) := A.separated
  have : T2Space (Points V) := B.separated
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (ComplexPoints.product_bijective P Q sq))
    ((ComplexPoints.continuousMaps P).prodMk (ComplexPoints.continuousMaps Q))
  have mem (z : Points Z) : e z ∈ (locus f g).left ↔ underlying z ∈ range j.left.base := by
    change g.map (Analytification.push Q z) = f.map (Analytification.push P z) ↔ _
    rw [hf,hg]
    let v : origin ⟶ Z := z
    constructor
    · intro h
      have hv : (v.left ≫ P.left) ≫ a.left = (v.left ≫ Q.left) ≫ b.left :=
        congrArg (fun w : origin ⟶ X => w.left) h.symm
      let w := pullback.lift _ _ hv
      have hw : w ≫ j.left = v.left := by
        apply sq.hom_ext
        · rw [Category.assoc,jp]; exact pullback.lift_fst _ _ _
        · rw [Category.assoc,jq]; exact pullback.lift_snd _ _ _
      exact ⟨w (IsLocalRing.closedPoint ℂ),congrArg (fun k : origin.left ⟶ Z.left =>
        k (IsLocalRing.closedPoint ℂ)) hw⟩
    · intro h
      obtain ⟨w,rfl⟩ := closed_point_lift j z h
      apply Over.OverMorphism.ext
      change (((w : origin ⟶ W).left ≫ j.left) ≫ Q.left) ≫ b.left =
        (((w : origin ⟶ W).left ≫ j.left) ≫ P.left) ≫ a.left
      rw [Category.assoc _ j.left,Category.assoc _ j.left,jp,jq,Category.assoc,Category.assoc,st]
  obtain ⟨m,K,L,R,u,hu,hr⟩ := H.2.2.2.2
  have hleft : (locus f g).left = e.symm ⁻¹' (underlying ⁻¹' range j.left.base) := by
    ext z
    have h := mem (e.symm z)
    rw [Homeomorph.apply_symm_apply] at h
    exact h
  refine ⟨e.compactSpace, inferInstanceAs (T2Space (Points U × Points V)),?_,?_,
    m,K,L,R,e.symm.trans u,?_,?_⟩
  · rw [hleft]; exact H.2.2.1.preimage e.symm.continuous
  · have : (locus f g).right = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun _ h => h.elim (fun h => h trivial) (fun h => h trivial)
    rw [this]; exact isClosed_empty
  · rw [hleft]; exact congrArg (fun s => e.symm ⁻¹' s) hu
  · ext z
    change _ ↔ e.symm z ∈ u ⁻¹' R.carrier K
    rw [← hr]
    exact iff_of_false (fun h => h.elim (fun h => h trivial) (fun h => h trivial)) (fun h => h trivial)
end Geometry

lemma vanishing_cap {D : Cap.Data} (c : Cap.Operation) (h : Cap.Good D)
    (he : D.left = ∅) (p : ℕ) (k : ℤ) (a : HC (Cap.co D) p) (x : H D.rightPair k) :
    c D h p k a x = 0 := by
  have eq : (Cap.co D).subspace = Set.univ := by change D.leftᶜ = _; rw [he,Set.compl_empty]
  have ha : a = 0 := (ModuleCat.subsingleton_of_isZero
    (P202.ThomClass.relativeCohomology_isZero_of_subspace_eq_univ ℚ ℚ _ eq p)).elim _ _
  rw [ha,map_zero,LinearMap.zero_apply]

abbrev intersection (X : Variety) (x y : X.left) :=
  IntersectionSupport (reducedClosureι x) (reducedClosureι y)

lemma empty_locus {s : ℤ} {x : CyclePoint X.left r} {y : CyclePoint X.left s}
    {f : full (support X x.val) ⟶ full X} {g : full (support X y.val) ⟶ full X}
    (hf : ∀ t, f.map t = Analytification.push (inclusion X x.val) t)
    (hg : ∀ t, g.map t = Analytification.push (inclusion X y.val) t)
    (he : intersection X x.val y.val = ∅) : (locus f g).left = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z h
  change g.map z.2 = f.map z.1 at h
  rw [hg,hf] at h
  have hm : underlying (Analytification.push (inclusion X x.val) z.1) ∈ intersection X x.val y.val :=
    ⟨⟨underlying z.1,rfl⟩,⟨underlying z.2,congrArg underlying h⟩⟩
  rw [he] at hm
  exact hm


lemma single_product [AlgebraicGeometry.IsNoetherian X.left]
    (x : CyclePoint X.left (n-i)) (y : CyclePoint X.left (n-j)) :
    gradedCycleProduct n (Finsupp.single x 1) (Finsupp.single y 1) =
      intersectionCycle (n-(i+j)) (reducedClosureι x.val) (reducedClosureι y.val) := by
  let F := fun d => intersectionCycle d (reducedClosureι x.val) (reducedClosureι y.val)
  have hcast (a b : ℤ) (e : a = b) :
      cast (congrArg (Cycles X.left) e) (F a) = F b := by subst b; rfl
  unfold gradedCycleProduct cycleProduct Finsupp.sum
  simp only [Finsupp.support_single _ one_ne_zero,Finset.sum_singleton,
    Finsupp.single_eq_same,one_mul,one_smul]
  exact hcast _ _ (by omega)

lemma empty_product [AlgebraicGeometry.IsNoetherian X.left]
    (x : CyclePoint X.left (n-i)) (y : CyclePoint X.left (n-j))
    (he : intersection X x.val y.val = ∅) :
    gradedCycleProduct n (Finsupp.single x 1) (Finsupp.single y 1) = 0 := by
  rw [single_product x y]
  ext z
  have hz : z.val ∉ genericPointsIn (intersection X x.val y.val) := by
    rintro ⟨u,_,_⟩
    exact Set.eq_empty_iff_forall_notMem.mp he u.val u.property
  exact ite_eq_right hz

open private reducedClosure_range from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
lemma proper_pair (x : CyclePoint X.left (n-i)) (y : CyclePoint X.left (n-j))
    (h : CyclesMeetProperly n (Finsupp.single x 1) (Finsupp.single y 1)) :
    ProperIn (intersection X x.val y.val) (↑((n : ℤ)-i).toNat + ↑((n : ℤ)-j).toNat - n) := by
  have h' := h x (by simp) y (by simp)
  have hx := x.property.1
  have hy := y.property.1
  unfold intersection IntersectionSupport
  rw [reducedClosure_range,reducedClosure_range,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy]
  exact h'
open Set Scheme.IdealSheafData
open private exists_generic_specializing genericPointsIn_subset from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections

lemma factor_closed {Y Z : Variety} (a : Y ⟶ X) (b : Z ⟶ X)
    [IsClosedImmersion a.left] [IsClosedImmersion b.left] [IsReduced Y.left]
    (h : range a.left.base ⊆ range b.left.base) :
    ∃ f : Y ⟶ Z, IsClosedImmersion f.left ∧ f ≫ b = a := by
  have hk : b.left.ker ≤ a.left.ker := by
    rw [← map_bot a.left,le_map_iff_comap_le,le_bot_iff,← support_eq_top_iff,support_comap]
    exact top_unique fun z _ => b.left.range_subset_ker_support (h ⟨z,rfl⟩)
  let g := IsClosedImmersion.lift b.left a.left hk
  have hg : g ≫ b.left = a.left := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (g ≫ b.left) := hg.symm ▸ inferInstanceAs (IsClosedImmersion a.left)
  exact ⟨Over.homMk g (by rw [← Over.w b,← Category.assoc,hg,Over.w]),
    IsClosedImmersion.of_comp g b.left,Over.OverMorphism.ext hg⟩

abbrev MeetPair (X : Variety) (x y : X.left) :=
  Cap.out (locus (onPoints (inclusion X x)) (onPoints (inclusion X y)))

structure Presentation (X : Variety) (x y : X.left) where
  Y : Variety
  red : IsReduced Y.left
  j : Y ⟶ X
  closed : IsClosedImmersion j.left
  image : range j.left.base = intersection X x y
  T : Model Y (MeetPair X x y)
  tracks : ∀ t, (intoX (onPoints (inclusion X x)) (onPoints (inclusion X y))).map (T.incl t) =
    Analytification.push j t

lemma intersection_closed (X : Variety) (x y : X.left) : IsClosed (intersection X x y) :=
  (reducedClosureι x).isClosedEmbedding.isClosed_range.inter
    (reducedClosureι y).isClosedEmbedding.isClosed_range

lemma presentation (hx : projective X) (x y : X.left) : Nonempty (Presentation X x y) := by
  let S : TopologicalSpace.Closeds X.left := ⟨intersection X x y,intersection_closed X x y⟩
  let Y : Variety := Over.mk ((vanishingIdeal S).subschemeι ≫ X.hom)
  let j : Y ⟶ X := Over.homMk (vanishingIdeal S).subschemeι
  have hj : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (vanishingIdeal S).subschemeι)
  have hr : range j.left.base = intersection X x y := by
    change range (vanishingIdeal S).subschemeι = _
    rw [range_subschemeι,coe_support_vanishingIdeal]
    rfl
  have red : IsReduced Y.left :=
    (SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure X.left S).1
  let a := inclusion X x
  let b := inclusion X y
  have ha : IsClosedImmersion a.left := inferInstanceAs (IsClosedImmersion (reducedClosureι x))
  have hb : IsClosedImmersion b.left := inferInstanceAs (IsClosedImmersion (reducedClosureι y))
  obtain ⟨p,_,hp⟩ := factor_closed j a (by rw [hr]; exact inter_subset_left)
  obtain ⟨q,_,hq⟩ := factor_closed j b (by rw [hr]; exact inter_subset_right)
  let f := onPoints a
  let g := onPoints b
  have h := locus_good (support_projective hx x) (support_projective hx y) a b f g
    (fun _ => rfl) (fun _ => rfl)
  let m : Points Y → (MeetPair X x y).space := fun z =>
    ⟨(Analytification.push p z,Analytification.push q z),by
      change ((z : origin ⟶ Y) ≫ q) ≫ b = ((z : origin ⟶ Y) ≫ p) ≫ a
      rw [Category.assoc,hq,Category.assoc,hp]⟩
  have hm : Continuous m :=
    ((ComplexPoints.continuousMaps p).prodMk (ComplexPoints.continuousMaps q)).subtype_mk _
  have e (z : Points Y) : (intoX f g).map (m z) = Analytification.push j z := by
    change ((z : origin ⟶ Y) ≫ p) ≫ a = (z : origin ⟶ Y) ≫ j
    rw [Category.assoc,hp]
  have hi : Function.Injective (intoX f g).map := by
    intro s t eq
    apply Subtype.ext
    apply Prod.ext
    · exact (immersion_points a).1.injective eq
    · exact (immersion_points b).1.injective (s.property.trans (eq.trans t.property.symm))
  have sur : Function.Surjective m := by
    intro s
    have hs : underlying ((intoX f g).map s) ∈ range j.left.base := by
      rw [hr]
      exact ⟨⟨underlying s.val.1,rfl⟩,⟨underlying s.val.2,congrArg underlying s.property⟩⟩
    obtain ⟨z,hz⟩ := BettiTriangulation.closed_point_lift j _ hs
    exact ⟨z,hi ((e z).trans hz)⟩
  have emb := Topology.IsEmbedding.of_comp hm (intoX f g).map.hom.continuous
    (show Topology.IsEmbedding ((intoX f g).map ∘ m) from
      by rw [show (intoX f g).map ∘ m = Analytification.push j from funext e]; exact (immersion_points j).1)
  have := h.1
  have := h.2.1
  have := isCompact_iff_compactSpace.mp h.2.2.1.isCompact
  refine ⟨Y,red,j,hj,hr,⟨inferInstanceAs (CompactSpace (locus f g).left),
    inferInstanceAs (T2Space (locus f g).left),Cartier.out_polyhedral h.2.2.2.2,m,
    ⟨emb,by rw [sur.range_eq]; exact isOpen_univ⟩,?_⟩,e⟩
  rw [sur.range_eq]
  exact Set.ext fun _ => iff_of_true trivial fun h => h.elim (fun h => h trivial) (fun h => h trivial)

namespace Presentation
variable {x y : X.left} (B : Presentation X x y)

abbrev Index (X : Variety) (x y : X.left) := ↥(genericPointsIn (intersection X x y))

lemma good_scheme (hx : projective X) : good B.Y := by
  obtain ⟨_,_,_⟩ := (modelsThm X hx).1
  have := B.closed
  unfold good
  rw [← Over.w B.j]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma factor (u : Index X x y) :
    ∃ f : support X u.val ⟶ B.Y, IsClosedImmersion f.left ∧ f ≫ B.j = inclusion X u.val := by
  have := B.closed
  have : IsClosedImmersion (inclusion X u.val).left :=
    inferInstanceAs (IsClosedImmersion (reducedClosureι u.val))
  have := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral u.val
  have : IsIntegral (support X u.val).left := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral u.val
  apply factor_closed
  rw [B.image]
  change range (reducedClosureι u.val) ⊆ _
  rw [reducedClosure_range]
  exact closure_minimal (Set.singleton_subset_iff.mpr (genericPointsIn_subset _ u.property))
    (intersection_closed X x y)

def branch (u : Index X x y) := (B.factor u).choose
lemma branch_closed (u : Index X x y) : IsClosedImmersion (B.branch u).left :=
  (B.factor u).choose_spec.1
lemma comm (u : Index X x y) : (B.branch u).left ≫ B.j.left = reducedClosureι u.val :=
  congrArg (fun f : support X u.val ⟶ X => f.left) (B.factor u).choose_spec.2

lemma apply_comm (u : Index X x y) (t : (support X u.val).left) :
    B.j.left ((B.branch u).left t) = reducedClosureι u.val t :=
  congrArg (fun f : (support X u.val).left ⟶ X.left => f t) (B.comm u)

def liftBranch (u : Index X x y) : full (support X u.val) ⟶ MeetPair X x y :=
  ⟨TopCat.ofHom ⟨B.T.incl ∘ Analytification.push (B.branch u),
    B.T.embedding.continuous.comp (ComplexPoints.continuousMaps _)⟩,fun _ h => (h trivial).elim⟩

lemma track (u : Index X x y) :
    B.liftBranch u ≫ intoX (onPoints (inclusion X x)) (onPoints (inclusion X y)) =
      onPoints (inclusion X u.val) := by
  apply PairMap.ext
  ext t
  refine (B.tracks (Analytification.push (B.branch u) t)).trans ?_
  change ((t : origin ⟶ support X u.val) ≫ B.branch u) ≫ B.j = _
  rw [Category.assoc,show B.branch u ≫ B.j = _ from (B.factor u).choose_spec.2]
  rfl

open private range_generic from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiNormalizationComponents
open private reducedClosure_genericPoint from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange

def generic (u : Index X x y) : B.Y.left :=
  have := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral u.val
  (B.branch u).left (genericPoint (reducedClosure u.val))

lemma generic_image (u : Index X x y) : B.j.left (B.generic u) = u.val := by
  have := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral u.val
  exact (B.apply_comm u _).trans (reducedClosure_genericPoint u.val)

lemma detect [AlgebraicGeometry.IsNoetherian X.left] (hx : projective X) (d : ℕ)
    (hd : ∀ u : Index X x y, IntegralDim (support X u.val) d)
    (z w : H (MeetPair X x y) (2*d : ℕ))
    (h : ∀ u : Index X x y, ∃ V : B.Y.left.Opens, B.generic u ∈ V ∧
      ∀ t : Points B.Y, underlying t ∈ V →
      (∀ v, v ≠ u → underlying t ∉ range (B.branch v).left.base) →
      valueAt B.T d z t = valueAt B.T d w t) : z = w := by
  let := (finite_genericPointsIn (intersection X x y)).to_subtype
  have := B.closed
  refine ComponentTests.nearGenericsThm B.Y _ B.T d (B.good_scheme hx) B.red _ _
    B.branch B.generic hd B.branch_closed ?_ ?_ ?_ z w h
  · intro a b e
    exact Subtype.ext (by rw [← B.generic_image a,← B.generic_image b,e])
  · intro u
    have := (hd u).2.1
    have := B.branch_closed u
    exact range_generic (B.branch u).left
  · intro t
    have hm : B.j.left t ∈ intersection X x y := B.image ▸ mem_range_self t
    obtain ⟨η,hη,he⟩ := exists_generic_specializing (intersection_closed X x y) hm
    rw [← reducedClosure_range] at he
    obtain ⟨p,hp⟩ := he
    exact ⟨⟨η,hη⟩,p,B.j.left.isEmbedding.injective ((B.apply_comm ⟨η,hη⟩ p).trans hp)⟩

variable [AlgebraicGeometry.IsNoetherian X.left]

abbrev tor (X : Variety) [AlgebraicGeometry.IsNoetherian X.left] (x y : X.left) (r : ℤ) :=
  intersectionCycle r (reducedClosureι x) (reducedClosureι y)

def idx (v : (tor X x y r).support) : Index X x y :=
  ⟨v.val.val,by
    by_contra h
    exact Finsupp.mem_support_iff.mp v.property (ite_eq_right h)⟩

lemma idx_inj : Function.Injective (idx (X := X) (x := x) (y := y) (r := r)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : Index X x y => u.val) h))

def term (hx : projective X) (hd : ∀ u : Index X x y, HasDimension (pointDim u.val) r)
    (u : Index X x y) : H (MeetPair X x y) (2*r.toNat : ℕ) :=
  Betti.push (B.liftBranch u) _ (orientation hx (⟨u.val,hd u⟩ : CyclePoint X.left r))

def total (hx : projective X) (hd : ∀ u : Index X x y, HasDimension (pointDim u.val) r) :=
  ∑ v : (tor X x y r).support, tor X x y r v.val • B.term hx hd (idx v)

lemma total_supported (hx : projective X) (hd : ∀ u : Index X x y, HasDimension (pointDim u.val) r)
    (hr : 0 ≤ r) :
    SupportedCycle (onPoints (inclusion X x)) (onPoints (inclusion X y)) (tor X x y r)
      (shift _ (by omega) (B.total hx hd)) := by
  let e : ((2*r.toNat : ℕ) : ℤ) = 2*r := by omega
  refine ⟨fun v => shift _ e (B.term hx hd (idx v)),?_,?_⟩
  · intro v
    obtain ⟨T,hT⟩ := (modelsThm _ (support_projective hx v.val.val)).2
    exact ⟨_,orientation hx v.val,B.liftBranch (idx v),
      ⟨fun _ => rfl,T,hT,orientation_pos hx v.val T hT⟩,B.track _,shift_heq _ e _⟩
  · unfold total
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_zsmul _ _ _

lemma total_local (hx : projective X) (hd : ∀ u : Index X x y, HasDimension (pointDim u.val) r)
    (u : Index X x y) (t : Points B.Y)
    (ht : ∀ v, v ≠ u → underlying t ∉ range (B.branch v).left.base) :
    valueAt B.T r.toNat (B.total hx hd) t =
      tor X x y r ⟨u.val,hd u⟩ • valueAt B.T r.toNat (B.term hx hd u) t := by
  classical
  have van (v : Index X x y) (hv : v ≠ u) :
      valueAt B.T r.toNat (B.term hx hd v) t = 0 := by
    apply Cartier.off_component
    rintro ⟨a,ha⟩
    exact ht v hv ⟨underlying a,congrArg underlying (B.T.embedding.injective ha)⟩
  unfold valueAt total
  rw [map_sum]
  simp only [map_zsmul]
  let s : CyclePoint X.left r := ⟨u.val,hd u⟩
  by_cases h : s ∈ (tor X x y r).support
  · let v : (tor X x y r).support := ⟨s,h⟩
    rw [Finset.sum_eq_single v]
    · rfl
    · intro w _ hw
      rw [show Betti.push _ _ _ = _ from van (idx w) (fun e => hw (idx_inj (a₁ := w) (a₂ := v) e)),smul_zero]
    · simp
  · have hz := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)
    change _ = tor X x y r s • _
    rw [hz,zero_smul]
    apply Finset.sum_eq_zero
    intro v _
    have hn : idx v ≠ u := by
      intro e
      exact h ((show v.val = s from Subtype.ext (congrArg (fun u : Index X x y => u.val) e)) ▸ v.property)
    rw [show Betti.push _ _ _ = _ from van (idx v) hn,smul_zero]

def AtGeneric (d : ℕ) (u : Index X x y)
    (w z : H (MeetPair X x y) (2*d : ℕ)) (m : ℤ) : Prop :=
  ∃ V : B.Y.left.Opens, B.generic u ∈ V ∧
    ∀ t : Points B.Y, underlying t ∈ V →
    (∀ v, v ≠ u → underlying t ∉ range (B.branch v).left.base) →
    valueAt B.T d w t = m • valueAt B.T d z t

lemma identify (hx : projective X) (hd : ∀ u : Index X x y, HasDimension (pointDim u.val) r)
    (w : H (MeetPair X x y) (2*r.toNat : ℕ))
    (h : ∀ u, B.AtGeneric r.toNat u w (B.term hx hd u) (toCycle (tor X x y r) u.val)) :
    w = B.total hx hd := by
  refine B.detect hx r.toNat (fun u =>
    support_dim modelsThm hx (⟨u.val,hd u⟩ : CyclePoint X.left r)) _ _ ?_
  intro u
  obtain ⟨V,hv,he⟩ := h u
  refine ⟨V,hv,fun t ht ho => ?_⟩
  rw [he t ht ho,B.total_local hx hd u t ho]
  rw [toCycle_apply_of_dim _ (⟨u.val,hd u⟩ : CyclePoint X.left r)]

end Presentation

open CategoryTheory.Limits
abbrev inc (X : Variety) (x : X.left) := onPoints (inclusion X x)

def diagonalCut (hx : projective X)
    (a : CyclePoint X.left r) {s : ℤ} (b : CyclePoint X.left s)
    (c : Cap.Operation) (C : Cross.{0}) (u : HC (Thom.diag (Points X)) (2*n))
    (h : Cap.Good (locus (inc X a.val) (inc X b.val))) :=
  c _ h (2*n) _ (pull (back (inc X a.val) (inc X b.val)) _ u)
    (cross C _ _ (2*r.toNat) (2*s.toNat)
      (orientation hx a) (orientation hx b))

open DiagonalGerm (chartBase chartSquare chartFirst chartSecond sectionDifference)

lemma difference_germs {W : Scheme.{0}} (e : W ⟶ affineSpace ℂ n) (x : W) :
    coordinateDifferences e x =
      List.ofFn (fun i => (chartSquare e).left.presheaf.germ ⊤
        (pullback.diagonal (chartBase e) x) trivial (sectionDifference e i)) := rfl

namespace Spread
open Specs.SchemeFoundations.StalkPrimeFiltrationMultiplicity (generizes)
open private primeQuotient_dimension fromSpecStalk_zeroPrime fromSpecStalk_congr
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open Set

open AffineCuts (quotient_length)

lemma local_length {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (q : PrimeSpectrum A) [IsLocalization.AtPrime B q.asIdeal] (J : Ideal A) :
    BettiLength.genericLength q J = Module.length B (B ⧸ J.map (algebraMap A B)) := by
  let T := q.asIdeal.primeCompl
  let R := Localization.AtPrime q.asIdeal
  let f := Submodule.toLocalizedQuotient' R T (Algebra.linearMap A R) J
  let e := IsLocalizedModule.linearEquiv T (LocalizedModule.mkLinearMap T (A ⧸ J)) f
  let e' := e.extendScalarsOfIsLocalization T R
  have he : J.localized' R T (Algebra.linearMap A R) = J.map (algebraMap A R) := by
    rw [Submodule.localized'_eq_span]; rfl
  unfold BettiLength.genericLength
  rw [e'.length_eq]
  change Module.length R (R ⧸ J.localized' R T (Algebra.linearMap A R)) = _
  rw [he]
  let u := IsLocalization.algEquiv T R B
  have hker : RingHom.ker u.toRingHom ≤ J.map (algebraMap A R) :=
    (RingHom.injective_iff_ker_eq_bot _ |>.mp u.injective).symm ▸ bot_le
  rw [quotient_length _ u.surjective _ hker,Ideal.map_map]
  have h : u.toRingHom.comp (algebraMap A R) = algebraMap A B := RingHom.ext fun x => u.commutes x
  erw [h]

variable {P : Scheme.{0}} {x : P}

abbrev pt (x : P) (p : PrimeSpectrum (P.presheaf.stalk x)) := P.fromSpecStalk x p

lemma kernel_at (p q : PrimeSpectrum (P.presheaf.stalk x))
    (z : reducedClosure (pt x p)) (hz : pt x q = reducedClosureι (pt x p) z) :
    let i := reducedClosureι (pt x p)
    let τ := (P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ i.stalkMap z
    let g := P.presheaf.stalkSpecializes (generizes P x q)
    Ideal.comap g.hom (RingHom.ker τ.hom) = p.asIdeal := by
  intro i τ g
  have := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral (pt x p)
  let b : PrimeSpectrum ((reducedClosure (pt x p)).presheaf.stalk z) := ⊥
  have e : Spec.map τ ≫ P.fromSpecStalk (pt x q) =
      (reducedClosure (pt x p)).fromSpecStalk z ≫ i := by
    dsimp only [τ]
    rw [Spec.map_comp,Category.assoc,fromSpecStalk_congr,Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact hz
  have h : Spec.map g (Spec.map τ b) = p := by
    apply (P.fromSpecStalk x).isEmbedding.injective
    change (Spec.map τ ≫ Spec.map g ≫ P.fromSpecStalk x) b = _
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk,e]
    change i ((reducedClosure (pt x p)).fromSpecStalk z (⊥ : PrimeSpectrum _)) = _
    rw [fromSpecStalk_zeroPrime]
    apply IsGenericPoint.eq (S := closure ({pt x p} : Set P)) _ (by rfl)
    unfold IsGenericPoint
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq, genericPoint_closure, Set.image_univ]
    exact reducedClosure_range _
  exact congrArg PrimeSpectrum.asIdeal h

lemma length_step {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] (q : PrimeSpectrum A) [IsLocalization.AtPrime B q.asIdeal]
    (p : Ideal A) (τ : B →+* C) (ht : Function.Surjective τ)
    (hp : Ideal.comap (algebraMap A B) (RingHom.ker τ) = p) (t : A) :
    BettiLength.genericLength q (p ⊔ Ideal.span {t}) =
      Module.length C (C ⧸ Ideal.span {τ (algebraMap A B t)}) := by
  have h : Ideal.map (algebraMap A B) p = RingHom.ker τ := by
    rw [← hp]
    exact IsLocalization.map_under q.asIdeal.primeCompl _ _
  rw [local_length (B := B),Ideal.map_sup,h,Ideal.map_span,image_singleton,
    quotient_length τ ht _ le_sup_left,Ideal.map_sup,Ideal.map_span,image_singleton,
    show Ideal.map τ (RingHom.ker τ) = ⊥ from Ideal.map_comap_of_surjective τ ht ⊥,bot_sup_eq]

lemma edge_length [IsLocallyNoetherian P] (p q : PrimeSpectrum (P.presheaf.stalk x))
    (z : reducedClosure (pt x p)) (hz : pt x q = reducedClosureι (pt x p) z)
    (t : P.presheaf.stalk x) :
    let i := reducedClosureι (pt x p)
    let τ := (P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ i.stalkMap z
    let g := P.presheaf.stalkSpecializes (generizes P x q)
    let B := (reducedClosure (pt x p)).presheaf.stalk z
    BettiLength.genericLength q (p.asIdeal ⊔ Ideal.span {t}) =
      Module.length B (B ⧸ Ideal.span {τ (g t)}) := by
  intro i τ g B
  let : Algebra (P.presheaf.stalk x) (P.presheaf.stalk (pt x q)) := g.hom.toAlgebra
  have : IsLocalization.AtPrime (P.presheaf.stalk (pt x q)) q.asIdeal :=
    (SchemeFoundations.StalkPrimeFiltrationMultiplicity.stalk_localization P _
      (SchemeFoundations.ChowCycleGroups.closedModuleCoherent (𝟙 P)) x q).1
  exact length_step q p.asIdeal τ.hom
    ((i.stalkMap_surjective z).comp (ConcreteCategory.bijective_of_isIso _).surjective)
    (kernel_at p q z hz) t



open Filter Topology
variable [AlgebraicGeometry.IsNoetherian P]

lemma near_subset {S T : Set P} (hs : IsClosed S) (ht : IsClosed T)
    (h : ∀ p : PrimeSpectrum (P.presheaf.stalk x), pt x p ∈ S → pt x p ∈ T) :
    ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T := by
  have aux : ∀ᶠ y in 𝓝 x, ∀ z ∈ genericPointsIn S, z ⤳ y → z ∈ T := by
    apply (finite_genericPointsIn S).eventually_all.mpr
    intro z hz
    by_cases he : z ⤳ x
    · obtain ⟨p,rfl⟩ := (Set.ext_iff.mp (Scheme.range_fromSpecStalk (X := P) (x := x)) z).mpr he
      exact Eventually.of_forall fun _ _ => h p (genericPointsIn_subset _ hz)
    · have hm : x ∈ (closure ({z} : Set P))ᶜ := fun a => he (specializes_iff_mem_closure.mpr a)
      exact (isClosed_closure.isOpen_compl.eventually_mem hm).mono fun y hy e =>
        (hy e.mem_closure).elim
  filter_upwards [aux] with y hy hm
  obtain ⟨z,hz,hzy⟩ := exists_generic_specializing hs hm
  have e := specializes_iff_mem_closure.mpr hzy
  exact e.mem_closed ht (hy z hz e)

lemma near_iff {S T : Set P} (hs : IsClosed S) (ht : IsClosed T)
    (h : ∀ p : PrimeSpectrum (P.presheaf.stalk x), pt x p ∈ S ↔ pt x p ∈ T) :
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T := by
  filter_upwards [near_subset hs ht (fun p => (h p).mp),near_subset ht hs (fun p => (h p).mpr)]
    with y a b using ⟨a,b⟩

omit [AlgebraicGeometry.IsNoetherian P] in
lemma pt_mem (p q : PrimeSpectrum (P.presheaf.stalk x)) :
    pt x q ∈ closure ({pt x p} : Set P) ↔ p ≤ q :=
  specializes_iff_mem_closure.symm.trans
    ((P.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.trans
      (PrimeSpectrum.le_iff_specializes p q).symm)

variable {W : P.Opens}
lemma germ_mem (hx : x ∈ W) (s : Γ(P,W)) (p : PrimeSpectrum (P.presheaf.stalk x)) :
    P.presheaf.germ W x hx s ∈ p.asIdeal ↔ pt x p ∉ P.basicOpen s := by
  let a := P.presheaf.stalk x
  let b := P.presheaf.stalk (pt x p)
  let g := P.presheaf.stalkSpecializes (generizes P x p)
  let : Algebra a b := g.hom.toAlgebra
  have : IsLocalization.AtPrime b p.asIdeal :=
    (SchemeFoundations.StalkPrimeFiltrationMultiplicity.stalk_localization P _
      (SchemeFoundations.ChowCycleGroups.closedModuleCoherent (𝟙 P)) x p).1
  rw [P.mem_basicOpen s _ ((generizes P x p).mem_open W.isOpen hx)]
  have he : g (P.presheaf.germ W x hx s) =
      P.presheaf.germ W (pt x p) ((generizes P x p).mem_open W.isOpen hx) s :=
    CategoryTheory.congr_fun (P.presheaf.germ_stalkSpecializes hx (generizes P x p)) s
  rw [← he]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff b p.asIdeal _).symm.trans
    ((IsLocalRing.mem_maximalIdeal _).trans mem_nonunits_iff)

lemma branch_cover (hx : x ∈ W) (s : Γ(P,W)) (p : PrimeSpectrum (P.presheaf.stalk x))
    (F : Finset (PrimeSpectrum (P.presheaf.stalk x)))
    (hm : ∀ q, q ∈ F ↔ q.asIdeal ∈ (p.asIdeal ⊔ Ideal.span {P.presheaf.germ W x hx s}).minimalPrimes) :
    ∀ᶠ y in 𝓝 x, (y ∈ closure ({pt x p} : Set P) ∧ y ∉ P.basicOpen s) ↔
      ∃ q ∈ F, y ∈ closure ({pt x q} : Set P) := by
  let T := ⋃ q ∈ F, closure ({pt x q} : Set P)
  have ht : IsClosed T := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have he : ∀ q : PrimeSpectrum (P.presheaf.stalk x),
      pt x q ∈ closure ({pt x p} : Set P) ∩ (P.basicOpen s : Set P)ᶜ ↔ pt x q ∈ T := by
    intro q
    simp only [mem_inter_iff,mem_compl_iff,SetLike.mem_coe,pt_mem,← germ_mem hx s,T,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨hp,hq⟩
      obtain ⟨I,hI,hi⟩ := Ideal.exists_minimalPrimes_le
        (show p.asIdeal ⊔ Ideal.span {P.presheaf.germ W x hx s} ≤ q.asIdeal from
          sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr hq))
      exact ⟨⟨I,hI.1.1⟩,(hm _).mpr hI,hi⟩
    · rintro ⟨r,hr,hle⟩
      have h := ((hm r).mp hr).1.2.trans (show r.asIdeal ≤ q.asIdeal from hle)
      exact ⟨le_sup_left.trans h,(Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans h)⟩
  simpa only [mem_inter_iff,mem_compl_iff,SetLike.mem_coe,T,mem_iUnion,exists_prop] using
    near_iff (isClosed_closure.inter (P.basicOpen s).isOpen.isClosed_compl) ht he

omit [AlgebraicGeometry.IsNoetherian P] in
lemma transport_germ {y z : P} (e : y = z) (hy : y ∈ W) (s : Γ(P,W)) :
    (P.presheaf.stalkCongr (Inseparable.of_eq e)).hom (P.presheaf.germ W y hy s) =
      P.presheaf.germ W z (e ▸ hy) s := by
  subst z
  change P.presheaf.stalkSpecializes (specializes_refl y) _ = _
  rw [TopCat.Presheaf.stalkSpecializes_refl]; rfl

lemma branch_length (hx : x ∈ W) (s : Γ(P,W)) (p q : PrimeSpectrum (P.presheaf.stalk x))
    (z : reducedClosure (pt x p)) (hz : pt x q = reducedClosureι (pt x p) z) :
    let i := reducedClosureι (pt x p)
    let B := (reducedClosure (pt x p)).presheaf.stalk z
    let h : i z ∈ W := hz ▸ (generizes P x q).mem_open W.isOpen hx
    BettiLength.genericLength q (p.asIdeal ⊔ Ideal.span {P.presheaf.germ W x hx s}) =
      Module.length B (B ⧸ Ideal.span {((reducedClosure (pt x p)).presheaf.germ
        (i ⁻¹ᵁ W) z h (i.app W s))}) := by
  intro i B h
  have hg := CategoryTheory.congr_fun (P.presheaf.germ_stalkSpecializes hx (generizes P x q)) s
  have eq := edge_length p q z hz (P.presheaf.germ W x hx s)
  dsimp only [CommRingCat.comp_apply] at eq
  change P.presheaf.stalkSpecializes (generizes P x q) (P.presheaf.germ W x hx s) = _ at hg
  rw [hg] at eq
  have ht := transport_germ hz ((generizes P x q).mem_open W.isOpen hx) s
  rw [← Scheme.Hom.germ_stalkMap_apply,← ht]
  exact eq

variable {k : Type} [Field k] (f : P ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
omit [AlgebraicGeometry.IsNoetherian P] in
include f in
lemma cutDimension {d : ℕ} (hd : pointDim x = ↑d) (l : List (P.presheaf.stalk x))
    (p : PrimeSpectrum (P.presheaf.stalk x)) (m : ℤ) (h : BettiLength.CartierCuts l p.asIdeal m) :
    pointDim (pt x p) = ↑(d+l.length) := by
  cases l with
  | nil =>
    rw [BettiLength.CartierCuts] at h
    have hp : p = IsLocalRing.closedPoint _ := PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal h.1)
    rw [hp,pt,Scheme.fromSpecStalk_closedPoint,List.length_nil,Nat.add_zero,hd]
  | cons t l =>
    rw [BettiLength.CartierCuts] at h
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := primeQuotient_dimension f x p
    have h1 : b = d := by exact_mod_cast hb.symm.trans hd
    have h2 : c = l.length + 1 := by exact_mod_cast hc.symm.trans h.2.1
    rw [pt,ha,List.length_cons,← he,h1,h2,add_comm]

include f in
lemma spread {d : ℕ} (hd : pointDim x = ↑d) (hx : x ∈ W) (l : List Γ(P,W))
    (p : PrimeSpectrum (P.presheaf.stalk x)) (m : ℤ)
    (h : BettiLength.CartierCuts (l.map (P.presheaf.germ W x hx)) p.asIdeal m) :
    ∀ᶠ S in (𝓝 x).smallSets, GeometricCuts x d S l (pt x p) m := by
  classical
  induction l generalizing p m with
  | nil =>
    rw [List.map_nil,BettiLength.CartierCuts] at h
    have hp : p = IsLocalRing.closedPoint _ := PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal h.1)
    apply Eventually.of_forall
    intro S
    rw [GeometricCuts,hp,pt,Scheme.fromSpecStalk_closedPoint]
    exact ⟨rfl,h.2⟩
  | cons s l ih =>
    have dim := cutDimension f hd _ p m h
    rw [List.length_map,List.length_cons] at dim
    rw [List.map_cons,BettiLength.CartierCuts] at h
    obtain ⟨_,_,hs,F,c,hF,hc,hm⟩ := h
    have recs : ∀ᶠ S in (𝓝 x).smallSets, ∀ i : ↥F, GeometricCuts x d S l (pt x i.val) (c i.val) :=
      Filter.eventually_all.mpr fun i => ih i.val _ (hc _ i.property).2
    filter_upwards [(branch_cover hx s p F hF).smallSets,recs] with S cover children
    rw [GeometricCuts]
    let J := p.asIdeal ⊔ Ideal.span {P.presheaf.germ W x hx s}
    refine ⟨generizes P x p,dim,Classical.byContradiction fun e => hs ((germ_mem hx s p).mpr e),
      ↥F,inferInstance,fun i => pt x i.val, fun i => (BettiLength.genericLength i.val J).toNat,
      fun i => c i.val,(P.fromSpecStalk x).isEmbedding.injective.comp Subtype.val_injective,
      ?_,?_,children,?_⟩
    · intro z hz
      simpa only [Subtype.exists,exists_prop] using cover z hz
    · intro i
      have hy : pt x p ⤳ pt x i.val := specializes_iff_mem_closure.mpr
        ((pt_mem p i.val).mpr (le_sup_left.trans ((hF _).mp i.property).1.2))
      have di := cutDimension f hd _ i.val _ (hc _ i.property).2
      rw [List.length_map] at di
      obtain ⟨z,hz⟩ := (show pt x i.val ∈ Set.range (reducedClosureι (pt x p)) by
        rw [reducedClosure_range]; exact hy.mem_closure)
      refine ⟨hy,generizes P x i.val,di,z,hz.symm,
        hz.symm ▸ (generizes P x i.val).mem_open W.isOpen hx,?_⟩
      rw [ENat.natCast_toNat (hc _ i.property).1]
      exact (branch_length hx s p _ z hz.symm).symm
    · rw [hm]
      exact (Finset.sum_attach F (fun q => ((BettiLength.genericLength q J).toNat : ℤ) * c q)).symm

omit [AlgebraicGeometry.IsNoetherian P] in
lemma GeometricCuts.support {d : ℕ} {S : Set P} {l : List Γ(P,W)} {y : P} {m : ℤ}
    (h : GeometricCuts x d S l y m) (hv : ∀ s ∈ l, x ∉ P.basicOpen s) (z : P) (hz : z ∈ S) :
    (z ∈ closure {y} ∧ ∀ s ∈ l, z ∉ P.basicOpen s) ↔ z ∈ closure {x} := by
  induction l generalizing y m with
  | nil =>
    rw [GeometricCuts] at h
    simp [h.1]
  | cons s l ih =>
    rw [GeometricCuts] at h
    obtain ⟨hy,_,_,I,inst,u,a,c,_,hc,_,hr,_⟩ := h
    constructor
    · rintro ⟨hzy,hzv⟩
      obtain ⟨i,hi⟩ := (hc z hz).mp ⟨hzy,hzv _ (List.mem_cons_self ..)⟩
      exact (ih (hr i) (fun t ht => hv t (List.mem_cons_of_mem _ ht))).mp
        ⟨hi,fun t ht => hzv t (List.mem_cons_of_mem _ ht)⟩
    · intro hzx
      have e := specializes_iff_mem_closure.mpr hzx
      exact ⟨(hy.trans e).mem_closure,fun t ht hzt => hv t ht (e.mem_open (P.basicOpen t).isOpen hzt)⟩

include f in
lemma affine_spread {d : ℕ} (hd : pointDim x = ↑d) (hx : x ∈ W) (l : List Γ(P,W))
    (I : Ideal (P.presheaf.stalk x)) (m : ℤ)
    (h : BettiLength.CartierCuts (l.map (P.presheaf.germ W x hx)) I m) :
    ∃ (p : PrimeSpectrum (P.presheaf.stalk x)) (U : P.Opens), p.asIdeal = I ∧
      IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧ GeometricCuts x d U l (pt x p) m := by
  have hp : I.IsPrime := by
    cases l with
    | nil =>
      rw [List.map_nil,BettiLength.CartierCuts] at h
      exact h.1.isPrime
    | cons s l =>
      rw [List.map_cons,BettiLength.CartierCuts] at h
      exact h.1
  let p : PrimeSpectrum (P.presheaf.stalk x) := ⟨I,hp⟩
  obtain ⟨S,hS,hcut⟩ := Filter.eventually_smallSets.mp (spread f hd hx l p m h)
  obtain ⟨T,hT,ht,hxT⟩ := mem_nhds_iff.mp (inter_mem hS (W.isOpen.mem_nhds hx))
  obtain ⟨_,⟨U,hU,rfl⟩,hu,hut⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open hxT ht
  exact ⟨p,U,rfl,hU,hu,fun _ ha => (hT (hut ha)).2,hcut U fun _ ha => (hT (hut ha)).1⟩

variable {Y : Scheme.{0}} (g : Y ⟶ P) [IsOpenImmersion g]

omit [AlgebraicGeometry.IsNoetherian P] in
lemma chart_germ (t : Y) (hz : x = g t) (hx : x ∈ g ''ᵁ ⊤) (s : Γ(Y,⊤)) :
    ((P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ g.stalkMap t)
      (P.presheaf.germ _ x hx ((g.appIso ⊤).inv s)) = Y.presheaf.germ ⊤ t trivial s := by
  rw [CommRingCat.comp_apply,transport_germ hz,Scheme.Hom.germ_stalkMap_apply]
  have he := CategoryTheory.congr_fun (g.appIso_inv_app ⊤) s
  change g.app _ ((g.appIso ⊤).inv s) = _ at he
  rw [he,TopCat.Presheaf.germ_res_apply]

omit [AlgebraicGeometry.IsNoetherian P] in
lemma chart_list {n : ℕ} (t : Y) (hz : x = g t) (hx : x ∈ g ''ᵁ ⊤)
    (s : Fin n → Γ(Y,⊤)) (l : List (P.presheaf.stalk x))
    (e : l.map (((P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ g.stalkMap t).hom) =
      List.ofFn (fun i => Y.presheaf.germ ⊤ t trivial (s i))) :
    (List.ofFn fun i => (g.appIso ⊤).inv (s i)).map (P.presheaf.germ _ x hx) = l := by
  let u := (P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ g.stalkMap t
  apply List.map_injective_iff.mpr (ConcreteCategory.bijective_of_isIso u).injective
  refine Eq.trans ?_ e.symm
  rw [List.map_ofFn,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => chart_germ g t hz hx (s i))

omit [AlgebraicGeometry.IsNoetherian P] in
lemma chart_vanish {Z : Scheme.{0}} (δ : Z ⟶ Y) (t : Z) (hz : x = g (δ t))
    (hx : x ∈ g ''ᵁ ⊤) (s : Γ(Y,⊤)) (h : δ.appTop s = 0) :
    x ∉ P.basicOpen ((g.appIso ⊤).inv s) := by
  rw [P.mem_basicOpen _ x hx]
  intro hu
  have hv := hu.map (((P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫
    g.stalkMap (δ t)).hom)
  change IsUnit (((P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫
    g.stalkMap (δ t)) _) at hv
  rw [chart_germ g _ hz hx s] at hv
  have hw := hv.map (δ.stalkMap t).hom
  change IsUnit (δ.stalkMap t _) at hw
  change δ.app ⊤ s = 0 at h
  rw [Scheme.Hom.germ_stalkMap_apply,h,map_zero] at hw
  exact not_isUnit_zero hw

include f in
lemma chart_spread {Z : Scheme.{0}} (δ : Z ⟶ Y) (t : Z) (hz : x = g (δ t))
    {d n : ℕ} (hd : pointDim x = ↑d)
    (s : Fin n → Γ(Y,⊤)) (hs : ∀ i, δ.appTop (s i) = 0) (l : List (P.presheaf.stalk x))
    (e : l.map (((P.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ g.stalkMap (δ t)).hom) =
      List.ofFn (fun i => Y.presheaf.germ ⊤ (δ t) trivial (s i)))
    (I : Ideal (P.presheaf.stalk x)) (m : ℤ) (h : BettiLength.CartierCuts l I m) :
    let L := List.ofFn fun i => (g.appIso ⊤).inv (s i)
    ∃ (p : PrimeSpectrum (P.presheaf.stalk x)) (U : P.Opens), p.asIdeal = I ∧
      IsAffineOpen U ∧ x ∈ U ∧ U ≤ g ''ᵁ ⊤ ∧ GeometricCuts x d U L (pt x p) m ∧
      ∀ z ∈ U, (z ∈ closure {pt x p} ∧ ∀ r ∈ L, z ∉ P.basicOpen r) ↔ z ∈ closure {x} := by
  intro L
  have hx : x ∈ g ''ᵁ ⊤ := ⟨δ t,trivial,hz.symm⟩
  obtain ⟨p,U,hp,ha,hu,hle,hc⟩ := affine_spread f hd hx L I m (by
    unfold L
    rw [chart_list g _ hz hx s l e]
    exact h)
  refine ⟨p,U,hp,ha,hu,hle,hc,hc.support ?_⟩
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact chart_vanish g δ t hz hx _ (hs i)

open private closedModuleStalkQuotientAt from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

omit [AlgebraicGeometry.IsNoetherian P] in
lemma root_range {Z : Scheme.{0}} [IsIntegral Z] (c : Z ⟶ P) [IsClosedImmersion c]
    (t : Z) (ht : c t = x) (p : PrimeSpectrum (P.presheaf.stalk x))
    (hp : p.asIdeal = Module.annihilator (P.presheaf.stalk x) (ModuleStalk (closedModule c) x)) :
    closure ({pt x p} : Set P) = Set.range c := by
  subst x
  obtain ⟨d⟩ := closedModuleStalkQuotientAt c t
  rw [d.annihilator_eq,Ideal.annihilator_quotient] at hp
  have he : p = Spec.map (c.stalkMap t) (⊥ : PrimeSpectrum (Z.presheaf.stalk t)) :=
    PrimeSpectrum.ext hp
  rw [he]
  change closure ({((Spec.map (c.stalkMap t) ≫ P.fromSpecStalk (c t))
    (⊥ : PrimeSpectrum (Z.presheaf.stalk t)))} : Set P) = _
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.Hom.comp_apply,fromSpecStalk_zeroPrime,
    ← Set.image_singleton,c.isClosedEmbedding.closure_image_eq,genericPoint_closure,Set.image_univ]

open CategoryTheory.Limits Specs.SchemeFoundations.ProperIntersectionTorCycle

lemma product_range [IsAlgClosed k] {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    (π : P ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π]
    [AlgebraicGeometry.IsNoetherian (pullback π π)]
    (i : A ⟶ P) [IsClosedImmersion i] (j : B ⟶ P) [IsClosedImmersion j]
    (a b : ℕ) (ha : topologicalKrullDim A = ↑a) (hb : topologicalKrullDim B = ↑b)
    (hv : x ∈ IntersectionSupport i j)
    (p : PrimeSpectrum ((pullback π π).presheaf.stalk (pullback.diagonal π x)))
    (hp : p.asIdeal = Module.annihilator _ (ModuleStalk
      (externalProduct π (closedModule i) (closedModule j)) (pullback.diagonal π x))) :
    closure ({pt (pullback.diagonal π x) p} : Set ↥(pullback π π)) =
      (pullback.fst π π ⁻¹' Set.range i) ∩ (pullback.snd π π ⁻¹' Set.range j) := by
  let y := pullback.diagonal π x
  have hy : pullback.fst π π y = x :=
    congrArg (fun l : P ⟶ P => l x) (pullback.diagonal_fst π)
  have hy' : pullback.snd π π y = x :=
    congrArg (fun l : P ⟶ P => l x) (pullback.diagonal_snd π)
  obtain ⟨t,ht,⟨et⟩⟩ := BettiLength.exteriorStalk π i j y (hy.symm ▸ hv.1) (hy'.symm ▸ hv.2)
  let r := pullback.fst (pullback.fst π π) i
  let s := pullback.fst (pullback.snd π π) j
  obtain ⟨iso⟩ := BettiLength.productIso π i j
  obtain ⟨hprod,_⟩ := SchemeFoundations.ProperIntersectionTorCycle.integralProductDimension
    (i ≫ π) (j ≫ π) a b ha hb
  have : IsIntegral (pullback r s) := IsIntegral.of_isIso iso.inv
  refine (root_range (intersectionι r s) t ht p (hp.trans et.annihilator_eq)).trans ?_
  unfold intersectionι r s
  rw [Scheme.Pullback.range_fst_comp,Scheme.Pullback.range_fst,Scheme.Pullback.range_fst]

end Spread

/-- At one generic point, the ordered local
Cartier cuts must compute the germ of the supported topological cap. -/
def localCuts : Prop :=
  ∀ (X : Variety) [IsIntegral X.left] [IsNoetherian X.left] (n : ℕ)
    (hx : projective X), SmoothOfRelativeDimension n X.hom →
  ∀ (M : Model X (full X)), (∀ t, M.incl t = t) →
  ∀ a, Thom.powers a → ∀ u, Thom.coordinates M (a n) u →
  ∀ (L : Mixed.{0}) (c : Cap.Operation), Cap.formula L c → ∀ (C : Cross.{0})
    (r s : ℤ) (x : CyclePoint X.left r) (y : CyclePoint X.left s)
    (h : Cap.Good (locus (inc X x.val) (inc X y.val))),
    let d : ℤ := ↑r.toNat + ↑s.toNat - n
    ProperIn (intersection X x.val y.val) d → ∀ (hd : ∀ v : Presentation.Index X x.val y.val,
      HasDimension (pointDim v.val) d) (B : Presentation X x.val y.val)
      (v : Presentation.Index X x.val y.val),
    let p := X.hom
    let z := pullback.diagonal p v.val
    let A := (pullback p p).presheaf.stalk z
    let E := ModuleStalk (externalProduct p (closedModule (reducedClosureι x.val))
      (closedModule (reducedClosureι y.val))) z
    ∀ (W : X.left.Opens) (hv : v.val ∈ W) (e : W.toScheme ⟶ affineSpace ℂ n),
      Etale e → ∀ (he : e ≫ affineSpaceToField ℂ n = W.ι ≫ p),
      let f := e ≫ affineSpaceToField ℂ n
      let g := pullback.map f f p p W.ι W.ι (𝟙 _) (by simp [f, he]) (by simp [f, he])
      let w : W.toScheme := ⟨v.val,hv⟩
      let t := pullback.diagonal f w
      ∀ (hz : z = g t) (l : List A),
        l.map (((pullback p p).presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫
          g.stalkMap t).hom = coordinateDifferences e w →
        l.length = n → ∀ m, BettiLength.CartierCuts l (Module.annihilator A E) m →
        ∀ w' : H (MeetPair X x.val y.val) (2*d.toNat : ℕ),
          HEq w' (diagonalCut hx x y c C u h) →
          B.AtGeneric d.toNat v w' (B.term hx hd v) m

/-- The analytic comparison on an affine neighbourhood of the diagonal. -/
def affineCuts : Prop :=
  ∀ (X : Variety) [IsIntegral X.left] [IsNoetherian X.left] (n : ℕ)
    (hx : projective X), SmoothOfRelativeDimension n X.hom →
  ∀ (M : Model X (full X)), (∀ t, M.incl t = t) →
  ∀ a, Thom.powers a → ∀ u, Thom.coordinates M (a n) u →
  ∀ (L : Mixed.{0}) (c : Cap.Operation), Cap.formula L c → ∀ (C : Cross.{0})
    (r s : ℤ) (x : CyclePoint X.left r) (y : CyclePoint X.left s)
    (h : Cap.Good (locus (inc X x.val) (inc X y.val))),
    let d : ℤ := ↑r.toNat + ↑s.toNat - n
    ProperIn (intersection X x.val y.val) d → ∀ (hd : ∀ v : Presentation.Index X x.val y.val,
      HasDimension (pointDim v.val) d) (B : Presentation X x.val y.val)
      (v : Presentation.Index X x.val y.val),
    let p := X.hom
    let z := pullback.diagonal p v.val
    ∀ (W : X.left.Opens) (hv : v.val ∈ W) (e : W.toScheme ⟶ affineSpace ℂ n),
      Etale e → ∀ (he : e ≫ affineSpaceToField ℂ n = W.ι ≫ p),
      let f := e ≫ affineSpaceToField ℂ n
      let g := pullback.map f f p p W.ι W.ι (𝟙 _) (by simp [f, he]) (by simp [f, he])
      let w : W.toScheme := ⟨v.val,hv⟩
      let t := pullback.diagonal f w
      ∀ (hz : z = g t) (hg : IsOpenImmersion g),
        let L := List.ofFn fun i => (g.appIso ⊤).inv (sectionDifference e i)
        ∀ (m : ℤ) (q : ↥(pullback p p)) (D : (pullback p p).Opens),
          IsAffineOpen D → z ∈ D → D ≤ g ''ᵁ ⊤ →
          closure ({q} : Set ↥(pullback p p)) =
            (pullback.fst p p ⁻¹' Set.range (reducedClosureι x.val)) ∩
            (pullback.snd p p ⁻¹' Set.range (reducedClosureι y.val)) →
          Spread.GeometricCuts z d.toNat D L q m →
          (∀ b ∈ D, (b ∈ closure {q} ∧ ∀ r ∈ L, b ∉ (pullback p p).basicOpen r) ↔
            b ∈ closure {z}) →
        ∀ w' : H (MeetPair X x.val y.val) (2*d.toNat : ℕ),
          HEq w' (diagonalCut hx x y c C u h) →
          B.AtGeneric d.toNat v w' (B.term hx hd v) m

open private pointDim_closedImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

lemma difference_zero {W : Scheme.{0}} (e : W ⟶ affineSpace ℂ n) (i : Fin n) :
    (pullback.diagonal (chartBase e)).appTop (sectionDifference e i) = 0 := by
  have he : pullback.diagonal (chartBase e) ≫ (chartFirst e).left ≫ e =
      pullback.diagonal (chartBase e) ≫ (chartSecond e).left ≫ e := by
    change pullback.diagonal (chartBase e) ≫ pullback.fst _ _ ≫ e =
      pullback.diagonal (chartBase e) ≫ pullback.snd _ _ ≫ e
    simp
  have h := congrArg Scheme.Hom.appTop he
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at h
  unfold sectionDifference
  rw [map_sub,sub_eq_zero]
  exact CategoryTheory.congr_fun h _

set_option maxHeartbeats 1600000 in
lemma localCuts_of_affineCuts (hA : affineCuts) : localCuts := by
  intro X _ _ n hx sx M hM a ha u hu L c hc C r s x y h d hp hd B v
    p z A E W hv e het he f g w t hz l hl _ m hm
  have : Smooth X.hom := sx.smooth
  obtain ⟨_,_,_⟩ := (modelsThm X hx).1
  obtain ⟨_,ix,dx⟩ := support_dim modelsThm hx x
  obtain ⟨_,iy,dy⟩ := support_dim modelsThm hx y
  have : AlgebraicGeometry.IsIntegral (reducedClosure x.val) := ix
  have : AlgebraicGeometry.IsIntegral (reducedClosure y.val) := iy
  have hg : IsOpenImmersion g := by unfold g; infer_instance
  have : AlgebraicGeometry.IsNoetherian (pullback p p) :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst p p)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (pullback.fst p p) }
  have hdim : pointDim z = ↑d.toNat :=
    (pointDim_closedImmersion (pullback.diagonal p) v.val).trans (hd v).2
  rw [difference_germs] at hl
  obtain ⟨q,D,hq,hD,hzD,hle,hcuts,hzero⟩ := Spread.chart_spread
    (pullback.fst p p ≫ p) g (pullback.diagonal f) w hz hdim
    (sectionDifference e) (difference_zero e) l hl _ m hm
  have hmem := genericPointsIn_subset _ v.property
  have hr := Spread.product_range p (reducedClosureι x.val) (reducedClosureι y.val)
    _ _ dx dy hmem q hq
  exact hA X n hx sx M hM a ha u hu L c hc C r s x y h hp hd B v W hv e het he
    hz hg m _ D hD hzD hle hr hcuts hzero

/-- Compute the germ on the chosen presentation, using the same positive
orientations for both factors and the pushforward of the reduced component. -/
lemma affineCutsThm : affineCuts := by
  intro X _ _ n hx sx M hM a ha u hu L c hc C r s x y h d hp hd B v
    p z W hv e het he f g w t _hz hg sections m q D hD hzD hle hr hcuts hzero w' hw
  let τ : CyclePoint X.left d := ⟨v.val, hd v⟩
  obtain ⟨A,hA⟩ := (modelsThm _ (support_projective hx x.val)).2
  obtain ⟨E,hE⟩ := (modelsThm _ (support_projective hx y.val)).2
  obtain ⟨T,hT⟩ := (modelsThm _ (support_projective hx v.val)).2
  obtain ⟨O,ho,hval⟩ := DiagonalGerm.coefficientThm X n hx sx M hM a ha u hu L c hc C r s x y
    hp v.val v.property (hd v) A E T hA hE hT (orientation hx x) (orientation hx y)
    (orientation hx τ) (orientation_pos hx x A hA) (orientation_pos hx y E hE)
    (orientation_pos hx τ T hT) (inc X x.val) (inc X y.val) (fun _ => rfl) (fun _ => rfl)
    h B.Y B.red B.j B.closed B.image B.T B.tracks (B.branch v) (B.branch_closed v) (B.comm v)
    (B.liftBranch v) (fun _ => rfl) (B.generic v) (B.generic_image v) W hv e het he hg
    m q D hD hzD hle hr hcuts hzero w' hw
  exact ⟨O,ho,fun t ht _ => hval t ht⟩

lemma nonempty_calculation (lc : localCuts)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsNoetherian X.left]
    (hx : projective X) (sx : SmoothOfRelativeDimension n X.hom)
    (hM : ∀ t, M.incl t = t) {a} (ha : Thom.powers a) {u} (hu : Thom.coordinates M (a n) u)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c) (C : Cross.{0})
    {s : ℤ} (x : CyclePoint X.left r) (y : CyclePoint X.left s)
    (h : Cap.Good (locus (inc X x.val) (inc X y.val)))
    (hp : ProperIn (intersection X x.val y.val) (↑r.toNat + ↑s.toNat - n))
    (hne : intersection X x.val y.val ≠ ∅) :
    let d : ℤ := ↑r.toNat + ↑s.toNat - n
    ∃ w : H (MeetPair X x.val y.val) (2*d),
      HEq w (diagonalCut hx x y c C u h) ∧
      SupportedCycle (inc X x.val) (inc X y.val) (Presentation.tor X x.val y.val d) w := by
  intro d
  have hn := ambient_dim hx sx
  have : Smooth X.hom := sx.smooth
  obtain ⟨_,_,_⟩ := (modelsThm X hx).1
  obtain ⟨_,ix,dx⟩ := support_dim modelsThm hx x
  obtain ⟨_,iy,dy⟩ := support_dim modelsThm hx y
  have : AlgebraicGeometry.IsIntegral (reducedClosure x.val) := ix
  have : AlgebraicGeometry.IsIntegral (reducedClosure y.val) := iy
  obtain ⟨hd,hem⟩ := GeoVolumeTwo.Diagonal.properDimension X.hom
    (reducedClosureι x.val) (reducedClosureι y.val) n r.toNat s.toNat hn dx dy hp
  have hd0 : 0 ≤ d := le_of_not_gt (fun h => hne (hem h))
  let H : ∀ v : Presentation.Index X x.val y.val, HasDimension (pointDim v.val) d :=
    fun v => hd _ v.property
  obtain ⟨B⟩ := presentation hx x.val y.val
  let z := diagonalCut hx x y c C u h
  have e : ((2*r.toNat+2*s.toNat : ℕ) : ℤ) - (2*n : ℕ) = ↑(2*d.toNat : ℕ) := by
    unfold d at *
    omega
  let w := shift (MeetPair X x.val y.val) e z
  have hw : w = B.total hx H := by
    apply B.identify hx H
    intro v
    obtain ⟨W,hv,p,et,he,hz,l,hl,len,_,_,_,cuts,eq⟩ := BettiLength.comparison
      X.hom (reducedClosureι x.val) (reducedClosureι y.val) n r.toNat s.toNat hn dx dy hp
      v.val v.property
    unfold Presentation.tor
    rw [eq]
    exact lc X n hx sx M hM a ha u hu L c hc C r s x y h hp H B v W hv p et he
      hz l hl len _ cuts w (shift_heq _ e z)
  refine ⟨_,?_,B.total_supported hx H hd0⟩
  rw [← hw]
  exact (shift_heq _ _ _).trans (shift_heq _ _ _)

lemma canonical_image (hx : projective X) (x : CyclePoint X.left r)
    {f : full (support X x.val) ⟶ full X} {z : H (full (support X x.val)) (2*r.toNat : ℕ)}
    (hf : FundamentalImage x f z) : f = inc X x.val ∧ z = orientation hx x := by
  obtain ⟨hf,T,ht,hz⟩ := hf
  exact ⟨full_ext hf,(integralThm _ _ T _ (support_dim modelsThm hx x)).unique hz
    (orientation_pos hx x T ht)⟩

lemma support_calculation (lc : localCuts)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsNoetherian X.left]
    (hx : projective X) (sx : SmoothOfRelativeDimension n X.hom)
    (hM : ∀ t, M.incl t = t) {a} (ha : Thom.powers a) {u} (hu : Thom.coordinates M (a n) u)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c) (C : Cross.{0})
    (x : CyclePoint X.left (n-i)) (y : CyclePoint X.left (n-j))
    (h : Cap.Good (locus (inc X x.val) (inc X y.val)))
    (hp : CyclesMeetProperly n (Finsupp.single x 1) (Finsupp.single y 1)) :
    ∃ w : H (MeetPair X x.val y.val) (2*((n : ℤ)-(i+j))),
      HEq w (diagonalCut hx x y c C u h) ∧
      SupportedCycle (inc X x.val) (inc X y.val)
        (gradedCycleProduct n (Finsupp.single x 1) (Finsupp.single y 1)) w := by
  have h₁ := x.property.1
  have h₂ := y.property.1
  by_cases he : intersection X x.val y.val = ∅
  · refine ⟨0,?_,?_⟩
    · have hem := empty_locus (x := x) (y := y) (f := inc X x.val) (g := inc X y.val)
        (fun _ => rfl) (fun _ => rfl) he
      unfold diagonalCut
      rw [vanishing_cap c h hem]
      exact zero_heq _ (by omega)
    · rw [empty_product x y he]
      exact supported_empty
  · rw [single_product x y, show (n : ℤ)-(i+j) = ↑((n : ℤ)-i).toNat + ↑((n : ℤ)-j).toNat - n
      by omega]
    exact nonempty_calculation lc hx sx hM ha hu hc C x y h (proper_pair x y hp) he
where
  zero_heq (P : Pair.{0}) {a b : ℤ} (e : a = b) : HEq (0 : H P a) (0 : H P b) := by
    subst b
    rfl

theorem supported_of_localCuts (lc : localCuts) : supported := by
  obtain ⟨a,ha,H⟩ := Thom.constructionThm
  refine ⟨a,ha,?_⟩
  intro X _ _ n hx sx
  obtain ⟨M,hM,D,u,hf,hc,hu⟩ := H X n hx sx
  refine ⟨M,hM,D,u,hf,hc,hu,?_⟩
  intro L c h C R i j x y A B hp f z g t hz ht
  obtain ⟨rfl',ez⟩ := canonical_image hx x hz
  obtain ⟨rfl'',et⟩ := canonical_image hx y ht
  subst f z g t
  have hb : IsClosedImmersion (inclusion X y.val).left :=
    inferInstanceAs (IsClosedImmersion (reducedClosureι y.val))
  have hl := locus_good (support_projective hx x.val) (support_projective hx y.val)
    (inclusion X x.val) (inclusion X y.val) (inc X x.val) (inc X y.val)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨w,hw,hs⟩ := support_calculation lc hx sx hM ha hc h C x y hl hp
  refine ⟨hl,w,hw,hs,?_⟩
  intro α β hα hβ
  have hd := ambient_dim hx sx
  have := x.property.1
  have := y.property.1
  exact diagonal_value D u hu h C R (nonnegative hd x) (nonnegative hd y) (by omega) (by omega)
    _ _ hl _ _ w hw _ _ (generator_law hx D _ α hα x _ _ hz) (generator_law hx D _ β hβ y _ _ ht)

theorem supportedThm : supported :=
  supported_of_localCuts (localCuts_of_affineCuts affineCutsThm)

theorem productThm : product := product_of_supported supportedThm

theorem comparisonThm : comparison := comparison_of_supported supportedThm


open private smoothOfConstantRank from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata

lemma piece_smooth {I : Type} (B : ComponentPresentation X.hom I) (t : I) :
    SmoothOfRelativeDimension (B.dim t) (piece B t).hom := by
  have : Smooth (piece B t).hom := B.smooth t
  have : AlgebraicGeometry.IsIntegral (piece B t).left := B.integral t
  apply smoothOfConstantRank
  intro y
  have e := (dim_rank (modelsThm (piece B t) (B.projective t)).1 y).symm.trans (B.dimension t)
  exact_mod_cast e

/-- With componentwise grading there is no common dimension assumption,
including when the indexing set is empty. -/
theorem component_family (h : product) (X : Variety) [Smooth X.hom] (hx : projective X) :
    ∃ (I : Type) (_ : Finite I) (B : ComponentPresentation X.hom I),
    ∀ t : I, let Y := piece B t
             letI : AlgebraicGeometry.IsNoetherian Y.left := B.noetherian t
             ∃ (N : Model Y (full Y)) (_ : ∀ x, N.incl x = x) (D : PD N (B.dim t)),
               (∀ r : ℤ, ∃! a, RepresentsClass D r a) ∧
               ∀ i j : ℤ, (∃ m : Multiplication Y (B.dim t) i j, ChowLaw m) ∧
                 ∀ m : Multiplication Y (B.dim t) i j, ChowLaw m → CompatibleProduct D m := by
  obtain ⟨I,hI,⟨B⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents X.hom hx
  refine ⟨I,hI,B,?_⟩
  intro t Y
  have : AlgebraicGeometry.IsNoetherian Y.left := B.noetherian t
  have : AlgebraicGeometry.IsIntegral Y.left := B.integral t
  have hp : projective Y := B.projective t
  have hs := piece_smooth B t
  obtain ⟨N,hN,⟨D⟩⟩ := projectiveDuality hp hs
  exact ⟨N,hN,D,descentThm Y _ hp hs N hN D,h Y _ hp hs N hN D⟩

theorem componentProductThm : componentProduct := by
  classical
  intro X _ hx
  obtain ⟨I,hI,B,H⟩ := component_family productThm X hx
  refine ⟨I,hI,B,?_⟩
  intro Y
  choose N hN D hd hp using H
  refine ⟨N,D,hN,hd,?_⟩
  intro i j
  refine ⟨?_,?_⟩
  · choose m hm using fun t => (hp t i j).1
    exact ⟨m,hm⟩
  · intro m hm R a b c ha hb hc x y
    funext t
    exact (hp t i j).2 (m t) (hm t) R (a t) (b t) (c t) (ha t) (hb t) (hc t) (x t) (y t)

end GeoVolumeTwo.Betti.Comparison
