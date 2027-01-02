import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamBoundaryTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch

noncomputable section
namespace IndexGeometry.TOP08.SeamBoundaryTests
open SeamBoundarySpec DualCells CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open LocalSpec.Singular
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
variable {X : Type} [TopologicalSpace X]

lemma emptyInjective (n : ℕ) : Function.Injective (π (TopCat.of X) ∅ n) := by
  intro x y h
  have hz : π (TopCat.of X) ∅ n (x-y) = 0 := by rw [map_sub,h,sub_self]
  have hs := (FlagCap.proj_zero ∅ (show ZChain X n from x-y)).mp hz
  apply sub_eq_zero.mp
  change (x-y : ZChain X n) = 0
  ext s
  exact not_ne_iff.mp fun hn => hs s (Finsupp.mem_support_iff.mpr hn) (base n)

abbrev absolute (X : Type) [TopologicalSpace X] := nonnegative ℤ ℤ (TubeTarget.pair (∅ : Set X))

theorem generatorChain {k : ℕ} (hk : 0 < k)
    (z : (absolute X).cycles k) (o : ℤ ≃ₗ[ℤ] (absolute X).homology k)
    (hz : (absolute X).homologyπ k z = o 1) :
    ∃ g : ZChain X k, generates g ∧ π (TopCat.of X) ∅ k g = (absolute X).iCycles k z := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  let D := absolute X
  obtain ⟨g,hg⟩ := FlagCap.proj_surj (∅ : Set X) (n+1) (D.iCycles _ z)
  change ZChain X (n+1) at g
  change π (TopCat.of X) ∅ (n+1) g = D.iCycles _ z at hg
  refine ⟨g,⟨?_,?_⟩,hg⟩
  · change boundary ℤ ℤ (TopCat.of X) n g = 0
    apply emptyInjective (X := X) n
    rw [TubeTarget.proj_d,hg,map_zero]
    exact ConcreteCategory.congr_hom (D.iCycles_d (n+1) n) z
  intro x hx
  change boundary ℤ ℤ (TopCat.of X) n x = 0 at hx
  let y := π (TopCat.of X) ∅ (n+1) x
  have hy : D.d (n+1) n y = 0 := by
    exact (TubeTarget.proj_d ∅ n x).symm.trans (by rw [hx,map_zero])
  let a := D.cyclesMk y n (by simp) hy
  have ha : D.iCycles (n+1) a = y := D.i_cyclesMk y n (by simp) hy
  have iff (j : ℤ) : (∃ w : ZChain X (n+2), x - j • g =
      boundary ℤ ℤ (TopCat.of X) (n+1) w) ↔ D.homologyπ _ a = o j := by
    have eq : o j = j • o 1 := by rw [← map_zsmul]; simp
    rw [eq,← hz,← map_zsmul,← sub_eq_zero,← map_sub]
    refine Iff.trans ?_ (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (D.sc (n+1)) (a - j • z)).symm
    change _ ↔ ∃ w, D.d ((ComplexShape.down ℕ).prev (n+1)) (n+1) w =
      D.iCycles (n+1) (a - j • z)
    rw [show (ComplexShape.down ℕ).prev (n+1) = n+2 by simp,map_sub,map_zsmul,ha,← hg]
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨π (TopCat.of X) ∅ _ w,?_⟩
      exact (TubeTarget.proj_d ∅ (n+1) w).symm.trans (by rw [← hw,map_sub,map_zsmul])
    · rintro ⟨w,hw⟩
      obtain ⟨v,rfl⟩ := FlagCap.proj_surj (∅ : Set X) (n+2) w
      refine ⟨v,emptyInjective (X := X) (n+1) ?_⟩
      rw [map_sub,map_zsmul,TubeTarget.proj_d]
      exact hw.symm
  obtain ⟨j,hj⟩ := o.surjective (D.homologyπ _ a)
  exact ⟨j,(iff j).mpr hj.symm,fun i hi => o.injective (((iff i).mp hi).symm.trans hj.symm)⟩

open SimpleMaps KernelSpec Preferred SeamTopSpec TubeSpec
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
variable {N : Manifold} {Y : Type} [TopologicalSpace Y] {b : Y}

def reading [CWStructure X] {p : C(X,Y)} {A : Subcomplex X}
    {ω : Orientations} {l : Choices p b A} [CWStructure (DeckSpec.Space p b)]
    {P : Frame p b A ω l} {C : SimpleMaps.Chains (Pi1 Y b)}
    (e : Enumeration P C) (n : ℕ) (g : ZChain (DeckSpec.Space p b) n) : C.V n :=
  Transport.coord e n (P.cmp.e.inv.f n (π (TopCat.of (DeckSpec.Space p b)) P.B.carrier n g))

lemma generatorReading {n : ℕ} (hn : 0 < n) {g : ZChain X n}
    (hg : SeamTopSpec.Generator g) : generates g := by
  obtain ⟨_,z,o,eq,hz⟩ := hg
  obtain ⟨v,hv,ev⟩ := generatorChain hn z o hz
  have e : v = g := emptyInjective (X := X) n (ev.trans eq)
  exact e ▸ hv

variable [CWStructure N] {k m : ℕ}
def meridian (u : X) : C(X,X × X) := ⟨fun x => (u,x),continuous_const.prodMk continuous_id⟩
def longitude (u : X) : C(X,X × X) := ⟨fun x => (x,u),continuous_id.prodMk continuous_const⟩

def seamInclusion {S V : Subcomplex N} (h : C(N,Y)) (b : Y)
    (sub : S.carrier ⊆ V.carrier) :
    C(DeckSpec.Space (h.comp (inclusion S)) b,DeckSpec.Space (h.comp (inclusion V)) b) :=
  ⟨fun x => ⟨(⟨x.val.1.val,sub x.val.1.property⟩,x.val.2),x.property⟩,by
    apply Continuous.subtype_mk
    exact (Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)) _).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩

section Tests
open scoped MonoidAlgebra
variable {G : Type} [Group G] {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
open SeamBoundarySpec
def integrate (t : Test X G k) : ZChain X k →ₗ[ℤ] ℤ[G] :=
  Finsupp.linearCombination ℤ t

lemma integrate_eq (t : Test X G k) (g : ZChain X k) : integrate t g = integral t g := by
  rw [integrate,Finsupp.linearCombination_apply]
  rfl

lemma integrate_pull (v : C(X,Z)) (t : Test Z G k) (g : ZChain X k) :
    integrate (pull v t) g = integrate t (SmoothPDSpec.push v k g) := by
  have eq : integrate (pull v t) = integrate t ∘ₗ SmoothPDSpec.push v k := by
    apply Finsupp.lhom_ext
    intro s r
    erw [LinearMap.comp_apply,SmoothPDSpec.push,P202.SingularChains.chainMap_single,
      integrate,integrate,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    rfl
  exact DFunLike.congr_fun eq g

lemma integrate_cob (t : Test X G k) (g : ZChain X (k+1)) :
    integrate (cob t) g = integrate t (boundary ℤ ℤ (TopCat.of X) k g) := by
  have eq : integrate (cob t) = integrate t ∘ₗ boundary ℤ ℤ (TopCat.of X) k := by
    apply Finsupp.lhom_ext
    intro s r
    rw [show Finsupp.single s r = r • Finsupp.single s (1 : ℤ) by simp,map_zsmul,map_zsmul]
    congr 1
    erw [LinearMap.comp_apply,P202.SingularChains.boundary_single,map_sum]
    simp only [integrate,Finsupp.linearCombination_single,one_smul,cob,map_zsmul]
  exact DFunLike.congr_fun eq g

lemma pull_cob (v : C(X,Z)) (t : Test Z G k) :
    cob (pull v t) = pull v (cob t) := by
  funext s
  unfold cob pull
  apply Finset.sum_congr rfl
  intro i _
  congr 1

lemma axesOfRestriction {D : SimpleMaps.Chains G}
    (v : C(Z,W)) (L : C(X × X,Z)) (u : X) (gm gl : ZChain X k)
    (hm : generates gm) (hl : generates gl)
    (r : ZChain Z k → D.V k) (t : Test W G k) (a : D.V k → ℤ[G])
    (closed : cob (pull v t) = 0)
    (res : ∀ z : ZChain Z k, ((complex ℤ ℤ (TopCat.of Z)).d k (k-1)).hom z = 0 →
      integrate (pull v t) z = a (r z)) :
    axes u gm gl (pull (v.comp L) t)
      (a (r (SmoothPDSpec.push (L.comp (meridian u)) k gm)))
      (a (r (SmoothPDSpec.push (L.comp (longitude u)) k gl))) := by
  have axis (f : C(X,Z)) (g : ZChain X k) (hg : generates g) :
      integral (pull f (pull v t)) g = a (r (SmoothPDSpec.push f k g)) := by
    rw [← integrate_eq,integrate_pull]
    apply res
    have e := ConcreteCategory.congr_hom ((chainMap ℤ ℤ (TopCat.ofHom f)).comm k (k-1)) g
    exact e.trans ((congrArg ((chainMap ℤ ℤ (TopCat.ofHom f)).f (k-1)) hg.1).trans (map_zero _))
  refine ⟨?_,axis (L.comp (meridian u)) gm hm,axis (L.comp (longitude u)) gl hl⟩
  change cob (pull L (pull v t)) = 0
  rw [pull_cob,closed]
  rfl

end Tests

section Transfer
open Preadditive CategoryTheory.Limits
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    {A B D : ChainComplex 𝒞 ℕ} {R : 𝒞}

/-- Evaluating a chain homotopy against a cochain, retaining both terms. -/
lemma trackEvaluation {u v : A ⟶ B} (h : Homotopy u v) (n : ℕ)
    (t : B.X (n+1) ⟶ R) :
    u.f (n+1) ≫ t = A.d (n+1) n ≫ h.hom n (n+1) ≫ t +
      h.hom (n+1) (n+2) ≫ B.d (n+2) (n+1) ≫ t + v.f (n+1) ≫ t := by
  rw [h.comm,dNext_nat,prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)]
  simp only [add_comp,Category.assoc]
  rfl

/-- Lift a chosen primitive through a chain equivalence, correcting the
first lift by a closed cochain to recover the prescribed cellular values. -/
theorem liftPrimitive (e : HomotopyEquiv A B) (n : ℕ)
    (a : A.X (n+1) ⟶ R) (b : B.X (n+2) ⟶ R)
    (hb : B.d (n+3) (n+2) ≫ b = 0)
    (ha : A.d (n+2) (n+1) ≫ a = e.hom.f (n+2) ≫ b) :
    ∃ (t : B.X (n+1) ⟶ R) (η : A.X n ⟶ R),
      B.d (n+2) (n+1) ≫ t = b ∧ e.hom.f (n+1) ≫ t = a + A.d (n+1) n ≫ η := by
  let u := e.inv.f (n+1) ≫ a - e.homotopyInvHomId.hom (n+1) (n+2) ≫ b
  have hu : B.d (n+2) (n+1) ≫ u = b := by
    have H := trackEvaluation e.homotopyInvHomId (n+1) b
    rw [hb,comp_zero,add_zero,HomologicalComplex.id_f,Category.id_comp,
      HomologicalComplex.comp_f,Category.assoc] at H
    unfold u
    rw [comp_sub,← Category.assoc,← e.inv.comm,Category.assoc,ha,H]
    abel
  let z := e.hom.f (n+1) ≫ u - a
  have hz : A.d (n+2) (n+1) ≫ z = 0 := by
    unfold z
    rw [comp_sub,← Category.assoc,← e.hom.comm,Category.assoc,hu,ha,sub_self]
  refine ⟨u - e.inv.f (n+1) ≫ z,-(e.homotopyHomInvId.hom n (n+1) ≫ z),?_,?_⟩
  · rw [comp_sub,hu,← Category.assoc,← e.inv.comm,Category.assoc,hz,comp_zero,sub_zero]
  · have H := trackEvaluation e.homotopyHomInvId n z
    rw [hz,comp_zero,add_zero,HomologicalComplex.id_f,Category.id_comp,
      HomologicalComplex.comp_f,Category.assoc] at H
    rw [comp_sub,H,comp_neg]
    unfold z
    abel

/-- The prescribed track on a boundary subcomplex cancels the term
coming from the coboundary of the primitive. -/
theorem restrictPrimitive {S U : ChainComplex 𝒞 ℕ}
    (e : A ⟶ B) (i : S ⟶ A) (j : U ⟶ B) (f : S ⟶ U)
    (q : B ⟶ D) (h : Homotopy (i ≫ e) (f ≫ j)) (n : ℕ)
    (a : A.X (n+1) ⟶ R) (b : D.X (n+2) ⟶ R) (t : B.X (n+1) ⟶ R)
    (T : A.X (n+1) ⟶ D.X (n+2)) (η : A.X n ⟶ R)
    (ht : B.d (n+2) (n+1) ≫ t = q.f (n+2) ≫ b)
    (he : e.f (n+1) ≫ t = a + T ≫ b + A.d (n+1) n ≫ η)
    (control : i.f (n+1) ≫ T = h.hom (n+1) (n+2) ≫ q.f (n+2)) :
    f.f (n+1) ≫ j.f (n+1) ≫ t = i.f (n+1) ≫ a +
      S.d (n+1) n ≫ (i.f n ≫ η - h.hom n (n+1) ≫ t) := by
  have H := trackEvaluation h n t
  rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,Category.assoc,he,
    comp_add,comp_add,← Category.assoc _ T,control,Category.assoc,
    ← Category.assoc _ (A.d _ _),i.comm,Category.assoc,ht,Category.assoc] at H
  rw [comp_sub]
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr H.symm using 1
  abel

/-- A comparison track for the quotient determines one primitive, valid
simultaneously on every subcomplex on which the track is controlled. -/
theorem controlledPrimitive (e : HomotopyEquiv A B)
    (q : B ⟶ D) (r : A ⟶ D) (H : Homotopy (e.hom ≫ q) r)
    (n : ℕ) (a : A.X (n+1) ⟶ R) (b : D.X (n+2) ⟶ R)
    (hb : D.d (n+3) (n+2) ≫ b = 0)
    (ha : A.d (n+2) (n+1) ≫ a = r.f (n+2) ≫ b) :
    ∃ t : B.X (n+1) ⟶ R, B.d (n+2) (n+1) ≫ t = q.f (n+2) ≫ b ∧
      ∀ {S U : ChainComplex 𝒞 ℕ} (i : S ⟶ A) (j : U ⟶ B)
        (f : HomotopyEquiv S U) (h : Homotopy (i ≫ e.hom) (f.hom ≫ j)),
        j.f (n+2) ≫ q.f (n+2) = 0 →
        i.f (n+1) ≫ H.hom (n+1) (n+2) = h.hom (n+1) (n+2) ≫ q.f (n+2) →
        ∃ o : U.X n ⟶ R, j.f (n+1) ≫ t =
          f.inv.f (n+1) ≫ i.f (n+1) ≫ a + U.d (n+1) n ≫ o := by
  have closed : B.d (n+3) (n+2) ≫ q.f (n+2) ≫ b = 0 := by
    rw [← Category.assoc,← q.comm,Category.assoc,hb,comp_zero]
  have eq := trackEvaluation H (n+1) b
  rw [hb,comp_zero,add_zero,HomologicalComplex.comp_f,Category.assoc,← ha,add_comm (_ ≫ _ ≫ b) (A.d _ _ ≫ a),
    ← comp_add] at eq
  obtain ⟨t,η,ht,he⟩ := liftPrimitive e n _ _ closed eq.symm
  refine ⟨t,ht,?_⟩
  intro S U i j f h hj control
  have hs := restrictPrimitive e.hom i j f.hom q h n a b t _ η ht he control
  have hz : U.d (n+2) (n+1) ≫ j.f (n+1) ≫ t = 0 := by
    rw [← Category.assoc,← j.comm,Category.assoc,ht,← Category.assoc,hj,zero_comp]
  have hf := trackEvaluation f.homotopyInvHomId n (j.f (n+1) ≫ t)
  rw [hz,comp_zero,add_zero,HomologicalComplex.id_f,Category.id_comp,
    HomologicalComplex.comp_f,Category.assoc,hs,comp_add,← Category.assoc _ (S.d _ _),
    f.inv.comm,Category.assoc] at hf
  refine ⟨f.inv.f n ≫ (i.f n ≫ η - h.hom n (n+1) ≫ t) -
    f.homotopyInvHomId.hom n (n+1) ≫ j.f (n+1) ≫ t,?_⟩
  rw [comp_sub]
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr hf.symm using 1
  abel

end Transfer

namespace FilteredExtension
open JointTopology.CellComparison JointTopology.CellChains
open CategoryTheory.Limits CategoryTheory.Preadditive
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [Group G]
    {A : Subcomplex X} {B : Subcomplex Y} {a : Action G A} {b : Action G B}

/-- P selects the cellular summands belonging to the boundary, and Z
specifies the desired track there, extended by zero on the other cells. -/
structure Prescription (a : Action G A) (b : Action G B) (x : CCell A ⟶ Sing B) where
  P : ∀ n, group A ℤ ℤ n ⟶ group A ℤ ℤ n
  Z : ∀ n, group A ℤ ℤ n ⟶ (Sing B).X (n+1)
  idem : ∀ n, P n ≫ P n = P n
  stable : ∀ n, P (n+1) ≫ D A n ≫ P n = P (n+1) ≫ D A n
  action : ∀ n g, leftC a g n ≫ P n = P n ≫ leftC a g n
  supported : ∀ n, P n ≫ Z n = Z n
  equiv : ∀ n, EquivAt a b (MonoidHom.id G) n (n+1) (Z n)
  stage : ∀ n, ∃ t, Z n = t ≫ into B n (n+1)
  first : Z 0 ≫ (Sing B).d 1 0 = P 0 ≫ x.f 0
  next : ∀ n, Z (n+1) ≫ (Sing B).d (n+2) (n+1) =
    P (n+1) ≫ x.f (n+1) - P (n+1) ≫ D A n ≫ Z n

variable {x : CCell A ⟶ Sing B} (p : Prescription a b x)
include p in
lemma extendAt (n : ℕ) (r : group A ℤ ℤ n ⟶ (Sing B).X n)
    (hs : SmallClass n r) (he : EquivAt a b (MonoidHom.id G) n n r)
    (hd : ∀ j, r ≫ (Sing B).d n j = 0)
    (hz : p.Z n ≫ (Sing B).d (n+1) n = p.P n ≫ r)
    (hc : D A n ≫ r = D A n ≫ x.f n) :
    ∃ y : Filling a b (MonoidHom.id G) x n,
      y.y ≫ (Sing B).d (n+1) n = r ∧ p.P n ≫ y.y = p.Z n := by
  obtain ⟨w,hw,ew,t,ht⟩ := fillSmall a b (MonoidHom.id G) n r hs he hd
  let y := w - p.P n ≫ w + p.Z n
  have dy : y ≫ (Sing B).d (n+1) n = r := by
    unfold y
    rw [add_comp,sub_comp,Category.assoc,hw,hz,sub_add_cancel]
  refine ⟨⟨y,?_,?_,by rw [dy,hc]⟩,dy,?_⟩
  · intro g
    unfold y
    rw [comp_add,comp_sub,add_comp,sub_comp,← Category.assoc _ (p.P n),p.action,
      Category.assoc,ew g,p.equiv n g,Category.assoc]
  · obtain ⟨u,hu⟩ := p.stage n
    refine ⟨t - p.P n ≫ t + u,?_⟩
    unfold y
    rw [add_comp,sub_comp,Category.assoc,← ht,← hu]
  · unfold y
    rw [comp_add,comp_sub,← Category.assoc _ (p.P n),p.idem,sub_self,zero_add,p.supported]

theorem extendStages (hs : ∀ n, SmallClass n (x.f n))
    (he : ∀ n, EquivAt a b (MonoidHom.id G) n n (x.f n)) :
    ∃ y : ∀ n, Filling a b (MonoidHom.id G) x n,
      (∀ n, p.P n ≫ (y n).y = p.Z n) ∧
      (y 0).y ≫ (Sing B).d 1 0 = x.f 0 ∧
      ∀ n, (y (n+1)).y ≫ (Sing B).d (n+2) (n+1) =
        (show group A ℤ ℤ (n+1) ⟶ (Sing B).X (n+1) from x.f (n+1)) - D A n ≫ (y n).y := by
  let F := fun n => {y : Filling a b (MonoidHom.id G) x n // p.P n ≫ y.y = p.Z n}
  obtain ⟨z,hz,pz⟩ := extendAt p 0 _ (hs 0) (he 0) (by
    intro j
    rw [(Sing B).shape 0 j (by simp),comp_zero]) p.first rfl
  have step (n : ℕ) (u : F n) : ∃ v : F (n+1),
      v.val.y ≫ (Sing B).d (n+2) (n+1) = (show group A ℤ ℤ (n+1) ⟶ (Sing B).X (n+1) from x.f (n+1)) - D A n ≫ u.val.y := by
    let r : group A ℤ ℤ (n+1) ⟶ (Sing B).X (n+1) := (show group A ℤ ℤ (n+1) ⟶ (Sing B).X (n+1) from x.f (n+1)) - D A n ≫ u.val.y
    suffices ∃ y : Filling a b (MonoidHom.id G) x (n+1),
        y.y ≫ (Sing B).d (n+2) (n+1) = r ∧ p.P (n+1) ≫ y.y = p.Z (n+1) by
      obtain ⟨y,h,hy⟩ := this
      exact ⟨⟨y,hy⟩,h⟩
    apply extendAt p
    · obtain ⟨t,ht⟩ := u.val.stage
      unfold r
      rw [ht]
      exact smallSub _ (hs _) (previousSmall n t)
    · intro g
      unfold r
      rw [comp_sub,sub_comp,he _ g,← Category.assoc,commuteD,Category.assoc,
        u.val.equiv g,Category.assoc]
    · intro j
      by_cases hj : j = n
      · subst j
        unfold r
        rw [sub_comp,x.comm,Category.assoc,u.val.compat]
        simp only [JointTopology.CellChains.complex,ChainComplex.of_d,JointTopology.CellComparison.D,sub_self]
      rw [(Sing B).shape _ _ (by simp [hj]),comp_zero]
    · unfold r
      rw [p.next,comp_sub]
      apply congrArg (fun t => p.P (n+1) ≫ x.f (n+1) - t)
      exact (congrArg (fun t => p.P (n+1) ≫ JointTopology.CellComparison.D A n ≫ t)
        u.property.symm).trans (by
          simp only [← Category.assoc]
          rw [Category.assoc _ _ (p.P n),p.stable])
    · unfold r
      rw [comp_sub,← Category.assoc,JointTopology.CellChains.square,zero_comp,sub_zero]
  let v : ∀ n, F n := Nat.rec (motive := F) ⟨z,pz⟩ fun n u => (step n u).choose
  exact ⟨fun n => (v n).val,fun n => (v n).property,hz,fun n => (step n (v n)).choose_spec⟩

theorem extend {f g : CCell A ⟶ Sing B} (plan : Prescription a b (f-g))
    (hs : ∀ n, SmallClass n ((f-g).f n))
    (he : ∀ n, EquivAt a b (MonoidHom.id G) n n ((f-g).f n)) :
    ∃ H : Homotopy f g,
      (∀ n, plan.P n ≫ H.hom n (n+1) = plan.Z n) ∧
      (∀ n, ∃ t, H.hom n (n+1) = t ≫ into B n (n+1)) ∧
      ∀ u i j, leftC a u i ≫ H.hom i j = H.hom i j ≫ (leftS b u).f j := by
  obtain ⟨y,hy,h0,hstep⟩ := extendStages plan hs he
  let K (i j : ℕ) : (CCell A).X i ⟶ (Sing B).X j :=
    if h : i+1 = j then h ▸ (show (CCell A).X i ⟶ (Sing B).X (i+1) from (y i).y) else 0
  have hk (i : ℕ) : K i (i+1) = (y i).y := by simp [K]
  refine ⟨⟨K,?_,?_⟩,?_,?_,?_⟩
  · intro i j hij
    exact dite_eq_right (show i+1 ≠ j from fun e => hij (by simp [← e]))
  · intro i
    rw [← sub_eq_iff_eq_add,prevD_eq K (show (ComplexShape.down ℕ).Rel (i+1) i by simp),hk]
    cases i with
    | zero => rw [dNext_eq_zero _ _ (by simp),zero_add,h0,HomologicalComplex.sub_f_apply]
    | succ i =>
      rw [dNext_eq K (show (ComplexShape.down ℕ).Rel (i+1) i by simp),hk,hstep]
      simp only [JointTopology.CellChains.complex,ChainComplex.of_d,
        JointTopology.CellComparison.D,HomologicalComplex.sub_f_apply,add_sub_cancel]
  · intro n
    change plan.P n ≫ K n (n+1) = _
    rw [hk,hy]
  · intro n
    change ∃ t, K n (n+1) = t ≫ _
    rw [hk]
    exact (y n).stage
  · intro u i j
    change leftC a u i ≫ K i j = K i j ≫ _
    by_cases h : i+1 = j
    · subst j
      rw [hk]
      exact (y i).equiv u
    · simp [K,h]


/-- A summand of the boundary, with its cellular retraction in each degree.
The retraction need not commute with the differential. -/
structure Part (a : Action G A) (b : Action G B) (x : CCell A ⟶ Sing B)
    (S : ChainComplex (ModuleCat.{0} ℤ) ℕ) where
  i : S ⟶ CCell A
  r : ∀ n, (CCell A).X n ⟶ S.X n
  H : ∀ n, S.X n ⟶ (Sing B).X (n+1)
  split : ∀ n, i.f n ≫ r n = 𝟙 _
  act : ∀ n g, leftC a g n ≫ r n ≫ i.f n = (r n ≫ i.f n) ≫ leftC a g n
  equiv : ∀ n, EquivAt a b (MonoidHom.id G) n (n+1) (r n ≫ H n)
  stage : ∀ n, ∃ t, H n = t ≫ into B n (n+1)
  first : H 0 ≫ (Sing B).d 1 0 = i.f 0 ≫ x.f 0
  next : ∀ n, H (n+1) ≫ (Sing B).d (n+2) (n+1) =
    i.f (n+1) ≫ x.f (n+1) - S.d (n+1) n ≫ H n

variable {S T : ChainComplex (ModuleCat.{0} ℤ) ℕ}
variable (u : Part a b x S) (v : Part a b x T)
  (hu : ∀ n, u.i.f n ≫ v.r n = 0) (hv : ∀ n, v.i.f n ≫ u.r n = 0)

include hu in
lemma recover (n : ℕ) {M : ModuleCat.{0} ℤ} (l : S.X n ⟶ M) (r : T.X n ⟶ M) :
    u.i.f n ≫ (u.r n ≫ l + v.r n ≫ r) = l := by
  rw [comp_add,← Category.assoc,u.split,Category.id_comp,← Category.assoc,hu,zero_comp,add_zero]

include hv in
lemma recoverRight (n : ℕ) {M : ModuleCat.{0} ℤ} (l : S.X n ⟶ M) (r : T.X n ⟶ M) :
    v.i.f n ≫ (u.r n ≫ l + v.r n ≫ r) = r := by
  rw [add_comm]
  exact recover v u hv n r l

def combined (h₁ : ∀ n, u.i.f n ≫ v.r n = 0) (h₂ : ∀ n, v.i.f n ≫ u.r n = 0) :
    Prescription a b x where
  P n := u.r n ≫ u.i.f n + v.r n ≫ v.i.f n
  Z n := u.r n ≫ u.H n + v.r n ≫ v.H n
  idem n := by
    rw [add_comp,Category.assoc,Category.assoc (v.r _),recover u v h₁,recoverRight u v h₂]
  stable n := by
    rw [show JointTopology.CellComparison.D A n = (CCell A).d (n+1) n by simp only [JointTopology.CellChains.complex,ChainComplex.of_d,JointTopology.CellComparison.D]]
    rw [add_comp,add_comp,Category.assoc,Category.assoc (v.r _),
      ← Category.assoc (u.i.f _),← Category.assoc (v.i.f _),u.i.comm,v.i.comm,
      Category.assoc (S.d _ _),Category.assoc (T.d _ _),recover u v h₁,recoverRight u v h₂]
    rw [Category.assoc,Category.assoc (v.r _),u.i.comm,v.i.comm]
  action n g := by rw [comp_add,add_comp,u.act,v.act]
  supported n := by
    rw [add_comp,Category.assoc,Category.assoc (v.r _),recover u v h₁,recoverRight u v h₂]
  equiv n g := by rw [comp_add,add_comp,u.equiv n g,v.equiv n g]
  stage n := by
    obtain ⟨t,ht⟩ := u.stage n
    obtain ⟨w,hw⟩ := v.stage n
    exact ⟨u.r n ≫ t + v.r n ≫ w,by rw [ht,hw,add_comp,Category.assoc,Category.assoc]⟩
  first := by simp only [add_comp,Category.assoc,u.first,v.first]
  next n := by
    rw [show JointTopology.CellComparison.D A n = (CCell A).d (n+1) n by simp only [JointTopology.CellChains.complex,ChainComplex.of_d,JointTopology.CellComparison.D]]
    simp only [add_comp,Category.assoc,u.next,v.next,comp_sub]
    rw [← Category.assoc (u.i.f (n+1)) ((CCell A).d _ _),
      ← Category.assoc (v.i.f (n+1)) ((CCell A).d _ _),u.i.comm,v.i.comm,
      Category.assoc (S.d _ _),Category.assoc (T.d _ _),recover u v h₁,recoverRight u v h₂]
    abel

lemma zeroPlan {x : CCell A ⟶ Sing B} : Nonempty (Prescription a b x) := by
  refine ⟨⟨fun _ => 0, fun _ => 0,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp
  · simp
  · simp
  · simp
  · intro n g; simp
  · exact fun _ => ⟨0,by simp⟩
  · simp
  · simp

/-- Naturality with the stage bound retained in every degree. -/
theorem inclusionTrack (c : Comparison a) (d : Comparison b)
    (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)
    (equiv : ∀ g x, f.map ((a.act g).map x) = (b.act g).map (f.map x)) :
    ∃ H : Homotopy (chainMapOf A B ℤ ℤ f h ≫ d.e.hom) (c.e.hom ≫ push A B f h),
      (∀ n, ∃ t, H.hom n (n+1) = t ≫ into B n (n+1)) ∧
      ∀ g i j, leftC a g i ≫ H.hom i j = H.hom i j ≫ (leftS b g).f j := by
  obtain ⟨H,_,s,e⟩ := extend (Classical.choice zeroPlan)
    (differenceSmall a b c d f h) (differenceEquiv a b (MonoidHom.id G) c d f h equiv)
  refine ⟨H.symm,?_,?_⟩
  · intro n
    obtain ⟨t,ht⟩ := s n
    exact ⟨-t,by change -H.hom _ _ = _; rw [ht,neg_comp]⟩
  · intro g i j
    simp only [Homotopy.symm,Pi.neg_apply,comp_neg,neg_comp,e]

lemma stageProjection (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)
    (n j : ℕ) :
    (stagePush f h n).f (j : ℤ) ≫ into B n j = into A n j ≫ (push A B f h).f j := by
  have eq : stagePush f h n ≫ unionMap B n = unionMap A n ≫ R.map (onTotal A B f h) := by
    unfold stagePush unionMap
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  unfold into
  rw [← Category.assoc,← comp_f,eq,comp_f,Category.assoc,Category.assoc]
  exact congrArg (fun k => (unionMap A n).f (j : ℤ) ≫ k)
    (P202.MayerVietoris.ordinaryDegreeIso_naturality ℤ (onTotal A B f h) j)

def partOf (c : Comparison a) (d : Comparison b)
    (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)
    (i : S ⟶ CCell A) (r : ∀ n, (CCell A).X n ⟶ S.X n)
    (J : S ⟶ Sing A) (H : Homotopy (i ≫ c.e.hom) J)
    (split : ∀ n, i.f n ≫ r n = 𝟙 _)
    (act : ∀ n g, leftC a g n ≫ r n ≫ i.f n = (r n ≫ i.f n) ≫ leftC a g n)
    (eqv : ∀ n, EquivAt a a (MonoidHom.id G) n (n+1) (r n ≫ H.hom n (n+1)))
    (stage : ∀ n, ∃ t, H.hom n (n+1) = t ≫ into A n (n+1))
    (zeroS : ∀ n, J.f n ≫ (push A B f h).f n = 0)
    (zeroC : ∀ n, i.f n ≫ (chainMapOf A B ℤ ℤ f h).f n = 0)
    (comm : ∀ n g, (leftS a g).f n ≫ (push A B f h).f n =
        (push A B f h).f n ≫ (leftS b g).f n) :
    Part a b (difference a b c d f h) S where
  i := i
  r := r
  H n := H.hom n (n+1) ≫ (push A B f h).f (n+1)
  split := split
  act := act
  equiv n g := by
    rw [← Category.assoc (r n),← Category.assoc _ (r n ≫ _),eqv n g,Category.assoc,
      Category.assoc,Category.assoc,comm]
    rfl
  stage n := by
    obtain ⟨t,ht⟩ := stage n
    exact ⟨t ≫ (stagePush f h n).f _,by rw [ht,Category.assoc t (into A _ _),Category.assoc t ((stagePush f h n).f _),stageProjection]⟩
  first := by
    have E := H.comm 0
    rw [dNext_eq_zero _ _ (by simp),zero_add,
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),comp_f] at E
    unfold difference
    rw [HomologicalComplex.sub_f_apply,comp_f,comp_f,comp_sub,← Category.assoc (i.f 0)
      ((chainMapOf A B ℤ ℤ f h).f 0),zeroC,zero_comp,sub_zero,← Category.assoc (i.f 0),
      E,add_comp,zeroS,add_zero,Category.assoc,Category.assoc]
    exact congrArg (fun t => H.hom 0 1 ≫ t) ((push A B f h).comm 1 0)
  next n := by
    have E := H.comm (n+1)
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl),comp_f] at E
    unfold difference
    rw [HomologicalComplex.sub_f_apply,comp_f,comp_f,comp_sub,← Category.assoc (i.f _)
      ((chainMapOf A B ℤ ℤ f h).f _),zeroC,zero_comp,sub_zero,← Category.assoc (i.f _),
      E,add_comp,zeroS,add_zero,add_comp,Category.assoc,Category.assoc (S.d _ _),
      Category.assoc (H.hom _ _),add_sub_cancel_left]
    exact congrArg (fun t => H.hom (n+1) (n+2) ≫ t) ((push A B f h).comm (n+2) (n+1))

end FilteredExtension

section Geometry
open TubeModels (Book horizontal within)
open scoped MonoidAlgebra
open SimpleMaps.Transport JointTopology.CellComparison JointTopology.CellChains
variable {A V : Subcomplex N} {h : C(N,Y)} {ω : Orientations}
  {U B R L D : SimpleMaps.Chains (Pi1 Y b)}

theorem sourceFrame [CWStructure Y] {F : Subcomplex Y} {s : Arrow (Pi1 Y b)}
    {ε : Bases N b s} (ha : Restriction ω h A F ε) :
    letI := subcomplexCWStructure A
    let p := h.comp (inclusion A)
    let O := P202.Topology.emptySubcomplex A
    ∃ (l : Choices p b O) (_ : CWStructure (DeckSpec.Space p b)) (P : Frame p b O ω l)
      (e : Enumeration P s.src),
      ∀ n j z, ε.1 n j z = (inclusion A (characteristic A n (e.index n j).val z),
        ((l n (e.index n j)).val z).val.2) := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure F
  obtain ⟨f,hf,_,_,data⟩ := ha
  have eq : (inclusion F).comp f = h.comp (inclusion A) := ContinuousMap.ext hf
  obtain ⟨l,_,cw,_,P,_,e,_,_,_,_,hl,_⟩ := data
  suffices ∀ p : C(A,Y), p = (inclusion F).comp f →
      ∃ (u : Choices p b (P202.Topology.emptySubcomplex A)) (_ : CWStructure (DeckSpec.Space p b))
        (M : Frame p b _ ω u) (r : Enumeration M s.src),
        ∀ n j z, ε.1 n j z = (inclusion A (characteristic A n (r.index n j).val z),
          ((u n (r.index n j)).val z).val.2) from this _ eq.symm
  rintro _ rfl
  exact ⟨l,cw,P,e,hl⟩

/-- The inclusion on the common cover realizes the specified sublist, in the
actual two enumerations chosen by Geometric (or Restriction) and CapData. -/
theorem liftedInclusion (sub : A.carrier ⊆ V.carrier) (h : C(N,Y)) (ω : Orientations)
    (α : Disks N b U) (δ : Disks N b B)
    (i : ∀ n : ℕ, U.V n →ₗ[ℤ[Pi1 Y b]] B.V n)
    (matchCells : ∀ n j, ∃ k, i n (Pi.single j 1) = Pi.single k 1 ∧ α n j = δ n k) :
    letI := subcomplexCWStructure A
    letI := subcomplexCWStructure V
    let p := h.comp (inclusion A)
    let q := h.comp (inclusion V)
    let O := P202.Topology.emptySubcomplex A
    ∀ (K : Subcomplex V), K.carrier = ∅ →
    ∀ {l : Choices p b O} {r : Choices q b K}
      [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
      {P : Frame p b O ω l} {M : Frame q b K ω r}
      (e : Enumeration P U) (d : Enumeration M B),
      (∀ n j z, α n j z = (inclusion A (characteristic A n (e.index n j).val z),
        ((l n (e.index n j)).val z).val.2)) →
      (∀ n j z, δ n j z = (inclusion V (characteristic V n (d.index n j).val z),
        ((r n (d.index n j)).val z).val.2)) →
      ∃ (I : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
        (hi : Set.MapsTo I.map P.B.carrier M.B.carrier),
        I.map = seamInclusion h b sub ∧
        ∀ n x, coord d n (layerPush P.B M.B I hi n x) = i n (coord e n x) := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure V
  intro p q O K hK l r _ _ P M e d he hd
  let X : Book ω (A.carrier \ ∅) α :=
    ⟨A,inclusion A,p,O,within A O ∅ (by simp [O]),l,P,e,he⟩
  let Z : Book ω (V.carrier \ ∅) δ :=
    ⟨V,inclusion V,q,K,within V K ∅ hK,r,M,d,hd⟩
  have inc : Set.range X.i ⊆ Set.range Z.i := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,sub x.property⟩,rfl⟩
  obtain ⟨u,hu⟩ := horizontal X Z h (fun _ => rfl) (fun _ => rfl) inc
    (fun x _ => ⟨x.property,Set.notMem_empty _⟩)
  have eq (n : ℕ) : u.app n = i n := by
    apply LinearMap.ext
    intro y
    have expand : y = ∑ j, y j • (Pi.single j 1 : U.V n) := by
      ext1 j
      simp [Pi.single_apply]
    rw [expand,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨k,hk,hjk⟩ := matchCells n j
    rw [map_smul,map_smul,hk,hu.single n j k hjk]
  obtain ⟨I,hi,loc,real⟩ := hu
  refine ⟨I,hi,ContinuousMap.ext (fun x => Z.inj (loc x)),?_⟩
  intro n x
  rw [← eq]
  exact (real n x).symm

end Geometry
section Coordinates
open scoped MonoidAlgebra
open SimpleMaps.Transport JointTopology.CellComparison
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [CWStructure X] [CWStructure X'] {p : C(X,Y)} {q : C(X',Y)}
  {A : Subcomplex X} {A' : Subcomplex X'} {ω : Orientations}
  {l : Choices p b A} {l' : Choices q b A'}
  [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
  {P : Frame p b A ω l} {M : Frame q b A' ω l'}
  {U B : SimpleMaps.Chains (Pi1 Y b)} (e : Enumeration P U) (d : Enumeration M B)

lemma actCoord (n : ℕ) (g : Pi1 Y b) (x : (CCell P.B).X n) :
    coord e n (leftC P.action g n x) = LocalSpec.unitG b g • coord e n x := by
  change GeometryRows.readRows _ (P.coord n _) = LocalSpec.unitG b g •
    GeometryRows.readRows _ (P.coord n x)
  rw [P.equivariant,map_smul]

def integralHom {M N : ModuleCat.{0} ℤ} (a : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom {
    toFun := a, map_add' := map_add a, map_smul' := fun r x =>
        (congrArg a (int_smul_eq_zsmul M.isModule r x)).trans
          ((map_zsmul a r x).trans (int_smul_eq_zsmul N.isModule r (a x)).symm) }

def inCoords (n : ℕ) (a : U.V n →ₗ[ℤ[Pi1 Y b]] B.V n) :
    (CCell P.B).X n ⟶ (CCell M.B).X n :=
  integralHom ((coord d n).symm.toAddMonoidHom.comp (a.toAddMonoidHom.comp (coord e n).toAddMonoidHom))

lemma inCoords_apply (n : ℕ) (a : U.V n →ₗ[ℤ[Pi1 Y b]] B.V n)
    (x : (CCell P.B).X n) : coord d n (inCoords e d n a x) = a (coord e n x) :=
  (coord d n).apply_symm_apply _

lemma inCoords_comm (n : ℕ) (a : U.V n →ₗ[ℤ[Pi1 Y b]] B.V n) (g : Pi1 Y b) :
    leftC P.action g n ≫ inCoords e d n a = inCoords e d n a ≫ leftC M.action g n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coord d n).injective
  change coord d n (inCoords e d n a (leftC P.action g n x)) =
    coord d n (leftC M.action g n (inCoords e d n a x))
  rw [inCoords_apply,actCoord,actCoord,inCoords_apply,map_smul]

lemma inCoords_split (n : ℕ) (a : U.V n →ₗ[ℤ[Pi1 Y b]] B.V n)
    (r : B.V n →ₗ[ℤ[Pi1 Y b]] U.V n) (i : (CCell P.B).X n ⟶ (CCell M.B).X n)
    (hi : ∀ x, coord d n (i x) = a (coord e n x)) (hr : ∀ x, r (a x) = x) :
    i ≫ inCoords d e n r = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coord e n).injective
  change coord e n (inCoords d e n r (i x)) = coord e n x
  rw [inCoords_apply,hi,hr]
end Coordinates

section Vanishing
open JointTopology.CellComparison
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] [CWStructure Z]
  {A : Subcomplex X} {B : Subcomplex Y} {C : Subcomplex Z}

lemma push_twice_zero (f : CellularMap X Y) (g : CellularMap Y Z)
    (hf : Set.MapsTo f.map A.carrier B.carrier) (hg : Set.MapsTo g.map B.carrier C.carrier)
    (hz : ∀ x, g.map (f.map x) ∈ C.carrier) (n : ℕ) :
    (push A B f hf).f n ≫ (push B C g hg).f n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := FlagCap.proj_surj A.carrier n x
  change TubeTarget.relPush hg n (TubeTarget.relPush hf n (π (TopCat.of X) A.carrier n w)) = 0
  rw [← TubeTarget.proj_push,← TubeTarget.proj_push]
  apply (FlagCap.proj_zero C.carrier _).mpr
  apply SmoothCapTorsion.Cell.push_supported g.map (T := {y | g.map y ∈ C.carrier}) (fun _ h => h)
  exact SmoothCapTorsion.Cell.push_supported f.map (T := Set.univ) (fun x _ => hz x)
    (fun _ _ _ => Set.mem_univ _)

lemma push_equiv {G : Type} [Group G] (a : Action G A) (b : Action G B)
    (f : CellularMap X Y) (hf : Set.MapsTo f.map A.carrier B.carrier)
    (eq : ∀ g x, f.map ((a.act g).map x) = (b.act g).map (f.map x))
    (n : ℕ) (g : G) :
    (leftS a g).f n ≫ (push A B f hf).f n = (push A B f hf).f n ≫ (leftS b g).f n := by
  have H : leftS a g ≫ push A B f hf = push A B f hf ≫ leftS b g := by
    unfold leftS JointTopology.CellComparison.push
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact eq g x))
  exact congrArg (fun k => k.f n) H
end Vanishing

namespace FilteredExtension
open JointTopology.CellComparison JointTopology.CellChains
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [Group G]
    {A : Subcomplex X} {B : Subcomplex Y} {a : Action G A} {b : Action G B}
    {S T : ChainComplex (ModuleCat.{0} ℤ) ℕ}

/-- A single comparison track with both prescribed restrictions. -/
theorem both (c : Comparison a) (d : Comparison b)
    (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)
    (equiv : ∀ g x, f.map ((a.act g).map x) = (b.act g).map (f.map x))
    (u : Part a b (difference a b c d f h) S) (v : Part a b (difference a b c d f h) T)
    (hu : ∀ n, u.i.f n ≫ v.r n = 0) (hv : ∀ n, v.i.f n ≫ u.r n = 0) :
    ∃ H : Homotopy (c.e.hom ≫ push A B f h) (chainMapOf A B ℤ ℤ f h ≫ d.e.hom),
      (∀ n, u.i.f n ≫ H.hom n (n+1) = u.H n) ∧
      (∀ n, v.i.f n ≫ H.hom n (n+1) = v.H n) ∧
      ∀ g i j, leftC a g i ≫ H.hom i j = H.hom i j ≫ (leftS b g).f j := by
  obtain ⟨H,ctrl,_,e⟩ := extend (combined u v hu hv)
    (differenceSmall a b c d f h) (differenceEquiv a b (MonoidHom.id G) c d f h equiv)
  refine ⟨H,?_,?_,e⟩
  · intro n
    have E := congrArg (fun t => u.i.f n ≫ t) (ctrl n)
    dsimp only [combined] at E
    rw [← Category.assoc,recover u v hu,recover u v hu] at E
    exact E
  · intro n
    have E := congrArg (fun t => v.i.f n ≫ t) (ctrl n)
    dsimp only [combined] at E
    rw [← Category.assoc,recoverRight u v hv,recoverRight u v hv] at E
    exact E
end FilteredExtension
namespace FilteredExtension
open JointTopology.CellComparison JointTopology.CellChains
open CategoryTheory.Limits
variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] [CWStructure Z] [Group G]
    {A : Subcomplex X} {B : Subcomplex Y} {C : Subcomplex Z}
    {a : Action G A} {b : Action G B} {s : Action G C}

structure Inclusion (s : Action G C) (a : Action G A) where
  F : CellularMap Z X
  h : Set.MapsTo F.map C.carrier A.carrier
  acts : ∀ g x, F.map ((s.act g).map x) = (a.act g).map (F.map x)
  r : ∀ n, (CCell A).X n ⟶ (CCell C).X n
  split : ∀ n, layerPush C A F h n ≫ r n = 𝟙 _
  equiv : ∀ n g, leftC a g n ≫ r n = r n ≫ leftC s g n

namespace Inclusion
variable (I : Inclusion s a)
abbrev cells := chainMapOf C A ℤ ℤ I.F I.h
abbrev sing := push C A I.F I.h
lemma cellAct (g : G) (n : ℕ) :
    leftC s g n ≫ I.cells.f n = I.cells.f n ≫ leftC a g n := by
  change leftC s g n ≫ layerPush C A I.F I.h n = layerPush C A I.F I.h n ≫ leftC a g n
  unfold leftC layerPush
  rw [← Functor.map_comp,← Functor.map_comp]
  exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (I.acts g x.val)))

variable (c : Comparison a) (d : Comparison b) (e : Comparison s)
  (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier)

theorem prescribedPart
    (equiv : ∀ g x, f.map ((a.act g).map x) = (b.act g).map (f.map x))
    (zeroS : ∀ x, f.map (I.F.map x) ∈ B.carrier)
    (zeroC : ∀ n, I.cells.f n ≫ (chainMapOf A B ℤ ℤ f h).f n = 0) :
    ∃ (H : Homotopy (I.cells ≫ c.e.hom) (e.e.hom ≫ I.sing))
      (u : Part a b (difference a b c d f h) (CCell C)),
      u.i = I.cells ∧ u.r = I.r ∧
      (∀ n, u.H n = H.hom n (n+1) ≫ (push A B f h).f (n+1)) ∧
      ∀ g i j, leftC s g i ≫ H.hom i j = H.hom i j ≫ (leftS a g).f j := by
  obtain ⟨H,stage,he⟩ := inclusionTrack e c I.F I.h I.acts
  have act (n : ℕ) (g : G) :
      leftC a g n ≫ I.r n ≫ I.cells.f n = (I.r n ≫ I.cells.f n) ≫ leftC a g n := by
    rw [← Category.assoc,I.equiv,Category.assoc,I.cellAct,Category.assoc]
  have eqv (n : ℕ) : EquivAt a a (MonoidHom.id G) n (n+1) (I.r n ≫ H.hom n (n+1)) := by
    intro g
    rw [← Category.assoc,I.equiv,Category.assoc,he,Category.assoc]
    rfl
  have zs (n : ℕ) : (e.e.hom ≫ I.sing).f n ≫ (push A B f h).f n = 0 := by
    rw [comp_f,Category.assoc,push_twice_zero I.F f I.h h zeroS,comp_zero]
  exact ⟨H,partOf c d f h I.cells I.r _ H I.split act eqv stage zs zeroC
    (push_equiv a b f h equiv),rfl,rfl,fun _ => rfl,he⟩
end Inclusion

end FilteredExtension

section Relative
open CategoryTheory.Limits CategoryTheory.Preadditive
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
  {A B D E : ChainComplex 𝒞 ℕ} {R : 𝒞}

theorem relativePrimitive (e : HomotopyEquiv A B) (d : HomotopyEquiv D E)
    (q : B ⟶ E) (Q : A ⟶ D) (H : Homotopy (e.hom ≫ q) (Q ≫ d.hom))
    (n : ℕ) (a : A.X (n+1) ⟶ R) (β : D.X (n+2) ⟶ R)
    (hb : D.d (n+3) (n+2) ≫ β = 0)
    (ha : A.d (n+2) (n+1) ≫ a = Q.f (n+2) ≫ β) :
    ∃ t : B.X (n+1) ⟶ R, B.d (n+2) (n+1) ≫ t = q.f (n+2) ≫ d.inv.f (n+2) ≫ β ∧
      ∀ {S U : ChainComplex 𝒞 ℕ} (i : S ⟶ A) (j : U ⟶ B)
        (f : HomotopyEquiv S U) (h : Homotopy (i ≫ e.hom) (f.hom ≫ j)),
        i.f (n+1) ≫ Q.f (n+1) = 0 →
        j.f (n+2) ≫ q.f (n+2) = 0 →
        i.f (n+1) ≫ H.hom (n+1) (n+2) = h.hom (n+1) (n+2) ≫ q.f (n+2) →
        ∃ o : U.X n ⟶ R, j.f (n+1) ≫ t =
          f.inv.f (n+1) ≫ i.f (n+1) ≫ a + U.d (n+1) n ≫ o := by
  let b := d.inv.f (n+2) ≫ β
  let a' := a + Q.f (n+1) ≫ d.homotopyHomInvId.hom (n+1) (n+2) ≫ β
  have cb : E.d (n+3) (n+2) ≫ b = 0 := by
    unfold b
    rw [← Category.assoc,← d.inv.comm,Category.assoc,hb,comp_zero]
  have ca : A.d (n+2) (n+1) ≫ a' = (Q ≫ d.hom).f (n+2) ≫ b := by
    have w := trackEvaluation d.homotopyHomInvId (n+1) β
    rw [hb,comp_zero,add_zero,id_f,Category.id_comp,comp_f,Category.assoc] at w
    unfold a' b
    rw [comp_add,ha,← Category.assoc _ (Q.f _),← Q.comm,Category.assoc,comp_f,
      Category.assoc,w,comp_add]
    exact add_comm _ _
  obtain ⟨t,ht,k⟩ := controlledPrimitive e q _ H n a' b cb ca
  refine ⟨t,ht,?_⟩
  intro S U i j f h hi hj hc
  obtain ⟨o,ho⟩ := k i j f h hj hc
  refine ⟨o,?_⟩
  unfold a' at ho
  rw [comp_add,← Category.assoc _ (Q.f _),hi,zero_comp,add_zero] at ho
  exact ho
end Relative

namespace Equivariant
open JointTopology.CellComparison CategoryTheory.Limits
variable {G : Type} [Group G] {K M : ChainComplex (ModuleCat.{0} ℤ) ℕ}
  {r : ChainAction G K} {s : ChainAction G M}

def liftTrack {u v : K ⟶ M} (U V : r.chains ⟶ s.chains)
    (eu : ∀ n, (forgetRep G).map (U.f n) = u.f n)
    (ev : ∀ n, (forgetRep G).map (V.f n) = v.f n)
    (H : Homotopy u v)
    (eq : ∀ g i j, (r.act g).f i ≫ H.hom i j = H.hom i j ≫ (s.act g).f j) :
    Homotopy U V where
  hom i j := Rep.ofHom { toLinearMap := (H.hom i j).hom
                         isIntertwining' := fun g => congrArg ModuleCat.Hom.hom (eq g i j) }
  zero i j w := (forgetRep G).map_injective (by rw [Functor.map_zero]; exact H.zero i j w)
  comm i := by
    apply (forgetRep G).map_injective
    have E := H.comm i
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i+1) i from rfl)] at E ⊢
    cases i with
    | zero =>
      rw [dNext_eq_zero _ _ (by simp),zero_add] at E ⊢
      rw [Functor.map_add,Functor.map_comp,eu,ev]
      exact E
    | succ i =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (i+1) i from rfl)] at E ⊢
      rw [Functor.map_add,Functor.map_add,Functor.map_comp,Functor.map_comp,eu,ev]
      exact E

variable {X : Type} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X} {a : Action G A}
def lifted (c : Comparison a) :
    HomotopyEquiv (cellularAction a).chains (singularAction a).chains where
  hom := (cellularAction a).lift (singularAction a) c.e.hom c.forward
  inv := (singularAction a).lift (cellularAction a) c.e.inv c.backward
  homotopyHomInvId := liftTrack _ _ (fun _ => rfl) (fun _ => rfl)
    c.e.homotopyHomInvId c.cells
  homotopyInvHomId := liftTrack _ _ (fun _ => rfl) (fun _ => rfl)
    c.e.homotopyInvHomId c.singular

open scoped MonoidAlgebra

def regular (G : Type) [Group G] : Rep.{0} ℤ G :=
  Rep.of (show Representation ℤ G ℤ[G] from
    { toFun := fun g => LinearMap.mul ℤ ℤ[G] (MonoidAlgebra.single g 1)
      map_one' := by
        apply LinearMap.ext; intro x
        change (1 : ℤ[G]) * x = x
        exact one_mul x
      map_mul' := by
        intro g h
        apply LinearMap.ext; intro x
        change (MonoidAlgebra.single (g*h) 1 : ℤ[G]) * x =
          MonoidAlgebra.single g 1 * (MonoidAlgebra.single h 1 * x)
        rw [← mul_assoc,MonoidAlgebra.single_mul_single,one_mul] })

abbrev Co (r : ChainAction G K) (n : ℕ) := r.chains.X n ⟶ regular G
def underlying {n : ℕ} (t : Co r n) : K.X n ⟶ ModuleCat.of ℤ ℤ[G] :=
  (forgetRep G).map t

lemma equiv {n : ℕ} (t : Co r n) (g : G) (z : K.X n) :
    underlying t ((r.act g).f n z) = MonoidAlgebra.single g 1 * underlying t z :=
  DFunLike.congr_fun (t.hom.2 g) z

section
open SimpleMaps.Transport
open CapSection.Reversed (gen gen_diff gen_move)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]
  {p : C(X,Y)} {b : Y} {A : Subcomplex X} {ω : Orientations}
  {l : Choices p b A} [CWStructure (DeckSpec.Space p b)] {P : Frame p b A ω l}
  {B : SimpleMaps.Chains (Pi1 Y b)} (e : Enumeration P B) {n : ℕ}

def cellular (a : B.V n →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b]) : Co (cellularAction P.action) n :=
  Rep.ofHom {
    toLinearMap := (integralHom (M := (CCell P.B).X n) (N := ModuleCat.of ℤ ℤ[Pi1 Y b])
       (a.toAddMonoidHom.comp (coord e n).toAddMonoidHom)).hom
    isIntertwining' := by
      intro g
      apply LinearMap.ext
      intro z
      change a (coord e n (leftC P.action g n z)) = LocalSpec.unitG b g * a (coord e n z)
      rw [actCoord,map_smul,smul_eq_mul] }

def simplexTest (P : Frame p b A ω l) (t : Co (singularAction P.action) n) :
    Test (DeckSpec.Space p b) (Pi1 Y b) n :=
  fun z => underlying t (gen (X := TopCat.of X) (Y := TopCat.of Y) P z)

lemma simplexTest_equiv (t : Co (singularAction P.action) n) :
    equivariant (simplexTest P t) := by
  intro u v g h
  unfold simplexTest
  rw [gen_move (X := TopCat.of X) (Y := TopCat.of Y) P (u := u) (v := v) (k := g) h]
  exact equiv t g _

lemma simplexTest_cob (t : Co (singularAction P.action) n) :
    cob (simplexTest P t) =
      simplexTest P ((singularAction P.action).chains.d (n+1) n ≫ t) := by
  funext z
  change _ = underlying t ((Sing P.B).d (n+1) n (gen (X := TopCat.of X) (Y := TopCat.of Y) P z))
  rw [gen_diff (X := TopCat.of X) (Y := TopCat.of Y) P z,map_sum]
  simp only [map_zsmul,cob,simplexTest]

lemma simplexTest_integrate (t : Co (singularAction P.action) n)
    (z : ZChain (DeckSpec.Space p b) n) :
    integrate (simplexTest P t) z =
      underlying t (π (TopCat.of (DeckSpec.Space p b)) P.B.carrier n z) := by
  have eq : integrate (simplexTest P t) =
      (underlying t).hom ∘ₗ π (TopCat.of (DeckSpec.Space p b)) P.B.carrier n := by
    apply Finsupp.lhom_ext
    intro s j
    rw [show Finsupp.single s j = j • Finsupp.single s (1 : ℤ) by simp,map_zsmul,map_zsmul]
    congr 1
    rw [integrate,Finsupp.linearCombination_single,one_smul]
    rfl
  exact DFunLike.congr_fun eq z
end

section Maps
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
  {a : Action G A} {b : Action G B}

structure MapData (a : Action G A) (b : Action G B) where
  F : CellularMap X Y
  h : Set.MapsTo F.map A.carrier B.carrier
  eq : ∀ g x, F.map ((a.act g).map x) = (b.act g).map (F.map x)

namespace MapData
open JointTopology.CellChains
variable (I : MapData a b)
abbrev i := chainMapOf A B ℤ ℤ I.F I.h
abbrev j := push A B I.F I.h
def cells := (cellularAction a).lift (cellularAction b) I.i (by
  intro g n
  change leftC a g n ≫ layerPush A B I.F I.h n = layerPush A B I.F I.h n ≫ leftC b g n
  unfold leftC layerPush
  rw [← Functor.map_comp,← Functor.map_comp]
  exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (I.eq g x.val))))
def sing := (singularAction a).lift (singularAction b) I.j
  (fun g n => push_equiv a b I.F I.h I.eq n g)
end MapData
end Maps

section Tests
open SimpleMaps.Transport
open CapSection.Reversed (gen)
variable {X X' Y : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [CWStructure X] [CWStructure X'] {b : Y} {p : C(X,Y)} {p' : C(X',Y)}
    {A : Subcomplex X} {A' : Subcomplex X'} {ω : Orientations}
    {l : Choices p b A} {l' : Choices p' b A'}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space p' b)]
    {P : Frame p b A ω l} {M : Frame p' b A' ω l'} {n : ℕ}
    {U B : SimpleMaps.Chains (Pi1 Y b)}

lemma simplexTest_pull (I : MapData P.action M.action)
    (t : Co (singularAction M.action) n) :
    pull I.F.map (simplexTest M t) = simplexTest P (I.sing.f n ≫ t) := by
  funext z
  change underlying t (gen (X := TopCat.of X') (Y := TopCat.of Y) M _) =
    underlying t (TubeTarget.relPush I.h n
      (π (TopCat.of (DeckSpec.Space p b)) P.B.carrier n (Finsupp.single z 1)))
  rw [← TubeTarget.proj_push]
  unfold TubeTarget.absPush SmoothPDSpec.push
  erw [P202.SingularChains.chainMap_single]
  rfl

lemma cellular_closed (e : Enumeration P U)
    (a : U.V n →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b]) (ha : ∀ w, a (U.d n w) = 0) :
    (cellularAction P.action).chains.d (n+1) n ≫ cellular e a = 0 := by
  apply (forgetRep (Pi1 Y b)).map_injective
  rw [Functor.map_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change a (coord e n ((CCell P.B).d (n+1) n x)) = 0
  rw [← CapSection.Reversed.coord_boundary (X := TopCat.of X) (Y := TopCat.of Y) P e,ha]

lemma testReading (e : Enumeration P U)
    (a : U.V n →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b]) (z : ZChain (DeckSpec.Space p b) n) :
    integrate (simplexTest P ((lifted P.cmp).inv.f n ≫ cellular e a)) z =
      a (reading e n z) := by
  rw [simplexTest_integrate]
  rfl

lemma readingSum (e : Enumeration P U) (q : ℕ) (z : ZChain (DeckSpec.Space p b) q)
    (j : Fin (U.r q)) :
    reading e q z j = z.sum fun t g => g •
      KernelDualitySpec.readFace (X := TopCat.of X) (Y := TopCat.of Y) e q t j := by
  have h := testReading e (n := q) (LinearMap.proj j) z
  rw [integrate_eq] at h
  exact h.symm
end Tests

section Link
open FilteredExtension CategoryTheory.Limits
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] [CWStructure X] [CWStructure Y] [CWStructure Z] [CWStructure W]
  {A : Subcomplex X} {B : Subcomplex Y} {C : Subcomplex Z} {D : Subcomplex W}
  {a : Action G A} {b : Action G B} {s : Action G C} {l : Action G D}

abbrev maps (I : Inclusion s a) : MapData s a := ⟨I.F,I.h,I.acts⟩

theorem twoTracks (c : Comparison a) (d : Comparison b)
    (u : Comparison s) (v : Comparison l) (q : MapData a b)
    (I : Inclusion s a) (J : Inclusion l a)
    (hi : ∀ n, I.cells.f n ≫ J.r n = 0) (hj : ∀ n, J.cells.f n ≫ I.r n = 0)
    (si : ∀ x, q.F.map (I.F.map x) ∈ B.carrier)
    (sj : ∀ x, q.F.map (J.F.map x) ∈ B.carrier)
    (ci : ∀ n, I.cells.f n ≫ q.i.f n = 0)
    (cj : ∀ n, J.cells.f n ≫ q.i.f n = 0) :
    ∃ (H : Homotopy ((lifted c).hom ≫ q.sing) (q.cells ≫ (lifted d).hom))
      (L : Homotopy ((maps I).cells ≫ (lifted c).hom) ((lifted u).hom ≫ (maps I).sing))
      (R : Homotopy ((maps J).cells ≫ (lifted c).hom) ((lifted v).hom ≫ (maps J).sing)),
      (∀ n, (maps I).cells.f n ≫ H.hom n (n+1) = L.hom n (n+1) ≫ q.sing.f (n+1)) ∧
      (∀ n, (maps J).cells.f n ≫ H.hom n (n+1) = R.hom n (n+1) ≫ q.sing.f (n+1)) := by
  obtain ⟨L,p,pi,pr,ph,pe⟩ := I.prescribedPart c d u q.F q.h q.eq si ci
  obtain ⟨R,t,ti,tr,th,te⟩ := J.prescribedPart c d v q.F q.h q.eq sj cj
  obtain ⟨H,hp,ht,he⟩ := both c d q.F q.h q.eq p t
    (by rw [pi,tr]; exact hi) (by rw [ti,pr]; exact hj)
  rw [pi] at hp
  rw [ti] at ht
  refine ⟨liftTrack _ _ (fun _ => rfl) (fun _ => rfl) H he,
    liftTrack _ _ (fun _ => rfl) (fun _ => rfl) L pe,
    liftTrack _ _ (fun _ => rfl) (fun _ => rfl) R te,?_,?_⟩
  · intro n
    exact (forgetRep G).map_injective ((hp n).trans (ph n))
  · intro n
    exact (forgetRep G).map_injective ((ht n).trans (th n))

def Restricted (_c : Comparison a) (u : Comparison s) (I : Inclusion s a) (n : ℕ)
    (t : Co (singularAction a) (n+1)) (α : Co (cellularAction a) (n+1)) : Prop :=
  ∃ o : Co (singularAction s) n,
    (maps I).sing.f (n+1) ≫ t =
      (lifted u).inv.f (n+1) ≫ (maps I).cells.f (n+1) ≫ α +
      (singularAction s).chains.d (n+1) n ≫ o

theorem twoRestrictions (c : Comparison a) (d : Comparison b)
    (u : Comparison s) (v : Comparison l) (q : MapData a b)
    (I : Inclusion s a) (J : Inclusion l a)
    (hi : ∀ n, I.cells.f n ≫ J.r n = 0) (hj : ∀ n, J.cells.f n ≫ I.r n = 0)
    (si : ∀ x, q.F.map (I.F.map x) ∈ B.carrier)
    (sj : ∀ x, q.F.map (J.F.map x) ∈ B.carrier)
    (ci : ∀ n, I.cells.f n ≫ q.i.f n = 0)
    (cj : ∀ n, J.cells.f n ≫ q.i.f n = 0)
    (n : ℕ) (α : Co (cellularAction a) (n+1)) (β : Co (cellularAction b) (n+2))
    (hb : (cellularAction b).chains.d (n+3) (n+2) ≫ β = 0)
    (ha : (cellularAction a).chains.d (n+2) (n+1) ≫ α = q.cells.f (n+2) ≫ β) :
    ∃ t : Co (singularAction a) (n+1),
      (singularAction a).chains.d (n+2) (n+1) ≫ t =
        q.sing.f (n+2) ≫ (lifted d).inv.f (n+2) ≫ β ∧
      Restricted c u I n t α ∧ Restricted c v J n t α := by
  obtain ⟨H,L,R,hl,hr⟩ := twoTracks c d u v q I J hi hj si sj ci cj
  obtain ⟨t,ht,res⟩ := relativePrimitive (lifted c) (lifted d) q.sing q.cells H n α β hb ha
  refine ⟨t,ht,res _ _ (lifted u) L ?_ ?_ (hl _),res _ _ (lifted v) R ?_ ?_ (hr _)⟩
  · apply (forgetRep G).map_injective
    rw [Functor.map_zero]
    exact ci _
  · apply (forgetRep G).map_injective
    rw [Functor.map_zero]
    exact push_twice_zero I.F q.F I.h q.h si _
  · apply (forgetRep G).map_injective
    rw [Functor.map_zero]
    exact cj _
  · apply (forgetRep G).map_injective
    rw [Functor.map_zero]
    exact push_twice_zero J.F q.F J.h q.h sj _

end Link
end Equivariant

open scoped MonoidAlgebra
open SimpleMaps.Transport JointTopology.CellComparison FilteredExtension
section Realization
variable {A V : Subcomplex N} {U B : SimpleMaps.Chains (Pi1 Y b)}
theorem realizedInclusion (sub : A.carrier ⊆ V.carrier) (h : C(N,Y)) (ω : Orientations)
    (α : Disks N b U) (δ : Disks N b B)
    (i : ∀ n : ℕ, U.V n →ₗ[ℤ[Pi1 Y b]] B.V n)
    (r0 : ∀ n : ℕ, B.V n →ₗ[ℤ[Pi1 Y b]] U.V n)
    (split : ∀ n x, r0 n (i n x) = x)
    (matchCells : ∀ n j, ∃ k, i n (Pi.single j 1) = Pi.single k 1 ∧ α n j = δ n k) :
    letI := subcomplexCWStructure A
    letI := subcomplexCWStructure V
    let p := h.comp (inclusion A)
    let q := h.comp (inclusion V)
    let O := P202.Topology.emptySubcomplex A
    ∀ (K : Subcomplex V), K.carrier = ∅ →
    ∀ {l : Choices p b O} {r : Choices q b K}
      [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
      {P : Frame p b O ω l} {M : Frame q b K ω r}
      (e : Enumeration P U) (d : Enumeration M B),
      (∀ n j z, α n j z = (inclusion A (characteristic A n (e.index n j).val z),
        ((l n (e.index n j)).val z).val.2)) →
      (∀ n j z, δ n j z = (inclusion V (characteristic V n (d.index n j).val z),
        ((r n (d.index n j)).val z).val.2)) →
      ∃ I : Inclusion P.action M.action,
        I.F.map = seamInclusion h b sub ∧
        (∀ n x, coord d n (I.cells.f n x) = i n (coord e n x)) ∧
        ∀ n x, coord e n (I.r n x) = r0 n (coord d n x) := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure V
  intro p q O K hK l r _ _ P M e d he hd
  obtain ⟨F,hF,hmap,hcoord⟩ := liftedInclusion sub h ω α δ i matchCells K hK e d he hd
  have acts (g : Pi1 Y b) x : F.map ((P.action.act g).map x) =
      (M.action.act g).map (F.map x) := by
    rw [P.acts,M.acts,hmap]
    rfl
  exact ⟨⟨F,hF,acts,fun n => inCoords d e n (r0 n),
    fun n => inCoords_split e d n (i n) (r0 n) _ (hcoord n) (split n),
    fun n => inCoords_comm d e n (r0 n)⟩,hmap,hcoord,fun n => inCoords_apply d e n (r0 n)⟩
end Realization
namespace Equivariant
section Evaluation
open CategoryTheory.Limits
variable {X X' Y : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [CWStructure X] [CWStructure X'] {b : Y} {p : C(X,Y)} {p' : C(X',Y)}
    {A : Subcomplex X} {A' : Subcomplex X'} {ω : Orientations}
    {l : Choices p b A} {l' : Choices p' b A'}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space p' b)]
    {P : Frame p b A ω l} {M : Frame p' b A' ω l'} {n : ℕ}
    {U B : SimpleMaps.Chains (Pi1 Y b)}

lemma dualRestriction (I : Inclusion P.action M.action)
    (α : Co (cellularAction M.action) (n+1))
    (ha : (cellularAction M.action).chains.d (n+2) (n+1) ≫ α = 0) :
    Restricted M.cmp P.cmp I n ((lifted M.cmp).inv.f (n+1) ≫ α) α := by
  obtain ⟨F,hF,_,H,e⟩ := KernelInducedRead.inverseNatural (MonoidHom.id _) P.cmp M.cmp
    I.F I.h I.acts
  have eq : F = I.cells := HomologicalComplex.hom_ext _ _ hF
  subst F
  let L : Homotopy ((maps I).sing ≫ (lifted M.cmp).inv)
      ((lifted P.cmp).inv ≫ (maps I).cells) :=
    liftTrack _ _ (fun _ => rfl) (fun _ => rfl) H e
  have h := trackEvaluation L n α
  rw [ha,comp_zero,add_zero,comp_f,comp_f,Category.assoc,Category.assoc,add_comm
    ((singularAction P.action).chains.d _ _ ≫ _)] at h
  exact ⟨L.hom n (n+1) ≫ α,h⟩

omit [CWStructure X] in
lemma cob_zero (o : Test X (Pi1 Y b) n) : cob (cob o) = 0 := by
  funext z
  have eq := integrate_cob (cob o) (Finsupp.single z 1)
  rw [integrate_cob o] at eq
  have hh := ConcreteCategory.congr_hom ((complex ℤ ℤ (TopCat.of X)).d_comp_d
    (n+2) (n+1) n) (Finsupp.single z (1 : ℤ))
  have hz : boundary ℤ ℤ (TopCat.of X) n (boundary ℤ ℤ (TopCat.of X) (n+1)
      (Finsupp.single z 1)) = 0 := hh
  erw [hz,map_zero,integrate,Finsupp.linearCombination_single,one_smul] at eq
  exact eq

lemma corrected (I : Inclusion P.action M.action) (e : Enumeration P U)
    (t : Co (singularAction M.action) (n+1)) (α : Co (cellularAction M.action) (n+1))
    (a : U.V (n+1 : ℕ) →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b])
    (h : Restricted M.cmp P.cmp I n t α)
    (ha : (maps I).cells.f (n+1) ≫ α = cellular e a) :
    ∃ o : Test (DeckSpec.Space p b) (Pi1 Y b) n, equivariant o ∧
      pull I.F.map (simplexTest M t) =
        simplexTest P ((lifted P.cmp).inv.f (n+1) ≫ cellular e a) + cob o := by
  obtain ⟨o,ho⟩ := h
  refine ⟨simplexTest P o,simplexTest_equiv o,?_⟩
  change pull (maps I).F.map _ = _
  rw [simplexTest_pull,ho,ha,simplexTest_cob]
  rfl

lemma evaluateRestriction (I : Inclusion P.action M.action) (e : Enumeration P U)
    (t : Co (singularAction M.action) (n+1)) (α : Co (cellularAction M.action) (n+1))
    (a : U.V (n+1 : ℕ) →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b])
    (h : Restricted M.cmp P.cmp I n t α)
    (ha : (maps I).cells.f (n+1) ≫ α = cellular e a)
    (closed : ∀ w, a (U.d (n+1 : ℕ) w) = 0) :
    cob (pull I.F.map (simplexTest M t)) = 0 ∧
    ∀ z : ZChain (DeckSpec.Space p b) (n+1),
      boundary ℤ ℤ (TopCat.of (DeckSpec.Space p b)) n z = 0 →
      integrate (pull I.F.map (simplexTest M t)) z = a (reading e (n+1) z) := by
  obtain ⟨o,_,eq⟩ := corrected I e t α a h ha
  rw [eq]
  constructor
  · have ca := cellular_closed e a closed
    have ct := simplexTest_cob (P := P) ((lifted P.cmp).inv.f (n+1) ≫ cellular e a)
    rw [← Category.assoc,← (lifted P.cmp).inv.comm,Category.assoc,ca,comp_zero] at ct
    funext z
    rw [show ∀ u v : Test (DeckSpec.Space p b) (Pi1 Y b) (n+1),
      cob (u+v) = cob u + cob v from fun u v => by
        funext x; simp [cob,smul_add,Finset.sum_add_distrib],ct,cob_zero,add_zero]
    rfl
  · intro z hz
    have hz' := integrate_cob o z
    rw [hz,map_zero] at hz'
    rw [show ∀ u v : Test (DeckSpec.Space p b) (Pi1 Y b) (n+1),
      integrate (u+v) z = integrate u z + integrate v z from fun u v => by
        simp [integrate_eq,integral,Finsupp.sum,smul_add,Finset.sum_add_distrib],
      hz',add_zero,testReading]
end Evaluation
end Equivariant

section Old
variable {A V : Subcomplex N} (sub : A.carrier ⊆ V.carrier) (h : C(N,Y))
  {n : ℕ}
abbrev Over (A V : Subcomplex N) (h : C(N,Y)) (b : Y)
    (z : DualCells.S (DeckSpec.Space (h.comp (inclusion V)) b) n) : Prop :=
  ∀ r, (DualCells.eval z r).val.1.val ∈ A.carrier

def restrictSimplex (A : Subcomplex N)
    (z : DualCells.S (DeckSpec.Space (h.comp (inclusion V)) b) n)
    (hz : Over A V h b z) :
    DualCells.S (DeckSpec.Space (h.comp (inclusion A)) b) n :=
  (simplexEquiv _ n).symm ⟨fun r =>
    ⟨(⟨(DualCells.eval z r).val.1.val,hz r⟩,(DualCells.eval z r).val.2),(DualCells.eval z r).property⟩,
    by
      apply Continuous.subtype_mk
      have hc := continuous_subtype_val.comp (DualCells.eval z).continuous
      exact (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp hc)) _).prodMk
        (continuous_snd.comp hc)⟩

lemma restrict_eval (A : Subcomplex N)
    (z : DualCells.S (DeckSpec.Space (h.comp (inclusion V)) b) n)
    (hz : Over A V h b z) (r : DualCells.D n) :
    DualCells.eval (restrictSimplex h A z hz) r =
      ⟨(⟨(DualCells.eval z r).val.1.val,hz r⟩,(DualCells.eval z r).val.2),(DualCells.eval z r).property⟩ := by
  unfold DualCells.eval restrictSimplex
  rw [Equiv.apply_symm_apply]
  rfl

include sub in
lemma extendOld (t : Test (DeckSpec.Space (h.comp (inclusion V)) b) (Pi1 Y b) (n+1))
    (o : Test (DeckSpec.Space (h.comp (inclusion A)) b) (Pi1 Y b) n)
    (ho : equivariant o) (ht : pull (seamInclusion h b sub) t = cob o) :
    ∃ u : Test (DeckSpec.Space (h.comp (inclusion V)) b) (Pi1 Y b) n, equivariant u ∧
      ∀ z, Over A V h b z → t z = cob u z := by
  classical
  let u : Test (DeckSpec.Space (h.comp (inclusion V)) b) (Pi1 Y b) n :=
    fun z => if hz : Over A V h b z then o (restrictSimplex h A z hz) else 0
  have back : pull (seamInclusion h b sub) u = o := by
    funext x
    let z := (TopCat.toSSet.map (TopCat.ofHom (seamInclusion h b sub))).app _ x
    have hz : Over A V h b z := fun r => (DualCells.eval x r).val.1.property
    change u z = o x
    unfold u
    rw [dite_eq_left hz]
    apply congrArg o
    apply (simplexEquiv _ n).injective
    apply ContinuousMap.ext
    intro r
    change DualCells.eval _ r = _
    rw [restrict_eval]
    rfl
  refine ⟨u,?_,?_⟩
  · intro x y g e
    have same : Over A V h b y ↔ Over A V h b x := by
      unfold Over
      simp only [e,DeckSpec.move]
    unfold u
    by_cases hx : Over A V h b x
    · rw [dite_eq_left hx,dite_eq_left (same.mpr hx)]
      apply ho _ _ g
      intro r
      rw [restrict_eval,restrict_eval]
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg (fun w => w.val.1.val) (e r)
      · exact congrArg (fun w => w.val.2) (e r)
    rw [dite_eq_right hx,dite_eq_right (mt same.mp hx),mul_zero]
  · intro z hz
    have e := congrFun (ht.trans ((congrArg cob back).symm.trans
      (pull_cob (seamInclusion h b sub) u))) (restrictSimplex h A z hz)
    let w := (TopCat.toSSet.map (TopCat.ofHom (seamInclusion h b sub))).app _ (restrictSimplex h A z hz)
    have eq : w = z := by
      apply (simplexEquiv _ _).injective
      apply ContinuousMap.ext
      intro r
      change seamInclusion h b sub (DualCells.eval (restrictSimplex h A z hz) r) = _
      rw [restrict_eval]
      rfl
    change t w = cob u w at e
    rwa [eq] at e
end Old
section Rows
variable {G : Type} [Group G] {S B R L D E : SimpleMaps.Chains G}
def fstRow (q : Seq S B R) (i : ℤ) : B.V i →ₗ[ℤ[G]] S.V i :=
  LinearMap.fst _ _ _ ∘ₗ (q.e i).symm.toLinearMap
def secRow (q : Seq S B R) (i : ℤ) : R.V i →ₗ[ℤ[G]] B.V i :=
  (q.e i).toLinearMap ∘ₗ LinearMap.inr _ _ _
def connectRow (q : Seq S B R) (l : Seq L R D) (i : ℤ) :
    D.V (i+1) →ₗ[ℤ[G]] S.V i :=
  fstRow q i ∘ₗ B.d i ∘ₗ secRow q (i+1) ∘ₗ secRow l (i+1)

lemma descendRow (q : Seq S B R) (i : ℤ) (a : B.V i →ₗ[ℤ[G]] ℤ[G])
    (h : ∀ x, a (q.e i (x,0)) = 0) (x : B.V i) :
    a (secRow q i (q.quot.app i x)) = a x := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (q.e i).surjective x
  have eq : q.quot.app i (q.e i (u,v)) = v := by simp [Seq.quot]
  rw [eq,show (u,v) = (u,0)+(0,v) by simp,map_add,map_add,h,zero_add]
  rfl

lemma connectRow_eq (q : Seq S B R) (l : Seq L R D) (i : ℤ)
    (sep : ∀ u, fstRow q i (B.d i (q.e (i+1) (0,l.e (i+1) (u,0)))) = 0)
    (a : S.V i →ₗ[ℤ[G]] ℤ[G]) (ha : ∀ w, a (S.d i w) = 0) (x : B.V (i+1)) :
    a (connectRow q l i (l.quot.app (i+1) (q.quot.app (i+1) x))) =
      a (fstRow q i (B.d i x)) := by
  let t := a ∘ₗ fstRow q i ∘ₗ B.d i
  have ht (w) : t (q.e (i+1) (w,0)) = 0 := by simp [t,fstRow,q.inc,ha]
  have hl (u) : (t ∘ₗ secRow q (i+1)) (l.e (i+1) (u,0)) = 0 :=
    (congrArg a (sep u)).trans (map_zero a)
  exact (descendRow l _ _ hl _).trans (descendRow q _ _ ht x)

lemma connectRow_closed (q : Seq S B R) (l : Seq L R D) (i : ℤ)
    (sep : ∀ u, fstRow q i (B.d i (q.e (i+1) (0,l.e (i+1) (u,0)))) = 0)
    (a : S.V i →ₗ[ℤ[G]] ℤ[G]) (ha : ∀ w, a (S.d i w) = 0) (x : D.V (i+1+1)) :
    a (connectRow q l i (D.d (i+1) x)) = 0 := by
  let y := q.e (i+1+1) (0,l.e (i+1+1) (0,x))
  have hy : l.quot.app _ (q.quot.app _ y) = x := by simp [y,Seq.quot]
  have e := connectRow_eq q l i sep a ha (B.d (i+1) y)
  rw [← q.quot.comm,← l.quot.comm,hy,B.dd,map_zero,map_zero] at e
  exact e

def dualRow (p : SmoothPDSpec.Dual (2*k+1) B E) (y : E.V ((k : ℤ)+1)) :
    B.V k →ₗ[ℤ[G]] ℤ[G] where
  toFun x := evalAt (p.index k ((k : ℤ)+1) (by omega)) x y
  map_add' := by intro x z; simp [evalAt,add_mul,Finset.sum_add_distrib]
  map_smul' := by intro r x; simp [evalAt,Finset.mul_sum,mul_assoc]

lemma dualRow_closed (p : SmoothPDSpec.Dual (2*k+1) B E) (y : E.V ((k : ℤ)+1))
    (hy : E.d k y = 0) (w : B.V ((k : ℤ)+1)) : dualRow p y (B.d k w) = 0 := by
  have e := KernelDuality.ev_d p k k (by omega) y w
  rw [hy] at e
  have t := congrArg (fun z : ℤ[G] => SmoothPD.Adjoint.sign ((k : ℤ)+1) • z) e.symm
  simp only [smul_smul,SmoothPD.Adjoint.sign_sq,one_smul] at t
  apply Quadratic.bar.injective
  simp only [dualRow,LinearMap.coe_mk,AddHom.coe_mk,evalAt,map_sum,
    Quadratic.bar_mul,Quadratic.bar_bar,map_zero]
  exact t.trans (by simp [KernelDuality.ev])
end Rows

open Equivariant
section Translation
variable {X X' X'' Y : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
    [TopologicalSpace Y] [CWStructure X] [CWStructure X'] [CWStructure X''] {b : Y}
    {p : C(X,Y)} {p' : C(X',Y)} {p'' : C(X'',Y)}
    {A : Subcomplex X} {A' : Subcomplex X'} {A'' : Subcomplex X''} {ω : Orientations}
    {l : Choices p b A} {l' : Choices p' b A'} {l'' : Choices p'' b A''}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space p' b)]
    [CWStructure (DeckSpec.Space p'' b)]
    {P : Frame p b A ω l} {M : Frame p' b A' ω l'} {C : Frame p'' b A'' ω l''}
    {U B D : SimpleMaps.Chains (Pi1 Y b)}
    (e : Enumeration P U) (d : Enumeration M B) (r : Enumeration C D)

lemma coordZero (n : ℕ) (i : (CCell P.B).X n ⟶ (CCell M.B).X n)
    (j : (CCell M.B).X n ⟶ (CCell C.B).X n)
    (a : U.V n → B.V n) (c : B.V n → D.V n)
    (hi : ∀ x, coord d n (i x) = a (coord e n x))
    (hj : ∀ x, coord r n (j x) = c (coord d n x)) (zero : ∀ x, c (a x) = 0) :
    i ≫ j = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coord r n).injective
  change coord r n (j (i x)) = coord r n 0
  rw [hj,hi,zero,map_zero]

lemma coordPull (I : MapData P.action M.action) (n : ℕ)
    (a : U.V n →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b]) (c : B.V n →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b])
    (h : ∀ x, c (coord d n (I.i.f n x)) = a (coord e n x)) :
    I.cells.f n ≫ cellular d c = cellular e a := by
  apply (forgetRep (Pi1 Y b)).map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact h

lemma coordCob (I : MapData P.action M.action) (n : ℕ)
    (a : U.V n →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b]) (c : B.V (n+1 : ℕ) →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b])
    (h : ∀ x, c (coord d (n+1) (I.i.f (n+1) x)) = a (U.d n (coord e (n+1) x))) :
    (cellularAction P.action).chains.d (n+1) n ≫ cellular e a = I.cells.f (n+1) ≫ cellular d c := by
  apply (forgetRep (Pi1 Y b)).map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change a (coord e n ((CCell P.B).d (n+1) n x)) = c (coord d (n+1) (I.i.f (n+1) x))
  rw [h,CapSection.Reversed.coord_boundary (X := TopCat.of X) (Y := TopCat.of Y) P e]
end Translation


section Main
open KernelDualitySpec (readFace)
variable {X X' X'' Y : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
    [TopologicalSpace Y] [CWStructure X] [CWStructure X'] [CWStructure X''] {b : Y}
    {p : C(X,Y)} {p' : C(X',Y)} {p'' : C(X'',Y)}
    {A : Subcomplex X} {O K : Subcomplex X'} {A'' : Subcomplex X''} {ω : Orientations}
    {l : Choices p b A} {l' : Choices p' b O} {l'' : Choices p'' b A''} {v : Choices p' b K}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space p' b)]
    [CWStructure (DeckSpec.Space p'' b)]
    {P : Frame p b A ω l} {M : Frame p' b O ω l'} {T : Frame p'' b A'' ω l''}
    {C : Frame p' b K ω v}
    {S B D R L E : SimpleMaps.Chains (Pi1 Y b)}
    (q : Seq S B R) (j : Seq L R D)
    (e : Enumeration P S) (r : Enumeration M B) (d : Enumeration C D) (u : Enumeration T L)
    (I : Inclusion P.action M.action) (J : Inclusion T.action M.action)
    (Q : MapData M.action C.action)
    (ie : ∀ n x, coord r n (I.cells.f n x) = q.e n (coord e n x,0))
    (ir : ∀ n x, coord e n (I.r n x) = fstRow q n (coord r n x))
    (je : ∀ n x, coord r n (J.cells.f n x) = q.e n (0,j.e n (coord u n x,0)))
    (jr : ∀ n x, coord u n (J.r n x) = fstRow j n (q.quot.app n (coord r n x)))
    (qi : ∀ x, Q.F.map x = x)
    (qr : ∀ n x, coord d n (Q.i.f n x) = j.quot.app n (q.quot.app n (coord r n x)))
    (si : ∀ x, I.F.map x ∈ C.B.carrier) (sj : ∀ x, J.F.map x ∈ C.B.carrier)

include ie ir je jr qi qr si sj in
theorem oneTest (n : ℕ)
    (sep : ∀ u, fstRow q (n+1 : ℕ) (B.d (n+1 : ℕ) (q.e ((n+1 : ℕ)+1 : ℤ)
        (0,j.e ((n+1 : ℕ)+1 : ℤ) (u,0)))) = 0)
    (a : S.V (n+1 : ℕ) →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b])
    (ha : ∀ w, a (S.d (n+1 : ℕ) w) = 0) :
    ∃ t : Test (DeckSpec.Space p' b) (Pi1 Y b) (n+1), equivariant t ∧
      (∀ z, cob t z = a (connectRow q j (n+1 : ℕ)
        (readFace (X := TopCat.of X') (Y := TopCat.of Y) d (n+2) z))) ∧
      (∃ o : Test (DeckSpec.Space p'' b) (Pi1 Y b) n, equivariant o ∧ pull J.F.map t = cob o) ∧
      cob (pull I.F.map t) = 0 ∧
      ∀ z : ZChain (DeckSpec.Space p b) (n+1),
        boundary ℤ ℤ (TopCat.of (DeckSpec.Space p b)) n z = 0 →
        integrate (pull I.F.map t) z = a (reading e (n+1) z) := by
  have hi (k : ℕ) : I.cells.f k ≫ J.r k = 0 :=
    coordZero e r u k _ _ (fun x => q.e k (x,0)) (fun x => fstRow j k (q.quot.app k x)) (ie k) (jr k) (by simp [fstRow,Seq.quot])
  have hj (k : ℕ) : J.cells.f k ≫ I.r k = 0 :=
    coordZero u r e k _ _ (fun x => q.e k (0,j.e k (x,0))) (fstRow q k) (je k) (ir k) (by simp [fstRow])
  have ci (k : ℕ) : I.cells.f k ≫ Q.i.f k = 0 :=
    coordZero e r d k _ _ (fun x => q.e k (x,0)) (fun x => j.quot.app k (q.quot.app k x)) (ie k) (qr k) (by simp [Seq.quot])
  have cj (k : ℕ) : J.cells.f k ≫ Q.i.f k = 0 :=
    coordZero u r d k _ _ (fun x => q.e k (0,j.e k (x,0))) (fun x => j.quot.app k (q.quot.app k x)) (je k) (qr k) (by simp [Seq.quot])
  let α : B.V (n+1 : ℕ) →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b] := a ∘ₗ fstRow q (n+1 : ℕ)
  let β : D.V (n+2 : ℕ) →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b] := a ∘ₗ connectRow q j (n+1 : ℕ)
  have de (x) : β (coord d (n+2) (Q.i.f (n+2) x)) = α (B.d (n+1 : ℕ) (coord r (n+2) x)) := by
    rw [qr]
    exact connectRow_eq q j _ sep a ha _
  obtain ⟨t,ht,hI,hJ⟩ := twoRestrictions M.cmp C.cmp P.cmp T.cmp Q I J hi hj
    (fun x => by rw [qi]; exact si x) (fun x => by rw [qi]; exact sj x) ci cj n
    (cellular r α) (cellular d β) (cellular_closed d β (connectRow_closed q j _ sep a ha))
    (coordCob r d Q (n+1) α β de)
  have ai := coordPull e r (maps I) (n+1) a α (by
    intro x
    change α (coord r _ (I.cells.f _ x)) = _
    rw [ie]
    simp [α,fstRow])
  have aj := coordPull u r (maps J) (n+1) 0 α (by
    intro x
    change α (coord r _ (J.cells.f _ x)) = _
    rw [je]
    simp [α,fstRow])
  obtain ⟨o,ho,old⟩ := corrected J u t _ 0 hJ aj
  refine ⟨simplexTest M t,simplexTest_equiv t,?_,⟨o,ho,?_⟩,evaluateRestriction I e t _ a hI ai ha⟩
  · intro z
    rw [simplexTest_cob,ht,← simplexTest_pull Q]
    unfold pull
    rw [show Q.F.map = ContinuousMap.id _ from ContinuousMap.ext qi]
    rfl
  · rw [old]
    funext z
    change (0 : ℤ[Pi1 Y b]) + cob o z = _
    exact zero_add _

include ie in
theorem dualTest (n : ℕ) (pD : SmoothPDSpec.Dual (2*(n+1)+1) B E)
    (y : E.V ((n+1 : ℕ)+1 : ℤ)) (hy : E.d (n+1 : ℕ) y = 0) :
    let t := fun z => dualRow pD y (readFace (X := TopCat.of X') (Y := TopCat.of Y) r (n+1) z)
    cob (pull I.F.map t) = 0 ∧
      ∀ z : ZChain (DeckSpec.Space p b) (n+1),
        boundary ℤ ℤ (TopCat.of (DeckSpec.Space p b)) n z = 0 →
        integrate (pull I.F.map t) z = dualRow pD y (q.e (n+1 : ℕ) (reading e (n+1) z,0)) := by
  let a := dualRow pD y ∘ₗ (inc q).app (n+1 : ℕ)
  have ha (w) : a (S.d (n+1 : ℕ) w) = 0 := by
    rw [LinearMap.comp_apply,← (inc q).comm]
    exact dualRow_closed pD y hy _
  have ai := coordPull e r (maps I) (n+1) a (dualRow pD y) (by
    intro x
    change dualRow pD y (coord r _ (I.cells.f _ x)) = _
    rw [ie]
    rfl)
  have cc := cellular_closed r (n := n+1) (dualRow pD y) (dualRow_closed pD y hy)
  have rr := dualRestriction (n := n) I (cellular r (n := n+1) (dualRow pD y)) cc
  have ev := evaluateRestriction (n := n) I e _ _ a rr ai ha
  have eq : simplexTest M ((lifted M.cmp).inv.f (n+1) ≫ cellular r (n := n+1) (dualRow pD y)) =
      fun z => dualRow pD y (readFace (X := TopCat.of X') (Y := TopCat.of Y) r (n+1) z) := by
    funext z
    rfl
  rw [eq] at ev
  exact ev
end Main

lemma geometricLifts [CWStructure Y] {a : Fin m → Tube N (k+1) (k+1)}
    {S : Subcomplex N} {ω : Orientations} {h : C(N,Y)}
    {s : Arrow (Pi1 Y b)} {γ : Bases N b s} {c : SeamTopSpec.Product s.ker k m}
    {v : Fin m → Y} {idx : Fin m ≃ Fin (s.dst.r 0)}
    (hk : 0 < k) (hc : Geometric a S ω h γ c v idx) :
    letI := subcomplexCWStructure S
    let p := h.comp (inclusion S)
    let A := P202.Topology.emptySubcomplex S
    let H := CoreSpec.Sphere (k+1)
    let Xj := fun j => ((s.model.e k).symm (c.middle (Pi.single j 1))).2
    ∃ (l : Choices p b A) (_ : CWStructure (DeckSpec.Space p b))
      (P : Frame p b A ω l) (e : Enumeration P s.src),
      (∀ n j z, γ.1 n j z = (inclusion S (characteristic S n (e.index n j).val z),
        ((l n (e.index n j)).val z).val.2)) ∧
      ∃ (L : Fin m → C(H × H,DeckSpec.Space p b)) (u : Fin m → H)
        (gm gl : Fin m → ZChain H k), ∀ i,
        (∀ z, (L i z).val.1.val = attach (a i) (z.1,rim z.2)) ∧
        generates (gm i) ∧ generates (gl i) ∧
        reading e k (SmoothPDSpec.push ((L i).comp (meridian (u i))) k (gm i)) =
          Xj (Fin.castAdd m i) ∧
        reading e k (SmoothPDSpec.push ((L i).comp (longitude (u i))) k (gl i)) =
          Xj (Fin.natAdd m i) := by
  let := subcomplexCWStructure S
  intro p A H Xj
  obtain ⟨l,inst,P,e,he,geom⟩ := hc
  refine ⟨l,inst,P,e,he,?_⟩
  suffices ∀ i, ∃ (L : C(H × H,DeckSpec.Space p b)) (u : H)
      (gm gl : ZChain H k),
      (∀ z, (L z).val.1.val = attach (a i) (z.1,rim z.2)) ∧
      generates gm ∧ generates gl ∧
      reading e k (SmoothPDSpec.push (L.comp (meridian u)) k gm) = Xj (Fin.castAdd m i) ∧
      reading e k (SmoothPDSpec.push (L.comp (longitude u)) k gl) = Xj (Fin.natAdd m i) by
    choose L u gm gl hL using this
    exact ⟨L,u,gm,gl,hL⟩
  intro i
  obtain ⟨w,L,u,gm,gl,t,_,hL,hm,hl,_,ex,ey,_⟩ := geom i
  refine ⟨L,u,gm,gl,fun z => congrArg Prod.fst (hL z),
    generatorReading hk hm,generatorReading hk hl,?_,?_⟩
  · simp only [Xj,ex,LinearEquiv.symm_apply_apply]
    funext j
    exact readingSum e k _ j
  · simp only [Xj,ey,LinearEquiv.symm_apply_apply]
    funext j
    exact readingSum e k _ j

set_option maxHeartbeats 1000000 in
theorem restriction : SeamBoundarySpec.statement := by
  intro Y ty cy conn fin X ξ k m hk hm
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  intro A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd T
  let := T.cw
  intro fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD cq cl
    r j hr hj tor hd hb c idx sw geom capData adj
  let := subcomplexCWStructure V
  intro dim F O K hO hK x w u v' cw M C r0 d Z p cap hx hw hδ hσ hc hcap hbound quotient separate f hf inv
  let := cw
  let := subcomplexCWStructure S
  let := subcomplexCWStructure T.sub
  obtain ⟨_,_,_,edge,_,old,_,_⟩ := Tubes.pieces a
    (P.dim.trans (by omega)) (by omega) hi
  have sv : S.carrier ⊆ V.carrier := by
    rw [hs,hv,← edge]
    exact Set.inter_subset_right
  have av : T.sub.carrier ⊆ V.carrier := by rw [T.carrier,hv]; exact old
  obtain ⟨ls,cs,Ps,es,he,Λ,u₀,gm,gl,geomL⟩ := geometricLifts (by omega) geom
  obtain ⟨la,ca,Pa,ea,ha⟩ := sourceFrame hL
  let := cs
  let := ca
  obtain ⟨I,hI,ie,ir⟩ := realizedInclusion sv h ω γ.1 δ.1
    (fun n => (SeamTopSpec.inc q.src).app n) (fun n => fstRow q.src n)
    (by intro i y; simp [SeamTopSpec.inc,fstRow]) (fun n => (cq.1 n).1) O hO es r0 he hδ
  obtain ⟨W,hW,je,jr⟩ := realizedInclusion av h ω ε.1 δ.1
    (fun n => secRow q.src n ∘ₗ (SeamTopSpec.inc l.src).app n)
    (fun n => fstRow l.src n ∘ₗ q.src.quot.app n)
    (by intro i y; simp [secRow,SeamTopSpec.inc,fstRow,Seq.quot])
    (by
      intro i y
      obtain ⟨t,h1,e1⟩ := (cl.1 i).1 y
      obtain ⟨z,h2,e2⟩ := (cq.1 i).2 t
      refine ⟨z,?_,e1.trans e2⟩
      change q.src.e i (0,l.src.e i (Pi.single y 1,0)) = _
      rw [h1,h2]) O hO ea r0 ha hδ
  obtain ⟨Id,hId,idEq,real⟩ := quotient
  let π₀ : MapData M.action C.action := ⟨Id,hId,by
    intro g x
    rw [idEq,idEq,M.acts,C.acts]⟩
  have si (x) : I.F.map x ∈ C.B.carrier := by
    rw [C.carrier,hK,hI]
    exact Or.inl x.val.1.property
  have sj (x) : W.F.map x ∈ C.B.carrier := by
    rw [C.carrier,hK,hW]
    exact Or.inr x.val.1.property
  let aRow (j : Fin (m+m)) := LinearMap.proj j ∘ₗ f
  have af (j : Fin (m+m)) (w) : aRow j (s.src.d (n+1 : ℕ) w) = 0 := by
    exact congrFun (hf w) j
  have tests (j : Fin (m+m)) := oneTest q.src l.src es r0 d ea I W π₀ ie ir je jr
    idEq (fun i y => (real i y).symm) si sj n separate (aRow j) (af j)
  choose t spec using tests
  refine ⟨fun i => I.F.map.comp (Λ i),u₀,gm,gl,t,?_,?_,?_,?_⟩
  · intro i z
    rw [hI]
    exact (geomL i).1 z
  · exact fun i => ⟨(geomL i).2.1,(geomL i).2.2.1⟩
  · intro j
    refine ⟨(spec j).1,(spec j).2.1,?_,?_⟩
    · obtain ⟨o,ho,eq⟩ := (spec j).2.2.1
      rw [hW] at eq
      obtain ⟨v,hv,ev⟩ := extendOld av h (t j) o ho eq
      exact ⟨n,rfl,v,hv,ev⟩
    · intro i
      obtain ⟨_,hm,hl,em,el⟩ := geomL i
      have E := axesOfRestriction (D := s.src) I.F.map (Λ i) (u₀ i) (gm i) (gl i) hm hl
        (reading es (n+1)) (t j) (aRow j) (spec j).2.2.2.1 (spec j).2.2.2.2
      rw [em,el] at E
      simpa only [aRow,LinearMap.comp_apply,inv,LinearMap.proj_apply,Pi.single_apply] using E
  · intro y hy e test value i
    obtain ⟨_,hm,hl,em,el⟩ := geomL i
    obtain ⟨closed,ev⟩ := dualTest q.src es r0 I ie n p y hy
    have E := axesOfRestriction (D := s.src) I.F.map (Λ i) (u₀ i) (gm i) (gl i) hm hl
      (reading es (n+1)) test (fun x => dualRow p y (q.src.e (n+1 : ℕ) (x,0))) closed ev
    rw [em,el] at E
    exact E
end IndexGeometry.TOP08.SeamBoundaryTests
