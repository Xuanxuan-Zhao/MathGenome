import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomShufflePairing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalOddIndependence
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP05.ThomShufflePairing
open ThomShufflePairingSpec ThomLevels ThomComoduleSpec ThomHomologySpec
open UniversalHomologySpec OddPowerSpec SmashSpec ProductSpec
open P202Specs.RelativeSingularChains
open EMRepresentSpec ModOperationsSpec CategoryTheory JointGeometry.Spectra.Specs
open MilnorProduct.Detection MilnorDetectionSpec
open scoped TensorProduct
variable {p : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
section Reduction
open OrdinarySpec P202Specs.UniversalCoefficientsCohomology P202Specs.SingularChains
open HomologicalComplex Opposite
open BocksteinSpec (back)
open P202Specs.RelativeCupProduct (TwoSubspaces sumQuotient sumToUnion)
open Top03.Products.Expected (productSubspaces)

abbrev reduceDual (p : ℕ) (D : Ch.{0}) := coefficientMap ℤ ℤ (ZMod p) D (modMap p)
abbrev reduceCoh (p : ℕ) (D : Ch.{0}) (n : ℕ) := homologyMap (reduceDual p D) (n : ℤ)
abbrev reduceRel (p : ℕ) (Q : Pair.{0}) (n : ℕ) := reduceCoh p (Chains.integralChains Q) n

lemma mod_eval (p : ℕ) (D : Ch.{0}) (n : ℕ)
    (u : (dualChain ℤ ℤ D).homology (n : ℤ)) (z : D.homology (n : ℤ)) :
    evaluation ℤ (ZMod p) D n (reduceCoh p D n u) z =
      modMap p (evaluation ℤ ℤ D n u z) := by
  have e := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ (ZMod p)
    (𝟙 D) (modMap p) n u z
  rw [dualMap,op_id,CategoryTheory.Functor.map_id,Category.id_comp,homologyMap_id] at e
  exact e

lemma mod_back {D E : Ch.{0}} (f : D ⟶ E) (n : ℕ)
    (u : (dualChain ℤ ℤ E).homology (n : ℤ)) :
    back f (ZMod p) n (reduceCoh p E n u) = reduceCoh p D n (back f ℤ n u) := by
  have h : reduceDual p E ≫ (contra (ZMod p)).map f.op =
      (contra ℤ).map f.op ≫ reduceDual p D := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  exact ConcreteCategory.congr_hom ((homologyMap_comp _ _ (n : ℤ)).symm.trans
    ((congrArg (fun k => homologyMap k (n : ℤ)) h).trans (homologyMap_comp _ _ _))) u

lemma eval_inj (p n : ℕ) (Y : BasedSpace.{0}) [Module.Free ℤ (HZ Y.space n)] :
    Function.Injective (evaluation ℤ (ZMod p) (sing.obj Y.space) ((n+1 : ℕ) : ℤ)) := by
  let D := ordinaryComplex ℤ ℤ Y.space
  let j := previousDegree (n+1)
  let q := AlgebraicExt.resolutionFamily ℤ (D.homology j)
  have : Module.Free ℤ (D.homology j) := inferInstanceAs (Module.Free ℤ (HZ Y.space n))
  have : Subsingleton (actualExt ℤ (ZMod p) D j) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (D.homology j) (ZMod p)
      Module.Projective.of_free q.val q.property 0
  obtain ⟨_,_,_,exactness,_,_⟩ :=
    (P202.UniversalCoefficientsCohomology.all_degrees ℤ (ZMod p)).1 Y.space (n+1)
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨b,rfl⟩ := (exactness a).mp ha
  rw [show b = 0 from Subsingleton.elim _ _,map_zero]

lemma abs_lift (hp : p.Prime) (X : BasedSpace.{0})
    (freeX : ∀ n, Module.Free ℤ (HZ X.space n)) (n : ℕ)
    (x : Coh p (absPair X.space) n) :
    ∃ y, reduceRel p (absPair X.space) n y = x := by
  let Y := X.space
  let D := sing.obj Y
  let π := projection sing (absPair Y)
  have hi : IsIso π := OddBoundary.absIso Y
  have free : Module.Free ℤ (D.homology (n : ℤ)) := freeX n
  have sur : Function.Surjective (modMap p) := by
    let : NeZero p := ⟨hp.ne_zero⟩
    intro a
    exact ⟨a.val,by change ((a.val : ℤ) : ZMod p) = a; simp⟩
  let g := evaluation ℤ (ZMod p) D n (back π (ZMod p) n x)
  obtain ⟨f,hf⟩ := Module.projective_lifting_property (modMap p) g sur
  obtain ⟨_,_,_,_,hs,_⟩ := (P202.UniversalCoefficientsCohomology.all_degrees ℤ ℤ).1 Y n
  obtain ⟨a,ha⟩ := hs f
  have bij (B : Type) [AddCommGroup B] : Function.Bijective (back π B (n : ℤ)) := by
    let F := contra B ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℤ) (n : ℤ)
    exact (F.mapIso (asIso π).op).toLinearEquiv.bijective
  obtain ⟨y,hy⟩ := (bij ℤ).2 a
  refine ⟨y,(bij (ZMod p)).1 ?_⟩
  change back π (ZMod p) n (reduceCoh p _ n y) = _
  rw [mod_back,hy]
  have inj : Function.Injective (evaluation ℤ (ZMod p) D n) := by
    cases n with
    | zero => exact ((P202.UniversalCoefficientsCohomology.topological_zero ℤ (ZMod p)).1 Y).1
    | succ m =>
      have := freeX m
      exact eval_inj p m X
  apply inj
  apply LinearMap.ext
  intro z
  rw [mod_eval]
  exact (congrArg (fun h => modMap p (h z)) ha).trans (DFunLike.congr_fun hf z)



open private UniversalOddIndependence.cup_coeff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalOddIndependence

lemma changeClass (D : Ch.{0}) (n : ℕ) (v : (dualChain ℤ ℤ D).cycles (n : ℤ)) :
    reduceCoh p D n ((dualChain ℤ ℤ D).homologyπ _ v) =
      (dualChain ℤ (ZMod p) D).homologyπ _ (cyclesMap (reduceDual p D) (n : ℤ) v) :=
  ConcreteCategory.congr_hom (homologyπ_naturality (reduceDual p D) (n : ℤ)) v

lemma raw (R : Pair.{0}) (n : ℕ) (v : (RC R ℤ).cycles (n : ℤ)) :
    rVal R (ZMod p) n (cyclesMap (reduceDual p (Chains.integralChains R)) (n : ℤ) v) =
      (modMap p).comp (rVal R ℤ n v) := by
  change relVal _ _ _ ((RC R (ZMod p)).iCycles _ _) = _
  have h := ConcreteCategory.congr_hom (cyclesMap_i (reduceDual p (Chains.integralChains R)) (n : ℤ)) v
  change (RC R (ZMod p)).iCycles _ _ = _ at h
  erw [h]
  rfl

lemma sumValMod (U : TwoSubspaces.{0}) (i j : ℕ) (w : (SC U ℤ).cycles ((i+j : ℕ) : ℤ)) : sVal U (ZMod p) (i+j)
    (cyclesMap (reduceDual p (sumQuotient ℤ U)) ((i+j : ℕ) : ℤ) w) =
      (modMap p).comp (sVal U ℤ (i+j) w) := by
  change ((sumCoord U (i+j)).lcomp ℤ (ZMod p)) ((SC U (ZMod p)).iCycles _ _) = _
  have h := ConcreteCategory.congr_hom
    (cyclesMap_i (reduceDual p (sumQuotient ℤ U)) ((i+j : ℕ) : ℤ)) w
  change (SC U (ZMod p)).iCycles _ _ = _ at h
  erw [h]
  rfl

lemma rawCrossMod {X Y : TopCat.{0}} {i j : ℕ} (x : Co X i ℤ) (y : Co Y j ℤ) :
    (modMap p).comp (ProductSpec.cross intPairing rfl x y) =
      ProductSpec.cross (zMul p) rfl ((modMap p).comp x) ((modMap p).comp y) := by
  rw [RelativeLaws.cross_cup,RelativeLaws.cross_cup]
  refine UniversalOddIndependence.cup_coeff (modMap p) (modMap p) (modMap p)
    intPairing (zMul p) ?_ _ _ _
  intro m n
  change ((m • n : ℤ) : ZMod p) = (m : ZMod p) * n
  simp

lemma reduce_cross {P Q : Pair.{0}} {i j : ℕ} (ho : IsOpen P.subspace) (hu : IsOpen Q.subspace)
    {a : CrossOp P Q ℤ ℤ ℤ i j} {b : CrossOp P Q (ZMod p) (ZMod p) (ZMod p) i j}
    (ha : RepresentsCross P Q intPairing i j a) (hb : RepresentsCross P Q (zMul p) i j b)
    (x : Chains.relativeCohomology P ℤ i) (y : Chains.relativeCohomology Q ℤ j) :
    reduceRel p _ (i+j) (a x y) = b (reduceRel p P i x) (reduceRel p Q j y) := by
  let U := productSubspaces P Q
  obtain ⟨u,rfl⟩ := RelativeLaws.reps P ℤ i x
  obtain ⟨v,rfl⟩ := RelativeLaws.reps Q ℤ j y
  obtain ⟨w,hw,ew⟩ := ha u v
  let u' := cyclesMap (reduceDual p (Chains.integralChains P)) (i : ℤ) u
  let v' := cyclesMap (reduceDual p (Chains.integralChains Q)) (j : ℤ) v
  obtain ⟨w',hw',ew'⟩ := hb u' v'
  have hi := OrdinaryProducts.toSum_iso U (ZMod p) (i+j)
    (.inl ⟨ho.preimage continuous_fst,hu.preimage continuous_snd⟩)
  have eu : reduceRel p P i (rClass P ℤ i u) = rClass P _ i u' := changeClass _ _ _
  have ev : reduceRel p Q j (rClass Q ℤ j v) = rClass Q _ j v' := changeClass _ _ _
  rw [eu,ev]
  apply (ModuleCat.mono_iff_injective (toSum U (ZMod p) (i+j))).mp inferInstance
  have hs (z : Chains.relativeCohomology U.unionPair ℤ (i+j : ℕ)) :
      toSum U (ZMod p) (i+j) (reduceRel p _ _ z) =
        reduceCoh p (sumQuotient ℤ U) (i+j) (toSum U ℤ (i+j) z) :=
    mod_back (sumToUnion ℤ U) _ z
  rw [hs,ew,ew']
  refine (changeClass (p := p) (sumQuotient ℤ U) (i+j) w).trans (congrArg (sClass U (ZMod p) (i+j))
    (OrdinaryProducts.sVal_inj U _ _ ?_))
  unfold u' v' at hw'
  rw [sumValMod U i j,hw,rawCrossMod,hw',raw,raw]

variable {n m i j : ℕ} {P Q : Pair.{0}}

/-- Evaluate after forgetting the subspace, extended by zero in other degrees. -/
def test (p : ℕ) (P : Pair.{0}) {n : ℕ} (x : HZ P.space n) (d : ℕ) :
    Chains.relativeCohomology P (ZMod p) d →+ ZMod p := by
  by_cases h : d = n
  · subst d
    exact {
      toFun := fun a => evaluation ℤ (ZMod p) (sing.obj P.space) n
        (back (projection sing P) (ZMod p) n a) x
      map_zero' := by simp only [map_zero,LinearMap.zero_apply]
      map_add' := by intros; simp only [map_add,LinearMap.add_apply] }
  · exact 0

lemma test_same (x : HZ P.space n) (a : Chains.relativeCohomology P (ZMod p) n) :
    test p P x n a = evaluation ℤ (ZMod p) (sing.obj P.space) n
        (back (projection sing P) (ZMod p) n a) x := by
  unfold test
  simp only
  rfl

lemma test_other (x : HZ P.space n) (a : Chains.relativeCohomology P (ZMod p) i)
    (h : i ≠ n) : test p P x i a = 0 := by
  unfold test
  simp only [dite_eq_right h,AddMonoidHom.zero_apply]

lemma test_pt {X : BasedSpace.{0}} (x : HZ X.space n) (a : H X (ZMod p) i) :
    test p (pt X) x i a = gradedEval a x := by
  by_cases h : i = n
  · subst i
    rw [test_same,gradedEval,dite_eq_left rfl]
    rfl
  rw [test_other _ _ h,gradedEval,dite_eq_right h]

lemma test_natural (f : P ⟶ Q) (x : HZ P.space n)
    (a : Chains.relativeCohomology Q (ZMod p) i) :
    test p P x i (hPull f (ZMod p) i a) =
      test p Q ((P202Specs.SingularChains.homologyFunctor ℤ ℤ n).map f.map x) i a := by
  by_cases h : i = n
  · subst i
    rw [test_same,test_same]
    have e : back (projection sing P) (ZMod p) n (hPull f (ZMod p) n a) =
        back (sing.map f.map) (ZMod p) n (back (projection sing Q) (ZMod p) n a) := by
      let G := contra (ZMod p) ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℤ)
        (ComplexShape.up ℤ) (n : ℤ)
      exact ConcreteCategory.congr_hom (show G.map (relativeMap sing f).op ≫
        G.map (projection sing P).op = G.map (projection sing Q).op ≫ G.map (sing.map f.map).op by
          rw [← G.map_comp,← G.map_comp,← op_comp,← op_comp,projection_map]) a
    rw [e]
    have he := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ (ZMod p) (ZMod p)
      (sing.map f.map) LinearMap.id n (back (projection sing Q) (ZMod p) n a) x
    have hi : coefficientMap ℤ (ZMod p) (ZMod p) (sing.obj P.space) LinearMap.id = 𝟙 _ := by
      apply HomologicalComplex.Hom.ext
      funext k
      rfl
    rw [dualMap,hi,Category.comp_id] at he
    exact he
  rw [test_other _ _ h,test_other _ _ h]

open ThomHomology (integrate integrate_of integrate_other crossZ integrate_cross)
open P202Specs.RelativeCupProduct (forget)

lemma test_reduce (x : HZ P.space n) (a : Chains.relativeCohomology P ℤ i) :
    test p P x i (reduceRel p P i a) =
      modMap p (integrate x (DirectSum.of _ i (forget ℤ P i a))) := by
  by_cases h : i = n
  · subst i
    rw [test_same,integrate_of]
    unfold reduceRel
    rw [mod_back,mod_eval]
    rfl
  rw [test_other _ _ h,integrate_other _ _ (Ne.symm h),map_zero]

lemma integral_pair (x : HZ P.space n) (y : HZ Q.space m)
    (a : Chains.relativeCohomology P ℤ i) (b : Chains.relativeCohomology Q ℤ j)
    (ho : IsOpen P.subspace) (hu : IsOpen Q.subspace)
    (μ : CrossOp P Q ℤ ℤ ℤ i j) (hm : RepresentsCross P Q intPairing i j μ) :
    integrate (crossZ x y) (DirectSum.of _ (i+j)
      (forget ℤ (productSubspaces P Q).unionPair (i+j) (μ a b))) =
    integrate x (DirectSum.of _ i (forget ℤ P i a)) *
      integrate y (DirectSum.of _ j (forget ℤ Q j b)) := by
  rw [(OrdinaryProducts.integralCrossComparison P Q ho hu i j μ hm a b).2]
  let C : ThomHomology.Cups := P202.CupProduct.naturalCupRing ℤ P202.EilenbergZilber.equivalence
  let := (C.ring (P202Specs.AlexanderWhitney.productSpace P.space Q.space)).gradedRing
  have e := integrate_cross C x y (DirectSum.of _ i (forget ℤ P i a))
    (DirectSum.of _ j (forget ℤ Q j b))
  rw [C.pullback_homogeneous,C.pullback_homogeneous,DirectSum.of_mul_of,
    (C.ring _).product_eq] at e
  exact e

lemma mod_pair (x : HZ P.space n) (y : HZ Q.space m)
    (a : Chains.relativeCohomology P ℤ i) (b : Chains.relativeCohomology Q ℤ j)
    (ho : IsOpen P.subspace) (hu : IsOpen Q.subspace)
    (ν : CrossOp P Q (ZMod p) (ZMod p) (ZMod p) i j)
    (hn : RepresentsCross P Q (zMul p) i j ν) :
    test p (productSubspaces P Q).unionPair (crossZ x y) (i+j)
      (ν (reduceRel p P i a) (reduceRel p Q j b)) =
    test p P x i (reduceRel p P i a) * test p Q y j (reduceRel p Q j b) := by
  obtain ⟨μ,hm,_⟩ := OrdinaryProducts.crossClasses P Q ℤ ℤ ℤ intPairing i j (.inl ⟨ho,hu⟩)
  rw [← reduce_cross ho hu hm hn,test_reduce,test_reduce,test_reduce]
  exact (congrArg (modMap p) (integral_pair x y a b ho hu μ hm)).trans (Int.cast_mul _ _)

abbrev homF (n : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,0} ℤ ℤ (n : ℤ)

variable {X Y W : BasedSpace.{0}}

lemma test_abs (x : HZ X.space n) (a : H X (ZMod p) i) :
    test p (absPair X.space) x i (hPull (fromAbs X) (ZMod p) i a) = gradedEval a x := by
  rw [test_natural,test_pt]
  exact congrArg (gradedEval a) (ConcreteCategory.congr_hom ((homF n).map_id X.space) x)

variable (hx : Nonempty (Spaces.basedCells X)) (hy : Nonempty (Spaces.basedCells Y))

def functional (p : ℕ) (x : HZ X.space n) (y : HZ Y.space m) (d : ℕ) :
    H (smash X Y) (ZMod p) d →+ ZMod p :=
  (test p (absProd X Y) (crossZ x y) d).comp (restrictAbs hx hy (ZMod p) d)

lemma lifted_pair (hp : p.Prime) (fx : ∀ t, Module.Free ℤ (HZ X.space t))
    (fy : ∀ t, Module.Free ℤ (HZ Y.space t))
    (x : HZ X.space n) (y : HZ Y.space m)
    (a : Coh p (absPair X.space) i) (b : Coh p (absPair Y.space) j)
    (ν : CrossOp (absPair X.space) (absPair Y.space) (ZMod p) (ZMod p) (ZMod p) i j)
    (hn : RepresentsCross _ _ (zMul p) i j ν) :
    test p (absProd X Y) (crossZ x y) (i+j) (ν a b) =
      test p (absPair X.space) x i a * test p (absPair Y.space) y j b := by
  obtain ⟨u,rfl⟩ := abs_lift hp X fx i a
  obtain ⟨v,rfl⟩ := abs_lift hp Y fy j b
  exact mod_pair (P := absPair X.space) (Q := absPair Y.space) x y u v
    isOpen_empty isOpen_empty ν hn

lemma exterior (hp : p.Prime) (fx : ∀ t, Module.Free ℤ (HZ X.space t))
    (fy : ∀ t, Module.Free ℤ (HZ Y.space t))
    (x : HZ X.space n) (y : HZ Y.space m)
    (a : H X (ZMod p) i) (b : H Y (ZMod p) j) (c : H (smash X Y) (ZMod p) (i+j))
    (hc : Exterior (zMul p) a b c) :
    functional hx hy p x y (i+j) c = gradedEval a x * gradedEval b y := by
  obtain ⟨ν,hn,_⟩ := OrdinaryProducts.crossClasses (absPair X.space) (absPair Y.space)
    (ZMod p) (ZMod p) (ZMod p) (zMul p) i j (.inl ⟨isOpen_empty,isOpen_empty⟩)
  exact (congrArg (test p (absProd X Y) (crossZ x y) (i+j))
    (restrict_cross hx hy ν hn hc)).trans
      ((lifted_pair hp fx fy x y (hPull (fromAbs X) (ZMod p) i a)
        (hPull (fromAbs Y) (ZMod p) j b) ν hn).trans
        (congrArg₂ (· * ·) (test_abs x a) (test_abs y b)))

lemma functional_fat (x : HZ X.space n) (y : HZ Y.space m)
    (a : H (smash X Y) (ZMod p) i) :
    functional hx hy p x y i a =
      test p (fat X Y) (crossZ x y) i (fatEquiv hx hy (ZMod p) i a) := by
  change test p (absProd X Y) (crossZ x y) i
    (hPull (fromProduct X Y) (ZMod p) i (fatEquiv hx hy (ZMod p) i a)) = _
  rw [test_natural]
  exact congrArg (fun z => test p (fat X Y) z i (fatEquiv hx hy (ZMod p) i a))
    (ConcreteCategory.congr_hom ((homF (n+m)).map_id (fat X Y).space) (crossZ x y))

lemma block_pull (x : HZ X.space n) (y : HZ Y.space m)
    (f : BasedMap (smash X Y) W) (u : HZ (kFat X Y).space (n+m))
    (hu : (homF (n+m)).map (forgetK X Y).map u = crossZ x y)
    (v : H W (ZMod p) i) :
    functional hx hy p x y i (pullH f (ZMod p) i v) =
      gradedEval v ((homF (n+m)).map ((collapse X Y).map ≫ (pointed f).map) u) := by
  rw [functional_fat,← hu]
  unfold homF
  rw [← test_natural,fatEquiv_eq,test_natural]
  unfold pullH
  rw [test_natural,test_pt,CategoryTheory.Functor.map_comp]
  rfl

lemma graded_heq (v : H W (ZMod p) i) {x : HZ W.space n} {y : HZ W.space m}
    (e : n = m) (h : HEq x y) : gradedEval v x = gradedEval v y := by
  subst m
  rw [eq_of_heq h]

theorem pairing : ThomShufflePairingSpec.pairing := by
  intro p hp A R r _ U V W hx hy fx fy f hf k l x y z hz
  obtain ⟨_,u,hu,he⟩ := hz
  refine ⟨functional hx hy p x y,?_,fun _ _ a b c hc => exterior hx hy hp fx fy x y a b c hc⟩
  intro d v
  rw [block_pull hx hy x y f u hu v]
  apply graded_heq v (by unfold ThomHomologySpec.deg; omega)
  have e : (collapse U V).map ≫ (pointed f).map =
      @TopCat.ofHom (Spaces.product U V).space W.space _ _
        ⟨fun t => R.mul r 1 t.1 t.2, R.cont r 1⟩ := by
    apply TopCat.ext
    intro t
    exact hf t.1 t.2
  rw [e]
  exact he

end Reduction
end IndexGeometry.TOP05.ThomShufflePairing
