import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeEZ
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsRelativeLaws
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsShuffleLaws
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsCoefficients
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsSmashComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsReducedKunneth
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory P202Specs.SingularChains P202Specs.AlexanderWhitney
open scoped TensorProduct
open private Top03.Products.homologyEquiv from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
universe u v w t
namespace IndexGeometry.TOP05.OrdinaryProducts
open ProductSpec
open RelativeLaws (cup_single pull_single cross_cup front_single coeff_ext rVal_pull rClass_pull)
set_option backward.isDefEq.respectTransparency false

theorem ringLaws : ProductSpec.ringLaws.{u,w} :=
  ⟨Top03.Products.relativeEZ, Top03.Products.relativeExternalProducts,
   Top03.Products.relativeCohomologyKunneth, P202.CupProduct.cochainLaws,
   P202.CupProduct.cohomologyRing, P202.CapProducts.pairing,
   P202.CapProducts.ordinaryBoundary, P202.CapProducts.ordinaryNaturality,
   P202.CapProducts.pairProducts⟩

theorem fieldHomology : ProductSpec.fieldHomology.{u,w} := by
  intro k _ P Q
  obtain ⟨M,T,⟨s⟩,_⟩ := Top03.Products.relativeHomologyKunneth.{u,w} k
  exact ⟨Top03.Products.homologyEquiv k s P Q, s.α_product P Q⟩

theorem comparison : ProductSpec.comparison.{u,w} := by
  intro R _ P Q hP hQ p q a b
  refine ⟨rfl, ?_⟩
  exact Top03.Products.relativeExternalProducts.cohomology_absolute R P Q hP hQ p q a b
    ((P202.CupProduct.naturalCupRing R P202.EilenbergZilber.equivalence).ring _)

theorem natural : ProductSpec.natural.{u,v,w,t} := by
  intro X Y X' Y' f g A B C _ _ _ m p q a b
  apply LinearMap.ext
  intro z
  simp only [pull, cross, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [← LinearMap.comp_apply (aw ℤ X Y (p+q)), ← P202.AlexanderWhitney.naturality]
  simp only [LinearMap.comp_apply]
  apply congrArg (TensorProduct.lift m)
  exact DFunLike.congr_fun (TensorProduct.map_comp a b ((chainMap ℤ ℤ f).f p).hom ((chainMap ℤ ℤ g).f q).hom).symm _

theorem leibniz : ProductSpec.leibniz.{u,v,w,t} := by
  intro X Y A B C _ _ _ m p q a b
  have hl : (TensorProduct.map a b).comp (leftBoundary ℤ X Y p q) =
      TensorProduct.map (d a) b := by
    ext x y
    simp [leftBoundary, d]
    rfl
  have hr : (TensorProduct.map a b).comp (rightBoundary ℤ X Y p q) =
      TensorProduct.map a (d b) := by
    ext x y
    simp [rightBoundary, d]
    rfl
  apply LinearMap.ext
  intro z
  simp only [d, cross, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.add_apply, LinearMap.smul_apply]
  rw [← LinearMap.comp_apply (aw ℤ X Y (p+q)), ← P202.AlexanderWhitney.chain_identity]
  simp only [LinearMap.comp_apply, totalBoundary, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, map_zsmul]
  rw [← LinearMap.comp_apply (TensorProduct.map a b) (leftBoundary ℤ X Y p q), hl,
      ← LinearMap.comp_apply (TensorProduct.map a b) (rightBoundary ℤ X Y p q), hr]
  rfl

theorem cupAssoc : ProductSpec.cupAssoc.{u,w} := by
  intro X A B C D E F _ _ _ _ _ _ ab bc dc ae h p q r a b c
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X (p+(q+r)))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, cup_single, P202.CupProduct.interval_interval,
    Nat.zero_add, Nat.add_zero, h]

theorem cupLeibniz : ProductSpec.cupLeibniz.{u,v,w,t} := by
  intro X A B C _ _ _ m p q a b
  let f := P202Specs.CupProduct.diagonalMap X
  apply LinearMap.ext
  intro z
  have hz := congrArg (fun g : (complex ℤ ℤ X).X (p+q+1) ⟶
      (complex ℤ ℤ (productSpace X X)).X (p+q) => g z)
    ((chainMap ℤ ℤ f).comm (p+q+1) (p+q))
  change boundary ℤ ℤ _ (p+q) (((chainMap ℤ ℤ f).f _).hom z) =
    ((chainMap ℤ ℤ f).f (p+q)).hom (boundary ℤ ℤ X (p+q) z) at hz
  change cross m rfl a b (((chainMap ℤ ℤ f).f (p+q)).hom
    (boundary ℤ ℤ X (p+q) z)) = _
  rw [← hz]
  exact DFunLike.congr_fun (leibniz X X A B C m p q a b) (((chainMap ℤ ℤ f).f _).hom z)

theorem capBoundary : ProductSpec.capBoundary.{u,v,w,t} := by
  intro X A B C _ _ _ m p q a b z
  let μ := (TensorProduct.mk ℤ (Chains ℤ X q) C).flip.comp (m.flip b)
  have he : cup μ (n := p+q+1) (by omega) a (d (X := X) (p := q) LinearMap.id) =
      ((P202Specs.CupProduct.chainBoundary ℤ X q).rTensor C).comp (capPure m (q := q+1) (by omega) a b) := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X (p+q+1))).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, capPure, cup_single]
    rfl
  have hz := cupLeibniz X A (Chains ℤ X q) _ μ p q a LinearMap.id
  rw [he] at hz
  exact DFunLike.congr_fun hz z

variable {X : TopCat.{w}} {A : Type u} {B : Type v} {C : Type t}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def capLinear (m : A →ₗ[ℤ] B →ₗ[ℤ] C) {p q n : ℕ} (h : p+q=n)
    (a : Co X p A) : B →ₗ[ℤ] Co X n (WithCoeff X q C) where
  toFun := capPure m h a
  map_add' := by
    intro b c
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.add_apply, capPure, cup_single,
      LinearMap.comp_apply, LinearMap.flip_apply, map_add]
  map_smul' := by
    intro r b
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.smul_apply, capPure, cup_single,
      LinearMap.comp_apply, LinearMap.flip_apply, map_smul, RingHom.id_apply]

def frontCap (m : A →ₗ[ℤ] B →ₗ[ℤ] C) : CapFamily X A B C := fun {p q n} h => {
  toFun := fun a => TensorProduct.lift (capLinear m h a).flip
  map_add' := by
    intro a a'
    apply TensorProduct.ext'
    intro z b
    change capPure m h (a+a') b z = capPure m h a b z + capPure m h a' b z
    suffices capPure m h (a+a') b = capPure m h a b + capPure m h a' b from
      DFunLike.congr_fun this z
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.add_apply, capPure, cup_single,
      LinearMap.comp_apply, LinearMap.flip_apply, map_add]
  map_smul' := by
    intro r a
    apply TensorProduct.ext'
    intro z b
    change capPure m h (r • a) b z = r • capPure m h a b z
    suffices capPure m h (r • a) b = r • capPure m h a b from DFunLike.congr_fun this z
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.smul_apply, capPure, cup_single,
      LinearMap.comp_apply, LinearMap.flip_apply, map_smul]
}

theorem capChains : ProductSpec.capChains.{u,v,w,t} := by
  intro X A B C _ _ _ m
  refine ⟨frontCap m, ?_, ?_⟩
  · intros
    rfl
  intro p q a z
  induction z using TensorProduct.inductionOn with
  | tmul x b => exact capBoundary X A B C m p q a b x
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add, smul_add]; abel

theorem cupNatural : ProductSpec.cupNatural.{u,v,w,t} := by
  intro X Y f A B C _ _ _ m p q n h a b
  exact RelativeLaws.cup_pull f m h a b

open P202Specs.CupProduct (DiagonalHomotopy chainDiagonal interchange)

variable {p q n : ℕ}

def evaluate (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n) (a : Co X p A) (b : Co X q B) :
    Total ℤ X X n →ₗ[ℤ] C :=
  (TensorProduct.lift m).comp ((TensorProduct.map a b).comp
    (LinearMap.proj (⟨(p,q),h⟩ : Diagonal n)))

lemma evaluate_swap (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (a : Co X p A) (b : Co X q B) (z : Total ℤ X X n) :
    evaluate m h a b (interchange ℤ X n z) =
      (-1 : ℤ)^(p*q) • evaluate m.flip (by omega) b a z := by
  let E := (TensorProduct.lift m).comp (TensorProduct.map a b)
  change E ((-1 : ℤ)^(p*q) • TensorProduct.comm ℤ _ _
    (z ⟨(q,p),by omega⟩)) = _
  rw [map_zsmul]
  congr 1
  change E (TensorProduct.comm ℤ _ _ (z ⟨(q,p),by omega⟩)) =
    (TensorProduct.lift m.flip).comp (TensorProduct.map b a) (z ⟨(q,p),by omega⟩)
  induction z ⟨(q,p),by omega⟩ using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

lemma evaluate_boundary (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (a : Co X p A) (b : Co X q B) (ha : d a = 0) (hb : d b = 0)
    (z : Total ℤ X X (n+1)) : evaluate m h a b (totalBoundary ℤ X X n z) = 0 := by
  let E := (TensorProduct.lift m).comp (TensorProduct.map a b)
  have hl (x : Summand ℤ X X (p+1) q) : E (leftBoundary ℤ X X p q x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      change m (d a x) (b y) = 0
      simp [ha]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  have hr (x : Summand ℤ X X p (q+1)) : E (rightBoundary ℤ X X p q x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      change m (a x) (d b y) = 0
      simp [hb]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  change E (leftBoundary ℤ X X p q (z ⟨(p+1,q),by omega⟩) +
    (-1 : ℤ)^p • rightBoundary ℤ X X p q (z ⟨(p,q+1),by omega⟩)) = 0
  rw [map_add, map_zsmul, hl, hr, smul_zero, add_zero]

lemma evaluate_restrict {Z : TopCat.{w}} (i : Z ⟶ X)
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n) (a : Co X p A) (b : Co X q B)
    (hi : pull i a = 0 ∨ pull i b = 0) (z : Total ℤ Z Z n) :
    evaluate m h a b (totalMap ℤ i i n z) = 0 := by
  change TensorProduct.lift m ((TensorProduct.map a b).comp
    (TensorProduct.map ((chainMap ℤ ℤ i).f p).hom ((chainMap ℤ ℤ i).f q).hom)
      (z ⟨(p,q),h⟩)) = 0
  rw [← TensorProduct.map_comp]
  change TensorProduct.lift m (TensorProduct.map (pull i a) (pull i b) _) = 0
  rcases hi with hi | hi <;> simp [hi]

theorem gradedCup : ProductSpec.gradedCup.{u,v,w,t} := by
  intro X A B C _ _ _ m p q n h a b ha hb
  obtain ⟨H⟩ := P202.CupProduct.diagonalHomotopy.{0,w} ℤ
  constructor
  · intro Z i hi
    apply LinearMap.ext
    intro x
    change evaluate m h a b ((chainDiagonal ℤ X n).comp ((chainMap ℤ ℤ i).f n).hom x) = 0
    rw [← P202.CupProduct.chainDiagonal_natural]
    exact evaluate_restrict i m h a b hi _
  dsimp only
  constructor
  · intro e
    subst e
    apply LinearMap.ext
    intro x
    have he := congrArg (evaluate m h a b) (LinearMap.congr_fun (H.zero X) x)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, evaluate_swap,
      evaluate_boundary m h a b ha hb] at he
    exact he
  · intro k e
    subst e
    refine ⟨(evaluate m h a b).comp (H.hom X k), ?_, ?_⟩
    · intro Z i hi
      apply LinearMap.ext
      intro x
      change evaluate m h a b ((H.hom X k).comp ((chainMap ℤ ℤ i).f k).hom x) = 0
      rw [← H.naturality]
      exact evaluate_restrict i m h a b hi _
    · apply LinearMap.ext
      intro x
      have he := congrArg (evaluate m h a b) (LinearMap.congr_fun (H.succ X k) x)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub,
        map_add, evaluate_swap, evaluate_boundary m h a b ha hb, zero_add] at he
      exact he.symm

open P202Specs.ShuffleModel (castChains shuffleComponent)
variable {Y : TopCat.{w}}

lemma shuffle_tmul (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (x : Chains ℤ X p) (a : A) (y : Chains ℤ Y q) (b : B) :
    shufflePair m h (x ⊗ₜ[ℤ] a) (y ⊗ₜ[ℤ] b) =
    castChains ℤ h (shuffleComponent ℤ X Y p q (x ⊗ₜ[ℤ] y)) ⊗ₜ[ℤ] m a b := rfl

lemma bd_tmul (x : Chains ℤ X (p+1)) (a : A) :
    bd X A p (x ⊗ₜ[ℤ] a) = boundary ℤ ℤ X p x ⊗ₜ[ℤ] a := rfl

theorem shuffleBoundary : ProductSpec.shuffleBoundary.{u,v,w,t} := by
  intro X Y A B C _ _ _ m
  refine ⟨?_, ?_, ?_⟩
  · intro p q x y
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' =>
      simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]
      abel
    | tmul x a =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' =>
        simp only [map_add, hy, hy', smul_add]
        abel
      | tmul y b =>
        rw [shuffle_tmul, bd_tmul, bd_tmul, bd_tmul, shuffle_tmul, shuffle_tmul,
          P202.EilenbergZilber.boundary_shuffle_positive, TensorProduct.add_tmul,
          TensorProduct.smul_tmul']
  · intro p x y
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul x a =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul y b =>
        exact congrArg (fun z : Chains ℤ (productSpace X Y) p => z ⊗ₜ[ℤ] m a b)
          (P202.EilenbergZilber.boundary_shuffle_zero_right ℤ X Y p x y)
  · intro q x y
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul x a =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul y b =>
        exact congrArg (fun z : Chains ℤ (productSpace X Y) q => z ⊗ₜ[ℤ] m a b)
          (P202.EilenbergZilber.boundary_shuffle_zero_left ℤ X Y q x y)

theorem shuffleNatural : ProductSpec.shuffleNatural.{u,v,w,t} := by
  intro X X' Y Y' f g A B C _ _ _ m p q x y
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul x a =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul y b =>
      exact congrArg (fun z : Chains ℤ (productSpace X' Y') (p+q) => z ⊗ₜ[ℤ] m a b)
        (LinearMap.congr_fun (P202.ShuffleChains.component_natural ℤ f g p q) (x ⊗ₜ[ℤ] y))


lemma pull_closed (f : Y ⟶ X) (a : Co X p A) (ha : d a = 0) : d (pull f a) = 0 := by
  rw [RelativeLaws.d_pull, ha]
  rfl

lemma pull_swap (a : Co X p A) (b : Co Y q B) :
    pull (swapMap X Y) (pull (firstProjection Y X) b) = pull (secondProjection X Y) b ∧
    pull (swapMap X Y) (pull (secondProjection Y X) a) = pull (firstProjection X Y) a := by
  constructor
  · apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ (productSpace X Y) q)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, pull_single]
    rfl
  · apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ (productSpace X Y) p)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, pull_single]
    rfl

theorem gradedCross : ProductSpec.gradedCross.{u,v,w,t} := by
  intro X Y A B C _ _ _ m p q n h a b
  refine ⟨cross_cup m h a b, ?_⟩
  intro ha hb
  dsimp only
  rw [cross_cup m, cross_cup m.flip, cupNatural, (pull_swap a b).1, (pull_swap a b).2]
  exact gradedCup _ A B C m p q n h _ _ (pull_closed _ a ha) (pull_closed _ b hb)


theorem capNatural : ProductSpec.capNatural.{u,v,w,t} := RelativeLaws.front_natural

theorem capAssoc : ProductSpec.capAssoc.{u,w} := by
  intro X A B C D E F _ _ _ _ _ _ ab ac dc be he ca cb cd ha hb hd p q r a b z
  suffices cd (Nat.add_assoc p q r) (cup ab rfl a b) =
      (cb (q := r) rfl b).comp (ca rfl a) from DFunLike.congr_fun this z
  apply coeff_ext
  intro s c
  simp only [LinearMap.comp_apply, front_single dc hd, front_single ac ha,
    front_single be hb, cup_single, P202.CupProduct.interval_interval, Nat.zero_add,
    Nat.add_zero, he]

theorem capRelative : ProductSpec.capRelative.{u,v,w,t} := by
  intro X U V i j A B C _ _ _ m p q n h a ha S T
  let c : CapFamily X A B C := frontCap m
  have hc : IsFront m c := by unfold IsFront; intros; rfl
  have hi : IsFront m (frontCap (X := U) m) := by unfold IsFront; intros; rfl
  have hj : IsFront m (frontCap (X := V) m) := by unfold IsFront; intros; rfl
  have hs : S ≤ T.comap (c h a) := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      change c h a (pushChain i B n x) ∈ T
      rw [capNatural i A B C m c _ hc hi p q n h a x, ha, map_zero,
        LinearMap.zero_apply, map_zero]
      exact T.zero_mem
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (capNatural j A B C m c _ hc hj p q n h a x).symm⟩
  exact ⟨S.mapQ T (c h a) hs, fun _ _ => rfl⟩

theorem shuffleRelative : ProductSpec.shuffleRelative.{u,v,w,t} := by
  intro X Y U V i j A B C _ _ _ m p q S T W
  let F : WithCoeff X p A →ₗ[ℤ] WithCoeff Y q B →ₗ[ℤ]
      (WithCoeff (productSpace X Y) (p+q) C ⧸ W) :=
    (LinearMap.llcomp ℤ _ _ _ W.mkQ).comp (shufflePair m rfl)
  have hs : S ≤ F.ker := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    change W.mkQ (shufflePair m rfl (pushChain i A p x) y) = 0
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    apply Submodule.mem_sup_left
    refine ⟨shufflePair m rfl x y, ?_⟩
    rw [shuffleNatural, ShuffleLaws.pushId]
  have ht : T ≤ F.flip.ker := by
    rintro _ ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change W.mkQ (shufflePair m rfl x (pushChain j B q y)) = 0
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    apply Submodule.mem_sup_right
    refine ⟨shufflePair m rfl x y, ?_⟩
    rw [shuffleNatural, ShuffleLaws.pushId]
  exact ⟨F.liftQ₂ S T hs ht, fun _ _ => rfl⟩

theorem cupRelative : ProductSpec.cupRelative.{u,v,w,t} := by
  intro X U V i j A B C _ _ _ m p q n h a b ha hb S
  have hs : S ≤ (cup m h a b).ker := by
    apply sup_le
    · rintro _ ⟨z,rfl⟩
      change pull i (cup m h a b) z = 0
      rw [cupNatural, ha]
      simp [cup, cross, pull]
    · rintro _ ⟨z,rfl⟩
      change pull j (cup m h a b) z = 0
      rw [cupNatural, hb]
      simp [cup, cross, pull]
  exact ⟨S.liftQ (cup m h a b) hs, fun _ => rfl⟩

open HomologicalComplex CategoryTheory.Limits Opposite
open P202Specs.RelativeCupProduct (sumToUnion sumQuotient)
open P202Specs.RelativeSingularChains (ordinary)

lemma oppositeInjective (K : OrdinarySpec.Ch.{w}) [∀ n, Projective (K.X n)]
    (h : ∀ n : ℤ, n < 0 → IsZero (K.X n)) : CochainComplex.IsKInjective K.op := by
  have : CochainComplex.IsStrictlyGE K.op 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => (h n hn).op
  have (n : ℤ) : Injective (K.op.X n) := by
    change Injective (op (K.X n))
    infer_instance
  exact CochainComplex.isKInjective_of_injective K.op 0

lemma projectiveComparison (K L : OrdinarySpec.Ch.{w})
    [∀ n, Projective (K.X n)] [∀ n, Projective (L.X n)]
    (hk : ∀ n : ℤ, n < 0 → IsZero (K.X n))
    (hl : ∀ n : ℤ, n < 0 → IsZero (L.X n))
    (f : K ⟶ L) [QuasiIso f] (D : Type u) [AddCommGroup D] :
    OrdinarySpec.isoOnGroups f D := by
  have := oppositeInjective K hk
  have := oppositeInjective L hl
  let g : L.op ⟶ K.op := (opFunctor (ModuleCat.{w} ℤ) (.down ℤ)).map f.op
  have : QuasiIso g := inferInstance
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff g).mp inferInstance
  let r : L ⟶ K := (unopFunctor (ModuleCat.{w} ℤ) (.up ℤ)).map e.inv.op
  have hkr : Homotopy (f ≫ r) (𝟙 K) := by
    convert e.homotopyInvHomId.unop using 1 <;> (try simp [g,r,he,opFunctor,unopFunctor]) <;> rfl
  have hlr : Homotopy (r ≫ f) (𝟙 L) := by
    convert e.homotopyHomInvId.unop using 1 <;> (try simp [g,r,he,opFunctor,unopFunctor]) <;> rfl
  exact Ordinary.isoOfEquiv (K := K) (L := L) ⟨f,r,hkr,hlr⟩ D

theorem openComparison : ProductSpec.openComparison.{u,w} := by
  intro P hP D _
  let := P202.RelativeCupProduct.sumToUnion_quasiIso ℤ P hP
  let (n : ℤ) := P202.RelativeCupProduct.ordinary_relative_projective ℤ P.unionPair n
  exact projectiveComparison (sumQuotient ℤ P) (ordinary ℤ ℤ P.unionPair)
    (P202.RelativeCupProduct.sumQuotient_negative ℤ P)
    (fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P.unionPair n hn).1)
    (sumToUnion ℤ P) D

open P202Specs.RelativeCupProduct (TwoSubspaces sumProjection sumChains sumInclusion)

theorem sumCoordinates : ProductSpec.sumCoordinates.{w} := by
  intro P n
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  let π := sumProjection ℤ P
  let j := sumInclusion ℤ P
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective ((sumProjection ℤ P).f (n : ℤ))).mp
      inferInstance x
    refine ⟨e.hom y, ?_⟩
    change (sumProjection ℤ P).f (n : ℤ) (e.inv (e.hom y)) = x
    rw [e.hom_inv_id_apply, hy]
  · have hk : (j.f (n : ℤ)).hom.range = (π.f (n : ℤ)).hom.ker :=
      ((ShortComplex.cokernelSequence_exact j).map
        (HomologicalComplex.eval _ _ (n : ℤ))).moduleCat_range_eq_ker
    rw [← P202.RelativeCupProduct.sumInclusion_post_range]
    ext x
    change (π.f (n : ℤ)).hom (e.inv x) = 0 ↔ ∃ y, e.hom (j.f (n : ℤ) y) = x
    rw [← LinearMap.mem_ker, ← hk]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y, (congrArg e.hom hy).trans (e.inv_hom_id_apply x)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y, (e.hom_inv_id_apply _).symm⟩
  · intro z
    let e' := ordinaryNonnegativeIso ℤ ℤ P.space (n+1)
    have he := P202.SingularChains.ordinary_boundary ℤ ℤ P.space n
    have h : e'.inv ≫ (ordinaryComplex ℤ ℤ P.space).d ((n+1 : ℕ) : ℤ) n =
        (complex ℤ ℤ P.space).d (n+1) n ≫ e.inv := by
      rw [← he, Category.assoc, Category.assoc]
      simp [e, e']
    change (e'.inv ≫ π.f ((n+1 : ℕ) : ℤ) ≫ (sumQuotient ℤ P).d _ (n : ℤ)) z =
      ((complex ℤ ℤ P.space).d (n+1) n ≫ e.inv ≫ π.f (n : ℤ)) z
    rw [π.comm, ← Category.assoc]
    erw [h, Category.assoc]

theorem sumCup : ProductSpec.sumCup.{u,v,w,t} := by
  intro P A B C _ _ _ m p q n h a b ha hb
  obtain ⟨hs,hk,_⟩ := sumCoordinates P n
  have hc : (sumCoord P n).ker ≤ (cup m h a b).ker := by
    rw [hk]
    obtain ⟨f,hf⟩ := cupRelative P.leftPair.inclusion P.rightPair.inclusion A B C m p q n h a b ha hb
    intro z hz
    change cup m h a b z = 0
    rw [← hf]
    exact (congrArg f ((Submodule.Quotient.mk_eq_zero (sumChains ℤ P n)).mpr hz)).trans
      (map_zero f)
  refine ⟨(sumCoord P n).liftOfSurjective hs ⟨cup m h a b,hc⟩, ?_, ?_⟩
  · exact LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs hc
  · intro f hf
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := hs x
    exact (DFunLike.congr_fun hf z).trans (LinearMap.equivOfSurjective_apply hs hc).symm

lemma supported_lift (P : TwoSubspaces.{w}) {a : Co P.space p A} {b : Co P.space q B}
    (ha : pull P.leftPair.inclusion a = 0) (hb : pull P.rightPair.inclusion b = 0)
    {z : Co P.space n C} (hz : supported a b z) :
    ∃ c : SumCo P n C, c.comp (sumCoord P n) = z := by
  obtain ⟨hs,hk,_⟩ := sumCoordinates P n
  have hc : (sumCoord P n).ker ≤ z.ker := by
    rw [hk]
    apply sup_le
    · rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun (hz P.leftPair.inclusion (Or.inl ha)) x
    · rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun (hz P.rightPair.inclusion (Or.inr hb)) x
  exact ⟨(sumCoord P n).liftOfSurjective hs ⟨z,hc⟩,
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs hc⟩

lemma sum_ext (P : TwoSubspaces.{w}) (n : ℕ) {c c' : SumCo P n C}
    (h : c.comp (sumCoord P n) = c'.comp (sumCoord P n)) : c = c' := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (sumCoordinates P n).1 x
  exact DFunLike.congr_fun h z

lemma sumD_coord (P : TwoSubspaces.{w}) (n : ℕ) (c : SumCo P n C) :
    (sumD P n c).comp (sumCoord P (n+1)) = d (c.comp (sumCoord P n)) :=
  LinearMap.ext fun z => congrArg c ((sumCoordinates P n).2.2 z)

lemma sum_closed (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (a : Co P.space p A) (b : Co P.space q B) (ha : d a = 0) (hb : d b = 0)
    (c : SumCo P n C) (hc : c.comp (sumCoord P n) = cup m h a b) :
    sumD P n c = 0 := by
  subst h
  apply sum_ext P (p+q+1)
  rw [sumD_coord, hc, cupLeibniz, ha, hb]
  simp [cup, cross, pull]

theorem relativeSwap : ProductSpec.relativeSwap.{u,v,w,t} := by
  intro P A B C _ _ _ m p q n h a b hi hj ha hb
  obtain ⟨c,hc,_⟩ := sumCup P A B C m p q n h a b hi hj
  obtain ⟨hs,hzero,hpos⟩ := gradedCup P.space A B C m p q n h a b ha hb
  have e : q+p=n := by omega
  have hs' : supported a b (cup m.flip e b a) := by
    intro Z i hZ
    exact (gradedCup P.space B A C m.flip q p n e b a hb ha).1 i hZ.symm
  obtain ⟨c',hc'⟩ := supported_lift P hi hj hs'
  refine ⟨c,c',hc,hc',sum_closed P m h a b ha hb c hc,
    sum_closed P m.flip e b a hb ha c' hc', ?_, ?_⟩
  · intro hn
    apply sum_ext P n
    rw [LinearMap.sub_comp, LinearMap.smul_comp, hc, hc', LinearMap.zero_comp]
    exact hzero hn
  · intro k hk
    obtain ⟨z,hz,hd⟩ := hpos k hk
    obtain ⟨t,ht⟩ := supported_lift P hi hj hz
    subst hk
    refine ⟨t, sum_ext P (k+1) ?_⟩
    rw [sumD_coord, ht, LinearMap.sub_comp, LinearMap.smul_comp, hc, hc']
    exact hd


open P202Specs.RelativeSingularChains (Pair projection inclusion)
open P202.RelativeCupProduct (cycleOfElement iCycles_cycleOfElement)
set_option backward.defeqAttrib.useBackward true

lemma rel_restrict (P : Pair.{w}) (a : (RC P A).X (n : ℤ)) :
    pull P.inclusion (relVal P A n a) = 0 := by
  apply LinearMap.ext
  intro x
  have hr : ((chainMap ℤ ℤ P.inclusion).f n).hom x ∈
      (((inclusion OrdinarySpec.sing P).f (n : ℤ)) ≫
       (ordinaryNonnegativeIso ℤ ℤ P.space n).hom).hom.range := by
    rw [P202.RelativeCupProduct.ordinary_inclusion_post_range]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hr
  change (show (Chains.integralChains P).X (n : ℤ) →ₗ[ℤ] A from a)
    (relCoord P n (((chainMap ℤ ℤ P.inclusion).f n).hom x)) = 0
  rw [← hy]
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  let j := inclusion OrdinarySpec.sing P
  have hz : relCoord P n (e.hom (j.f (n : ℤ) y)) = 0 := by
    change (cokernel.π j).f (n : ℤ) (e.inv (e.hom (j.f (n : ℤ) y))) = 0
    rw [e.hom_inv_id_apply]
    exact congrArg (fun g => g.f (n : ℤ) y) (cokernel.condition j)
  exact (congrArg (show (Chains.integralChains P).X (n : ℤ) →ₗ[ℤ] A from a) hz).trans
    (map_zero _)

lemma rel_d (P : Pair.{w}) (a : (RC P A).X (n : ℤ)) :
    relVal P A (n+1) ((RC P A).d (n : ℤ) ((n+1 : ℕ) : ℤ) a) = d (relVal P A n a) := by
  apply LinearMap.ext
  intro z
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  let e' := ordinaryNonnegativeIso ℤ ℤ P.space (n+1)
  let π := projection OrdinarySpec.sing P
  have he := P202.SingularChains.ordinary_boundary ℤ ℤ P.space n
  have h : e'.inv ≫ (ordinaryComplex ℤ ℤ P.space).d ((n+1 : ℕ) : ℤ) n =
      (complex ℤ ℤ P.space).d (n+1) n ≫ e.inv := by
    rw [← he, Category.assoc, Category.assoc]
    simp [e, e']
  apply congrArg (show (Chains.integralChains P).X (n : ℤ) →ₗ[ℤ] A from a)
  change (e'.inv ≫ π.f ((n+1 : ℕ) : ℤ) ≫ (Chains.integralChains P).d _ (n : ℤ)) z =
    ((complex ℤ ℤ P.space).d (n+1) n ≫ e.inv ≫ π.f (n : ℤ)) z
  rw [π.comm, ← Category.assoc]
  erw [h, Category.assoc]

lemma sVal_inj (P : TwoSubspaces.{w}) (C : Type t) [AddCommGroup C] (n : ℕ) :
    Function.Injective (sVal P C n) := by
  intro a b h
  apply (ModuleCat.mono_iff_injective ((SC P C).iCycles (n : ℤ))).mp inferInstance
  exact sum_ext P n (C := C) h

lemma cupCycle_exists (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (RC P.rightPair B).cycles (q : ℤ)) :
    ∃ c : (SC P C).cycles ((p+q : ℕ) : ℤ),
      sVal P C (p+q) c = cup m rfl (rVal P.leftPair A p a) (rVal P.rightPair B q b) := by
  obtain ⟨c,_,hc,_,hz,_⟩ := relativeSwap P A B C m p q (p+q) rfl
    (rVal P.leftPair A p a) (rVal P.rightPair B q b)
    (rel_restrict _ _) (rel_restrict _ _) (RelativeLaws.closed _ a) (RelativeLaws.closed _ b)
  refine ⟨cycleOfElement ℤ (SC P C) (p+q) c hz, ?_⟩
  unfold sVal
  rw [LinearMap.comp_apply]
  change ((sumCoord P (p+q)).lcomp ℤ C)
    ((SC P C).iCycles _ (cycleOfElement ℤ _ _ c hz)) = _
  rw [iCycles_cycleOfElement]
  exact hc

def cupZ (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (RC P.rightPair B).cycles (q : ℤ)) :=
  (cupCycle_exists P m a b).choose

lemma cupZ_val (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (RC P.rightPair B).cycles (q : ℤ)) :
    sVal P C (p+q) (cupZ P m a b) =
      cup m rfl (rVal P.leftPair A p a) (rVal P.rightPair B q b) :=
  (cupCycle_exists P m a b).choose_spec

lemma bilin_ext {R : Type} [CommRing R] {M : ModuleCat.{u} R} {N : ModuleCat.{v} R}
    {L : ModuleCat.{t} R} {f g : Bilin R M N L}
    (h : ∀ a b, f a b = g a b) : f = g :=
  LinearMap.ext fun a => LinearMap.ext fun b => h a b

set_option maxHeartbeats 600000 in
def cupCycles (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) :
    Bilin ℤ ((RC P.leftPair A).cycles (p : ℤ)) ((RC P.rightPair B).cycles (q : ℤ))
      ((SC P C).cycles ((p+q : ℕ) : ℤ)) := by
  refine LinearMap.mk₂ ℤ (cupZ (p := p) (q := q) P m)
    ?_ ?_ ?_ ?_ <;> intros <;> apply sVal_inj P C (p+q) <;>
    simp only [map_add, map_smul, cupZ_val] <;>
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ P.space (p+q))).ext <;>
    intro s <;>
    simp only [Finsupp.coe_basisSingleOne, LinearMap.add_apply, LinearMap.smul_apply,
      cup_single, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

lemma cupCycles_val (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (RC P.rightPair B).cycles (q : ℤ)) :
    sVal P C (p+q) (cupCycles P m p q a b) =
      cup m rfl (rVal P.leftPair A p a) (rVal P.rightPair B q b) :=
  (cupCycle_exists P m a b).choose_spec

lemma zero_rep (P : Pair.{w}) (a : (RC P A).cycles 0)
    (ha : rClass P A 0 a = 0) : a = 0 := by
  obtain ⟨x,hx⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    ((RC P A).sc 0) a).mp ha
  have hp : ((ComplexShape.down ℤ).symm).prev 0 = -1 :=
    ((ComplexShape.down ℤ).symm).prev_eq' (by simp)
  have hz := (P202.CohomologyPairs.negative ℤ A).2 P
    (((ComplexShape.down ℤ).symm).prev 0) (by rw [hp]; omega)
  have : Subsingleton (((RC P A).sc 0).X₁) := ModuleCat.subsingleton_of_isZero hz.1
  rw [show x = 0 from Subsingleton.elim _ _, map_zero] at hx
  apply (ModuleCat.mono_iff_injective ((RC P A).iCycles 0)).mp inferInstance
  exact hx.symm.trans (((RC P A).iCycles 0).hom.map_zero).symm

lemma zero_primitive (P : Pair.{w}) (a : (RC P A).cycles ((n+1 : ℕ) : ℤ))
    (ha : rClass P A (n+1) a = 0) :
    ∃ c : Co P.space n A, pull P.inclusion c = 0 ∧ rVal P A (n+1) a = d c := by
  have h := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    ((RC P A).sc ((n+1 : ℕ) : ℤ)) a).mp ha
  have hp : ((ComplexShape.down ℤ).symm).prev ((n+1 : ℕ) : ℤ) = (n : ℤ) :=
    ((ComplexShape.down ℤ).symm).prev_eq' (by simp)
  change ∃ x : (RC P A).X (((ComplexShape.down ℤ).symm).prev ((n+1 : ℕ) : ℤ)),
    (RC P A).d _ ((n+1 : ℕ) : ℤ) x = (RC P A).iCycles _ a at h
  erw [hp] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨relVal P A n c, rel_restrict P c,
    (congrArg (relVal P A (n+1)) hc.symm).trans (rel_d P c)⟩

def shiftCo {l : ℕ} (e : n=l) (a : Co X n A) : Co X l A := e ▸ a

lemma primitive_zero (P : TwoSubspaces.{w}) {l : ℕ} (e : l=n+1)
    (z : (SC P C).cycles (l : ℤ)) (u : SumCo P n C)
    (hu : shiftCo e (sVal P C l z) = d (u.comp (sumCoord P n))) :
    sClass P C l z = 0 := by
  subst l
  apply (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    ((SC P C).sc ((n+1 : ℕ) : ℤ)) z).mpr
  have hp : ((ComplexShape.down ℤ).symm).prev ((n+1 : ℕ) : ℤ) = (n : ℤ) :=
    ((ComplexShape.down ℤ).symm).prev_eq' (by simp)
  change ∃ x : (SC P C).X (((ComplexShape.down ℤ).symm).prev ((n+1 : ℕ) : ℤ)),
    (SC P C).d _ ((n+1 : ℕ) : ℤ) x = (SC P C).iCycles _ z
  rw [hp]
  refine ⟨u, sum_ext P (n+1) (C := C) ?_⟩
  exact (sumD_coord P n u).trans hu.symm

lemma shift_cup (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : p+q=n)
    (a : Co X p A) (b : Co X q B) :
    shiftCo e (cup m rfl a b) = cup m e a b := by subst n; rfl

lemma cup_left_zero (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (RC P.rightPair B).cycles (q : ℤ))
    (ha : rClass P.leftPair A p a = 0) :
    sClass P C (p+q) (cupCycles P m p q a b) = 0 := by
  cases p with
  | zero => rw [zero_rep P.leftPair a ha, map_zero, LinearMap.zero_apply, map_zero]
  | succ p =>
    obtain ⟨x,hx,hax⟩ := zero_primitive P.leftPair a ha
    obtain ⟨u,hu,_⟩ := sumCup P A B C m p q _ rfl x (rVal P.rightPair B q b)
      hx (rel_restrict _ _)
    apply primitive_zero P (n := p+q) (by omega) _ u
    rw [cupCycles_val, hax, shift_cup, hu, cupLeibniz, RelativeLaws.closed]
    simp [cup, cross, pull]

lemma cup_right_zero (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (RC P.rightPair B).cycles (q : ℤ))
    (hb : rClass P.rightPair B q b = 0) :
    sClass P C (p+q) (cupCycles P m p q a b) = 0 := by
  cases q with
  | zero => rw [zero_rep P.rightPair b hb, map_zero, map_zero]
  | succ q =>
    obtain ⟨y,hy,hby⟩ := zero_primitive P.rightPair b hb
    obtain ⟨u,hu,_⟩ := sumCup P A B C m p q _ rfl (rVal P.leftPair A p a) y
      (rel_restrict _ _) hy
    apply primitive_zero P (n := p+q) (by omega) _ ((-1 : ℤ)^p • u)
    have hd (x : Co P.space (p+q) C) : d ((-1 : ℤ)^p • x) = (-1 : ℤ)^p • d x := rfl
    rw [cupCycles_val, hby, shift_cup, LinearMap.smul_comp, hu, hd, cupLeibniz,
      RelativeLaws.closed, smul_add, smul_smul, ← mul_pow]
    simp [cup, cross, pull]
def sumClassProduct (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) :
    Bilin ℤ ((RC P.leftPair A).homology (p : ℤ)) ((RC P.rightPair B).homology (q : ℤ))
      ((SC P C).homology ((p+q : ℕ) : ℤ)) :=
  P202.CupProduct.descendBilinear (rClass P.leftPair A p) (rClass P.rightPair B q)
    (RelativeLaws.reps _ _ _) (RelativeLaws.reps _ _ _)
    ((LinearMap.llcomp ℤ _ _ _ (sClass P C (p+q))).comp (cupCycles P m p q))
    (fun a ha => LinearMap.ext fun b => cup_left_zero P m a b ha)
    (fun a b hb => cup_right_zero P m a b hb)

lemma sumClassProduct_apply (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (RC P.rightPair B).cycles (q : ℤ)) :
    sumClassProduct P m p q (rClass P.leftPair A p a) (rClass P.rightPair B q b) =
      sClass P C (p+q) (cupCycles P m p q a b) := by
  unfold sumClassProduct
  rw [P202.CupProduct.descendBilinear_apply]
  rfl

lemma toSum_iso (P : TwoSubspaces.{w}) (C : Type t) [AddCommGroup C] (n : ℕ)
    (h : P.IsOpen ∨ IsIso (toSum P C n)) : IsIso (toSum P C n) := by
  rcases h with h|h
  · have := (openComparison P h C).2
    unfold toSum
    infer_instance
  · exact h

theorem cupClasses : ProductSpec.cupClasses.{u,v,w,t} := by
  intro P A B C _ _ _ m p q h
  have := toSum_iso P C (p+q) h
  let e := asIso (toSum P C (p+q))
  let μ : CupOp P A B C p q :=
    (LinearMap.llcomp ℤ _ _ _ e.inv.hom).comp (sumClassProduct P m p q)
  have hm : RepresentsCup P m p q μ := by
    intro a b
    refine ⟨cupCycles P m p q a b, cupCycles_val P m a b, ?_⟩
    change e.hom (e.inv (sumClassProduct P m p q _ _)) = _
    rw [e.inv_hom_id_apply, sumClassProduct_apply]
  refine ⟨μ,hm,?_⟩
  intro ν hn
  apply bilin_ext
  intro x y
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P.leftPair A p x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps P.rightPair B q y
  obtain ⟨z,hz,ez⟩ := hn a b
  obtain ⟨z',hz',ez'⟩ := hm a b
  apply (ModuleCat.mono_iff_injective (toSum P C (p+q))).mp inferInstance
  exact ez.trans ((congrArg (sClass P C (p+q)) (sVal_inj P C _ (hz.trans hz'.symm))).trans ez'.symm)
open Top03.Products.Expected (productSubspaces fstPairMap sndPairMap productPairMap)
open P202Specs.RelativeSingularChains (relativeMap projection_map)

def preBilin {R : Type} [CommRing R] {M M' : ModuleCat.{u} R} {N N' : ModuleCat.{v} R}
    {L : ModuleCat.{t} R} (μ : Bilin R M N L) (f : M' →ₗ[R] M) (g : N' →ₗ[R] N) :
    Bilin R M' N' L := (μ.comp f).compl₂ g

def projectCup (P Q : Pair.{w}) (μ : CupOp (productSubspaces P Q) A B C p q) :
    CrossOp P Q A B C p q :=
  preBilin μ (hPull (fstPairMap P Q) A p) (hPull (sndPairMap P Q) B q)

lemma projectCup_rep (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (μ : CupOp (productSubspaces P Q) A B C p q)
    (hμ : RepresentsCup (productSubspaces P Q) m p q μ) :
    RepresentsCross P Q m p q (projectCup P Q μ) := by
  intro a b
  obtain ⟨z,hz,he⟩ := hμ (cyclesMap (relPull (fstPairMap P Q) A) _ a)
    (cyclesMap (relPull (sndPairMap P Q) B) _ b)
  refine ⟨z,?_,?_⟩
  · rw [hz, rVal_pull, rVal_pull, cross_cup]
    rfl
  · change toSum _ _ _ (μ (hPull (fstPairMap P Q) A p (rClass P A p a))
      (hPull (sndPairMap P Q) B q (rClass Q B q b))) = _
    rw [rClass_pull, rClass_pull]
    exact he

theorem crossClasses : ProductSpec.crossClasses.{u,v,w,t} := by
  intro P Q A B C _ _ _ m p q h
  have h' : (productSubspaces P Q).IsOpen ∨ IsIso (toSum (productSubspaces P Q) C (p+q)) :=
    h.imp_left fun e => ⟨e.1.preimage continuous_fst, e.2.preimage continuous_snd⟩
  have := toSum_iso _ _ _ h'
  obtain ⟨μ,hμ,_⟩ := cupClasses (productSubspaces P Q) A B C m p q h'
  have hm := projectCup_rep P Q m μ hμ
  refine ⟨projectCup P Q μ,hm,?_⟩
  intro ν hn
  apply bilin_ext
  intro x y
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P A p x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps Q B q y
  obtain ⟨z,hz,ez⟩ := hn a b
  obtain ⟨z',hz',ez'⟩ := hm a b
  apply (ModuleCat.mono_iff_injective (toSum (productSubspaces P Q) C (p+q))).mp inferInstance
  exact ez.trans ((congrArg (sClass _ C (p+q)) (sVal_inj _ C _ (hz.trans hz'.symm))).trans ez'.symm)
open P202.RelativeCupProduct (sumChainMap sumProjection_map sumChainMap_union)

abbrev sumPull {P Q : TwoSubspaces.{w}} (f : P.Map Q) (C : Type t) [AddCommGroup C] :=
  (OrdinarySpec.contra C).map (sumChainMap ℤ f).op

lemma sVal_pull {P Q : TwoSubspaces.{w}} (f : P.Map Q)
    (a : (SC Q C).cycles (n : ℤ)) :
    sVal P C n (cyclesMap (sumPull f C) (n : ℤ) a) = pull f.map (sVal Q C n a) := by
  have he := congrArg (fun k => k a) (cyclesMap_i (sumPull f C) (n : ℤ))
  change (SC P C).iCycles (n : ℤ) (cyclesMap (sumPull f C) (n : ℤ) a) =
    (sumPull f C).f (n : ℤ) ((SC Q C).iCycles (n : ℤ) a) at he
  change ((sumCoord P n).lcomp ℤ C) ((SC P C).iCycles _ _) = _
  rw [he]
  apply LinearMap.ext
  intro x
  apply congrArg (show SumCo Q n C from (SC Q C).iCycles _ a)
  have h := congrArg (fun k => k.f (n : ℤ)) (sumProjection_map ℤ f)
  simp only [comp_f] at h
  change ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫
    (sumProjection ℤ P).f (n : ℤ) ≫ (sumChainMap ℤ f).f (n : ℤ)) x =
    ((chainMap ℤ ℤ f.map).f n ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space n).inv ≫
      (sumProjection ℤ Q).f (n : ℤ)) x
  rw [h, ← Category.assoc]
  erw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural, Category.assoc]

lemma toSum_pull {P Q : TwoSubspaces.{w}} (f : P.Map Q)
    (x : (RC Q.unionPair C).homology (n : ℤ)) :
    toSum P C n (hPull f.unionMap C n x) =
      homologyMap (sumPull f C) (n : ℤ) (toSum Q C n x) := by
  have h : homologyMap (relPull f.unionMap C) (n : ℤ) ≫ toSum P C n =
      toSum Q C n ≫ homologyMap (sumPull f C) (n : ℤ) := by
    unfold relPull toSum sumPull
    rw [← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
        ← op_comp, ← op_comp, sumChainMap_union]
  exact congrArg (fun k => k x) h

lemma class_natural {P Q : TwoSubspaces.{w}} (f : P.Map Q)
    (h : P.IsOpen ∨ IsIso (toSum P C n))
    {x : (RC Q.unionPair C).homology (n : ℤ)} {y : (RC P.unionPair C).homology (n : ℤ)}
    {a : (SC Q C).cycles (n : ℤ)} {b : (SC P C).cycles (n : ℤ)}
    (hx : toSum Q C n x = sClass Q C n a) (hy : toSum P C n y = sClass P C n b)
    (hv : pull f.map (sVal Q C n a) = sVal P C n b) : hPull f.unionMap C n x = y := by
  have := toSum_iso P C n h
  apply (ModuleCat.mono_iff_injective (toSum P C n)).mp inferInstance
  rw [toSum_pull, hx, hy]
  have he := congrArg (fun k => k a) (homologyπ_naturality (sumPull f C) (n : ℤ))
  refine he.trans (congrArg (sClass P C n) ?_)
  exact sVal_inj P C n ((sVal_pull f a).trans hv)

theorem cupClassNatural : ProductSpec.cupClassNatural.{u,v,w,t} := by
  intro P Q f A B C _ _ _ m p q μ ν h hm hn x y
  obtain ⟨a,rfl⟩ := RelativeLaws.reps Q.leftPair A p x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps Q.rightPair B q y
  rw [rClass_pull, rClass_pull]
  obtain ⟨z,hz,ez⟩ := hn a b
  obtain ⟨z',hz',ez'⟩ := hm (cyclesMap (relPull f.leftMap A) _ a)
    (cyclesMap (relPull f.rightMap B) _ b)
  apply class_natural f h ez ez'
  rw [hz, hz', rVal_pull, rVal_pull, cupNatural]
  rfl

theorem crossClassNatural : ProductSpec.crossClassNatural.{u,v,w,t} := by
  intro P P' Q Q' f g A B C _ _ _ m p q μ ν h hm hn x y
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P' A p x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps Q' B q y
  rw [rClass_pull, rClass_pull]
  obtain ⟨z,hz,ez⟩ := hn a b
  obtain ⟨z',hz',ez'⟩ := hm (cyclesMap (relPull f A) _ a) (cyclesMap (relPull g B) _ b)
  have h' : (productSubspaces P Q).IsOpen ∨ IsIso (toSum (productSubspaces P Q) C (p+q)) :=
    h.imp_left fun e => ⟨e.1.preimage continuous_fst, e.2.preimage continuous_snd⟩
  apply class_natural (productPairMap f g) h' ez ez'
  rw [hz, hz', rVal_pull, rVal_pull]
  exact natural f.map g.map A B C m p q _ _


lemma flip_condition (P : TwoSubspaces.{w}) :
    sumInclusion ℤ (flipPair P) ≫ sumProjection ℤ P = 0 := by
  have h := cokernel.condition (sumInclusion ℤ P)
  have hl := congrArg (fun k => biprod.inl ≫ k) h
  have hr := congrArg (fun k => biprod.inr ≫ k) h
  simp only [sumInclusion, biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero] at hl hr
  apply biprod.hom_ext' <;>
    simp only [sumInclusion, biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero]
  · exact hr
  · exact hl

def flipSum (P : TwoSubspaces.{w}) : sumQuotient ℤ (flipPair P) ⟶ sumQuotient ℤ P :=
  cokernel.desc _ (sumProjection ℤ P) (flip_condition P)

def reverseMap {P Q : TwoSubspaces.{w}} (f : P.Map (flipPair Q)) :
    sumQuotient ℤ P ⟶ sumQuotient ℤ Q := sumChainMap ℤ f ≫ flipSum Q

lemma reverseMap_proj {P Q : TwoSubspaces.{w}} (f : P.Map (flipPair Q)) :
    sumProjection ℤ P ≫ reverseMap f =
      OrdinarySpec.sing.map f.map ≫ sumProjection ℤ Q := by
  rw [reverseMap, ← Category.assoc, sumProjection_map, Category.assoc]
  simp only [flipSum, sumProjection, cokernel.π_desc]

lemma reverseMap_union {P Q : TwoSubspaces.{w}} (f : P.Map (flipPair Q)) :
    reverseMap f ≫ sumToUnion ℤ Q =
      sumToUnion ℤ P ≫ relativeMap OrdinarySpec.sing (revUnion f) := by
  apply (cancel_epi (sumProjection ℤ P)).mp
  rw [← Category.assoc, reverseMap_proj, Category.assoc, ← Category.assoc (sumProjection ℤ P)]
  simp only [sumProjection, sumToUnion, cokernel.π_desc]
  exact (projection_map OrdinarySpec.sing (revUnion f)).symm

abbrev reversePull {P Q : TwoSubspaces.{w}} (f : P.Map (flipPair Q)) (C : Type t)
    [AddCommGroup C] := (OrdinarySpec.contra C).map (reverseMap f).op
lemma sVal_reverse {P Q : TwoSubspaces.{w}} (f : P.Map (flipPair Q))
    (a : (SC Q C).cycles (n : ℤ)) :
    sVal P C n (cyclesMap (reversePull f C) (n : ℤ) a) = pull f.map (sVal Q C n a) := by
  have he := congrArg (fun k => k a) (cyclesMap_i (reversePull f C) (n : ℤ))
  change (SC P C).iCycles (n : ℤ) (cyclesMap (reversePull f C) (n : ℤ) a) =
    (reversePull f C).f (n : ℤ) ((SC Q C).iCycles (n : ℤ) a) at he
  change ((sumCoord P n).lcomp ℤ C) ((SC P C).iCycles _ _) = _
  rw [he]
  apply LinearMap.ext
  intro x
  apply congrArg (show SumCo Q n C from (SC Q C).iCycles _ a)
  have h := congrArg (fun k => k.f (n : ℤ)) (reverseMap_proj f)
  simp only [comp_f] at h
  change ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫
    (sumProjection ℤ P).f (n : ℤ) ≫ (reverseMap f).f (n : ℤ)) x =
    ((chainMap ℤ ℤ f.map).f n ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space n).inv ≫
      (sumProjection ℤ Q).f (n : ℤ)) x
  rw [h, ← Category.assoc]
  erw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural, Category.assoc]

lemma toSum_reverse {P Q : TwoSubspaces.{w}} (f : P.Map (flipPair Q))
    (x : (RC Q.unionPair C).homology (n : ℤ)) :
    toSum P C n (hPull (revUnion f) C n x) =
      homologyMap (reversePull f C) (n : ℤ) (toSum Q C n x) := by
  have h : homologyMap (relPull (revUnion f) C) (n : ℤ) ≫ toSum P C n =
      toSum Q C n ≫ homologyMap (reversePull f C) (n : ℤ) := by
    unfold relPull toSum reversePull
    rw [← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
        ← op_comp, ← op_comp, reverseMap_union]
  exact congrArg (fun k => k x) h

lemma reverse_class {P Q : TwoSubspaces.{w}} (f : P.Map (flipPair Q)) {k : ℕ} (e : k=n)
    {x : (RC Q.unionPair C).homology (k : ℤ)} {a : (SC Q C).cycles (k : ℤ)}
    (hx : toSum Q C k x = sClass Q C k a) :
    ∃ b : (SC P C).cycles (n : ℤ),
      toSum P C n (hPull (revUnion f) C n (regrade e x)) = sClass P C n b ∧
      sVal P C n b = pull f.map (shiftCo e (sVal Q C k a)) := by
  subst k
  refine ⟨cyclesMap (reversePull f C) _ a, ?_, sVal_reverse f a⟩
  unfold regrade
  rw [toSum_reverse, hx]
  exact congrArg (fun k => k a) (homologyπ_naturality (reversePull f C) (n : ℤ))

def trivialRel (P : TwoSubspaces.{w}) (a : Co P.space p A) (b : Co P.space q B)
    (z : Co P.space n C) : Prop :=
  (n = 0 → z = 0) ∧ ∀ (k : ℕ) (e : n = k+1), ∃ c : Co P.space k C,
    supported a b c ∧ d c = (e ▸ z)

lemma trivialRel_zero (P : TwoSubspaces.{w}) {a : Co P.space p A} {b : Co P.space q B}
    (ha : pull P.leftPair.inclusion a = 0) (hb : pull P.rightPair.inclusion b = 0)
    (z : (SC P C).cycles (n : ℤ)) (hz : trivialRel P a b (sVal P C n z)) :
    sClass P C n z = 0 := by
  cases n with
  | zero =>
    have : z = 0 := sVal_inj P C 0 ((hz.1 rfl).trans (map_zero _).symm)
    rw [this, map_zero]
  | succ k =>
    obtain ⟨u,hu,he⟩ := hz.2 k rfl
    obtain ⟨c,hc⟩ := supported_lift P ha hb hu
    apply primitive_zero P (n := k) rfl z c
    rw [hc]
    exact he.symm

lemma signed_eq (P : TwoSubspaces.{w}) {a : Co P.space p A} {b : Co P.space q B}
    (ha : pull P.leftPair.inclusion a = 0) (hb : pull P.rightPair.inclusion b = 0)
    (h : P.IsOpen ∨ IsIso (toSum P C n))
    {x y : (RC P.unionPair C).homology (n : ℤ)}
    {z w : (SC P C).cycles (n : ℤ)}
    (hx : toSum P C n x = sClass P C n z) (hy : toSum P C n y = sClass P C n w)
    (hd : trivialRel P a b (sVal P C n z - (-1 : ℤ)^(p*q) • sVal P C n w)) :
    x = (-1 : ℤ)^(p*q) • y := by
  have := toSum_iso P C n h
  have he := trivialRel_zero P ha hb (z - (-1 : ℤ)^(p*q) • w) (by rw [map_sub, map_zsmul]; exact hd)
  rw [map_sub, map_zsmul] at he
  apply (ModuleCat.mono_iff_injective (toSum P C n)).mp inferInstance
  rw [map_zsmul, hx, hy]
  exact sub_eq_zero.mp he

lemma pull_id (a : Co X n A) : pull (𝟙 X) a = a := by
  unfold pull
  rw [P202.SingularChains.chainMap_id]
  rfl

theorem cupClassSwap : ProductSpec.cupClassSwap.{u,v,w,t} := by
  intro P A B C _ _ _ m p q μ ν h hm hn x y
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P.leftPair A p x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps P.rightPair B q y
  obtain ⟨z,hz,ez⟩ := hm a b
  obtain ⟨w,hw,ew⟩ := hn b a
  let f : P.Map (flipPair (flipPair P)) := ⟨𝟙 P.space, fun _ h => h, fun _ h => h⟩
  obtain ⟨r,er,hr⟩ := reverse_class (Q := flipPair P) f (Nat.add_comm q p) ew
  have ha : pull P.leftPair.inclusion (rVal P.leftPair A p a) = 0 := rel_restrict _ _
  have hb : pull P.rightPair.inclusion (rVal P.rightPair B q b) = 0 := rel_restrict _ _
  apply signed_eq P ha hb h ez er
  rw [hz, hr, hw, shift_cup]
  change trivialRel P _ _ (_ - _ • pull (𝟙 P.space) _)
  rw [pull_id]
  exact (gradedCup P.space A B C m p q _ rfl _ _ (RelativeLaws.closed P.leftPair a)
    (RelativeLaws.closed P.rightPair b)).2

lemma shift_cross (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : p+q=n)
    (a : Co X p A) (b : Co Y q B) :
    shiftCo e (cross m rfl a b) = cross m e a b := by subst n; rfl

theorem crossClassSwap : ProductSpec.crossClassSwap.{u,v,w,t} := by
  intro P Q A B C _ _ _ m p q μ ν h hm hn x y
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P A p x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps Q B q y
  obtain ⟨z,hz,ez⟩ := hm a b
  obtain ⟨w,hw,ew⟩ := hn b a
  obtain ⟨r,er,hr⟩ := reverse_class (swapProduct P Q) (Nat.add_comm q p) ew
  have h' : (productSubspaces P Q).IsOpen ∨ IsIso (toSum (productSubspaces P Q) C (p+q)) :=
    h.imp_left fun e => ⟨e.1.preimage continuous_fst, e.2.preimage continuous_snd⟩
  have ha : pull (productSubspaces P Q).leftPair.inclusion
      (pull (fstPairMap P Q).map (rVal P A p a)) = 0 := by
    rw [← rVal_pull]
    exact rel_restrict _ _
  have hb : pull (productSubspaces P Q).rightPair.inclusion
      (pull (sndPairMap P Q).map (rVal Q B q b)) = 0 := by
    rw [← rVal_pull]
    exact rel_restrict _ _
  apply signed_eq (productSubspaces P Q) ha hb h' ez er
  rw [hz, hr, hw, shift_cross]
  exact ((gradedCross P.space Q.space A B C m p q _ rfl _ _).2 (RelativeLaws.closed P a)
    (RelativeLaws.closed Q b)).2

lemma intCup_eq (a : Co X p ℤ) (b : Co X q ℤ) :
    cup intPairing rfl a b = JointGeometry.Homology.Specs.cochainCup ℤ X p q a b := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X (p+q))).ext
  intro s
  rw [Finsupp.coe_basisSingleOne, cup_single]
  change _ = P202Specs.CupProduct.cup ℤ X p q a b (Finsupp.single s 1)
  rw [P202.CupProduct.cup_single]
  simp [intPairing]

theorem integralCupComparison : ProductSpec.integralCupComparison.{w} := by
  intro P h p q μ hm x y
  let D := P202.RelativeCupProduct.cupProductOfComparison ℤ
    P202.RelativeCupProduct.comparison
  have hi := toSum_iso P ℤ (p+q) (.inl h)
  have he : μ x y = JointGeometry.Homology.Specs.relativeCup ℤ P h p q (x ⊗ₜ[ℤ] y) := by
    obtain ⟨a,rfl⟩ := RelativeLaws.reps P.leftPair ℤ p x
    obtain ⟨b,rfl⟩ := RelativeLaws.reps P.rightPair ℤ q y
    obtain ⟨z,hz,ez⟩ := hm a b
    obtain ⟨w,hw,ew⟩ := D.represents P h p q a b
    have hzw : z = w := by
      apply sVal_inj P ℤ (p+q)
      rw [hz, intCup_eq]
      exact hw.symm
    apply (ModuleCat.mono_iff_injective (toSum P ℤ (p+q))).mp inferInstance
    exact ez.trans ((congrArg (sClass P ℤ (p+q)) hzw).trans ew.symm)
  refine ⟨he, ?_⟩
  rw [he]
  exact D.absolute P h p q x y
    ((P202.CupProduct.naturalCupRing ℤ P202.EilenbergZilber.equivalence).ring P.space)

theorem integralCrossComparison : ProductSpec.integralCrossComparison.{w} := by
  intro P Q hP hQ p q μ hm x y
  have h : (productSubspaces P Q).IsOpen :=
    ⟨hP.preimage continuous_fst, hQ.preimage continuous_snd⟩
  obtain ⟨ν,hn,_⟩ := cupClasses (productSubspaces P Q) ℤ ℤ ℤ intPairing p q (.inl h)
  have he : μ = projectCup P Q ν :=
    (crossClasses P Q ℤ ℤ ℤ intPairing p q (.inl ⟨hP,hQ⟩)).unique hm (projectCup_rep P Q _ ν hn)
  have hx : μ x y = Top03Specs.CohomologyCrossProduct.product ℤ P Q hP hQ p q
      (x ⊗ₜ[ℤ] y) := by
    rw [he, Top03Specs.CohomologyCrossProduct.product, LinearMap.comp_apply,
      TensorProduct.map_tmul]
    exact (integralCupComparison (productSubspaces P Q) h p q ν hn
      (hPull (fstPairMap P Q) ℤ p x) (hPull (sndPairMap P Q) ℤ q y)).1
  refine ⟨hx, ?_⟩
  rw [hx]
  exact (comparison ℤ P Q hP hQ p q x y).2

set_option maxHeartbeats 350000

theorem chainCoordinates : ProductSpec.chainCoordinates.{u,w} := by
  intro P A _ n
  exact RelativeLaws.tensor_coordinates P A n

lemma project_vanish (P : Pair.{w}) (f : X ⟶ P.space) (hf : ∀ x, f x ∈ P.subspace)
    (z : WithCoeff X n A) : projectChains P A n (pushChain f A n z) = 0 := by
  let g : X ⟶ P.sub := TopCat.ofHom ⟨fun x => ⟨f x,hf x⟩, f.hom.continuous.subtype_mk _⟩
  apply ((chainCoordinates P A n).2.1 _).mpr
  refine ⟨pushChain g A n z, ?_⟩
  exact ShuffleLaws.pushComp g P.inclusion z

def projectedShuffle (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) :=
  (LinearMap.llcomp ℤ _ _ _ (projectChains (boxPair P Q) C (p+q))).comp
    (shufflePair (X := P.space) (Y := Q.space) (p := p) (q := q) m rfl)

lemma shuffleKillsLeft (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (x : WithCoeff P.space p A) (hx : projectChains P A p x = 0) :
    projectedShuffle P Q m p q x = 0 := by
  obtain ⟨u,rfl⟩ := ((chainCoordinates P A p).2.1 x).mp hx
  apply LinearMap.ext
  intro y
  have h := project_vanish (boxPair P Q) (productMap P.inclusion (𝟙 Q.space))
    (fun z => Or.inl z.1.property) (shufflePair m rfl u y)
  rw [shuffleNatural P.inclusion (𝟙 Q.space) A B C m p q u y,ShuffleLaws.pushId] at h
  exact h

lemma shuffleKillsRight (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (x : WithCoeff P.space p A) (y : WithCoeff Q.space q B) (hy : projectChains Q B q y = 0) :
    projectedShuffle P Q m p q x y = 0 := by
  obtain ⟨u,rfl⟩ := ((chainCoordinates Q B q).2.1 y).mp hy
  have h := project_vanish (boxPair P Q) (productMap (𝟙 P.space) Q.inclusion)
    (fun z => Or.inr z.2.property) (shufflePair m rfl x u)
  rw [shuffleNatural (𝟙 P.space) Q.inclusion A B C m p q x u,ShuffleLaws.pushId] at h
  exact h

def relShuffle (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n) :
    Bilin ℤ ((HC P A).X (p : ℤ)) ((HC Q B).X (q : ℤ)) ((HC (boxPair P Q) C).X (n : ℤ)) := by
  subst n
  exact P202.CupProduct.descendBilinear (projectChains P A p) (projectChains Q B q)
    (chainCoordinates P A p).1 (chainCoordinates Q B q).1 (projectedShuffle P Q m p q)
    (shuffleKillsLeft P Q m) (shuffleKillsRight P Q m)

lemma relShuffle_project (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (x : WithCoeff P.space p A) (y : WithCoeff Q.space q B) :
    relShuffle P Q m h (projectChains P A p x) (projectChains Q B q y) =
      projectChains (boxPair P Q) C n (shufflePair m h x y) := by
  subst n
  unfold relShuffle
  simp only [P202.CupProduct.descendBilinear_apply]
  rfl

lemma bd_pos (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (x : (HC P A).X ((p+1 : ℕ) : ℤ)) (y : (HC Q B).X ((q+1 : ℕ) : ℤ)) :
    relBd (boxPair P Q) C (p+q+1) (relShuffle P Q m (by omega) x y) =
      relShuffle P Q m (by omega) (relBd P A p x) y +
      (-1 : ℤ)^(p+1) • relShuffle P Q m (by omega) x (relBd Q B q y) := by
  obtain ⟨a,rfl⟩ := (chainCoordinates P A (p+1)).1 x
  obtain ⟨b,rfl⟩ := (chainCoordinates Q B (q+1)).1 y
  rw [relShuffle_project, (chainCoordinates _ _ _).2.2, (shuffleBoundary P.space Q.space A B C m).1,
    (chainCoordinates P A p).2.2, (chainCoordinates Q B q).2.2, relShuffle_project,
    relShuffle_project, map_add, map_smul]

lemma bd_rightZero (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p : ℕ)
    (x : (HC P A).X ((p+1 : ℕ) : ℤ)) (y : (HC Q B).X 0) :
    relBd (boxPair P Q) C p (relShuffle P Q m (p := p+1) (q := 0) rfl x y) =
      relShuffle P Q m (p := p) (q := 0) rfl (relBd P A p x) y := by
  obtain ⟨a,rfl⟩ := (chainCoordinates P A (p+1)).1 x
  obtain ⟨b,rfl⟩ := (chainCoordinates Q B 0).1 y
  rw [relShuffle_project, (chainCoordinates _ _ _).2.2, (shuffleBoundary P.space Q.space A B C m).2.1,
    (chainCoordinates P A p).2.2, relShuffle_project]; rfl

lemma bd_leftZero (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (q : ℕ)
    (x : (HC P A).X 0) (y : (HC Q B).X ((q+1 : ℕ) : ℤ)) :
    relBd (boxPair P Q) C q (relShuffle P Q m (Nat.zero_add _) x y) =
      relShuffle P Q m (Nat.zero_add _) x (relBd Q B q y) := by
  obtain ⟨a,rfl⟩ := (chainCoordinates P A 0).1 x
  obtain ⟨b,rfl⟩ := (chainCoordinates Q B (q+1)).1 y
  rw [relShuffle_project, (chainCoordinates _ _ _).2.2, (shuffleBoundary P.space Q.space A B C m).2.2,
    (chainCoordinates Q B q).2.2, relShuffle_project]

lemma hVal_inj (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :
    Function.Injective (hVal P A n) :=
  (ModuleCat.mono_iff_injective ((HC P A).iCycles (n : ℤ))).mp inferInstance

lemma hClass_surj (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :
    Function.Surjective (hClass P A n) :=
  (ModuleCat.epi_iff_surjective ((HC P A).homologyπ (n : ℤ))).mp inferInstance

lemma hVal_closed (P : Pair.{w}) (a : (HC P A).cycles ((n+1 : ℕ) : ℤ)) :
    relBd P A n (hVal P A (n+1) a) = 0 :=
  congrArg (fun f => f a) ((HC P A).iCycles_d ((n+1 : ℕ) : ℤ) (n : ℤ))

lemma hClass_zero (P : Pair.{w}) (a : (HC P A).cycles (n : ℤ)) :
    hClass P A n a = 0 ↔ ∃ z, relBd P A n z = hVal P A n a := by
  change ((HC P A).sc (n : ℤ)).homologyπ a = 0 ↔ _
  rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff]
  change (∃ z : (HC P A).X ((ComplexShape.down ℤ).prev (n : ℤ)),
    (HC P A).d _ (n : ℤ) z = (HC P A).iCycles _ a) ↔ _
  rw [(ComplexShape.down ℤ).prev_eq' (by simp :
    (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) (n : ℤ))]
  rfl

lemma shuffle_closed (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (a : (HC P A).cycles (p : ℤ)) (b : (HC Q B).cycles (q : ℤ)) :
    (HC (boxPair P Q) C).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ))
      (relShuffle P Q m h (hVal P A p a) (hVal Q B q b)) = 0 := by
  cases p <;> cases q
  · subst n
    have hn : (ComplexShape.down ℤ).next ((0+0 : ℕ) : ℤ) = -1 :=
      (ComplexShape.down ℤ).next_eq' (by simp)
    rw [hn]
    have hz : Subsingleton ((Chains.integralChains (boxPair P Q)).X (-1)) :=
      ModuleCat.subsingleton_of_isZero
        (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (boxPair P Q) (-1) (by decide)).1
    suffices ∀ x : (Chains.integralChains (boxPair P Q)).X (-1) ⊗[ℤ] C, x = 0 from this _
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul z c => rw [show z = 0 from hz.elim _ _, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx,hy,zero_add]
  · rename_i q
    obtain rfl : q+1 = n := (Nat.zero_add _).symm.trans h
    rw [(ComplexShape.down ℤ).next_eq' (by simp :
      (ComplexShape.down ℤ).Rel ((q+1 : ℕ) : ℤ) (q : ℤ))]
    exact (bd_leftZero P Q m q (hVal P A 0 a) (hVal Q B (q+1) b)).trans
      (by rw [hVal_closed,map_zero])
  · rename_i p
    subst n
    rw [(ComplexShape.down ℤ).next_eq' (by simp :
      (ComplexShape.down ℤ).Rel ((p+1+0 : ℕ) : ℤ) (p : ℤ))]
    exact (bd_rightZero P Q m p (hVal P A (p+1) a) (hVal Q B 0 b)).trans
      (by rw [hVal_closed,map_zero,LinearMap.zero_apply])
  · rename_i p q
    obtain rfl : p+(q+1)+1 = n := (Nat.succ_add _ _).symm.trans h
    rw [(ComplexShape.down ℤ).next_eq' (by simp [add_assoc] :
      (ComplexShape.down ℤ).Rel ((p+(q+1)+1 : ℕ) : ℤ) ((p+q+1 : ℕ) : ℤ))]
    exact (bd_pos P Q m p q (hVal P A (p+1) a) (hVal Q B (q+1) b)).trans
      (by rw [hVal_closed,hVal_closed,map_zero,LinearMap.zero_apply,map_zero,smul_zero,zero_add])

lemma shuffle_cycle_exists (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (HC P A).cycles (p : ℤ)) (b : (HC Q B).cycles (q : ℤ)) :
    ∃ c, hVal (boxPair P Q) C (p+q) c =
      relShuffle P Q m rfl (hVal P A p a) (hVal Q B q b) := by
  let s := (HC (boxPair P Q) C).sc ((p+q : ℕ) : ℤ)
  let z : s.g.hom.ker :=
    ⟨relShuffle P Q m rfl (hVal P A p a) (hVal Q B q b), shuffle_closed P Q m rfl a b⟩
  exact ⟨s.moduleCatCyclesIso.inv z, congrArg (fun f => f z) s.moduleCatCyclesIso_inv_iCycles⟩

def shuffleCycles (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) :
    Bilin ℤ ((HC P A).cycles (p : ℤ)) ((HC Q B).cycles (q : ℤ))
      ((HC (boxPair P Q) C).cycles ((p+q : ℕ) : ℤ)) := by
  refine LinearMap.mk₂ ℤ (fun a b => (shuffle_cycle_exists (p := p) (q := q) P Q m a b).choose)
    ?_ ?_ ?_ ?_ <;> intros <;> apply hVal_inj (boxPair P Q) C (p+q) <;>
    rw [(shuffle_cycle_exists P Q m _ _).choose_spec] <;>
    simp only [map_add, map_smul, (shuffle_cycle_exists P Q m _ _).choose_spec,
      LinearMap.add_apply, LinearMap.smul_apply]

lemma shuffleCycles_val (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (HC P A).cycles (p : ℤ)) (b : (HC Q B).cycles (q : ℤ)) :
    hVal (boxPair P Q) C (p+q) (shuffleCycles P Q m p q a b) =
      relShuffle P Q m rfl (hVal P A p a) (hVal Q B q b) :=
  (shuffle_cycle_exists P Q m a b).choose_spec

lemma shuffle_left_zero (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (HC P A).cycles (p : ℤ)) (b : (HC Q B).cycles (q : ℤ))
    (ha : hClass P A p a = 0) :
    hClass (boxPair P Q) C (p+q) (shuffleCycles P Q m p q a b) = 0 := by
  obtain ⟨z,hz⟩ := (hClass_zero P a).mp ha
  rw [hClass_zero,shuffleCycles_val,← hz]
  refine ⟨relShuffle P Q m (by omega) z (hVal Q B q b), ?_⟩
  cases q with
  | zero => exact bd_rightZero P Q m p z _
  | succ q =>
    exact (bd_pos P Q m p q z (hVal Q B (q+1) b)).trans
      (by rw [hVal_closed,map_zero,smul_zero,add_zero]; rfl)

lemma shuffle_right_primitive (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (h : p+q=n) (a : (HC P A).cycles (p : ℤ)) (z : (HC Q B).X ((q+1 : ℕ) : ℤ)) :
    ∃ u, relBd (boxPair P Q) C n u =
      relShuffle P Q m h (hVal P A p a) (relBd Q B q z) := by
  cases p with
  | zero =>
    obtain rfl : q = n := (Nat.zero_add _).symm.trans h
    exact ⟨_, bd_leftZero P Q m q (hVal P A 0 a) z⟩
  | succ p =>
    obtain rfl : p+q+1 = n := (Nat.succ_add _ _).symm.trans h
    refine ⟨(-1 : ℤ)^(p+1) • relShuffle P Q m (by omega) (hVal P A (p+1) a) z, ?_⟩
    rw [map_zsmul, bd_pos, hVal_closed, map_zero, LinearMap.zero_apply, zero_add,
      smul_smul, ← mul_pow]
    simp

lemma shuffle_right_zero (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (HC P A).cycles (p : ℤ)) (b : (HC Q B).cycles (q : ℤ))
    (hb : hClass Q B q b = 0) :
    hClass (boxPair P Q) C (p+q) (shuffleCycles P Q m p q a b) = 0 := by
  obtain ⟨z,hz⟩ := (hClass_zero Q b).mp hb
  rw [hClass_zero,shuffleCycles_val,← hz]
  exact shuffle_right_primitive P Q m rfl a z

def homologyShuffle (P Q : Pair.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) :
    HomologyOp P Q A B C p q :=
  P202.CupProduct.descendBilinear (hClass P A p) (hClass Q B q)
    (hClass_surj _ _ _) (hClass_surj _ _ _)
    ((LinearMap.llcomp ℤ _ _ _ (hClass (boxPair P Q) C (p+q))).comp (shuffleCycles P Q m p q))
    (fun a ha => LinearMap.ext fun b => shuffle_left_zero P Q m a b ha)
    (fun a b hb => shuffle_right_zero P Q m a b hb)

theorem shuffleClasses : ProductSpec.shuffleClasses.{u,v,w,t} := by
  intro P Q A B C _ _ _ m p q
  have hm : RepresentsShuffle P Q m p q (homologyShuffle P Q m p q) := by
    intro a b x y hx hy
    refine ⟨shuffleCycles P Q m p q a b, ?_, ?_⟩
    · rw [shuffleCycles_val, ← hx, ← hy, relShuffle_project]
    · unfold homologyShuffle
      rw [P202.CupProduct.descendBilinear_apply]
      rfl
  refine ⟨_,hm,?_⟩
  intro μ hμ
  apply bilin_ext
  intro x y
  obtain ⟨a,rfl⟩ := hClass_surj P A p x
  obtain ⟨b,rfl⟩ := hClass_surj Q B q y
  obtain ⟨u,hu⟩ := (chainCoordinates P A p).1 (hVal P A p a)
  obtain ⟨v,hv⟩ := (chainCoordinates Q B q).1 (hVal Q B q b)
  obtain ⟨c,hc,h⟩ := hμ a b u v hu hv
  obtain ⟨d,hd,k⟩ := hm a b u v hu hv
  rw [h,k,hVal_inj _ _ _ (hc.trans hd.symm)]

lemma push_project {P Q : Pair.{w}} (f : P ⟶ Q) (x : WithCoeff P.space n A) :
    (relPush f A).f (n : ℤ) (projectChains P A n x) =
      projectChains Q A n (pushChain f.map A n x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    change ((relPush f A).f (n : ℤ)).hom _ = _
    simp only [map_add]
    exact congrArg₂ (· + ·) hx hy
  | tmul x a =>
    apply congrArg (fun v : (Chains.integralChains Q).X (n : ℤ) => v ⊗ₜ[ℤ] a)
    have h := congrArg (fun k => k.f (n : ℤ)) (projection_map OrdinarySpec.sing f)
    simp only [comp_f] at h
    change ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫
      (projection OrdinarySpec.sing P).f (n : ℤ) ≫ (relativeMap OrdinarySpec.sing f).f (n : ℤ)) x =
      ((chainMap ℤ ℤ f.map).f n ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space n).inv ≫
        (projection OrdinarySpec.sing Q).f (n : ℤ)) x
    rw [h, ← Category.assoc]
    erw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural, Category.assoc]

lemma hVal_push {P Q : Pair.{w}} (f : P ⟶ Q) (a : (HC P A).cycles (n : ℤ))
    (x : WithCoeff P.space n A) (hx : projectChains P A n x = hVal P A n a) :
    projectChains Q A n (pushChain f.map A n x) =
      hVal Q A n (cyclesMap (relPush f A) (n : ℤ) a) := by
  rw [← push_project,hx]
  exact (congrArg (fun k => k a) (cyclesMap_i (relPush f A) (n : ℤ))).symm

lemma hClass_push {P Q : Pair.{w}} (f : P ⟶ Q) (a : (HC P A).cycles (n : ℤ)) :
    hPush f A n (hClass P A n a) =
      hClass Q A n (cyclesMap (relPush f A) (n : ℤ) a) :=
  congrArg (fun k => k a) (homologyπ_naturality (relPush f A) (n : ℤ))

theorem shuffleClassNatural : ProductSpec.shuffleClassNatural.{u,v,w,t} := by
  intro P P' Q Q' f g A B C _ _ _ m p q μ ν hμ hν x y
  obtain ⟨a,rfl⟩ := hClass_surj P A p x
  obtain ⟨b,rfl⟩ := hClass_surj Q B q y
  obtain ⟨u,hu⟩ := (chainCoordinates P A p).1 (hVal P A p a)
  obtain ⟨v,hv⟩ := (chainCoordinates Q B q).1 (hVal Q B q b)
  obtain ⟨c,hc,h⟩ := hμ a b u v hu hv
  obtain ⟨d,hd,k⟩ := hν _ _ _ _ (hVal_push f a u hu) (hVal_push g b v hv)
  rw [h,hClass_push,hClass_push,hClass_push,k]
  apply congrArg (hClass _ _ _)
  apply hVal_inj
  rw [← hVal_push (boxMap f g) c _ hc.symm,hd]
  exact congrArg (projectChains (boxPair P' Q') C (p+q)) (shuffleNatural f.map g.map A B C m p q u v)


theorem sumChainCoordinates : ProductSpec.sumChainCoordinates.{v,w} := by
  intro P B _ n
  obtain ⟨hs,hk,hd⟩ := sumCoordinates P n
  refine ⟨LinearMap.rTensor_surjective B hs, ?_, ?_⟩
  · have he := rTensor_exact B (LinearMap.exact_subtype_ker_map (sumCoord P n)) hs
    apply le_antisymm
    · intro x hx
      obtain ⟨y,rfl⟩ := (he x).mp hx
      clear hx
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | tmul z b =>
        have hz : z.val ∈ sumChains ℤ P n := by erw [← hk]; exact z.property
        obtain ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,hst⟩ := Submodule.mem_sup.mp hz
        change z.val ⊗ₜ[ℤ] b ∈ _
        rw [← hst, TensorProduct.add_tmul]
        exact Submodule.mem_sup.mpr ⟨_,⟨s ⊗ₜ[ℤ] b,rfl⟩,_,⟨t ⊗ₜ[ℤ] b,rfl⟩,rfl⟩
    · apply sup_le
      · rintro _ ⟨x,rfl⟩
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | tmul z b =>
          apply (he _).mpr
          exact ⟨(⟨((chainMap ℤ ℤ P.leftPair.inclusion).f n).hom z, by rw [hk]; exact Submodule.mem_sup_left ⟨z,rfl⟩⟩ :
            (sumCoord P n).ker) ⊗ₜ[ℤ] b,rfl⟩
      · rintro _ ⟨x,rfl⟩
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | tmul z b =>
          apply (he _).mpr
          exact ⟨(⟨((chainMap ℤ ℤ P.rightPair.inclusion).f n).hom z, by rw [hk]; exact Submodule.mem_sup_right ⟨z,rfl⟩⟩ :
            (sumCoord P n).ker) ⊗ₜ[ℤ] b,rfl⟩
  · intro x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul z b => exact congrArg (fun v => v ⊗ₜ[ℤ] b) (hd z)

def rawCap (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n) :=
  (LinearMap.llcomp ℤ _ _ _ (projectChains P.rightPair C q)).comp
    ((frontCap (X := P.space) m h).comp (relVal P.leftPair A p))

lemma rawCap_zero (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (a : (RC P.leftPair A).X (p : ℤ)) (x : WithCoeff P.space n B)
    (hx : sumProject P B n x = 0) : rawCap P m h a x = 0 := by
  have hk : x ∈ (sumProject P B n).ker := hx
  rw [(sumChainCoordinates P B n).2.1] at hk
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hk
  have hf (X : TopCat.{w}) : IsFront m (frontCap (X := X) m) := by unfold IsFront; intros; rfl
  change projectChains P.rightPair C q (frontCap m h (relVal P.leftPair A p a)
    (pushChain P.leftPair.inclusion B n u + pushChain P.rightPair.inclusion B n v)) = 0
  rw [map_add,capNatural P.leftPair.inclusion A B C m _ _ (hf _) (hf _),
    rel_restrict,map_zero,LinearMap.zero_apply,map_zero,zero_add,
    capNatural P.rightPair.inclusion A B C m _ _ (hf _) (hf _)]
  exact ((chainCoordinates P.rightPair C q).2.1 _).mpr ⟨_,rfl⟩

def sumFront (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n) :
    SumCapOp P A B C p q n :=
  P202.CupProduct.descendBilinear LinearMap.id (sumProject P B n)
    Function.surjective_id (sumChainCoordinates P B n).1 (rawCap P m h)
    (fun a ha => by change a = 0 at ha; rw [ha,map_zero]) (rawCap_zero P m h)

lemma sumFront_apply (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (h : p+q=n)
    (a : (RC P.leftPair A).X (p : ℤ)) (x : WithCoeff P.space n B) :
    sumFront P m h a (sumProject P B n x) =
      projectChains P.rightPair C q (frontCap m h (relVal P.leftPair A p a) x) := by
  change sumFront P m h (LinearMap.id (R := ℤ) a) _ = _
  unfold sumFront
  rw [P202.CupProduct.descendBilinear_apply]
  rfl

theorem sumCap : ProductSpec.sumCap.{u,v,w,t} := by
  intro P A B C _ _ _ m p q n h
  refine ⟨sumFront P m h, fun a z b => sumFront_apply P m h a _, ?_⟩
  intro μ hμ
  apply bilin_ext
  intro a x
  obtain ⟨z,rfl⟩ := (sumChainCoordinates P B n).1 x
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z b => rw [hμ,sumFront_apply]; rfl

lemma sumFront_boundary (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (a : (RC P.leftPair A).X (p : ℤ)) (x : (SH P B).X ((p+q+1 : ℕ) : ℤ)) :
    sumFront P m (q := q) rfl a (sumBd P B (p+q) x) =
      sumFront P m (q := q) (by omega)
        ((RC P.leftPair A).d (p : ℤ) ((p+1 : ℕ) : ℤ) a) x +
      (-1 : ℤ)^p • relBd P.rightPair C q (sumFront P m (q := q+1) (by omega) a x) := by
  obtain ⟨z,rfl⟩ := (sumChainCoordinates P B (p+q+1)).1 x
  rw [(sumChainCoordinates P B (p+q)).2.2, sumFront_apply, sumFront_apply, sumFront_apply,
    rel_d, (chainCoordinates P.rightPair C q).2.2]
  have he (u : Co P.space p A) :
      frontCap (X := P.space) m (q := q) rfl u (bd P.space B (p+q) z) =
        frontCap m (q := q) (by omega) (d u) z +
        (-1 : ℤ)^p • bd P.space C q (frontCap m (q := q+1) (by omega) u z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x b => exact capBoundary P.space A B C m p q u b x
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,map_add,smul_add]; abel
  erw [he, map_add, map_zsmul]

lemma shVal_closed (P : TwoSubspaces.{w}) (b : (SH P B).cycles ((n+1 : ℕ) : ℤ)) :
    sumBd P B n (shVal P B (n+1) b) = 0 :=
  congrArg (fun f => f b) ((SH P B).iCycles_d ((n+1 : ℕ) : ℤ) (n : ℤ))

lemma shClass_primitive (P : TwoSubspaces.{w}) (a : (SH P B).cycles (n : ℤ))
    (ha : shClass P B n a = 0) : ∃ z, sumBd P B n z = shVal P B n a := by
  have h := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    ((SH P B).sc (n : ℤ)) a).mp ha
  change ∃ z : (SH P B).X ((ComplexShape.down ℤ).prev (n : ℤ)),
    (SH P B).d _ (n : ℤ) z = (SH P B).iCycles _ a at h
  rw [(ComplexShape.down ℤ).prev_eq' (by simp :
    (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) (n : ℤ))] at h
  exact h

lemma cap_closed (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (SH P B).cycles ((p+q : ℕ) : ℤ)) :
    (HC P.rightPair C).d (q : ℤ) ((ComplexShape.down ℤ).next (q : ℤ))
      (sumFront P m (q := q) rfl ((RC P.leftPair A).iCycles _ a) (shVal P B (p+q) b)) = 0 := by
  cases q with
  | zero =>
    rw [(ComplexShape.down ℤ).next_eq' (by simp :
      (ComplexShape.down ℤ).Rel ((0 : ℕ) : ℤ) (-1))]
    have hz : Subsingleton ((Chains.integralChains P.rightPair).X (-1)) :=
      ModuleCat.subsingleton_of_isZero
        (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P.rightPair (-1) (by decide)).1
    suffices ∀ x : (Chains.integralChains P.rightPair).X (-1) ⊗[ℤ] C, x = 0 from this _
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul z c => rw [show z = 0 from hz.elim _ _, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx,hy,zero_add]
  | succ q =>
    rw [(ComplexShape.down ℤ).next_eq' (by simp :
      (ComplexShape.down ℤ).Rel ((q+1 : ℕ) : ℤ) (q : ℤ))]
    have h := sumFront_boundary P m p q ((RC P.leftPair A).iCycles _ a) (shVal P B (p+q+1) b)
    have hz := congrArg (fun f => f a) ((RC P.leftPair A).iCycles_d (p : ℤ) ((p+1 : ℕ) : ℤ))
    change (RC P.leftPair A).d _ _ ((RC P.leftPair A).iCycles _ a) = 0 at hz
    rw [shVal_closed,map_zero,hz,map_zero,LinearMap.zero_apply,zero_add] at h
    have he := congrArg (fun x => (-1 : ℤ)^p • x) h.symm
    simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul,smul_zero] at he
    exact he

abbrev coVal (P : Pair.{w}) (A : Type u) [AddCommGroup A] (n : ℕ) :=
  ((RC P A).iCycles (n : ℤ)).hom

lemma cap_cycle_exists (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (SH P B).cycles ((p+q : ℕ) : ℤ)) :
    ∃ c, hVal P.rightPair C q c =
      sumFront P m (q := q) rfl (coVal P.leftPair A p a) (shVal P B (p+q) b) := by
  let s := (HC P.rightPair C).sc (q : ℤ)
  let z : s.g.hom.ker :=
    ⟨sumFront P m (q := q) rfl (coVal P.leftPair A p a) (shVal P B (p+q) b),
      cap_closed P m a b⟩
  exact ⟨s.moduleCatCyclesIso.inv z, congrArg (fun f => f z) s.moduleCatCyclesIso_inv_iCycles⟩

def capCycles (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) :
    Bilin ℤ ((RC P.leftPair A).cycles (p : ℤ)) ((SH P B).cycles ((p+q : ℕ) : ℤ))
      ((HC P.rightPair C).cycles (q : ℤ)) := by
  refine LinearMap.mk₂ ℤ (fun a b => (cap_cycle_exists (p := p) (q := q) P m a b).choose)
    ?_ ?_ ?_ ?_ <;> intros <;> apply hVal_inj P.rightPair C q <;>
    rw [(cap_cycle_exists P m _ _).choose_spec] <;>
    simp only [map_add, map_smul, (cap_cycle_exists P m _ _).choose_spec,
      LinearMap.add_apply, LinearMap.smul_apply]
  rename_i r a b
  exact LinearMap.map_smul ((sumFront P m (q := q) rfl (coVal P.leftPair A p a)).comp
    (shVal P B (p+q))) r b

lemma capCycles_val (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (SH P B).cycles ((p+q : ℕ) : ℤ)) :
    hVal P.rightPair C q (capCycles P m p q a b) =
      sumFront P m (q := q) rfl (coVal P.leftPair A p a) (shVal P B (p+q) b) :=
  (cap_cycle_exists P m a b).choose_spec

lemma cap_coboundary (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (h : p+1+q=n) (a : (RC P.leftPair A).X (p : ℤ)) (b : (SH P B).cycles (n : ℤ)) :
    ∃ z, relBd P.rightPair C q z =
      sumFront P m h ((RC P.leftPair A).d (p : ℤ) ((p+1 : ℕ) : ℤ) a) (shVal P B n b) := by
  obtain rfl : p+q+1 = n := (Nat.succ_add _ _).symm.trans h
  have he := sumFront_boundary P m p q a (shVal P B (p+q+1) b)
  rw [shVal_closed,map_zero] at he
  refine ⟨-((-1 : ℤ)^p • sumFront P m (q := q+1) (by omega) a (shVal P B (p+q+1) b)), ?_⟩
  rw [map_neg,map_zsmul]
  exact (eq_neg_of_add_eq_zero_left he.symm).symm

lemma cap_left_zero (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (SH P B).cycles ((p+q : ℕ) : ℤ))
    (ha : rClass P.leftPair A p a = 0) :
    hClass P.rightPair C q (capCycles P m p q a b) = 0 := by
  cases p with
  | zero => rw [zero_rep _ a ha,map_zero,LinearMap.zero_apply,map_zero]
  | succ p =>
    let K := RC P.leftPair A
    have h := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
      (K.sc ((p+1 : ℕ) : ℤ)) a).mp ha
    change ∃ x : K.X (((ComplexShape.down ℤ).symm).prev ((p+1 : ℕ) : ℤ)),
      K.d _ ((p+1 : ℕ) : ℤ) x = coVal P.leftPair A (p+1) a at h
    rw [((ComplexShape.down ℤ).symm).prev_eq' (by simp :
      ((ComplexShape.down ℤ).symm).Rel (p : ℤ) ((p+1 : ℕ) : ℤ))] at h
    obtain ⟨x,hx⟩ := h
    rw [hClass_zero,capCycles_val,← hx]
    exact cap_coboundary P m rfl x b

lemma cap_right_zero (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (SH P B).cycles ((p+q : ℕ) : ℤ))
    (hb : shClass P B (p+q) b = 0) :
    hClass P.rightPair C q (capCycles P m p q a b) = 0 := by
  obtain ⟨z,hz⟩ := shClass_primitive P b hb
  have ha : (RC P.leftPair A).d (p : ℤ) ((p+1 : ℕ) : ℤ) (coVal P.leftPair A p a) = 0 :=
    congrArg (fun f => f a) ((RC P.leftPair A).iCycles_d (p : ℤ) ((p+1 : ℕ) : ℤ))
  rw [hClass_zero,capCycles_val,← hz,sumFront_boundary,ha,map_zero,LinearMap.zero_apply,zero_add]
  exact ⟨_,map_zsmul (relBd P.rightPair C q) _ _⟩

lemma shClass_surj (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ) :
    Function.Surjective (shClass P B n) :=
  (ModuleCat.epi_iff_surjective ((SH P B).homologyπ (n : ℤ))).mp inferInstance

def capSumClass (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) :
    Bilin ℤ ((RC P.leftPair A).homology (p : ℤ)) ((SH P B).homology ((p+q : ℕ) : ℤ))
      ((HC P.rightPair C).homology (q : ℤ)) :=
  P202.CupProduct.descendBilinear (rClass P.leftPair A p) (shClass P B (p+q))
    (RelativeLaws.reps _ _ _) (shClass_surj _ _ _)
    ((LinearMap.llcomp ℤ _ _ _ (hClass P.rightPair C q)).comp (capCycles P m p q))
    (fun a ha => LinearMap.ext fun b => cap_left_zero P m a b ha)
    (fun a b hb => cap_right_zero P m a b hb)

lemma unionClass_iso (P : TwoSubspaces.{w}) (B : Type v) [AddCommGroup B] (n : ℕ)
    (e : ModelEq P.unionPair B) (h : P.IsOpen ∨ IsIso (unionHom P B n)) :
    IsIso (unionClass P B n e) := by
  have hi : IsIso (unionHom P B n) := by
    rcases h with h|h
    · have := (openComparison P h B).1
      unfold unionHom
      infer_instance
    · exact h
  unfold unionClass
  infer_instance

lemma capSumClass_apply (P : TwoSubspaces.{w}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P.leftPair A).cycles (p : ℤ)) (b : (SH P B).cycles ((p+q : ℕ) : ℤ)) :
    capSumClass P m p q (rClass P.leftPair A p a) (shClass P B (p+q) b) =
      hClass P.rightPair C q (capCycles P m p q a b) := by
  unfold capSumClass
  rw [P202.CupProduct.descendBilinear_apply]
  rfl

theorem capClasses : ProductSpec.capClasses.{u,v,w,t} := by
  intro P A B C _ _ _ m p q h
  have e : ModelEq P.unionPair B := (Ordinary.models (Chains.integralChains P.unionPair) B).1
  have := unionClass_iso P B (p+q) e h
  let i := asIso (unionClass P B (p+q) e)
  let μ : CapOp P A B C p q := preBilin (capSumClass P m p q) LinearMap.id i.inv.hom
  have hm : RepresentsCap P m p q μ := by
    refine ⟨e,?_⟩
    intro a b z hz c hc
    refine ⟨capCycles P m p q a b, ?_, ?_⟩
    · rw [capCycles_val,← hz,sumFront_apply]
      have he : c (q := q) rfl (rVal P.leftPair A p a) =
          frontCap m (q := q) rfl (rVal P.leftPair A p a) := by
        apply coeff_ext
        intro s t
        exact hc _ _ _ _
      rw [he]
      rfl
    · change capSumClass P m p q _ (i.inv (i.hom _)) = _
      rw [i.hom_inv_id_apply, LinearMap.id_apply, capSumClass_apply]
  refine ⟨μ,hm,?_⟩
  rintro ν ⟨e',hν⟩
  apply bilin_ext
  intro x y
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P.leftPair A p x
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective i.hom).mp inferInstance y
  obtain ⟨b,rfl⟩ := shClass_surj P B (p+q) w
  obtain ⟨z,hz⟩ := (sumChainCoordinates P B (p+q)).1 (shVal P B (p+q) b)
  have hf : IsFront m (frontCap (X := P.space) m) := by unfold IsFront; intros; rfl
  obtain ⟨d,hd,k⟩ := hν a b z hz _ hf
  obtain ⟨c,hc,l⟩ := hm.choose_spec a b z hz _ hf
  rw [hVal_inj _ _ _ (hd.trans hc.symm)] at k
  exact k.trans l.symm

abbrev sumPush {P Q : TwoSubspaces.{w}} (f : P.Map Q) (B : Type v) [AddCommGroup B] :=
  (OrdinarySpec.cov B).map (sumChainMap ℤ f)

lemma sum_push_project {P Q : TwoSubspaces.{w}} (f : P.Map Q) (x : WithCoeff P.space n B) :
    (sumPush f B).f (n : ℤ) (sumProject P B n x) =
      sumProject Q B n (pushChain f.map B n x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    change ((sumPush f B).f (n : ℤ)).hom _ = _
    simp only [map_add]
    exact congrArg₂ (· + ·) hx hy
  | tmul x b =>
    apply congrArg (fun v : (sumQuotient ℤ Q).X (n : ℤ) => v ⊗ₜ[ℤ] b)
    have h := congrArg (fun k => k.f (n : ℤ)) (sumProjection_map ℤ f)
    simp only [comp_f] at h
    change ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫
      (sumProjection ℤ P).f (n : ℤ) ≫ (sumChainMap ℤ f).f (n : ℤ)) x =
      ((chainMap ℤ ℤ f.map).f n ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space n).inv ≫
        (sumProjection ℤ Q).f (n : ℤ)) x
    rw [h, ← Category.assoc]
    erw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural, Category.assoc]

lemma union_representative (P : TwoSubspaces.{w}) (e : ModelEq P.unionPair B)
    (b : (SH P B).cycles (n : ℤ)) (z : WithCoeff P.space n B)
    (hz : sumProject P B n z = shVal P B n b) :
    ∃ y, projectChains P.unionPair B n z = hVal P.unionPair B n y ∧
      unionClass P B n e (shClass P B n b) = hClass P.unionPair B n y := by
  let F := (OrdinarySpec.cov B).map (sumToUnion ℤ P) ≫ eqToHom e
  refine ⟨cyclesMap F (n : ℤ) b, ?_, ?_⟩
  · symm
    refine (congrArg (fun k => k b) (cyclesMap_i F (n : ℤ))).trans ?_
    change F.f _ (shVal P B n b) = _
    rw [← hz]
    exact RelativeLaws.sum_project_union P e z
  · unfold unionClass unionHom
    rw [← homologyMap_comp]
    exact congrArg (fun k => k b) (homologyπ_naturality F (n : ℤ))

theorem capClassNatural : ProductSpec.capClassNatural.{u,v,w,t} := by
  intro P Q f A B C _ _ _ m p q μ ν h hm hn x y
  obtain ⟨e,hm⟩ := hm
  obtain ⟨e',hn⟩ := hn
  have := unionClass_iso P B (p+q) e h
  obtain ⟨a,rfl⟩ := RelativeLaws.reps Q.leftPair A p x
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (unionClass P B (p+q) e)).mp inferInstance y
  obtain ⟨b,rfl⟩ := shClass_surj P B (p+q) w
  obtain ⟨z,hz⟩ := (sumChainCoordinates P B (p+q)).1 (shVal P B (p+q) b)
  have hv : sumProject Q B (p+q) (pushChain f.map B (p+q) z) =
      shVal Q B (p+q) (cyclesMap (sumPush f B) ((p+q : ℕ) : ℤ) b) := by
    rw [← sum_push_project,hz]
    exact (congrArg (fun k => k b) (cyclesMap_i (sumPush f B) ((p+q : ℕ) : ℤ))).symm
  have hf (X : TopCat.{w}) : IsFront m (frontCap (X := X) m) := by unfold IsFront; intros; rfl
  obtain ⟨d,hd,k⟩ := hm (cyclesMap (relPull f.leftMap A) (p : ℤ) a) b z hz _ (hf _)
  obtain ⟨c,hc,l⟩ := hn a _ _ hv _ (hf _)
  obtain ⟨u,hu,hx⟩ := union_representative P e b z hz
  obtain ⟨v,hv',hy⟩ := union_representative Q e' _ _ hv
  have he : hPush f.unionMap B (p+q) (unionClass P B (p+q) e (shClass P B (p+q) b)) =
      unionClass Q B (p+q) e' (shClass Q B (p+q)
        (cyclesMap (sumPush f B) ((p+q : ℕ) : ℤ) b)) := by
    rw [hx,hy,hClass_push]
    exact congrArg (hClass Q.unionPair B (p+q))
      (hVal_inj _ _ _ ((hVal_push f.unionMap u z hu).symm.trans hv'))
  rw [rClass_pull,he,k,l,hClass_push]
  apply congrArg (hClass _ _ _)
  apply hVal_inj
  rw [← hVal_push f.rightMap d _ hd.symm, hc, rVal_pull,
    capNatural f.map A B C m _ _ (hf _) (hf _)]
  rfl

/- These versions apply directly with a three-subspace comparison. The open
versions below obtain it by subdivision. The connecting formulas use the
graphs of the actual boundary maps, including lifts in degree zero. -/
section Relative
open RelativeSpec (Connects Bounds tri Detects Lifts reassociate reassociateBox sameRestriction)

theorem cupConnecting :
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CupOp P A B C (p+1) q) (ν : CupOp P A B C p (q+1)),
    RepresentsCup P m (p+1) q μ → RepresentsCup P m p (q+1) ν →
    (∀ (a : Co P.space p A) (a' : (RC P.leftPair A).cycles ((p+1 : ℕ) : ℤ))
      (b : (RC P.rightPair B).cycles (q : ℤ)), rVal P.leftPair A (p+1) a' = d a →
      Connects P (by omega) (cup m rfl a (rVal P.rightPair B q b))
        (μ (rClass P.leftPair A (p+1) a') (rClass P.rightPair B q b))) ∧
    (∀ (a : (RC P.leftPair A).cycles (p : ℤ)) (b : Co P.space q B)
      (b' : (RC P.rightPair B).cycles ((q+1 : ℕ) : ℤ)), rVal P.rightPair B (q+1) b' = d b →
      Connects P (by omega) (cup m rfl (rVal P.leftPair A p a) b)
        ((-1 : ℤ)^p • ν (rClass P.leftPair A p a) (rClass P.rightPair B (q+1) b'))) :=
  RelativeLaws.cupConnecting cupLeibniz

theorem crossConnecting :
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ)
    (μ : CrossOp P Q A B C (p+1) q) (ν : CrossOp P Q A B C p (q+1)),
    RepresentsCross P Q m (p+1) q μ → RepresentsCross P Q m p (q+1) ν →
    (∀ (a : Co P.space p A) (a' : (RC P A).cycles ((p+1 : ℕ) : ℤ))
      (b : (RC Q B).cycles (q : ℤ)), rVal P A (p+1) a' = d a →
      Connects (productSubspaces P Q) (by omega) (cross m rfl a (rVal Q B q b))
        (μ (rClass P A (p+1) a') (rClass Q B q b))) ∧
    (∀ (a : (RC P A).cycles (p : ℤ)) (b : Co Q.space q B)
      (b' : (RC Q B).cycles ((q+1 : ℕ) : ℤ)), rVal Q B (q+1) b' = d b →
      Connects (productSubspaces P Q) (by omega) (cross m rfl (rVal P A p a) b)
        ((-1 : ℤ)^p • ν (rClass P A p a) (rClass Q B (q+1) b'))) :=
  RelativeLaws.crossConnecting leibniz

theorem capConnecting :
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (μ : CapOp P A B C p (q+1)),
    RepresentsCap P m p (q+1) μ →
    ∃ e : ModelEq P.unionPair B,
    ∀ (a : (RC P.leftPair A).cycles (p : ℤ))
      (b : (SH P B).cycles ((p+(q+1) : ℕ) : ℤ)) (z : WithCoeff P.space (p+(q+1)) B),
      sumProject P B (p+(q+1)) z = shVal P B (p+(q+1)) b →
      ∀ c : CapFamily P.space A B C, IsFront m c →
      Bounds P.rightPair q
        (μ (rClass P.leftPair A p a) (unionClass P B (p+(q+1)) e (shClass P B (p+(q+1)) b)))
        ((-1 : ℤ)^p • c rfl (rVal P.leftPair A p a) (bd P.space B (p+q) z)) :=
  RelativeLaws.capConnecting capChains chainCoordinates

theorem capCoboundary :
  ∀ (P : TwoSubspaces.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) (μ : CapOp P A B C (p+1) q),
    RepresentsCap P m (p+1) q μ →
    ∃ e : ModelEq P.unionPair B,
    ∀ (a : Co P.space p A) (a' : (RC P.leftPair A).cycles ((p+1 : ℕ) : ℤ)),
      rVal P.leftPair A (p+1) a' = d a →
    ∀ (b : (SH P B).cycles ((p+1+q : ℕ) : ℤ)) (z : WithCoeff P.space (p+1+q) B),
      sumProject P B (p+1+q) z = shVal P B (p+1+q) b →
    ∀ c : CapFamily P.space A B C, IsFront m c →
    ∃ y : (HC P.rightPair C).cycles (q : ℤ),
      hVal P.rightPair C q y = projectChains P.rightPair C q
        (c rfl a (bd P.space B (p+q) ((show p+1+q=p+q+1 by omega) ▸ z))) ∧
      hClass P.rightPair C q y =
        μ (rClass P.leftPair A (p+1) a') (unionClass P B (p+1+q) e (shClass P B (p+1+q) b)) :=
  RelativeLaws.capCoboundary capChains chainCoordinates

theorem connectingClasses :
  ∀ (P : TwoSubspaces.{w}) (C : Type t) [AddCommGroup C] (k n : ℕ) (e : k+1=n),
    IsIso (toSum P C n) →
    ∀ (a b : Co P.space k C) (x y : Chains.relativeCohomology P.unionPair C n),
    sameRestriction P a b → Connects P e a x → Connects P e b y → x = y :=
  RelativeLaws.connectingClasses sumCoordinates

theorem cupAssociativeOfComparison :
  ∀ (X : TopCat.{w}) (U V W : Set X) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = ae a (bc b c)) →
    ∀ (p q r : ℕ), Detects U V W F (p+q+r) →
    ∀ (i : CupOp (tri X U V) A B D p q) (j : CupOp (tri X V W) B C E q r)
      (l : CupOp (tri X (U ∪ V) W) D C F (p+q) r)
      (k : CupOp (tri X U (V ∪ W)) A E F p (q+r)),
    RepresentsCup _ ab p q i → RepresentsCup _ bc q r j →
    RepresentsCup _ dc (p+q) r l → RepresentsCup _ ae p (q+r) k →
    ∀ a b c, regrade (Nat.add_assoc p q r) (l (i a b) c) =
      hPull (reassociate U V W) F (p+(q+r)) (k a (j b c)) :=
  RelativeLaws.cupAssociative cupAssoc cupLeibniz sumCoordinates

theorem crossAssociativeOfComparison :
  ∀ (P Q R : Pair.{w}) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (bc : B →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (ae : A →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = ae a (bc b c)) →
    ∀ (p q r : ℕ), Detects (X := (boxPair (boxPair P Q) R).space)
      {x | x.1.1 ∈ P.subspace} {x | x.1.2 ∈ Q.subspace} {x | x.2 ∈ R.subspace} F (p+q+r) →
    ∀ (i : CrossOp P Q A B D p q) (j : CrossOp Q R B C E q r)
      (l : CrossOp (boxPair P Q) R D C F (p+q) r)
      (k : CrossOp P (boxPair Q R) A E F p (q+r)),
    RepresentsCross P Q ab p q i → RepresentsCross Q R bc q r j →
    RepresentsCross (boxPair P Q) R dc (p+q) r l → RepresentsCross P (boxPair Q R) ae p (q+r) k →
    ∀ a b c, regrade (Nat.add_assoc p q r) (l (i a b) c) =
      hPull (reassociateBox P Q R) F (p+(q+r)) (k a (j b c)) :=
  RelativeLaws.crossAssociative cupAssoc cupLeibniz sumCoordinates

theorem capAssociativeOfComparison :
  ∀ (X : TopCat.{w}) (U V W : Set X) (A B C D E F : Type u)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (ab : A →ₗ[ℤ] B →ₗ[ℤ] D) (ac : A →ₗ[ℤ] C →ₗ[ℤ] E)
    (dc : D →ₗ[ℤ] C →ₗ[ℤ] F) (be : B →ₗ[ℤ] E →ₗ[ℤ] F),
    (∀ a b c, dc (ab a b) c = be b (ac a c)) →
    ∀ (p q r : ℕ), Lifts U V W C (p+q+r) →
    ∀ (i : CupOp (tri X U V) A B D p q) (j : CapOp (tri X U (V ∪ W)) A C E p (q+r))
      (l : CapOp (tri X (U ∪ V) W) D C F (p+q) r)
      (k : CapOp (tri X V W) B E F q r),
    RepresentsCup _ ab p q i → RepresentsCap _ ac p (q+r) j →
    RepresentsCap _ dc (p+q) r l → RepresentsCap _ be q r k →
    ∀ a b z, l (i a b) z = k b (j a (hPush (reassociate U V W) C (p+(q+r))
      ((Nat.add_assoc p q r) ▸ z))) :=
  RelativeLaws.capAssociative capAssoc capChains sumCoordinates chainCoordinates sumChainCoordinates

end Relative

section Shuffle
open ShuffleSpec (Connect face leftTarget rightTarget leftMap rightMap move)

theorem connectingUnique (P : Pair.{w}) (S : Set P.sub) (A : Type u) [AddCommGroup A]
    (n : ℕ) (x : Chains.relativeHomology P A ((n+1 : ℕ) : ℤ)) :
    ∃! y, Connect P S A n x y :=
  ShuffleLaws.connectUnique chainCoordinates P S A n x

theorem shuffleConnecting :
  ∀ (P Q : Pair.{w}) (A : Type u) (B : Type v) (C : Type t)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    (∀ (μ : HomologyOp P Q A B C (p+1) q) (ν : HomologyOp (face P) Q A B C p q),
      RepresentsShuffle P Q m (p+1) q μ → RepresentsShuffle (face P) Q m p q ν →
      ∀ x dx y, Connect P ∅ A p x dx →
        Connect (boxPair P Q) (leftTarget P Q).subspace C (p+q)
          (move _ C (by omega : p+1+q=p+q+1) (μ x y))
          (hPush (leftMap P Q) C (p+q) (ν dx y))) ∧
    (∀ (μ : HomologyOp P Q A B C p (q+1)) (ν : HomologyOp P (face Q) A B C p q),
      RepresentsShuffle P Q m p (q+1) μ → RepresentsShuffle P (face Q) m p q ν →
      ∀ x y dy, Connect Q ∅ B q y dy →
        Connect (boxPair P Q) (rightTarget P Q).subspace C (p+q)
          (μ x y) ((-1 : ℤ)^p • hPush (rightMap P Q) C (p+q) (ν x dy))) :=
  ShuffleLaws.boundaries chainCoordinates chainCoordinates chainCoordinates
    shuffleNatural shuffleBoundary

end Shuffle


/- The class laws use the chain identities above. For open subspaces the
three-subspace comparison is available in every degree. -/

theorem cupAssociative : ProductTheorems.cupAssociative.{u,w} := by
  intro X U V W A B C D E F _ _ _ _ _ _ ab bc dc ae compat hu hv hw p q r
  exact cupAssociativeOfComparison
    X U V W A B C D E F ab bc dc ae compat p q r
    (RelativeLaws.openTriple X U V W hu hv hw F _).1

theorem crossAssociative : ProductTheorems.crossAssociative.{u,w} := by
  intro P Q R A B C D E F _ _ _ _ _ _ ab bc dc ae compat hp hq hr p q r
  let X := (boxPair (boxPair P Q) R).space
  have hu : IsOpen {x : X | x.1.1 ∈ P.subspace} :=
    hp.preimage (continuous_fst.comp continuous_fst)
  have hv : IsOpen {x : X | x.1.2 ∈ Q.subspace} :=
    hq.preimage (continuous_snd.comp continuous_fst)
  have hw : IsOpen {x : X | x.2 ∈ R.subspace} := hr.preimage continuous_snd
  exact crossAssociativeOfComparison
    P Q R A B C D E F ab bc dc ae compat p q r
    (RelativeLaws.openTriple X _ _ _ hu hv hw F _).1

theorem capAssociative : ProductTheorems.capAssociative.{u,w} := by
  intro X U V W A B C D E F _ _ _ _ _ _ ab ac dc be compat hu hv hw p q r
  exact capAssociativeOfComparison X U V W A B C D E F ab ac dc be compat p q r
    (RelativeLaws.openTriple X U V W hu hv hw C _).2

theorem shuffleSwap : ProductTheorems.shuffleSwap.{u,v,w,t} :=
  ShuffleLaws.interchange chainCoordinates chainCoordinates

universe d' e' g'

theorem shuffleAssociative : ProductTheorems.shuffleAssociative.{u,v,w,t,d',e',g'} :=
  ShuffleLaws.associativity chainCoordinates chainCoordinates chainCoordinates

open ProductTheorems
open P202Specs.RelativeCupProduct (HR)
open Top03Specs.RelativeHomologyKunneth (H)

lemma scalar_natural (R : Type u) [CommRing R] (e : ScalarSpec.Comparison.{u,w} R) :
    comparisonNatural R (fun P n => (e.rel P).hom n) (fun P n => (e.rel P).coh n) := by
  intro P Q f n
  exact ⟨(e.pair f n).2.1, (e.pair f n).2.2⟩

theorem scalarProducts : ProductTheorems.scalarProducts.{u,w} := by
  intro R _
  obtain ⟨e,hc,hx,hs⟩ := ProductsCoefficients.scalarComparison.{u,w} comparison R
  exact ⟨_,_,scalar_natural R e,hc,hx,hs⟩

/-- Over a field finite cohomology suffices in place of finite homology.
The vector space embeds in its double dual without a finiteness hypothesis. -/
lemma finite_homology (k : Type u) [Field k] (P : Pair.{w}) (h : finiteCohomology k P)
    (n : ℕ) : FiniteDimensional k (H k P n) := by
  let := h n
  let e : HR k P n ≃ₗ[k] Module.Dual k (H k P n) :=
    LinearEquiv.ofBijective (Top03Specs.RelativeExternalProducts.kronecker k P n)
      (P202.UniversalCoefficients.evaluation_bijective k (ordinary k k P) (n : ℤ))
  let : FiniteDimensional k (Module.Dual k (H k P n)) := e.finiteDimensional
  exact FiniteDimensional.of_injective (Module.Dual.eval k (H k P n))
    (Module.Free.chooseBasis k (H k P n)).eval_injective

theorem reducedKunneth : ProductTheorems.reducedKunneth.{u,w} := by
  intro k _
  obtain ⟨e,E,_,_,hl,hn⟩ := ProductsReducedKunneth.reduced.{u,w}
    fieldHomology ringLaws comparison openComparison shuffleClasses crossClasses crossClassNatural k
  refine ⟨_,_,E.hom,E.coh,scalar_natural k e,?_,hn⟩
  intro X Y a b
  obtain ⟨hf,hp⟩ := hl X Y a b
  refine ⟨?_,hp⟩
  rintro (h|hx|hy)
  · exact hf h
  · exact hf (.inl (finite_homology k _ hx))
  · exact hf (.inr (finite_homology k _ hy))

end IndexGeometry.TOP05.OrdinaryProducts
