import MathGenome.Internal.AlgebraCore.P103.Ch11.ArbitraryRankPIDSubmodules
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamSphereCup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch

noncomputable section
namespace IndexGeometry.TOP08.SeamSphereCup
open SeamSphereCupSpec
open SmoothPD.Adjoint (sign)
open DualCells FlagComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {k : ℕ}
variable {X : Type} [TopologicalSpace X] {n : ℕ}
open TubeTarget (absPush abs_d)
lemma onSingles {M : Type} [AddCommGroup M] (a b : ZChain X n →ₗ[ℤ] M)
    (h : ∀ s, a (Finsupp.single s 1) = b (Finsupp.single s 1)) :
    a = b := by
  apply Finsupp.lhom_ext
  intro s r
  rw [show Finsupp.single s r = r • Finsupp.single s (1 : ℤ) by simp,
    map_zsmul,map_zsmul,h]

open P202Specs.AlexanderWhitney P202Specs.CupProduct P202Specs.ShuffleModel
open P202.CupProduct
open scoped TensorProduct Classical
variable {Z : Type} [TopologicalSpace Z]
abbrev sendChain (f : C(Z,X)) (n : ℕ) : ZChain Z n →ₗ[ℤ] ZChain X n := absPush f n
lemma sendChain_d (f : C(Z,X)) (z : ZChain Z (n+1)) :
    integralD X n (sendChain f (n+1) z) = sendChain f n (integralD Z n z) := abs_d f n z

def product (a b : Cochain ℤ (TopCat.of X) k) (h : k+k=n) :
    ZChain (X × X) n →ₗ[ℤ] ℤ :=
  (totalPairing ℤ a b n h).comp (aw ℤ (TopCat.of X) (TopCat.of X) n)

lemma product_boundary (a b : Cochain ℤ (TopCat.of X) k)
    (ha : delta ℤ (TopCat.of X) k a = 0) (hb : delta ℤ (TopCat.of X) k b = 0)
    (h : k+k=n) (w : ZChain (X × X) (n+1)) :
    product a b h (integralD (X × X) n w) = 0 := by
  have e := LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity ℤ
    (TopCat.of X) (TopCat.of X) n) w
  exact (congrArg (totalPairing ℤ a b n h) e.symm).trans
    (totalPairing_boundary ℤ a b ha hb n h _)

lemma tensorClosed (x y : ZChain X (k+1)) (hx : integralD X k x = 0) (hy : integralD X k y = 0)
    (h : k+1+(k+1)=n+1) :
    totalBoundary ℤ (TopCat.of X) (TopCat.of X) n
      (Pi.single (⟨(k+1,k+1),h⟩ : Diagonal (n+1)) (x ⊗ₜ[ℤ] y)) = 0 := by
  obtain rfl : n = k+k+1 := by omega
  rw [P202.ShuffleBoundary.totalBoundary_single_positive]
  have l : leftBoundary ℤ (TopCat.of X) (TopCat.of X) k (k+1) (x ⊗ₜ[ℤ] y) = 0 := by
    change integralD X k x ⊗ₜ[ℤ] y = 0
    rw [hx,TensorProduct.zero_tmul]
  have r : rightBoundary ℤ (TopCat.of X) (TopCat.of X) (k+1) k (x ⊗ₜ[ℤ] y) = 0 := by
    change x ⊗ₜ[ℤ] integralD X k y = 0
    rw [hy,TensorProduct.tmul_zero]
  simp only [l,r,Pi.single_zero,smul_zero,add_zero]

lemma crossCycle (a b : Cochain ℤ (TopCat.of X) k)
    (ha : delta ℤ (TopCat.of X) k a = 0) (hb : delta ℤ (TopCat.of X) k b = 0)
    (h : k+k=n+1) (x y : ZChain X k)
    (hc : totalBoundary ℤ (TopCat.of X) (TopCat.of X) n
      (Pi.single (⟨(k,k),h⟩ : Diagonal (n+1)) (x ⊗ₜ[ℤ] y)) = 0) :
    ∃ z : ZChain (X × X) (n+1), integralD (X × X) n z = 0 ∧ product a b h z = a x * b y := by
  let W := TopCat.of X
  let t : Total ℤ W W (n+1) := Pi.single (⟨(k,k),h⟩ : Diagonal (n+1)) (x ⊗ₜ[ℤ] y)
  change totalBoundary ℤ W W n t = 0 at hc
  refine ⟨shuffle ℤ W W (n+1) t,?_,?_⟩
  · have e := LinearMap.congr_fun (P202.ShuffleChains.chain_identity ℤ W W n) t
    exact e.trans ((congrArg (shuffle ℤ W W n) hc).trans (map_zero _))
  obtain ⟨_,H,_,_⟩ := P202.EilenbergZilber.naturalHomotopies.{0,0} ℤ
  have eq := LinearMap.congr_fun (H.succ W W n) t
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,LinearMap.add_apply,
    hc,map_zero,add_zero] at eq
  have l := congrArg (totalPairing ℤ a b _ h) eq
  rw [map_sub,totalPairing_boundary ℤ a b ha hb _ h] at l
  refine (sub_eq_zero.mp l).trans ?_
  change tensorPairing ℤ a b (t ⟨(k,k),h⟩) = _
  rw [show t ⟨(k,k),h⟩ = x ⊗ₜ[ℤ] y from Pi.single_eq_same _ _]
  rfl

/-- The shuffle of the two cycles has evaluation one. Since z spans, its evaluation divides one. -/
theorem crossUnit (a b : Cochain ℤ (TopCat.of X) (k+1))
    (ha : delta ℤ (TopCat.of X) (k+1) a = 0) (hb : delta ℤ (TopCat.of X) (k+1) b = 0)
    (h : k+1+(k+1)=n+1) (x y : ZChain X (k+1))
    (hx : integralD X k x = 0) (hy : integralD X k y = 0)
    (ex : a x = 1) (ey : b y = 1)
    (z : ZChain (X × X) (n+1)) (hz : Spans z) :
    ∃ d : ℤ, product a b h z = sign d := by
  obtain ⟨r,hr,er⟩ := crossCycle a b ha hb h x y (tensorClosed x y hx hy h)
  obtain ⟨j,w,e⟩ := hz r hr
  have l := congrArg (product a b h) e
  rw [map_sub,map_zsmul,product_boundary a b ha hb h,er,ex,ey,one_mul,zsmul_eq_mul,Int.cast_id] at l
  have u : IsUnit (product a b h z) :=
    isUnit_of_mul_isUnit_right (show IsUnit (j * product a b h z) by
      rw [← sub_eq_zero.mp l]; exact isUnit_one)
  rcases Int.isUnit_iff.mp u with e|e
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩

abbrev scalar (X : Type) [TopologicalSpace X] (i : ℕ) := Cochain ℤ (TopCat.of X) i

def pairing (a b : scalar X k) (h : k+k=n) : scalar X n :=
  castCochain ℤ h (cup ℤ (TopCat.of X) k k a b)

lemma pullClosed {W : Type} [TopologicalSpace W] (f : C(W,X)) (a : scalar X k)
    (ha : delta ℤ (TopCat.of X) k a = 0) :
    delta ℤ (TopCat.of W) k (a.comp (sendChain f k)) = 0 := by
  apply LinearMap.ext
  intro z
  change a (sendChain f k (integralD W k z)) = 0
  rw [← sendChain_d]
  exact LinearMap.congr_fun ha _

lemma pairing_natural {W : Type} [TopologicalSpace W] (f : C(W,X)) (a b : scalar X k)
    (h : k+k=n) (z : ZChain W n) :
    pairing (a.comp (sendChain f k)) (b.comp (sendChain f k)) h z =
      pairing a b h (sendChain f n z) := by
  subst n
  exact (LinearMap.congr_fun (cup_natural ℤ (TopCat.ofHom f) k k a b) z).symm

lemma pairing_boundary (a b : scalar X k) (h : k+k=n)
    (ha : delta ℤ (TopCat.of X) k a = 0) (hb : delta ℤ (TopCat.of X) k b = 0)
    (w : ZChain X (n+1)) : pairing a b h (integralD X n w) = 0 := by
  subst n
  exact LinearMap.congr_fun (cup_cocycle ℤ (TopCat.of X) k k a b ha hb) w
lemma product_eq (a b : scalar X k) (h : k+k=n) :
    product a b h = pairing
      (a.comp (sendChain (⟨Prod.fst,continuous_fst⟩ : C(X × X,X)) k))
      (b.comp (sendChain (⟨Prod.snd,continuous_snd⟩ : C(X × X,X)) k)) h := by
  apply onSingles
  intro s
  rw [pairing,cast_cup_single,LinearMap.comp_apply,LinearMap.comp_apply]
  change tensorPairing ℤ a b (aw ℤ (TopCat.of X) (TopCat.of X) n
    (Finsupp.single s 1) ⟨(k,k),h⟩) = _
  rw [P202.AlexanderWhitney.formula,one_smul]
  erw [P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single]
  rfl

lemma pairing_swap (a b : scalar X k) (h : k+k=n+1)
    (ha : delta ℤ (TopCat.of X) k a = 0) (hb : delta ℤ (TopCat.of X) k b = 0)
    (z : ZChain X (n+1)) (hz : integralD X n z = 0) :
    pairing b a h z = (-1 : ℤ)^k * pairing a b h z := by
  obtain ⟨H⟩ := P202.CupProduct.diagonalHomotopy.{0,0} ℤ
  have e := LinearMap.congr_fun (cup_commutator_positive ℤ H b a hb ha n h) z
  change pairing b a h z - (-1 : ℤ)^(k*k) • pairing a b h z =
    commutativityPrimitive ℤ H b a n h (integralD X n z) at e
  rw [hz,map_zero,smul_eq_mul] at e
  have par : (-1 : ℤ)^(k*k) = (-1 : ℤ)^k := by
    rw [← SmoothPD.Adjoint.sign_nat,← SmoothPD.Adjoint.sign_nat]
    simp only [sign,Nat.cast_mul]
    rw [Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one (k : ℤ) with h|h <;> simp [h]
  rw [par] at e
  exact sub_eq_zero.mp e

open CategoryTheory HomologicalComplex P202Specs.SingularChains
abbrev Sp (k : ℕ) := CoreSpec.Sphere (k+1)

lemma sphereFill (hn : n ≠ k) (z : ZChain (Sp k) n) (hz : redCycle z) :
    ∃ y : ZChain (Sp k) (n+1), integralD (Sp k) n y = z := by
  let T := TopCat.of (Sp k)
  let U := augmentedShifted ℤ ℤ T
  have H : U.ExactAt (n+1) := by
    rw [exactAt_iff_isZero_homology]
    apply (U.extendHomologyIso (degreeEmbedding (-1)) (j := n+1) (show (degreeEmbedding (-1)).f (n+1) = (n : ℤ) by change -1 + (↑(n+1 : ℕ) : ℤ) = _; omega)).isZero_iff.mp
    exact (P202.SpheresDisks.sphereHomology ℤ ℤ k n).2 hn
  rw [exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),ShortComplex.moduleCat_exact_iff] at H
  apply H z
  cases n <;> exact hz

abbrev cp (u : X) (n : ℕ) := sendChain (ContinuousMap.const X u) n

/-- The image of the boundary is free over the integers even for infinitely many simplices. -/
lemma retractD (X : Type) [TopologicalSpace X] (n : ℕ) :
    ∃ r : ZChain X (n+1) →ₗ[ℤ] LinearMap.ker (integralD X n),
      ∀ x, integralD X n x = 0 → (r x).val = x := by
  let d := integralD X n
  have : Module.Free ℤ (LinearMap.range d) := P103.Ch11.ArbitraryRankPIDSubmodules.free_submodule ℤ _ _
  obtain ⟨s,hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  have sect (x) : d (s (d.rangeRestrict x)) = d x :=
    congrArg Subtype.val (DFunLike.congr_fun hs (d.rangeRestrict x))
  refine ⟨(LinearMap.id - s.comp d.rangeRestrict).codRestrict (LinearMap.ker d)
    (fun x => ?_),fun x hx => ?_⟩
  swap
  · change d (x - s (d.rangeRestrict x)) = 0
    rw [map_sub,sect,sub_self]
  · change x - s (d.rangeRestrict x) = x
    rw [show d.rangeRestrict x = 0 from Subtype.ext hx,map_zero,sub_zero]

def liftD (A : ZChain X n →ₗ[ℤ] ZChain X n) : ZChain X n →ₗ[ℤ] ZChain X (n+1) :=
  Finsupp.linearCombination ℤ fun s =>
    if h : ∃ y, integralD X n y = A (Finsupp.single s 1) then h.choose else 0

lemma lifted (A : ZChain X n →ₗ[ℤ] ZChain X n)
    (ha : ∀ x, ∃ y, integralD X n y = A x) :
    integralD X n ∘ₗ liftD A = A := by
  apply onSingles
  intro s
  rw [LinearMap.comp_apply,liftD,Finsupp.linearCombination_single,one_smul,dite_eq_left (ha _)]
  exact (ha _).choose_spec

/-- A partial homotopy from the identity to the constant map. Its identities are only needed below the dimension of the sphere. -/
def hom (u : X) : ∀ n, ZChain X n →ₗ[ℤ] ZChain X (n+1)
  | 0 => liftD (LinearMap.id - cp u 0)
  | i+1 => liftD (LinearMap.id - cp u (i+1) - hom u i ∘ₗ integralD X i)

lemma homZero (u : Sp k) (hk : 0 < k) :
    integralD (Sp k) 0 ∘ₗ hom u 0 = LinearMap.id - cp u 0 := by
  rw [hom]
  apply lifted
  intro x
  apply sphereFill hk.ne
  change augmentation ℤ ℤ (TopCat.of (Sp k)) (x - cp u 0 x) = 0
  rw [map_sub,sub_eq_zero]
  exact (ConcreteCategory.congr_hom (augmentation_naturality ℤ ℤ
    (TopCat.ofHom (ContinuousMap.const (Sp k) u))) x).symm

lemma homSucc (u : Sp k) (hn : n+1 < k) :
    integralD (Sp k) (n+1) ∘ₗ hom u (n+1) =
      LinearMap.id - cp u (n+1) - hom u n ∘ₗ integralD (Sp k) n := by
  induction n with
  | zero =>
    rw [hom]
    apply lifted
    intro x
    apply sphereFill hn.ne
    change integralD (Sp k) 0 (x - cp u 1 x - hom u 0 (integralD (Sp k) 0 x)) = 0
    unfold cp
    rw [map_sub,map_sub,sendChain_d,← LinearMap.comp_apply (integralD _ _) (hom u 0),
      homZero u (by omega)]
    exact sub_self _
  | succ n ih =>
    rw [hom]
    apply lifted
    intro x
    apply sphereFill hn.ne
    change integralD (Sp k) (n+1) (x - cp u (n+2) x - hom u (n+1) (integralD (Sp k) (n+1) x)) = 0
    unfold cp
    rw [map_sub,map_sub,sendChain_d,← LinearMap.comp_apply (integralD _ _) (hom u (n+1)),
      ih (by omega),LinearMap.sub_apply,LinearMap.comp_apply,integralD_squared,map_zero,sub_zero]
    exact sub_self _

abbrev Tot (X : Type) [TopologicalSpace X] := Total ℤ (TopCat.of X) (TopCat.of X)
abbrev bdT (X : Type) [TopologicalSpace X] := totalBoundary ℤ (TopCat.of X) (TopCat.of X)
abbrev tm (f g : C(X,X)) := totalMap ℤ (TopCat.ofHom f) (TopCat.ofHom g)
abbrev cst (u : X) := ContinuousMap.const X u
abbrev idc (X : Type) [TopologicalSpace X] := ContinuousMap.id X
lemma tm_id (n : ℕ) (x : ZChain X n) : sendChain (idc X) n x = x := TubeTarget.abs_id n x
lemma idMap (X : Type) [TopologicalSpace X] (n : ℕ) : sendChain (idc X) n = LinearMap.id :=
  LinearMap.ext (tm_id _)

def tensorH (u : X) (z : Tot X n) : Tot X (n+1) := fun i => by
  rcases i with ⟨⟨a,b⟩,h⟩
  cases a with
  | zero => exact 0
  | succ a => exact TensorProduct.map (hom u a) LinearMap.id (z ⟨(a,b),by dsimp at h; omega⟩)

lemma tensorHSucc (u : X) (z : Tot X n) (a b : ℕ) (h : a+1+b=n+1) :
    tensorH u z ⟨(a+1,b),h⟩ =
    TensorProduct.map (hom u a) LinearMap.id (z ⟨(a,b),by omega⟩) := rfl

lemma bdApply (z : Tot X (n+1)) (a b : ℕ) (h : a+b=n) :
    bdT X n z ⟨(a,b),h⟩ =
    TensorProduct.map (integralD X a) LinearMap.id (z ⟨(a+1,b),by omega⟩) +
    (-1 : ℤ)^a • TensorProduct.map LinearMap.id (integralD X b)
      (z ⟨(a,b+1),by omega⟩) := rfl

lemma tmApply (f g : C(X,X)) (z : Tot X n) (a b : ℕ) (h : a+b=n) :
    tm f g n z ⟨(a,b),h⟩ =
      TensorProduct.map (sendChain f a) (sendChain g b) (z ⟨(a,b),h⟩) := rfl

lemma tensorSub {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f g : A →ₗ[ℤ] B) :
    TensorProduct.map (f-g) (LinearMap.id : C →ₗ[ℤ] C) =
      TensorProduct.map f LinearMap.id - TensorProduct.map g LinearMap.id :=
  LinearMap.rTensor_sub f g

lemma tensorLow (u : Sp k) (z : Tot (Sp k) (n+1)) (a b : ℕ) (h : a+b=n+1) (ha : a < k) :
    bdT _ (n+1) (tensorH u z) ⟨(a,b),h⟩ +
      tensorH u (bdT _ n z) ⟨(a,b),h⟩ =
    z ⟨(a,b),h⟩ - tm (cst u) (idc _) _ z ⟨(a,b),h⟩ := by
  rw [bdApply,tmApply,idMap,tensorHSucc,TensorProduct.map_map,LinearMap.comp_id]
  cases a with
  | zero =>
    rw [homZero u ha]
    change _ + _ • (TensorProduct.map LinearMap.id (integralD _ b) 0) + 0 = _
    simp only [map_zero,smul_zero,add_zero,tensorSub,
      LinearMap.sub_apply,TensorProduct.map_id,LinearMap.id_apply]
  | succ a =>
    rw [homSucc u ha,tensorHSucc,tensorHSucc,bdApply]
    simp only [map_add,map_zsmul,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,
      tensorSub,LinearMap.sub_apply,
      TensorProduct.map_id,LinearMap.id_apply,pow_succ,mul_neg_one,neg_smul]
    unfold cp cst
    abel

lemma tensorHZero (u : X) (n : ℕ) : tensorH u (0 : Tot X n) = 0 := by
  funext ⟨⟨a,b⟩,h⟩
  cases a with
  | zero => rfl
  | succ a => rw [tensorHSucc,Pi.zero_apply,map_zero]; rfl

abbrev flipT (X : Type) [TopologicalSpace X] := interchange ℤ (TopCat.of X)
lemma flipAt (z : Tot X n) (a b : ℕ) (h : a+b=n) :
    flipT X n z ⟨(a,b),h⟩ = (-1 : ℤ)^(a*b) •
      TensorProduct.comm ℤ _ _ (z ⟨(b,a),by omega⟩) := rfl

lemma flipTm (f g : C(X,X)) (z : Tot X n) :
    flipT X n (tm f g n z) = tm g f n (flipT X n z) := by
  funext ⟨⟨a,b⟩,h⟩
  rw [flipAt,tmApply,tmApply,flipAt,map_zsmul]
  congr 1
  exact (TensorProduct.map_comm _ _ _).symm

lemma flipD (z : Tot X (n+1)) :
    bdT X n (flipT X _ z) = flipT X n (bdT X n z) :=
  LinearMap.congr_fun (interchange_boundary ℤ (TopCat.of X) n) z

/-- Contract in the first variable. The residual cycle r is supported in bidegree (n+1,0). Interchange factors and contract again, then correct by the right constant projection of the first filling. -/
lemma tensorFill (hn : 0 < n) (u : Sp (n+1)) (z : Tot (Sp (n+1)) (n+1))
    (hz : bdT _ n z = 0)
    (hl : tm (cst u) (idc _) _ z = 0) (hr : tm (idc _) (cst u) _ z = 0) :
    ∃ w, bdT _ (n+1) w = z := by
  let X := Sp (n+1)
  let l := tensorH u z
  let r := z - bdT X (n+1) l
  have rc : bdT X n r = 0 := by
    rw [show r = _ from rfl,map_sub,hz]
    have e : bdT X n (bdT X (n+1) l) = 0 :=
      LinearMap.congr_fun (totalBoundary_square ℤ (TopCat.of X) (TopCat.of X) n) l
    rw [e,sub_zero]
  have low (a b : ℕ) (h : a+b=n+1) (ha : a < n+1) : r ⟨(a,b),h⟩ = 0 := by
    have e := tensorLow u z a b h ha
    rw [hz,tensorHZero,hl,Pi.zero_apply,add_zero,sub_zero] at e
    exact sub_eq_zero.mpr e.symm
  let v := flipT X (n+1) r
  have vc : bdT X n v = 0 := by rw [show v = _ from rfl,flipD,rc,map_zero]
  have ev : bdT X (n+1) (tensorH u v) = v - tm (cst u) (idc _) _ v := by
    funext ⟨⟨a,b⟩,h⟩
    by_cases ha : a < n+1
    · have e := tensorLow u v a b h ha
      rw [vc,tensorHZero,Pi.zero_apply,add_zero] at e
      exact e
    dsimp at h
    obtain rfl : b = 0 := by omega
    obtain rfl : a = n+1 := by omega
    have e (i j : ℕ) (p : i+j=n+1) (hi : 0 < i) : v ⟨(i,j),p⟩ = 0 := by
      rw [show v = flipT X (n+1) r from rfl,flipAt,low _ _ _ (by omega),map_zero,smul_zero]
    rw [Pi.sub_apply,bdApply,tmApply,tensorHSucc,tensorHSucc,e _ _ _ (by omega)]
    rw [e n 1 (by omega) hn]
    simp only [map_zero,smul_zero,add_zero,sub_zero]
  have ef := congrArg (flipT X (n+1)) ev
  have ff : flipT X (n+1) v = r :=
    LinearMap.congr_fun (interchange_squared ℤ (TopCat.of X) (n+1)) r
  rw [← flipD,map_sub,flipTm,ff] at ef
  let R := tm (idc X) (cst u)
  have er : bdT X (n+1) (R (n+2) l) = R (n+1) (bdT X (n+1) l) :=
    LinearMap.congr_fun (P202.AlexanderWhitney.totalMap_boundary ℤ
      (TopCat.ofHom (idc X)) (TopCat.ofHom (cst u)) (n+1)) l
  refine ⟨flipT X _ (tensorH u v) + l - R _ l,?_⟩
  rw [map_sub,map_add,ef,er]
  change r - R _ r + _ - _ = _
  dsimp only [r]
  change R _ z = 0 at hr
  rw [map_sub,hr]
  abel

abbrev fstC (X : Type) [TopologicalSpace X] : C(X × X,X) := ⟨Prod.fst,continuous_fst⟩
abbrev sndC (X : Type) [TopologicalSpace X] : C(X × X,X) := ⟨Prod.snd,continuous_snd⟩
abbrev M (u : X) := (mer u).comp (sndC X)
abbrev L (u : X) := (lon u).comp (fstC X)
abbrev AW (X : Type) [TopologicalSpace X] := aw ℤ (TopCat.of X) (TopCat.of X)

lemma reducedFill (hn : 0 < n) (u : Sp (n+1))
    (x : ZChain (Sp (n+1) × Sp (n+1)) (n+1)) (hx : integralD _ n x = 0)
    (hm : sendChain (M u) _ x = 0) (hl : sendChain (L u) _ x = 0) :
    ∃ w, integralD _ (n+1) w = x := by
  let X := Sp (n+1)
  let T := TopCat.of X
  have eq : bdT X n (AW X (n+1) x) = AW X n (integralD _ n x) :=
    LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity ℤ T T n) x
  rw [hx,map_zero] at eq
  have em : tm (cst u) (idc X) _ (AW X (n+1) x) = AW X _ (sendChain (M u) _ x) :=
    LinearMap.congr_fun (P202.AlexanderWhitney.naturality ℤ
      (TopCat.ofHom (cst u)) (TopCat.ofHom (idc X)) (n+1)) x
  have el : tm (idc X) (cst u) _ (AW X (n+1) x) = AW X _ (sendChain (L u) _ x) :=
    LinearMap.congr_fun (P202.AlexanderWhitney.naturality ℤ
      (TopCat.ofHom (idc X)) (TopCat.ofHom (cst u)) (n+1)) x
  rw [hm,map_zero] at em
  rw [hl,map_zero] at el
  obtain ⟨w,hw⟩ := tensorFill hn u _ eq em el
  obtain ⟨H,_,_,_⟩ := P202.EilenbergZilber.naturalHomotopies.{0,0} ℤ
  let y : Chains ℤ (productSpace T T) (n+1) := x
  let D := P202Specs.EZProductHomotopy.differential ℤ (productSpace T T)
  have hy : D n y = 0 := hx
  have e := LinearMap.congr_fun (H.succ T T n) y
  change shuffle ℤ T T (n+1) (AW X _ y) - y =
    D (n+1) (H.hom T T (n+1) y) + H.hom T T n (D n y) at e
  rw [hy,map_zero,add_zero] at e
  refine ⟨shuffle ℤ T T _ w - H.hom T T (n+1) y,?_⟩
  have d : D (n+1) (shuffle ℤ T T _ w) =
      shuffle ℤ T T _ (bdT X (n+1) w) :=
    LinearMap.congr_fun (P202.ShuffleChains.chain_identity ℤ T T (n+1)) w
  change D (n+1) (shuffle ℤ T T _ w - H.hom T T (n+1) y) = y
  rw [map_sub,d,hw,← e,sub_sub_cancel]

lemma sendComp {Y : Type} [TopologicalSpace Y] (f : C(X,Y)) (g : C(Y,Z))
    (z : ZChain X n) :
    sendChain g n (sendChain f n z) = sendChain (g.comp f) n z :=
  (TubeTarget.abs_comp f g n z).symm

abbrev Coc (a : scalar X n) := delta ℤ (TopCat.of X) n a = 0

lemma cocEval {a : scalar X n} (ha : Coc a) (x : ZChain X (n+1)) :
    a (integralD X n x) = 0 := LinearMap.congr_fun ha x

lemma integralDual (g : ZChain X (k+1)) (hg : Generator g) :
    ∃ a : scalar X (k+1), Coc a ∧ a g = 1 := by
  obtain ⟨r,hr⟩ := retractD X k
  have loc (x) := hg.2 (r x).val (r x).property
  choose j hj using fun x => (loc x).exists
  have unique (x) (t : ℤ) (h : ∃ w, (r x).val - t • g = integralD X (k+1) w) :
      j x = t := (loc x).unique (hj x) h
  let a : scalar X (k+1) := AddMonoidHom.toIntLinearMap {
    toFun := j
    map_zero' := unique _ _ ⟨0,by simp⟩
    map_add' := by
      intro x y
      obtain ⟨w,hw⟩ := hj x
      obtain ⟨v,hv⟩ := hj y
      apply unique
      refine ⟨w+v,?_⟩
      rw [map_add,map_add,← hw,← hv,add_smul,Submodule.coe_add]
      abel }
  refine ⟨a,?_,unique g 1 ⟨0,by rw [hr _ hg.1,one_smul,sub_self,map_zero]⟩⟩
  apply LinearMap.ext
  intro w
  exact unique (integralD X (k+1) w) 0 ⟨w,by rw [hr _ (integralD_squared w),zero_smul,sub_zero]⟩

lemma coordinates (g : ZChain X (k+1)) (hg : Generator g)
    (a b : scalar X (k+1)) (ha : Coc a) (hb : Coc b) (e : a g = 1)
    (x : ZChain X (k+1)) (hx : integralD X k x = 0) : b x = a x * b g := by
  obtain ⟨j,⟨w,hw⟩,_⟩ := hg.2 x hx
  have eval (c : scalar X (k+1)) (hc : Coc c) : c x = j * c g := by
    have eq := congrArg c hw
    rw [map_sub,map_zsmul,cocEval hc,smul_eq_mul] at eq
    exact sub_eq_zero.mp eq
  rw [eval b hb,eval a ha,e,mul_one]

lemma constFill (u : X) (x : ZChain X (k+1)) (hx : integralD X k x = 0) :
    ∃ w, integralD X (k+1) w = cp u (k+1) x := by
  let f := ContinuousMap.const X (PUnit.unit : PUnit.{1})
  let g := ContinuousMap.const PUnit.{1} u
  have h : integralD _ k (sendChain f _ x) = 0 := by rw [sendChain_d,hx,map_zero]
  obtain ⟨w,hw⟩ := fill_contractible (z := sendChain f _ x) h
  exact ⟨sendChain g _ w,by rw [sendChain_d,hw,sendComp]; rfl⟩

/-- Subtract both axis projections by successive differences. Their composite is constant and hence contributes zero in positive degree. -/
lemma axes (hn : 0 < n) (u : Sp (n+1)) (a : scalar (Sp (n+1) × Sp (n+1)) (n+1))
    (ha : Coc a) (x : ZChain (Sp (n+1) × Sp (n+1)) (n+1)) (hx : integralD _ n x = 0) :
    a x = a (sendChain (M u) _ x) + a (sendChain (L u) _ x) := by
  let X := Sp (n+1)
  let y := x - sendChain (M u) _ x
  let z := y - sendChain (L u) _ y
  have hy : integralD _ n y = 0 := by
    dsimp only [y]
    rw [map_sub,sendChain_d,hx,map_zero,sub_zero]
  have hz : integralD _ n z = 0 := by
    dsimp only [z]
    rw [map_sub,sendChain_d,hy,map_zero,sub_zero]
  have ey : sendChain (M u) _ y = 0 := by
    dsimp only [y]
    rw [map_sub,sendComp,show (M u).comp (M u) = M u from rfl,sub_self]
  have em : sendChain (M u) _ z = 0 := by
    dsimp only [z]
    rw [map_sub,ey,sendComp,show (M u).comp (L u) = (L u).comp (M u) from rfl,
      ← sendComp,ey,map_zero,sub_zero]
  have el : sendChain (L u) _ z = 0 := by
    dsimp only [z]
    rw [map_sub,sendComp,show (L u).comp (L u) = L u from rfl,sub_self]
  obtain ⟨w,hw⟩ := reducedFill hn u z hz em el
  have e := cocEval ha w
  rw [hw] at e
  dsimp only [z,y] at e
  obtain ⟨v,hv⟩ := constFill (u,u) x hx
  have ec : a (sendChain ((L u).comp (M u)) _ x) = 0 := by
    change a (cp (u,u) _ x) = 0
    rw [← hv,cocEval ha]
  rw [map_sub (sendChain (L u) _),sendComp,map_sub,map_sub,map_sub,ec] at e
  omega

/-- Evaluation against the back face leaves a chain on the front face. The Leibniz rule makes this a cycle for a closed test and a cycle input. -/
def slice (h : k+k=n) (b : scalar X k) : ZChain X n →ₗ[ℤ] ZChain X k :=
  Finsupp.linearCombination ℤ fun s =>
    b (Finsupp.single (back h s) 1) • Finsupp.single (front h s) 1

lemma slice_eval (a b : scalar X k) (h : k+k=n) (z : ZChain X n) :
    pairing a b h z = a (slice h b z) := by
  suffices pairing a b h = a ∘ₗ slice h b from DFunLike.congr_fun this z
  apply onSingles
  intro s
  rw [pairing,cast_cup_single,LinearMap.comp_apply,slice,Finsupp.linearCombination_single,
    one_smul,map_zsmul,smul_eq_mul,mul_comm]

lemma slice_cycle (h : k+1+(k+1)=n+1) (b : scalar X (k+1)) (hb : Coc b)
    (z : ZChain X (n+1)) (hz : integralD X n z = 0) :
    integralD X k (slice h b z) = 0 := by
  obtain rfl : n = k+(k+1) := by omega
  ext s
  let a : scalar X k := Finsupp.lapply s
  have e := LinearMap.congr_fun (cup_boundary_left ℤ (TopCat.of X) k (k+1) a b hb) z
  change pairing (delta ℤ (TopCat.of X) k a) b h z =
    cup ℤ (TopCat.of X) k (k+1) a b (integralD X _ z) at e
  rw [slice_eval,hz,map_zero] at e
  exact e

abbrev pull (f : C(Z,X)) (a : scalar X k) : scalar Z k := a.comp (sendChain f k)

lemma pairing_expand (hk : 0 < k) (u : Sp (k+1)) (h : k+1+(k+1)=n+1)
    (gm gl : ZChain (Sp (k+1)) (k+1)) (hm : Generator gm) (hl : Generator gl)
    (p q : scalar (Sp (k+1)) (k+1)) (hp : Coc p) (hq : Coc q) (ep : p gm = 1) (eq : q gl = 1)
    (z : ZChain (Sp (k+1) × Sp (k+1)) (n+1)) (hz : integralD _ n z = 0)
    (a b : scalar (Sp (k+1) × Sp (k+1)) (k+1)) (ha : Coc a) (hb : Coc b) :
    pairing a b h z =
      pairing (pull (sndC _) p) b h z * pull (mer u) a gm +
      pairing (pull (fstC _) q) b h z * pull (lon u) a gl := by
  rw [slice_eval,slice_eval,slice_eval]
  let x := slice h b z
  have hx := slice_cycle h b hb z hz
  rw [axes hk u a ha _ hx]
  let X := Sp (k+1)
  have cy (f : C(X × X,X)) : integralD X k (sendChain f _ x) = 0 := by
    rw [sendChain_d,hx,map_zero]
  have e := coordinates gm hm p (pull (mer u) a) hp (pullClosed _ a ha) ep _ (cy (sndC X))
  have l := coordinates gl hl q (pull (lon u) a) hq (pullClosed _ a ha) eq _ (cy (fstC X))
  unfold M L
  rw [← sendComp,← sendComp]
  exact congrArg₂ (· + ·) e l

lemma square_zero (h : k+1+(k+1)=n+1) (f : C(X,Sp (k+1)))
    (p : scalar (Sp (k+1)) (k+1)) (hp : Coc p) (z : ZChain X (n+1))
    (hz : integralD X n z = 0) : pairing (pull f p) (pull f p) h z = 0 := by
  have hc : integralD _ n (sendChain f _ z) = 0 := by rw [sendChain_d,hz,map_zero]
  obtain ⟨w,hw⟩ := sphereFill (k := k+1) (n := n+1) (by omega) (sendChain f _ z) hc
  unfold pull
  rw [pairing_natural,← hw,pairing_boundary p p h hp hp]

/-- The shuffle uses longitude first. Commuting the two factors changes the common sign by the parity of the sphere dimension. -/
lemma scalarFormula (hk : 0 < k) (u : Sp (k+1)) (h : k+1+(k+1)=n+1)
    (gm gl : ZChain (Sp (k+1)) (k+1)) (hm : Generator gm) (hl : Generator gl)
    (z : ZChain (Sp (k+1) × Sp (k+1)) (n+1)) (hz : integralD _ n z = 0) (hs : Spans z) :
    ∃ d : ℤ, ∀ a b : scalar (Sp (k+1) × Sp (k+1)) (k+1), Coc a → Coc b →
      pairing a b h z = sign d * (pull (mer u) a gm * pull (lon u) b gl +
        (-1 : ℤ)^(k+1) * (pull (lon u) a gl * pull (mer u) b gm)) := by
  obtain ⟨p,hp,ep⟩ := integralDual gm hm
  obtain ⟨q,hq,eq⟩ := integralDual gl hl
  obtain ⟨d,ed⟩ := crossUnit q p hq hp h gl gm hl.1 hm.1 eq ep z hs
  let X := Sp (k+1)
  let P := pull (sndC X) p
  let Q := pull (fstC X) q
  have hP : Coc P := pullClosed _ _ hp
  have hQ : Coc Q := pullClosed _ _ hq
  rw [product_eq] at ed
  change pairing Q P h z = sign d at ed
  have eP : pairing P P h z = 0 := square_zero h (sndC X) p hp z hz
  have eQ : pairing Q Q h z = 0 := square_zero h (fstC X) q hq z hz
  have ePQ := pairing_swap Q P h hQ hP z hz
  refine ⟨d+↑(k+1 : ℕ),?_⟩
  intro a b ha hb
  have expand := pairing_expand hk u h gm gl hm hl p q hp hq ep eq z hz
  have e := expand a b ha hb
  change pairing a b h z = pairing P b h z * _ + pairing Q b h z * _ at e
  rw [e,pairing_swap b P h hb hP z hz,pairing_swap b Q h hb hQ z hz,
    expand b P hb hP,expand b Q hb hQ]
  change _ * (pairing P P h z * _ + pairing Q P h z * _) * _ + _ * (pairing P Q h z * _ + pairing Q Q h z * _) * _ = _
  rw [eP,eQ,ePQ,ed,← SmoothPD.Adjoint.sign_mul,SmoothPD.Adjoint.sign_nat]
  ring

open DeckSpec
variable {G : Type} [Group G]
def coord (i : G) : RingOf G →ₗ[ℤ] ℤ :=
  (Finsupp.lapply i).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom.toIntLinearMap

lemma decompose (x y : RingOf G) (t : Finset G) (h : x.coeff.support ⊆ t) :
    x * y = ∑ i ∈ t, MonoidAlgebra.single i (1 : ℤ) * (coord i x • y) := by
  have ex : x = ∑ i ∈ t, coord i x • MonoidAlgebra.single i (1 : ℤ) := by
    refine (MonoidAlgebra.sum_coeff_single x).symm.trans ?_
    unfold Finsupp.sum
    rw [Finset.sum_subset h (by
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi,MonoidAlgebra.single_zero])]
    apply Finset.sum_congr rfl
    intro i _
    rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    rfl
  conv_lhs => rw [ex,Finset.sum_mul]
  simp only [smul_mul_assoc,mul_smul_comm]

/-- First recover the second factor coefficientwise. Then expand the first factor over the finite union of its supports, keeping multiplication in the given order. -/
lemma liftPair {I : Type} (s : Finset I) (j : I → ℤ) (x y : I → RingOf G)
    (a b c d : RingOf G) (r e : ℤ)
    (h : ∀ i l : G, (∑ t ∈ s, j t • (coord i (x t) * coord l (y t))) =
      r * (coord i a * coord l b + e * (coord i c * coord l d))) :
    (∑ t ∈ s, j t • (x t * y t)) = r • (a*b + e • (c*d)) := by
  have hc (i : G) : (∑ t ∈ s, j t • (coord i (x t) • y t)) =
      r • (coord i a • b + e • (coord i c • d)) := by
    apply MonoidAlgebra.coeff_injective
    ext l
    change coord l (∑ t ∈ s, j t • (coord i (x t) • y t)) = coord l (r • (coord i a • b + e • (coord i c • d)))
    simp only [map_sum,map_zsmul,map_add,smul_eq_mul]
    simpa only [smul_eq_mul] using h i l
  let T := (s.biUnion fun t => (x t).coeff.support) ∪ (a.coeff.support ∪ c.coeff.support)
  have hx (t) (ht : t ∈ s) : (x t).coeff.support ⊆ T :=
    Finset.Subset.trans (Finset.subset_biUnion_of_mem (fun t => (x t).coeff.support) ht) Finset.subset_union_left
  have ha : a.coeff.support ⊆ T := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have hd : c.coeff.support ⊆ T := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  rw [decompose a b T ha,decompose c d T hd]
  calc
    _ = ∑ t ∈ s, ∑ i ∈ T, MonoidAlgebra.single i (1 : ℤ) * (j t • (coord i (x t) • y t)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [decompose _ _ T (hx t ht),Finset.smul_sum]
      simp only [mul_smul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,hc]
      simp only [mul_smul_comm,mul_add,Finset.sum_add_distrib,← Finset.smul_sum]

def test (a : S X k → RingOf G) (f : RingOf G →ₗ[ℤ] ℤ) : scalar X k :=
  Finsupp.linearCombination ℤ fun s => f (a s)

lemma test_closed (a : S X k → RingOf G) (ha : SeamSphereCupSpec.Closed a)
    (f : RingOf G →ₗ[ℤ] ℤ) : Coc (test a f) := by
  apply onSingles
  intro s
  change test a f (integralD X k (Finsupp.single s 1)) = 0
  rw [integralD_one,map_sum]
  simp only [test,map_zsmul,Finsupp.linearCombination_single,one_smul]
  simpa only [map_sum,map_zsmul,map_zero] using congrArg f (ha s)

lemma test_axis (a : S X k → RingOf G) (f : RingOf G →ₗ[ℤ] ℤ) (g : ZChain Z k)
    (v : C(Z,X)) : pull v (test a f) g = f (value v g a) := by
  simp only [pull,LinearMap.comp_apply,test,Finsupp.linearCombination_apply,value,
    Finsupp.sum,map_sum,map_zsmul]
  rfl

omit [Group G] in
lemma test_pair (a b : S X k → RingOf G) (f g : RingOf G →ₗ[ℤ] ℤ)
    (h : k+k=n) (z : ZChain X n) :
    pairing (test a f) (test b g) h z =
      ∑ s ∈ z.support, z s • (f (a (front h s)) * g (b (back h s))) := by
  let t : scalar X n := Finsupp.linearCombination ℤ fun s =>
    f (a (front h s)) * g (b (back h s))
  suffices pairing (test a f) (test b g) h = t by rw [this]; rfl
  apply onSingles
  intro s
  rw [pairing,cast_cup_single]
  simp only [t,test,Finsupp.linearCombination_single,one_smul]

theorem statement : SeamSphereCupSpec.statement := by
  intro k n hk h G inst
  dsimp only
  intro u gm gl hm hl z hz hs
  obtain ⟨d,hd⟩ := scalarFormula (by omega) u h gm gl hm hl z hz hs
  refine ⟨d,?_⟩
  intro a b ha hb
  refine liftPair z.support (fun s => z s) (fun s => bar (a (front h s)))
    (fun s => b (back h s)) (bar (value (mer u) gm a)) (value (lon u) gl b)
    (bar (value (lon u) gl a)) (value (mer u) gm b) (sign d) ((-1 : ℤ)^(k+1)) ?_
  intro i l
  let f := (coord i).comp (DeckSpec.bar (G := G)).toAddMonoidHom.toIntLinearMap
  have e := hd (test a f) (test b (coord l)) (test_closed a ha f) (test_closed b hb _)
  rw [test_pair,test_axis,test_axis,test_axis,test_axis] at e
  exact e

end IndexGeometry.TOP08.SeamSphereCup
