import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLerayLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLerayKunneth
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open CategoryTheory P202.Cellular P202Specs.AlexanderWhitney P202Specs.CupProduct
open P202Specs.SingularChains P202Specs.CohomologyPairs
open scoped TensorProduct
namespace JointTopology.BLerayLocal
universe u w
variable {R : Type u} [CommRing R] {U F Y : TopCat.{w}} {t : ℕ}
variable (d : Fin t → ℕ)

abbrev V (R : Type u) [CommRing R] (U : TopCat.{w}) (t : ℕ) := Fin t → HStar R U
abbrev Src (R : Type u) [CommRing R] (U : TopCat.{w}) {t : ℕ} (d : Fin t → ℕ) (k : ℕ) :=
  DirectSum (Index d k) (Coeff R U d k)

lemma onSingles {P : V R U t → Prop} (z : P 0)
    (s : ∀ j p (a : H R U p), P (Pi.single j (DirectSum.of (H R U) p a)))
    (add : ∀ a b, P a → P b → P (a+b)) (a : V R U t) : P a := by
  rw [← Finset.univ_sum_single a]
  suffices ∀ I : Finset (Fin t), P (∑ i ∈ I, Pi.single i (a i)) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simpa using z
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    apply add _ _ _ ih
    generalize a i = x
    induction x using DirectSum.induction_on with
    | zero => simpa using z
    | of p b => exact s i p b
    | add x y hx hy => rw [Pi.single_add]; exact add _ _ hx hy

def embed (k : ℕ) : Src R U d k →ₗ[R] V R U t :=
  DirectSum.toModule R _ _ fun i =>
    (LinearMap.single R _ i.val.2).comp (DirectSum.lof R _ (H R U) i.val.1)

def select (k : ℕ) : V R U t →ₗ[R] Src R U d k :=
  ∑ j : Fin t, (DirectSum.toModule R ℕ (Src R U d k) (M := H R U)
    fun p => if h : p + d j = k then
      DirectSum.lof R _ (Coeff R U d k) ⟨(p,j),h⟩ else 0).comp (LinearMap.proj j)

lemma select_single (k : ℕ) (j : Fin t) (p : ℕ) (a : H R U p) :
    select d k (Pi.single j (DirectSum.of (H R U) p a)) =
      if h : p+d j=k then DirectSum.lof R _ (Coeff R U d k) ⟨(p,j),h⟩ a else 0 := by
  rw [select, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
      ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    split <;> rfl
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- Restrict a homogeneous total isomorphism using the complementary-degree projection. -/
lemma gradedIso (T : V R U t →ₗ[R] HStar R Y) (bij : Function.Bijective T)
    (f : ∀ p j, H R U p → H R Y (p+d j))
    (hf : ∀ j p a, T (Pi.single j (DirectSum.of (H R U) p a)) =
      DirectSum.of (H R Y) (p+d j) (f p j a)) (k : ℕ) :
    ∃ e : Src R U d k ≃ₗ[R] H R Y k, ∀ p j (h : p+d j=k) a,
      e (DirectSum.lof R _ (Coeff R U d k) ⟨(p,j),h⟩ a) = h ▸ f p j a := by
  let L := (DirectSum.component R _ (H R Y) k).comp (T.comp (embed d k))
  have calcL : ∀ p j (h : p+d j=k) a,
      L (DirectSum.lof R _ (Coeff R U d k) ⟨(p,j),h⟩ a) = h ▸ f p j a := by
    intro p j h a
    subst k
    simp only [L, LinearMap.comp_apply, embed, DirectSum.toModule_lof]
    change (T (Pi.single j (DirectSum.of (H R U) p a))) (p+d j) = _
    rw [hf, DirectSum.of_eq_same]
  have left : (select d k).comp (embed d k) = (LinearMap.id : Src R U d k →ₗ[R] _) := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨p,j⟩,h⟩
    apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply, embed, DirectSum.toModule_lof]
    change select d k (Pi.single j (DirectSum.of (H R U) p a)) = _
    rw [select_single, dite_eq_left h]
    rfl
  have eq : (DirectSum.lof R _ (H R Y) k).comp L = T.comp (embed d k) := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨p,j⟩,h⟩
    dsimp at h
    subst k
    apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply, calcL, embed, DirectSum.toModule_lof]
    exact (hf j p a).symm
  have comm : ∀ a, L (select d k a) = T a k := by
    apply onSingles
    · simp
    · intro j p a
      rw [select_single, hf]
      split
      next h => subst k; rw [calcL, DirectSum.of_eq_same]
      next h => rw [map_zero, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    · intro a b ha hb
      simp [ha,hb]
  have b : Function.Bijective L := by
    constructor
    · intro x y h
      have he : embed d k x = embed d k y := bij.1 (by
        change (T.comp (embed d k)) x = (T.comp (embed d k)) y
        rw [← eq]; simp [h])
      simpa only [← LinearMap.comp_apply, left, LinearMap.id_apply] using
        congrArg (select d k) he
    · intro y
      obtain ⟨a,ha⟩ := bij.2 (DirectSum.of (H R Y) k y)
      exact ⟨select d k a, by rw [comm,ha, DirectSum.of_eq_same]⟩
  exact ⟨LinearEquiv.ofBijective L b, calcL⟩

open BLerayKunneth
variable (c : NaturalCohomologyRing.{u,w} R)

def op (U F : TopCat.{w}) (v : Fin t → HStar R (productSpace U F)) :
    V R U t →ₗ[R] HStar R (productSpace U F) := by
  letI := (c.ring U).gradedRing
  letI := (c.ring U).algebra
  letI := (c.ring (productSpace U F)).gradedRing
  letI := (c.ring (productSpace U F)).algebra
  exact ∑ j, (LinearMap.mulRight R (v j)).comp
    ((c.pullback (firstProjection U F)).toLinearMap.comp (LinearMap.proj j))

lemma op_apply (v : Fin t → HStar R (productSpace U F)) (a : V R U t) :
    letI := (c.ring (productSpace U F)).gradedRing
    op c U F v a = ∑ j, c.pullback (firstProjection U F) (a j) * v j := by
  simp only [op, LinearMap.sum_apply]
  rfl

lemma op_single (v : Fin t → HStar R (productSpace U F)) (j : Fin t) (a : HStar R U) :
    letI := (c.ring (productSpace U F)).gradedRing
    op c U F v (Pi.single j a) = c.pullback (firstProjection U F) a * v j := by
  letI := (c.ring (productSpace U F)).gradedRing
  rw [op_apply,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

lemma extInd [CWStructure F] [Finite (Σ n, Cell F n)] [Module.Free R (HStar R F)]
    [Module.Finite R (HStar R F)] (n : ℕ) (P : H R (productSpace U F) n → Prop)
    (z : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (s : ∀ p q (h : p+q=n) a b, P (h ▸ cross R U F c p q a b)) :
    ∀ x, P x := by
  obtain ⟨e,he⟩ := (kunneth R U F inferInstance inferInstance).2 c n
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  induction x using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | of i x =>
    rcases i with ⟨⟨p,q⟩,h⟩
    change H R U p ⊗[R] H R F q at x
    rw [← DirectSum.lof_eq_of R]
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add]; exact add _ _ ha hb
    | tmul a b => rw [he]; exact s p q h a b

variable (b : Module.Basis (Fin t) R (HStar R F))

def coordPiece (U : TopCat.{w}) (p q : ℕ) (i : Fin t) :
    H R U p ⊗[R] H R F q →ₗ[R] HStar R U :=
  (TensorProduct.rid R _).toLinearMap.comp
    (TensorProduct.map (DirectSum.lof R _ (H R U) p)
      ((b.coord i).comp (DirectSum.lof R _ (H R F) q)))

variable [CWStructure F] [Finite (Σ n, Cell F n)] [Module.Free R (HStar R F)]
    [Module.Finite R (HStar R F)]

/-- Invert the external product and apply a fiber coordinate functional to each tensor. -/
def coords (U : TopCat.{w}) : HStar R (productSpace U F) →ₗ[R] V R U t :=
  DirectSum.toModule R _ _ fun n =>
    (LinearMap.pi fun i => DirectSum.toModule R _ _ (M := Piece R U F n)
      fun k => coordPiece b U k.val.1 k.val.2 i).comp
        ((kunneth R U F inferInstance inferInstance).2 c n).choose.symm.toLinearMap

lemma coords_pure (p q : ℕ) (a : H R U p) (y : H R F q) (i : Fin t) :
    coords c b U (DirectSum.of (H R (productSpace U F)) (p+q) (cross R U F c p q a y)) i =
      b.repr (DirectSum.of (H R F) q y) i • DirectSum.of (H R U) p a := by
  let E := (kunneth R U F inferInstance inferInstance).2 c (p+q)
  have h : E.choose (DirectSum.lof R _ (Piece R U F (p+q))
      ⟨(p,q),rfl⟩ (a ⊗ₜ[R] y)) = cross R U F c p q a y := E.choose_spec p q rfl a y
  rw [coords, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, ← h]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.pi_apply, DirectSum.toModule_lof, coordPiece, TensorProduct.map_tmul,
    TensorProduct.rid_tmul]
  rfl

def fixed (U : TopCat.{w}) (i : Fin t) := c.pullback (secondProjection U F) (b i)

lemma pure_mul (p q : ℕ) (a : H R U p) (y : H R F q) :
    letI := (c.ring (productSpace U F)).gradedRing
    c.pullback (firstProjection U F) (DirectSum.of (H R U) p a) *
      c.pullback (secondProjection U F) (DirectSum.of (H R F) q y) =
    DirectSum.of (H R (productSpace U F)) (p+q) (cross R U F c p q a y) := by
  letI := (c.ring (productSpace U F)).gradedRing
  rw [c.pullback_homogeneous,c.pullback_homogeneous,DirectSum.of_mul_of,
    (c.ring _).product_eq]
  rfl

lemma reconstruct (x : HStar R (productSpace U F)) :
    op c U F (fixed c b U) (coords c b U x) = x := by
  letI := (c.ring (productSpace U F)).gradedRing
  letI := (c.ring (productSpace U F)).algebra
  letI := (c.ring U).gradedRing
  letI := (c.ring U).algebra
  letI := (c.ring F).gradedRing
  letI := (c.ring F).algebra
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a y ha hy => simp only [map_add,ha,hy]
  | of n x =>
    revert x
    apply extInd c n
    · simp
    · intro a y ha hy
      simp only [map_add,ha,hy]
    · intro p q h a y
      subst n
      rw [op_apply]
      conv_rhs => rw [← pure_mul]
      conv_rhs => rw [← b.sum_repr (DirectSum.of (H R F) q y),map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [coords_pure,fixed,map_smul,map_smul,smul_mul_assoc,mul_smul_comm]

def HomBasis (d : Fin t → ℕ) (b : Module.Basis (Fin t) R (HStar R F)) :=
  ∀ i, ∃ y, b i = DirectSum.of (H R F) (d i) y

lemma fixedBij (U : TopCat.{w}) (hb : HomBasis d b) :
    Function.Bijective (op c U F (fixed c b U)) := by
  have left : Function.LeftInverse (coords c b U) (op c U F (fixed c b U)) := by
    unfold Function.LeftInverse
    apply onSingles
    · simp
    · intro j p a
      obtain ⟨y,hy⟩ := hb j
      rw [op_single,fixed,hy,pure_mul]
      funext i
      rw [coords_pure, ← hy, b.repr_self,Pi.single_apply,Finsupp.single_apply]
      by_cases e : i = j <;> simp [e,Ne.symm]
    · intro x y hx hy
      simp only [map_add,hx,hy]
  exact ⟨left.injective, fun x => ⟨_,reconstruct c b x⟩⟩

lemma repr_zero (hb : HomBasis d b) (q : ℕ) (z : H R F q) (i : Fin t) (h : d i ≠ q) :
    b.repr (DirectSum.of (H R F) q z) i = 0 := by
  let L := (DirectSum.lof R _ (H R F) q).comp (DirectSum.component R _ (H R F) q)
  have e : (b.coord i).comp L = 0 := by
    apply b.ext
    intro j
    obtain ⟨y,hy⟩ := hb j
    rw [LinearMap.comp_apply, hy]
    change b.repr (DirectSum.of (H R F) q ((DirectSum.of (H R F) (d j) y) q)) i = 0
    by_cases hj : q = d j
    · subst q
      rw [DirectSum.of_eq_same, ← hy,b.repr_self,Finsupp.single_apply,ite_eq_right]
      grind
    rw [DirectSum.of_eq_of_ne _ _ _ hj]
    simp
  have he := LinearMap.congr_fun e (DirectSum.of (H R F) q z)
  rw [LinearMap.comp_apply,show L (DirectSum.of (H R F) q z) = DirectSum.of (H R F) q z from
    congrArg (DirectSum.of (H R F) q) (DirectSum.of_eq_same q z)] at he
  exact he

lemma weight (hb : HomBasis d b) (n : ℕ) (x : H R (productSpace U F) n) (i : Fin t) :
    ∀ m, m + d i ≠ n → (coords c b U (DirectSum.of (H R (productSpace U F)) n x) i) m = 0 := by
  intro m hm
  revert x
  apply extInd c n
  · simp
  · intro a z ha hz
    simp [ha,hz]
  · intro p q h a z
    subst n
    rw [coords_pure]
    by_cases e : d i = q
    · rw [← DirectSum.of_smul, DirectSum.of_eq_of_ne _ _ _ (by omega)]
    rw [repr_zero d b hb q z i e]
    simp

section Zero
open P202.CupProduct

def zeroIso (R : Type u) [CommRing R] (U : TopCat.{w}) :
    (ordinaryCochains R R U).cycles 0 ≃ₗ[R] H R U 0 :=
  LinearEquiv.ofBijective (classMap R U 0) ⟨by
    intro a b h
    apply sub_eq_zero.mp
    apply (homologyπ_eq_zero_iff_zero R U _).mp
    change classMap R U 0 (a-b) = 0
    rw [map_sub,h,sub_self], classMap_surjective R U 0⟩

def atZero (s : Simplex U 0) : H R U 0 →ₗ[R] R :=
  (LinearMap.applyₗ (Finsupp.single s 1 : Chains R U 0)).comp
    ((cocycleValueLinear R U 0).comp (zeroIso R U).symm.toLinearMap)

lemma atZero_rep (s : Simplex U 0) (z : (ordinaryCochains R R U).cycles 0) :
    atZero s ((ordinaryCochains R R U).homologyπ 0 z) =
      cocycleValue R U 0 z (Finsupp.single s 1) := by
  change atZero s (zeroIso R U z) = _
  change cocycleValue R U 0 ((zeroIso R U).symm (zeroIso R U z)) _ = _
  rw [LinearEquiv.symm_apply_apply]

lemma zero_ext {a b : H R U 0} (h : ∀ s, atZero s a = atZero s b) : a = b := by
  apply (zeroIso R U).symm.injective
  apply cocycleValue_injective R U 0
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R U 0)).ext
  intro s
  exact h s

lemma delta_face (a : Cochain R U 0) (s : Simplex U 1) :
    delta R U 0 a (Finsupp.single s 1) =
      a (Finsupp.single (face 0 s) 1) - a (Finsupp.single (face 1 s) 1) := by
  change a (boundary R R U 0 _) = _
  rw [P202.SingularChains.boundary_single,Fin.sum_univ_two]
  simp [sub_eq_add_neg]

lemma edge (a : H R U 0) (s : Simplex U 1) :
    atZero (face 0 s) a = atZero (face 1 s) a := by
  apply sub_eq_zero.mp
  let z := (zeroIso R U).symm a
  change cocycleValue R U 0 z _ - cocycleValue R U 0 z _ = 0
  rw [← delta_face, cocycleValue_delta]
  rfl

/-- A function on vertices equal at the endpoints of every singular edge defines an H⁰ class. -/
lemma realize (f : Simplex U 0 → R) (h : ∀ s : Simplex U 1, f (face 0 s) = f (face 1 s)) :
    ∃ a : H R U 0, ∀ s, atZero s a = f s := by
  let a : Cochain R U 0 := Finsupp.llift R R R _ f
  have ha (s : Simplex U 0) : a (Finsupp.single s 1) = f s := by
    simp [a,Finsupp.llift_apply,Finsupp.lift_apply]
  have hz : delta R U 0 a = 0 := by
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R U 1)).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,delta_face,ha,ha,h,sub_self]
    rfl
  refine ⟨(ordinaryCochains R R U).homologyπ 0 (cycleOfCochain R U 0 a hz),fun s => ?_⟩
  rw [atZero_rep,cocycleValue_cycleOfCochain,ha]

lemma zeroProduct (s : Simplex U 0) (a b : H R U 0) :
    atZero s ((c.ring U).product 0 0 a b) = atZero s a * atZero s b := by
  obtain ⟨a,rfl⟩ := (zeroIso R U).surjective a
  obtain ⟨b,rfl⟩ := (zeroIso R U).surjective b
  obtain ⟨z,hz,he⟩ := (c.ring U).represents 0 0 a b
  change (c.ring U).product 0 0 (zeroIso R U a) (zeroIso R U b) = zeroIso R U z at he
  rw [he]
  change atZero s ((ordinaryCochains R R U).homologyπ 0 z) =
    atZero s ((ordinaryCochains R R U).homologyπ 0 a) * atZero s ((ordinaryCochains R R U).homologyπ 0 b)
  rw [atZero_rep,atZero_rep,atZero_rep,hz,cup_single,one_mul,P202.AlexanderWhitney.interval_self]

lemma zero_one (s : Simplex U 0) :
    letI := (c.ring U).gradedRing
    atZero s (GradedMonoid.GOne.one : H R U 0) = 1 := by
  obtain ⟨a,ha,h⟩ := (c.ring U).unit_represents
  rw [h,atZero_rep,ha]
  exact P202.SingularChains.augmentationLinear_single R R U s 1

def pt (s : Simplex U 0) : U := simplexEquiv U 0 s (Convexity.StdSimplex.single 0)
def cs (x : U) (n : ℕ) : Simplex U n := (simplexEquiv U n).symm (ContinuousMap.const _ x)
def constMap (Y : TopCat.{w}) (x : U) : Y ⟶ U := TopCat.ofHom (ContinuousMap.const _ x)

lemma const_apply (x : U) (n : ℕ) (a : Cochain R U n) (s : Simplex Y n) :
    pullback R (constMap Y x) n a (Finsupp.single s 1) = a (Finsupp.single (cs x n) 1) := by
  change a (((chainMap R R (constMap Y x)).f n).hom _) = _
  rw [P202.SingularChains.chainMap_single]
  rfl

/-- On constant simplices, the cocycle relation gives an explicit primitive in positive degree. -/
lemma const_positive (x : U) (Y : TopCat.{w}) (n : ℕ) (a : H R U (n+1)) :
    hPullback R (constMap Y x) (n+1) a = 0 := by
  obtain ⟨z,rfl⟩ := (classMap_surjective R U (n+1)) a
  let A := cocycleValue R U (n+1) z
  let r := A (Finsupp.single (cs x (n+1)) 1)
  let B : Cochain R Y n := Finsupp.llift R R R _ (fun _ => r)
  have hb (s : Simplex Y n) : B (Finsupp.single s 1) = r := by
    simp [B,Finsupp.llift_apply,Finsupp.lift_apply]
  have hz : A (boundary R R U (n+1) (Finsupp.single (cs x (n+2)) 1)) = 0 := by
    change delta R U (n+1) A _ = _
    rw [show delta R U (n+1) A = 0 from cocycleValue_delta R U (n+1) z]
    rfl
  rw [P202.SingularChains.boundary_single,map_sum,Fin.sum_univ_succ] at hz
  have faceVal (i : Fin (n+1+2)) : A (Finsupp.single (face i (cs x (n+2))) 1) = r := rfl
  simp only [map_zsmul,faceVal] at hz
  simp only [Fin.val_zero, pow_zero, one_smul,Fin.val_succ,
    pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib] at hz
  change hPullback R _ _ ((ordinaryCochains R R U).homologyπ _ z) = _
  rw [hPullback_homologyπ]
  apply homologyπ_eq_zero_of_delta R Y _ n _ rfl B
  rw [castCochain_rfl,cocycleValue_pullback]
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R Y (n+1))).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,const_apply]
  change r = B (boundary R R Y n _)
  rw [P202.SingularChains.boundary_single,map_sum]
  simp only [map_zsmul,hb]
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hz)

lemma const_zero (s : Simplex U 0) (Y : TopCat.{w}) (a : H R U 0) :
    letI := (c.ring Y).gradedRing
    hPullback R (constMap Y (pt s)) 0 a = atZero s a • (GradedMonoid.GOne.one : H R Y 0) := by
  apply zero_ext
  intro i
  rw [map_smul,zero_one c,smul_eq_mul,mul_one]
  obtain ⟨z,rfl⟩ := (classMap_surjective R U 0) a
  change atZero i (hPullback R _ 0 ((ordinaryCochains R R U).homologyπ ((0 : ℕ) : ℤ) z)) =
    atZero s ((ordinaryCochains R R U).homologyπ ((0 : ℕ) : ℤ) z)
  erw [hPullback_homologyπ R (constMap Y (pt s)) 0 z,atZero_rep,atZero_rep,cocycleValue_pullback,const_apply]
  have hs : cs (pt s) 0 = s := by
    apply (simplexEquiv U 0).injective
    rw [cs,Equiv.apply_symm_apply]
    ext x
    exact congrArg (simplexEquiv U 0 s) (Subsingleton.elim _ _)
  rw [hs]

lemma pullConst (s : Simplex U 0) (Y : TopCat.{w}) (a : HStar R U) :
    letI := (c.ring Y).gradedRing
    c.pullback (constMap Y (pt s)) a = atZero s (a 0) • (1 : HStar R Y) := by
  letI := (c.ring Y).gradedRing
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb,add_smul]
  | of p a =>
    rw [c.pullback_homogeneous]
    cases p with
    | zero => rw [DirectSum.of_eq_same,const_zero c,DirectSum.of_smul,DirectSum.one_def]
    | succ p => rw [const_positive,DirectSum.of_eq_of_ne _ _ _ (by omega)]; simp

end Zero

abbrev Mat (S : Type*) (t : ℕ) := Matrix (Fin t) (Fin t) S

/-- Row vectors act on the left. After removing the diagonal, every nonzero entry lowers degree. -/
lemma triangular {S : Type*} [Ring S] (A D B : Mat S t)
    (hd : D * B = 1) (hb : B * D = 1)
    (lo : ∀ i j, d i ≤ d j → A i j = D i j)
    (diag : ∀ i j, d i ≠ d j → B i j = 0) : IsUnit A := by
  let N := (A-D)*B
  have hn (i j) (e : d i ≤ d j) : N i j = 0 := by
    rw [show N = (A-D)*B from rfl,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : d k = d j
    · rw [Matrix.sub_apply,lo i k (by omega),sub_self,zero_mul]
    rw [diag k j hk,mul_zero]
  have hp (n : ℕ) (i j) (e : d i < d j + n) : (N^n) i j = 0 := by
    induction n generalizing i j with
    | zero =>
      rw [pow_zero,Matrix.one_apply_ne]
      grind
    | succ n ih =>
      rw [pow_succ,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : d k ≤ d j
      · rw [hn k j hk,mul_zero]
      rw [ih i k (by omega),zero_mul]
  have nil : IsNilpotent N := by
    refine ⟨Finset.univ.sup d + 1, ?_⟩
    ext i j
    have := Finset.le_sup (f := d) (Finset.mem_univ i)
    exact hp _ i j (by omega)
  have u : IsUnit D := ⟨⟨D,B,hd,hb⟩,rfl⟩
  convert nil.isUnit_one_add.mul u using 1
  simp [N,add_mul,mul_assoc,hb]

def liftM (A : Mat (H R U 0) t) : Mat (HStar R U) t :=
  Matrix.of fun i j => DirectSum.of (H R U) 0 (A i j)

def evM (s : Simplex U 0) (A : Mat (H R U 0) t) : Mat R t :=
  Matrix.of fun i j => atZero s (A i j)

lemma lift_inverse (A B : Mat (H R U 0) t)
    (h : ∀ s, evM s A * evM s B = 1) :
    letI := (c.ring U).gradedRing
    liftM A * liftM B = 1 := by
  letI := (c.ring U).gradedRing
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [liftM,Matrix.of_apply,DirectSum.of_mul_of,(c.ring U).product_eq,
    ← map_sum]
  have e : (if i = j then (1 : HStar R U) else 0) =
      DirectSum.of (H R U) 0 (if i = j then GradedMonoid.GOne.one else 0) := by
    split <;> simp [DirectSum.one_def]
  rw [e]
  apply congrArg (DirectSum.of (H R U) 0)
  apply zero_ext
  intro s
  rw [map_sum]
  simp only [zeroProduct c]
  have he := congrArg (fun M : Mat R t => M i j) (h s)
  simpa [Matrix.mul_apply, Matrix.one_apply,evM,apply_ite (atZero s),zero_one c] using he

lemma pullComp {X Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : HStar R Z) :
    c.pullback f (c.pullback g a) = c.pullback (f ≫ g) a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | of n a =>
    rw [c.pullback_homogeneous,c.pullback_homogeneous,c.pullback_homogeneous]
    simp only [hPullback,op_comp,Functor.map_comp]
    rfl

lemma pullId (a : HStar R Y) : c.pullback (𝟙 Y) a = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | of n a =>
    rw [c.pullback_homogeneous,hPullback,op_id]
    erw [(ordinaryCohomologyFunctor R R (n : ℤ)).map_id (Opposite.op Y)]
    rfl

lemma restrict_coord (s : Simplex U 0) (x : HStar R (productSpace U F)) (i : Fin t) :
    atZero s (coords c b U x i 0) = b.repr (c.pullback (fiber U F (pt s)) x) i := by
  letI := (c.ring F).gradedRing
  letI := (c.ring F).algebra
  letI := (c.ring (productSpace U F)).gradedRing
  letI := (c.ring (productSpace U F)).algebra
  conv_rhs => rw [← reconstruct c b x,op_apply,map_sum]
  have he (j : Fin t) :
      c.pullback (fiber U F (pt s))
        (c.pullback (firstProjection U F) (coords c b U x j) * fixed c b U j) =
        atZero s (coords c b U x j 0) • b j := by
    rw [map_mul,fixed,pullComp,pullComp,
      show fiber U F (pt s) ≫ firstProjection U F = constMap F (pt s) from rfl,
      show fiber U F (pt s) ≫ secondProjection U F = 𝟙 F from rfl,
      pullConst,pullId,smul_mul_assoc,one_mul]
  simp [he, map_sum,Finsupp.finsetSum_apply,Finsupp.single_apply]

/-- Uniqueness makes the pointwise inverse agree at both ends of every edge. -/
lemma invLift (A : Mat (H R U 0) t) (C : Simplex U 0 → Mat R t)
    (h : ∀ s, evM s A * C s = 1) (g : ∀ s, C s * evM s A = 1) :
    ∃ B : Mat (H R U 0) t, ∀ s, evM s B = C s := by
  have he (s : Simplex U 1) : C (face 0 s) = C (face 1 s) := by
    have e : evM (face 0 s) A = evM (face 1 s) A := by
      ext i j
      exact edge _ _
    calc
      _ = C (face 0 s) * (evM (face 1 s) A * C (face 1 s)) := by rw [h,mul_one]
      _ = _ := by rw [← e,← mul_assoc,g,one_mul]
  choose f hf using fun i j => realize (fun s => C s i j) (fun s => by rw [he])
  refine ⟨Matrix.of f,fun s => ?_⟩
  ext i j
  exact hf i j s

def changeM (v : Fin t → HStar R (productSpace U F)) : Mat (HStar R U) t :=
  Matrix.of fun i j => coords c b U (v i) j

open scoped Matrix

lemma changeUnit (v : Fin t → HStar R (productSpace U F))
    (hv : ∀ i, ∃ a, v i = DirectSum.of (H R (productSpace U F)) (d i) a)
    (hb : HomBasis d b) (B : U → Module.Basis (Fin t) R (HStar R F))
    (hB : ∀ x i, B x i = c.pullback (fiber U F x) (v i)) :
    letI := (c.ring U).gradedRing
    IsUnit (changeM c b v) := by
  letI := (c.ring U).gradedRing
  let A : Mat (H R U 0) t := Matrix.of fun i j => changeM c b v i j 0
  let C : Simplex U 0 → Mat R t := fun s => ((B (pt s)).toMatrix b)ᵀ
  have eval (s : Simplex U 0) : evM s A = (b.toMatrix (B (pt s)))ᵀ := by
    ext i j
    rw [Matrix.transpose_apply,Module.Basis.toMatrix_apply,hB]
    exact restrict_coord c b s (v i) j
  have h (s) : evM s A * C s = 1 := by
    rw [eval,show C s = ((B (pt s)).toMatrix b)ᵀ from rfl,
      ← Matrix.transpose_mul,Module.Basis.toMatrix_mul_toMatrix]
    simp
  have g (s) : C s * evM s A = 1 := by
    unfold C
    rw [eval,← Matrix.transpose_mul,Module.Basis.toMatrix_mul_toMatrix]
    simp
  obtain ⟨D,hD⟩ := invLift A C h g
  apply triangular d _ (liftM A) (liftM D)
  · apply lift_inverse c
    intro s
    rw [hD,h]
  · apply lift_inverse c
    intro s
    rw [hD,g]
  · intro i j hij
    apply DirectSum.ext
    intro m
    by_cases e : m = 0
    · subst m
      exact (DirectSum.of_eq_same 0 (A i j)).symm
    change coords c b U (v i) j m = (DirectSum.of (H R U) 0 (A i j)) m
    obtain ⟨a,ha⟩ := hv i
    rw [ha,weight d c b hb _ a j m (by omega), DirectSum.of_eq_of_ne _ _ _ e]
  · intro i j hij
    have hd : D i j = 0 := by
      apply zero_ext
      intro s
      rw [map_zero]
      change evM s D i j = 0
      rw [hD]
      change (B (pt s)).repr (b i) j = 0
      obtain ⟨a,ha⟩ := hb i
      rw [ha]
      apply repr_zero d _ _ _ _ _ (Ne.symm hij)
      intro k
      obtain ⟨z,hz⟩ := hv k
      rw [hB,hz,c.pullback_homogeneous]
      exact ⟨_,rfl⟩
    simp [liftM,hd]

lemma changeOp (v : Fin t → HStar R (productSpace U F)) (a : V R U t) :
    letI := (c.ring U).gradedRing
    op c U F v a = op c U F (fixed c b U) (a ᵥ* changeM c b v) := by
  letI := (c.ring U).gradedRing
  letI := (c.ring U).algebra
  letI := (c.ring (productSpace U F)).gradedRing
  letI := (c.ring (productSpace U F)).algebra
  rw [op_apply,op_apply]
  simp only [Matrix.vecMul,dotProduct,changeM,Matrix.of_apply,map_sum,Finset.sum_mul,map_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← reconstruct c b (v i),op_apply,Finset.mul_sum]
  simp only [mul_assoc]

lemma emptyStar (c : NaturalCohomologyRing.{u,w} R) (X : TopCat.{w}) [IsEmpty X] :
    Subsingleton (HStar R X) := by
  letI := (c.ring X).gradedRing
  apply subsingleton_of_zero_eq_one
  rw [DirectSum.one_def,show (GradedMonoid.GOne.one : H R X 0) = 0 from
    zero_ext (fun s => isEmptyElim (pt s)),map_zero]

lemma vecBij {S : Type*} [Ring S] {A : Mat S t} (h : IsUnit A) :
    Function.Bijective (fun a : Fin t → S => a ᵥ* A) := by
  obtain ⟨u,rfl⟩ := h
  have l : Function.LeftInverse (fun a => a ᵥ* (↑u⁻¹ : Mat S t))
      (fun a => a ᵥ* (↑u : Mat S t)) := by
    intro a
    simp [Matrix.vecMul_vecMul]
  refine ⟨l.injective,fun a => ⟨a ᵥ* (↑u⁻¹ : Mat S t),?_⟩⟩
  simp [Matrix.vecMul_vecMul]

/-- Leray–Hirsch on a product over an arbitrary space. -/
theorem localIso : Expected.localIso.{u,w} := by
  intro R _ U F _ _ hfree hfin c t d v basis k
  let V' := fun j => DirectSum.of (H R (productSpace U F)) (d j) (v j)
  have bij : Function.Bijective (op c U F V') := by
    cases isEmpty_or_nonempty U with
    | inl h =>
      letI : IsEmpty (productSpace U F) := ⟨fun x => isEmptyElim x.1⟩
      letI := emptyStar c U
      letI := emptyStar c (productSpace U F)
      exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
    | inr h =>
      obtain ⟨x⟩ := h
      choose B hB using basis
      have hb : HomBasis d (B x) := fun i => ⟨_, hB x i⟩
      have hB' : ∀ y i, B y i = c.pullback (fiber U F y) (V' i) := by
        intro y i
        rw [hB,c.pullback_homogeneous]
      letI := (c.ring U).gradedRing
      have unit := changeUnit d c (B x) V' (fun i => ⟨_,rfl⟩) hb B hB'
      have eq : ⇑(op c U F V') = (op c U F (fixed c (B x) U)) ∘
          (fun a => a ᵥ* changeM c (B x) V') := funext (changeOp c (B x) V')
      rw [eq]
      exact (fixedBij d c (B x) U hb).comp (vecBij unit)
  apply gradedIso d (op c U F V') bij (fun p j a =>
    (c.ring (productSpace U F)).product p (d j) (hPullback R (firstProjection U F) p a) (v j)) _ k
  intro j p a
  letI := (c.ring (productSpace U F)).gradedRing
  rw [op_single,c.pullback_homogeneous]
  unfold V'
  rw [DirectSum.of_mul_of,(c.ring _).product_eq]

end JointTopology.BLerayLocal
