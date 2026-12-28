import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Intervals
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.OrderedPontryaginTop
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_15
noncomputable section
open CategoryTheory P202Specs.CupProduct P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex)
namespace JointTopology.Characteristic
namespace OrderedFrames
open BOrientationSpec BundleOrientationSpec EulerSpec ThomSpec ThomSumSpec ProjectiveFormula
open DiskSpec DiskProduct LinearSignSpec
open private represents_unique from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
attribute [-instance] AddCommGroup.toIntModule
universe w
lemma interleavingSign (m : ℕ) :
    (-1 : ℤ)^((2*m)*(2*m-1)/2) = (-1 : ℤ)^m := by
  cases m with
  | zero => rfl
  | succ n =>
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      show 2*(n+1)-1 = 2*n+1 by omega, pow_mul, pow_succ, pow_mul, ← pow_mul ( -1 : ℤ) (n+1) 2, Nat.mul_comm (n+1) 2, pow_mul (-1 : ℤ) 2,
      neg_one_sq, one_pow, one_pow, one_mul]

def splitComplex (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) where
  toFun z := (fun i => (z i).re, fun i => (z i).im)
  invFun v i := ⟨v.1 i, v.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' t v := by ext <;> simp

/-- Position in the interleaved frame of each vector in the block frame. -/
def blockToInterleaved (n : ℕ) : Equiv.Perm (Fin (2*n)) where
  toFun j := ⟨if j.val < n then 2*j.val else 2*(j.val-n)+1,by split <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val/2 else n+j.val/2,by split <;> omega⟩
  left_inv j := by apply Fin.ext; dsimp; split_ifs <;> omega
  right_inv j := by apply Fin.ext; dsimp; split_ifs <;> omega

lemma sign_block (n : ℕ) :
    (blockToInterleaved n).sign = (-1 : ℤˣ) ^ (n*(n-1)/2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have g (i j : Fin (2*n)) :
      blockToInterleaved n i < blockToInterleaved n j ↔
      (if i.val < n then 2*i.val else 2*(i.val-n)+1) <
        (if j.val < n then 2*j.val else 2*(j.val-n)+1) := Iff.rfl
  have count (i : Fin (2*n)) :
      (∏ j ∈ Finset.Ioi i, (if blockToInterleaved n i < blockToInterleaved n j
        then (1 : ℤˣ) else -1)) = if i.val < n then (-1 : ℤˣ)^i.val else 1 := by
    split
    next h =>
      let u (k : Fin i.val) : Fin (2*n) := ⟨n+k.val,by omega⟩
      rw [← Finset.card_fin i.val, ← Finset.prod_const]
      symm
      apply Finset.prod_of_injOn u
      · intro a _ b _ e
        apply Fin.ext
        have := congrArg Fin.val e
        dsimp [u] at this
        omega
      · intro k _
        simp only [Finset.mem_coe,Finset.mem_Ioi, Fin.lt_def,u]
        omega
      · intro j hj hj'
        rw [Finset.mem_Ioi] at hj
        have a : ¬(n ≤ j.val ∧ j.val < n+i.val) := by
          intro ha
          exact hj' ⟨⟨j.val-n,by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [u]; omega)⟩
        rw [ite_eq_left]
        rw [g]
        split_ifs <;> omega
      · intro k _
        rw [ite_eq_right]
        rw [g]
        dsimp [u]
        split_ifs <;> omega
    next h =>
      apply Finset.prod_eq_one
      intro j hj
      rw [Finset.mem_Ioi] at hj
      rw [ite_eq_left]
      rw [g]
      split_ifs <;> omega
  simp_rw [count]
  rw [← Finset.sum_range_id, ← Finset.prod_pow_eq_pow_sum]
  let f (j : ℕ) := if j < n then (-1 : ℤˣ)^j else 1
  rw [Fin.prod_univ_eq_prod_range f]
  rw [← Finset.prod_subset (Finset.range_mono (show n ≤ 2*n by omega))
    (f := f) (fun j _ h => ite_eq_right (by simpa using h))]
  apply Finset.prod_congr rfl
  intro i hi
  exact ite_eq_left (Finset.mem_range.mp hi)

lemma sign_even_block (m : ℕ) :
    ((blockToInterleaved (2*m)).sign : ℤ) = (-1 : ℤ)^m := by
  rw [sign_block,Units.val_pow_eq_pow_val]
  exact interleavingSign m


lemma sign_permuted_frame {n : ℕ} (a : DiskSpec.E n ≃L[ℝ] DiskSpec.E n)
    (σ : Equiv.Perm (Fin n))
    (h : ∀ i, a (EuclideanSpace.single i 1) = EuclideanSpace.single (σ i) 1) :
    LinearSignSpec.sign a = (σ.sign : ℤ) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hb (i) : b i = EuclideanSpace.single i 1 :=
    EuclideanSpace.basisFun_apply _ _ i
  have t : LinearMap.toMatrix b b a.toLinearEquiv.toLinearMap =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id σ := by
    ext i j
    rw [LinearMap.toMatrix_apply,Matrix.submatrix_apply,Matrix.one_apply]
    have e : a.toLinearEquiv.toLinearMap (b j) = b (σ j) := by
      rw [hb,hb]; exact h j
    rw [e,Module.Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]
  unfold LinearSignSpec.sign
  rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix b,t,Matrix.det_permute',Matrix.det_one,mul_one]
  rcases Int.units_eq_one_or σ.sign with g|g <;> rw [g] <;> norm_num

def blocks (n : ℕ) : E (n+n) ≃L[ℝ] E n × E n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (WithLp.toLp 2 (fun i => x (Fin.castAdd n i)),
      WithLp.toLp 2 (fun j => x (Fin.natAdd n j)))
    invFun := fun z => WithLp.toLp 2 (Fin.append (⇑z.1) (⇑z.2))
    left_inv := by
      intro x
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
    right_inv := by intro z; ext <;> simp only [Fin.append_left, Fin.append_right]
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

variable {A : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
  {n : ℕ} (b : E n ≃L[ℝ] A)

def blockFrame := (blocks n).trans (b.prodCongr b)

/-- The ordered shuffle is the positive class of the concatenated real frame. -/
lemma orientedBlock {g} (hg : Radial n g)
    (z : relativeHomology ℤ ℤ (localPair (A × A) 0) (↑(n+n : ℕ)))
    (hz : Represents ℤ (localPair (A × A) 0)
      (cross ℤ (orientedChain ℤ b 1 g) (orientedChain ℤ b 1 g)) z) :
    Oriented ℤ (blockFrame b) 1 z := by
  intro f hf
  obtain ⟨u,hu,hu'⟩ := ((ordered ℤ n n).2.2 g g f hg hg hf).2.2
  have hp := represents_push ℤ (induced (blockFrame b)) hu
  let merge : prodPair (localPair A 0) (localPair A 0) ⟶ localPair (A × A) 0 :=
    ⟨𝟙 _, by
      rintro z (h|h) e
      · exact h (congrArg Prod.fst e)
      · exact h (congrArg Prod.snd e)⟩
  have he : joinLocal n n ≫ induced (blockFrame b) =
      prodMap (induced b) (induced b) ≫ merge := by
    apply PairMap.ext
    ext z
    exact congrArg (b.prodCongr b) ((blocks n).apply_symm_apply z)
  rw [← push_comp, Category.assoc, he, push_comp, push_comp, push_cross, push_cross] at hp
  unfold orientedChain at hz
  rw [Units.val_one,one_smul,← Category.assoc,push_comp] at hz
  have hi (s : P202Specs.SingularChains.Chains ℤ (TopCat.of (A × A)) (n+n)) :
      DiskSpec.push ℤ merge s = s := by
    change ((P202Specs.SingularChains.chainFunctor ℤ ℤ).map (𝟙 (TopCat.of (A × A)))).f _ s = s
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hi] at hp
  rw [push_comp ℤ g] at hz
  have eq := represents_unique ℤ hp hz rfl
  unfold orientedChain
  rw [Units.val_one,one_smul,← Category.assoc,push_comp,← eq]
  exact represents_push ℤ _ hu'

lemma shuffle (n d : ℕ) (hd : d = 2*n) :
    ∃ a : E d ≃L[ℝ] E d, LinearSignSpec.sign a = ((blockToInterleaved n).sign : ℤ) ∧
      ∀ (z : E d) (i : Fin d), a.symm z i =
        z ⟨if i.val < n then 2*i.val else 2*(i.val-n)+1, by split <;> omega⟩ := by
  subst d
  let σ := blockToInterleaved n
  let a : E (2*n) ≃L[ℝ] E (2*n) := LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => WithLp.toLp 2 (fun i => z (σ.symm i))
    invFun := fun z => WithLp.toLp 2 (fun i => z (σ i))
    left_inv := by intro z; ext; simp
    right_inv := by intro z; ext; simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  refine ⟨a,sign_permuted_frame a σ ?_,fun _ _ => rfl⟩
  intro i
  ext j
  change EuclideanSpace.single i (1:ℝ) (σ.symm j) = EuclideanSpace.single (σ i) (1:ℝ) j
  simp [EuclideanSpace.single, PiLp.single_apply, Equiv.symm_apply_eq]

variable {X : Type w} [TopologicalSpace X] {V : VBundle ℝ X} (T : Complexification V)
def back (x : X) := (T.parts.equiv x).symm.toContinuousLinearEquiv

def liftFrame {x : X} (b : Frame V x) : (Fin V.rank → ℂ) ≃ₗ[ℂ] T.W.E x :=
  let e := ((EuclideanSpace.equiv (Fin V.rank) ℝ).symm.trans b).toLinearEquiv
  let l := ((splitComplex V.rank).trans (e.prodCongr e)).trans (T.parts.equiv x).symm
  { toFun := l
    invFun := l.symm
    left_inv := l.left_inv
    right_inv := l.right_inv
    map_add' := l.map_add
    map_smul' := by
      intro c z
      apply (T.parts.equiv x).injective
      rw [T.action]
      dsimp only [l,LinearEquiv.trans_apply]
      erw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
      change (e (fun i => (c * z i).re),e (fun i => (c * z i).im)) =
        (c.re • e (fun i => (z i).re) - c.im • e (fun i => (z i).im),
         c.im • e (fun i => (z i).re) + c.re • e (fun i => (z i).im))
      rw [← map_smul,← map_smul,← map_smul,← map_smul,← map_sub,← map_add]
      apply Prod.ext <;> apply congrArg e <;> funext i <;> simp [Complex.mul_re,Complex.mul_im,add_comm] }

def IsComplex {W : VBundle ℂ X} {x : X} {d l : ℕ} (h : d = 2*l)
    (c : E d ≃L[ℝ] W.underlyingReal.E x) : Prop :=
  ∃ v : Module.Basis (Fin l) ℂ (W.E x), ∀ z,
    c z = ∑ j : Fin l,
      ((z ⟨2*j.val, by omega⟩ : ℂ) + Complex.I * z ⟨2*j.val+1, by omega⟩) • v j

/-- The inverse shuffle gives complex coordinates in real, imaginary pairs. -/
lemma frames {x : X} (b : Frame V x) {l : ℕ} (hl : l = V.rank)
    (h : V.rank+V.rank = 2*l) :
    ∃ c : E (V.rank+V.rank) ≃L[ℝ] T.W.underlyingReal.E x,
      IsComplex (W := T.W) (x := x) h c ∧
      LinearSignSpec.sign (((blockFrame b).trans (back T x)).trans c.symm) =
        ((blockToInterleaved V.rank).sign : ℤ) := by
  subst l
  obtain ⟨a,ha,ea⟩ := shuffle _ _ h
  let p := (blockFrame b).trans (back T x)
  refine ⟨a.symm.trans p, ?_, ?_⟩
  · let e := liftFrame T b
    let v := Module.Basis.ofEquivFun e.symm
    refine ⟨v,fun z => ?_⟩
    let u : Fin V.rank → ℂ := fun j =>
      (z ⟨2*j.val, by omega⟩ : ℂ) + Complex.I * z ⟨2*j.val+1, by omega⟩
    change p (a.symm z) = ∑ j, u j • v j
    rw [← v.equivFun_symm_apply]
    change p (a.symm z) = e u
    apply (T.parts.equiv x).injective
    change (T.parts.equiv x) ((T.parts.equiv x).symm (blockFrame b (a.symm z))) =
      (T.parts.equiv x) ((T.parts.equiv x).symm
        (b (WithLp.toLp 2 (fun j => (u j).re)), b (WithLp.toLp 2 (fun j => (u j).im))))
    erw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    apply Prod.ext <;> refine congrArg b ?_ <;> ext i
    · change a.symm z (Fin.castAdd V.rank i) = (u i).re
      rw [ea]; simp [u]
    · change a.symm z (Fin.natAdd V.rank i) = (u i).im
      rw [ea]; simp [u]
  · have eq : p.trans (a.symm.trans p).symm = a := by
      ext z
      change a (p.symm (p z)) _ = _
      rw [p.symm_apply_apply]
    rw [eq,ha]

abbrev LH (A : Type) [TopologicalSpace A] [Zero A] (d : ℕ) :=
  relativeHomology ℤ ℤ (localPair A 0) (d : ℤ)

def move {B : Type} [TopologicalSpace B] [AddCommGroup B] [Module ℝ B]
    (a : A ≃L[ℝ] B) {j d : ℕ} (r : j = d) : LH A j →ₗ[ℤ] LH B d := by
  subst j
  exact ((relativeHomologyFunctor ℤ ℤ d).map (induced a)).hom

lemma move_apply {B : Type} [TopologicalSpace B] [AddCommGroup B] [Module ℝ B]
    (a : A ≃L[ℝ] B) {j d : ℕ} (r : j = d) (z : LH A j) :
    move a r z = cast (congrArg (fun i => ↥(LH B i)) r)
      ((relativeHomologyFunctor ℤ ℤ j).map (induced a) z) := by
  subst j
  rfl

lemma readAction {W : VBundle ℂ X} {x : X} (h : W.underlyingReal.rank = 2*W.rank)
    (g : BOrientationSpec.H W.underlyingReal x →ₗ[ℤ] ℤ)
    (norm : ∀ c, ComplexFrame W h x c → ∀ y, Oriented ℤ c 1 y → g y = 1)
    (a : A ≃L[ℝ] W.underlyingReal.E x)
    {j : ℕ} (r : j = W.underlyingReal.rank) (e : n = j)
    (c : E n ≃L[ℝ] W.underlyingReal.E x)
    (hc : IsComplex (W := W) (x := x) (e.trans (r.trans h)) c)
    (z : LH A j) (hz : Oriented ℤ b 1 (cast (congrArg (fun i => ↥(LH A i)) e.symm) z)) :
    g (move a r z) = LinearSignSpec.sign ((b.trans a).trans c.symm) := by
  subst n j
  obtain ⟨y,hy,_⟩ := (DLinearSign.generators ℤ _ _ c 1).exists
  have eq := DLinearSign.action ℤ _ _ _ b c a 1 1 z y hz hy
  rw [move_apply]
  change g ((relativeHomologyFunctor ℤ ℤ _).map (induced a) z) = _
  rw [eq,map_zsmul,norm c hc y hy,Units.val_one,one_mul,one_mul,zsmul_eq_mul,mul_one,Int.cast_id]

/-- Two functionals on a free integral line agree if both send the same element to one. -/
lemma ext_at_unit {M : Type} [AddCommGroup M] [Module ℤ M]
    (e : ℤ ≃ₗ[ℤ] M) (f g : M →ₗ[ℤ] ℤ) (z : M) (hf : f z = 1) (hg : g z = 1) :
    ∀ a, f a = g a := by
  obtain ⟨k,rfl⟩ := e.surjective z
  have h (v : M →ₗ[ℤ] ℤ) (n : ℤ) : v (e n) = n * v (e 1) := by
    have he := map_zsmul (v.comp e.toLinearMap) n (1 : ℤ)
    simp only [zsmul_eq_mul,Int.cast_id,mul_one] at he
    exact he
  rw [h] at hf hg
  have hk : k ≠ 0 := by intro t; simp [t] at hf
  intro a
  obtain ⟨n,rfl⟩ := e.surjective a
  rw [h,h g,mul_left_cancel₀ hk (hf.trans hg.symm)]

variable (S : Orientation (V.sum V)) (D : Orientation T.W.underlyingReal)
  (φ : D.system ⟶ constLine ℤ X)

def readSum (r : (V.sum V).rank = T.W.underlyingReal.rank) (x : X) :
    BOrientationSpec.H (V.sum V) x →ₗ[ℤ] ℤ :=
  ((φ.app ⟨x⟩).hom.comp (D.fiber x).toLinearMap).comp (move (back T x) r)

open P202Specs.CohomologyPairs P202.CupProduct
variable {L : LocalSystems.System.{0,0,w} ℤ X}
def scale (g : L ⟶ constLine ℤ X) (k : ℤ) : L ⟶ constLine ℤ X where
  app x := ModuleCat.ofHom (k • (g.app x).hom)
  naturality := by
    intro x y p
    ext a
    exact congrArg (fun z : ℤ => k • z) (ConcreteCategory.congr_hom (g.naturality p) a)

variable (O : Orientation V)
lemma signedRead {n d : ℕ} (h : V.rank = n) (hd : V.rank = d)
    (k : ℤ) (g : O.system ⟶ constLine ℤ X) (hp : 0 < V.rank)
    {v : P202Specs.CupProduct.H ℤ (TopCat.of X) n} (hv : ReadsTop V h hp O g v)
    (a : cycles ℤ (base X) O.system V.rank)
    (ha : Submodule.Quotient.mk a = integralEuler V O hp) :
    Rep (n := V.rank) (hd.symm ▸ (k • (h.symm.trans hd ▸ v : P202Specs.CupProduct.H ℤ (TopCat.of X) d)))
      (fun s => (scale g k).app ⟨vertex s 0⟩ (a.val.val s)) := by
  subst n d
  obtain ⟨z,hz,ez⟩ := hv a ha
  refine ⟨k • z,?_,fun s => ?_⟩
  · rw [map_zsmul,hz]
  rw [cocycleValue_zsmul,LinearMap.smul_apply,ez]
  rfl

/-- The coefficient sign cancels the orientation sign on the ordered cross product. -/
lemma compat (r : (V.sum V).rank = T.W.underlyingReal.rank)
    (h : T.W.underlyingReal.rank = 2*T.W.rank)
    (norm : ∀ x b, ComplexFrame T.W h x b → ∀ a, Oriented ℤ b 1 a →
      φ.app ⟨x⟩ (D.fiber x a) = (1 : ℤ))
    (m : ℕ) (k : V.rank = 2*m)
    (χ : S.system ⟶ constLine ℤ X)
    (ord : ∀ (x : X) (b : Frame V x) f, DiskSpec.Radial V.rank f →
      let s := LinearSignSpec.orientedChain ℤ b 1 f
      ∃ z : BOrientationSpec.H (V.sum V) x,
        DiskSpec.Represents ℤ (localPair ((V.sum V).E x) 0)
          (DiskSpec.cross ℤ s s) (ThomSumSpec.crossValue V V x z) ∧
        χ.app ⟨x⟩ (S.fiber x z) = (1 : ℤ))
    (x : X) (a : BOrientationSpec.H (V.sum V) x) :
    χ.app ⟨x⟩ (S.fiber x a) = (-1:ℤ)^m * readSum T D φ r x a := by
  let b := frame V (BOrientation.center V x) x (BOrientation.mem V x)
  obtain ⟨z,hz,hχ⟩ := ord x b _ (radial V.rank).choose_spec
  obtain ⟨c,hc,es⟩ := frames T b T.rank ((rankEq V V).trans (r.trans h))
  have he : readSum T D φ r x z = ((blockToInterleaved V.rank).sign : ℤ) :=
    (readAction (blockFrame b) (W := T.W) (x := x) h
      ((φ.app ⟨x⟩).hom.comp (D.fiber x).toLinearMap) (norm x)
      (back T x) r (rankEq V V) c hc z
      (orientedBlock b (radial V.rank).choose_spec (crossValue V V x z) hz)).trans es
  rw [k,sign_even_block] at he
  let e := BOrientation.basis (V.sum V)
    (frame _ (BOrientation.center _ x) x (BOrientation.mem _ x))
  refine ext_at_unit e ((χ.app ⟨x⟩).hom.comp (S.fiber x).toLinearMap)
    ((-1:ℤ)^m • readSum T D φ r x) z hχ ?_ a
  change (-1:ℤ)^m * readSum T D φ r x z = 1
  rw [he,← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma readPontryagin (μ : NaturalCohomologyRing.{0,w} ℤ)
    (m : ℕ) (k : T.W.rank = 2*m)
    (h : T.W.underlyingReal.rank = 2*T.W.rank)
    (hd : T.W.underlyingReal.rank = 4*m)
    (hp : 0 < T.W.underlyingReal.rank)
    (hv : ReadsTop T.W.underlyingReal h hp D φ (chern μ T.W T.W.rank)) :
    ReadsTop T.W.underlyingReal hd hp D (scale φ ((-1:ℤ)^m)) (pontryaginValue μ T m) := by
  unfold pontryaginValue
  generalize T.W.rank = l at k h hv
  subst l
  exact signedRead D h hd _ φ hp hv

end OrderedFrames
open OrderedFrames
universe w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
attribute [-instance] AddCommGroup.toIntModule

theorem orderedPontryaginTop_conditional (cmp : comparisonComplexType.{w}) :
    orderedPontryaginTopType.{w} := by
  intro μ X _ V _ S hs T m k χ ord
  obtain ⟨h,_,hc⟩ := cmp μ T.W
  have hr : (V.sum V).rank = 4*m := by rw [← ThomSumSpec.rankEq,k]; omega
  have hd : T.W.underlyingReal.rank = 4*m := by rw [h,T.rank,k]; omega
  have hp : 0 < T.W.underlyingReal.rank := by omega
  obtain ⟨D⟩ := BOrientation.assembly T.W.underlyingReal
  obtain ⟨φ,norm,hv⟩ := hc hp D
  have hy := readPontryagin T D φ μ m (T.rank.trans k) h hd hp hv
  have hid : hPullback ℤ (TopCat.ofHom (ContinuousMap.id X)) (4*m) (pontryaginValue μ T m) =
      pontryaginValue μ T m := by
    change hPullback ℤ (𝟙 (TopCat.of X)) _ _ = _
    rw [hPullback,op_id]
    erw [(P202Specs.CohomologyPairs.ordinaryCohomologyFunctor ℤ ℤ ((4*m : ℕ) : ℤ)).map_id]
    rfl
  rw [← hid]
  refine ProjectiveFormula.image_of_bundle_map (R := ℤ) (V.sum V) S T.W.underlyingReal D χ
    (scale φ ((-1:ℤ)^m)) (ContinuousMap.id X) (back T) T.parts.continuous_inv
    hs hp hr hd ?_ hy
  intro x a
  rw [compat T S D φ (hr.trans hd.symm) h norm m k χ ord x a]
  unfold readSum
  erw [LinearMap.comp_apply,move_apply]
  rfl

end JointTopology.Characteristic

universe v8_closure_87617276fd683c7d_u0
theorem _root_.«JointTopology».«Characteristic».«orderedPontryaginTop» : _root_.«JointTopology».«Characteristic».«orderedPontryaginTopType».{v8_closure_87617276fd683c7d_u0} :=
  @_root_.«JointTopology».«Characteristic».«orderedPontryaginTop_conditional».{v8_closure_87617276fd683c7d_u0} (@_root_.«JointTopology».«Characteristic».«comparisonComplex».{v8_closure_87617276fd683c7d_u0})
