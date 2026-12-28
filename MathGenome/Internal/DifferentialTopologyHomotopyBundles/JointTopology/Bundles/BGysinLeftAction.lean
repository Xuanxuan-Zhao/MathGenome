import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGysinLeftAction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_3

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (postcompose vertex)
namespace JointTopology.GysinLeftAction
open EmbeddingSpec ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
open SmoothManifolds
open ModelData AtlasData BundleOperationsData AbstractTubularData
  BundleMetricData TubeContracts Set
attribute [local instance] normalTopology
universe u v w
variable {R : Type u} [CommRing R]
section Homotopy
open ThomIso LocalHomology HomologicalComplex
variable {X Y : Pair.{w}} (A : System.{u,v} R X.space) (B : System.{u,v} R Y.space)
lemma homotopyPull (f g : X ⟶ Y) (H : ContinuousMap.Homotopy f.map.hom g.map.hom)
    (hs : ∀ t (x : X.subspace), H (t,x.val) ∈ Y.subspace)
    (b : pullback g.map B ⟶ A) (k : ℕ) :
    onH f (K := B) ((homotopyIso H B).hom ≫ b) k = onH g (K := B) b k := by
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply (bridge X A k).injective
  have he := (LocalHomology.homotopy Compare.pairs A B f g H hs k).2 b
  exact (bridge_natural f (K := B) ((homotopyIso H B).hom ≫ b) k c).symm.trans
    ((ConcreteCategory.congr_hom he (bridge Y B k (Submodule.Quotient.mk c))).trans
      (bridge_natural g (K := B) b k c))
end Homotopy
section Scalar
variable {X : TopCat.{w}} (A : System.{u,v} R X)
def Leibniz : Prop :=
  ∀ {d q : ℕ} (b : Cochain (constLine R X) d) (a : Cochain A q),
    coboundary (constLine R X) d b = 0 →
    coboundary A (d+q) (left A rfl b a) =
      (-1 : ℤ)^d • left A (Nat.add_succ d q) b (coboundary A q a)

variable (hd : Leibniz A)
include hd
lemma leftClosed {d q : ℕ} (b : Cochain (constLine R X) d) (a : Cochain A q)
    (hb : coboundary (constLine R X) d b = 0) (ha : coboundary A q a = 0) :
    coboundary A (d+q) (left A rfl b a) = 0 := by
  rw [hd b a hb,ha]
  funext s
  simp [left,CupCapSpec.readFace]

end Scalar

section Left
open P202Specs.SingularChains (Simplex face)
open CupCapSpec P202Specs.AlexanderWhitney
open scoped TensorProduct
variable {X : TopCat.{w}} (A : System.{u,v} R X)
abbrev tensorLeft := tensor (X := X) (constLine R X) A
def scalarEval {q : ℕ} (s : Simplex X q) :
    Fiber (tensorLeft A) s ≃ₗ[R] Fiber A s := TensorProduct.lid R _
lemma scalarEval_face {q : ℕ} (s : Simplex X (q+1)) (j : Fin (q+2))
    (x : Fiber (tensorLeft A) (face j s)) :
    scalarEval A s ((faceTransport (tensorLeft A) j s).symm x) =
      (faceTransport A j s).symm (scalarEval A (face j s) x) := by
  change TensorProduct R R (Fiber A (face j s)) at x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul r y =>
    change TensorProduct.lid R (Fiber A s)
      (TensorProduct.map (LinearMap.id : R →ₗ[R] R)
        (faceTransport A j s).symm.toLinearMap (r ⊗ₜ[R] y)) =
      (faceTransport A j s).symm (TensorProduct.lid R _ (r ⊗ₜ[R] y))
    rw [TensorProduct.map_tmul,TensorProduct.lid_tmul,TensorProduct.lid_tmul,map_smul]
    rfl

def contract (q : ℕ) : Cochain (tensorLeft A) q ≃ₗ[R] Cochain A q :=
  LinearEquiv.piCongrRight (scalarEval A)
lemma contract_d (q : ℕ) (a : Cochain (tensorLeft A) q) :
    contract A (q+1) (coboundary (tensorLeft A) q a) =
    coboundary A q (contract A q a) := by
  funext s
  change scalarEval A s _ = _
  simp only [coboundary,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,LinearEquiv.coe_coe,map_sum,map_zsmul,scalarEval_face]
  rfl
end Left
open CupCapSpec P202Specs.AlexanderWhitney in
lemma leibniz {X : TopCat.{w}} (A : System.{u,v} R X) : Leibniz A := by
  intro d q b a hb
  have h : left A rfl b a = contract A (d+q) (ThomIso.mulAt rfl a b) := rfl
  rw [h,← contract_d,ThomIso.mulAt_closed_left _ _ hb,map_zsmul]
  rfl

open CupCapSpec P202Specs.AlexanderWhitney ThomIso
open scoped Simplicial TensorProduct
open P202Specs.SingularChains (Simplex)
open Top03Specs.LocalSingular (precompose simplexArrow)
universe t

section ScalarPull
variable {X Y : TopCat.{w}} {d : ℕ}
def absMap (f : X ⟶ Y) : absPair X ⟶ absPair Y := ⟨f, fun _ h => h.elim⟩

def scalarPull (f : X ⟶ Y) (b : Z (constLine R Y) d) : Z (constLine R X) d :=
  onCycles (absMap f) (K := constLine R Y) (𝟙 _) d b

lemma samePull (f g : X ⟶ Y) (H : ContinuousMap.Homotopy f.hom g.hom)
    (b : Z (constLine R Y) d) :
    (Submodule.Quotient.mk (scalarPull f b) : Coh (constLine R X) d) =
      Submodule.Quotient.mk (scalarPull g b) := by
  have hh := homotopyPull (X := absPair X) (Y := absPair Y)
    (constLine R X) (constLine R Y) (absMap f) (absMap g) H
    (fun _ x => x.property.elim) (𝟙 _) d
  have iden : (homotopyIso (f := (absMap f).map) (g := (absMap g).map) H
      (constLine R Y)).hom ≫ (𝟙 (pullback (absMap g).map (constLine R Y))) =
      (𝟙 (pullback (absMap f).map (constLine R Y))) := by
    ext x
    rfl
  rw [iden] at hh
  have eq := DFunLike.congr_fun hh (Submodule.Quotient.mk b)
  exact eq
end ScalarPull

section Relative
variable {P : Pair.{w}} {A : System.{u,v} R P.space} {d q k : ℕ}

lemma supported (h : d+q=k) (b : Cochain (constLine R P.space) d)
    (a : RelativeCochain P A q) : left A h b a.val ∈ vanishing P A k := by
  intro s hs
  unfold left
  rw [CupCap.read_zero a.property _ hs,smul_zero]

lemma leftCongr (h : d+q=k) (b : Z (constLine R P.space) d) (a c : cycles R P A q)
    (hac : (Submodule.Quotient.mk a : localH R P A q) = Submodule.Quotient.mk c)
    (s t : cycles R P A k) (hs : s.val.val = left A h b.val.val a.val.val)
    (ht : t.val.val = left A h b.val.val c.val.val) :
    (Submodule.Quotient.mk s : localH R P A k) = Submodule.Quotient.mk t := by
  subst k
  have hm := (Submodule.Quotient.eq _).mp hac
  change a.val - c.val ∈ boundaries R P A q at hm
  cases q with
  | zero =>
    change a.val - c.val = 0 at hm
    have h : a = c := Subtype.ext (sub_eq_zero.mp hm)
    subst c
    exact congrArg Submodule.Quotient.mk (show s = t from Subtype.ext (Subtype.ext (hs.trans ht.symm)))
  | succ q =>
    obtain ⟨u,hu⟩ := hm
    apply (Submodule.Quotient.eq _).mpr
    change s.val - t.val ∈ LinearMap.range (relativeCoboundary P A (d+q))
    let v : RelativeCochain P A (d+q) :=
      ⟨left A rfl b.val.val u.val, supported rfl b.val.val u⟩
    refine ⟨(-1 : ℤ)^d • v, ?_⟩
    rw [map_zsmul]
    apply Subtype.ext
    change (-1 : ℤ)^d • coboundary A (d+q) (left A rfl b.val.val u.val) = s.val.val - t.val.val
    have hb : coboundary (constLine R P.space) d b.val.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp b.property)
    have hu' : coboundary A q u.val = a.val.val - c.val.val := congrArg Subtype.val hu
    rw [leibniz A _ _ hb,smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul,hu',hs,ht]
    funext y
    simp only [left, CupCapSpec.readFace, Pi.sub_apply, map_sub, smul_sub]
    rfl

def act (h : d+q=k) (b : Z (constLine R P.space) d) (a : cycles R P A q) :
    cycles R P A k :=
  ⟨⟨left A h b.val.val a.val.val,supported h b.val.val a.val⟩, by
    subst k
    exact LinearMap.mem_ker.mpr (Subtype.ext (leftClosed A (leibniz A) _ _
      (congrArg Subtype.val (LinearMap.mem_ker.mp b.property))
      (congrArg Subtype.val (LinearMap.mem_ker.mp a.property))))⟩

/-- Changing the scalar by a boundary preserves the product relative to the same subspace. -/
lemma scalarCongr (h : d+q=k) (b c : Z (constLine R P.space) d)
    (he : (Submodule.Quotient.mk b : Coh (constLine R P.space) d) = Submodule.Quotient.mk c)
    (a : cycles R P A q) :
    (Submodule.Quotient.mk (act h b a) : localH R P A k) =
      Submodule.Quotient.mk (act h c a) := by
  subst k
  have hm := (Submodule.Quotient.eq _).mp he
  change b.val - c.val ∈ boundaries R (absPair P.space) (constLine R P.space) d at hm
  cases d with
  | zero =>
    change b.val - c.val = 0 at hm
    have hbc : b = c := Subtype.ext (sub_eq_zero.mp hm)
    subst c
    rfl
  | succ d =>
    obtain ⟨u,hu⟩ := hm
    apply (Submodule.Quotient.eq _).mpr
    change (act rfl b a).val - (act rfl c a).val ∈ boundaries R P A (d+1+q)
    have ha : coboundary A q a.val.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
    have hu' : coboundary (constLine R P.space) d u.val = b.val.val - c.val.val :=
      congrArg Subtype.val hu
    have aux (n : ℕ) (en : d+q+1=n) (e : d+1+q=n) :
        (act e b a).val - (act e c a).val ∈ boundaries R P A n := by
      subst n
      refine ⟨⟨left A rfl u.val a.val.val,supported rfl u.val a.val⟩,Subtype.ext ?_⟩
      change coboundary A (d+q) (contract A _ (mulAt rfl a.val.val u.val)) =
        left A e b.val.val a.val.val - left A e c.val.val a.val.val
      rw [← contract_d, mulAt_d _ _ ha, hu', map_sub, map_sub]
      rfl
    exact aux _ (by omega) rfl
end Relative

section Cochains
variable {X : TopCat.{w}} {A : System.{u,v} R X} {B : System.{u,t} R X}
  {d q r k : ℕ}

lemma readLeft (b : Cochain (constLine R X) d) (a : Cochain A q)
    (g : ⦋d+q⦌ ⟶ ⦋k⦌) (s : Simplex X k) :
    readFace (left A rfl b a) g s =
      (show R from readFace b (intervalInclusion 0 d (d+q) (by omega) ≫ g) s) •
      readFace a (intervalInclusion d q (d+q) le_rfl ≫ g) s := by
  rw [← CupCap.read_comp, ← CupCap.read_comp]
  unfold readFace left
  rw [map_smul]
  rfl

lemma assocLeft (b : Cochain (constLine R X) d) (a : Cochain A q) (c : Cochain B r) :
    mulAt rfl c (left A rfl b a) =
    left (tensor A B) (Nat.add_assoc d q r).symm b (mulAt rfl c a) := by
  funext s
  have h (a k : ℕ) (h : a+k ≤ d+q+r) (b l : ℕ) (h2 : b+l ≤ k) :
      intervalInclusion b l k h2 ≫ intervalInclusion a k (d+q+r) h =
      intervalInclusion (a+b) l (d+q+r) (by omega) := by
    ext j
    simp [intervalInclusion, Nat.add_assoc]
  unfold left
  change readFace (left A rfl b a) (intervalInclusion 0 (d+q) (d+q+r) (by omega)) s ⊗ₜ[R]
    readFace c (intervalInclusion (d+q) r (d+q+r) le_rfl) s = _
  simp only [readLeft, mulAt_face, h, Nat.zero_add, Nat.add_zero]
  exact (TensorProduct.smul_tmul' (R := R)
    (show R from readFace b (intervalInclusion 0 d (d+q+r) (by omega)) s)
    (readFace a (intervalInclusion d q (d+q+r) (by omega)) s)
    (readFace c (intervalInclusion (d+q) r (d+q+r) le_rfl) s)).symm

lemma changeLeft (e : ∀ x : X, A.obj ⟨x⟩ ≃ₗ[R] B.obj ⟨x⟩)
    (he : ∀ (x y : FundamentalGroupoid X) (p : x ⟶ y) a,
      e y.as (A.map p a) = B.map p (e x.as a))
    (h : d+q=k) (b : Cochain (constLine R X) d) (a : Cochain A q)
    (a' : Cochain B q) (ha : ∀ s, a' s = e (vertex s 0) (a s)) (s : Simplex X k) :
    e (vertex s 0) (left A h b a s) = left B h b a' s := by
  unfold left
  rw [map_smul]
  congr 1
  unfold readFace
  rw [ha]
  exact he _ _ (Groupoid.inv (simplexArrow (intervalInclusion d q k h.le).op s)) _
end Cochains

section Tube
variable {P Q U : Pair.{w}} {L : System.{u,v} R P.space}
  {K : System.{u,t} R Q.space} {d q k : ℕ}

/-- Compare two tube representatives, allowing both the scalar pullback and the
second factor to change by boundaries. -/
lemma compareTube (f : U.space ⟶ P.space) (j : U.space ⟶ Q.space)
    (g : Q.space ⟶ P.space) (H : ContinuousMap.Homotopy (j ≫ g).hom f.hom)
    (e : ∀ x : U.space, K.obj ⟨j x⟩ ≃ₗ[R] L.obj ⟨f x⟩)
    (he : ∀ (x y : FundamentalGroupoid U.space) (p : x ⟶ y) a,
      e y.as ((pullback j K).map p a) = (pullback f L).map p (e x.as a))
    (h : d+q=k) (b : Z (constLine R P.space) d)
    (a : cycles R Q K q) (c : cycles R P L q) (a' : cycles R Q K k)
    (ha : a'.val.val = left K h (restrictAlong g (A := constLine R P.space) b.val.val) a.val.val)
    (x y : cycles R U (pullback f L) q)
    (hx : ∀ s, x.val.val s = e (vertex s 0) (restrictAlong j (A := K) a.val.val s))
    (hy : y.val.val = restrictAlong f (A := L) c.val.val)
    (hxy : (Submodule.Quotient.mk x : localH R U (pullback f L) q) = Submodule.Quotient.mk y)
    (z w : cycles R U (pullback f L) k)
    (hz : ∀ s, z.val.val s = e (vertex s 0) (restrictAlong j (A := K) a'.val.val s))
    (hw : w.val.val = restrictAlong f (A := L) (act h b c).val.val) :
    (Submodule.Quotient.mk z : localH R U (pullback f L) k) = Submodule.Quotient.mk w := by
  have zx : z = act h (scalarPull (j ≫ g) b) x := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    rw [hz, ha]
    exact changeLeft (A := pullback j K) (B := pullback f L) e he h
      (scalarPull (j ≫ g) b).val.val (restrictAlong j (A := K) a.val.val) x.val.val hx s
  rw [zx]
  refine (scalarCongr h _ _ (samePull _ _ H b) x).trans ?_
  apply leftCongr h (scalarPull f b) x y hxy _ _ rfl
  rw [hw,hy]
  rfl
end Tube

set_option maxHeartbeats 4000000 in
theorem projection : GysinLeftActionSpec.projectionType.{u,v,w} := by
  intro m n P M _ _ T S i hi hc N D hr O R _ L A hA j hj H e he hgen b G data
  intro d q l a c hc'
  let s := act (P := absPair (TopCat.of P)) rfl (scalarPull (TopCat.ofHom i) l) a
  let h := (Nat.add_assoc d q D.V.rank).symm
  let t := act (P := absPair (TopCat.of M)) h l c
  refine ⟨s,t,rfl,rfl,?_⟩
  obtain ⟨Φ,E,hΦ,⟨B,hB,hE⟩,hG⟩ := data q
  obtain ⟨Φ',E',hΦ',⟨B',hB',hE'⟩,hG'⟩ := data (d+q)
  obtain ⟨u,hu,hu'⟩ := hΦ a
  obtain ⟨v,hv,hv'⟩ := hΦ' s
  obtain ⟨w,hw⟩ := Submodule.Quotient.mk_surjective _ (E (Submodule.Quotient.mk u))
  obtain ⟨y,hy,hy'⟩ := hB w
  obtain ⟨x,hx,hx'⟩ := hE u
  have hxy := hx'.symm.trans ((congrArg B hw.symm).trans hy')
  let w' := act (P := supportPair i) h l w
  obtain ⟨y',hy₂,hy₂'⟩ := hB' w'
  obtain ⟨x',hx₂,hx₂'⟩ := hE' v
  -- Reassociate before changing coefficients on the tube.
  let g := ThomSpec.projection D.V ≫ TopCat.ofHom i
  have hassoc : v.val.val = left (output i L N D O) h
      (restrictAlong g (A := constLine R M) l.val.val) u.val.val := by
    rw [hv,hu]
    exact assocLeft (X := (punctured D.V).space)
      (A := pullback (ThomSpec.projection D.V) (input i L N D O))
      (B := twist D.V R O.system)
      (restrictAlong g (A := constLine R M) l.val.val)
      (restrictAlong (ThomSpec.projection D.V) (A := input i L N D O) a.val.val) b.val.val
  have hnew : E' (Φ' (Submodule.Quotient.mk s)) = Submodule.Quotient.mk w' := by
    rw [hv']
    apply B'.injective
    rw [hx₂',hy₂']
    exact compareTube (P := supportPair i) (Q := punctured D.V) (U := tubePair i N A)
      (L := L) (K := output i L N D O) (chartMap i N A) j g H e he h l u w v hassoc
      x y hx hy hxy x' y' hx₂ hy₂
  -- Forget support and switch to the given representative of the output.
  obtain ⟨z,hz,hz'⟩ := hG _ w ((congrArg E hu').trans hw.symm)
  obtain ⟨z',hz₂,hz₂'⟩ := hG' _ w' hnew
  rw [hz₂']
  apply leftCongr (P := absPair (TopCat.of M)) (A := L) h l z c (hz'.symm.trans hc') z' t _ rfl
  rw [hz₂,hz]
  rfl

end JointTopology.GysinLeftAction
