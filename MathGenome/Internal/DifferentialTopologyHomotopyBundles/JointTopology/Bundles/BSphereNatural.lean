import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSphereNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (vertex postcompose precompose)
open scoped TensorProduct Simplicial
namespace JointTopology.SphereNatural
open BOrientationSpec BundleOrientationSpec ThomSpec LocalSystems ThomClassSpec
universe u v w t

open SphereGysinSpec SphereLiftSpec EulerSpec
namespace Formula
open CupCapSpec
open P202Specs.SingularChains (Simplex)
variable {R : Type u} [CommRing R] {X Y : TopCat.{w}}
  {M : System.{u,v} R X} {N : System.{u,v} R Y}
  {K : System.{u,u} R X} {H : System.{u,u} R Y}
  {L : System.{u,t} R X} {J : System.{u,t} R Y}
  {d q r n : ℕ}

/-- First-vertex transport commutes with change of coefficients on each face. -/
lemma read_pull (f : X ⟶ Y) (η : pullback f N ⟶ M) (a : Cochain N q)
    (i : ⦋q⦌ ⟶ ⦋n⦌) (s : Simplex X n) :
    readFace (pull f (K := N) η q a) i s =
      η.app ⟨vertex s 0⟩ (readFace a i (postcompose f s)) := by
  apply (along M i s).injective
  rw [readFace, LinearEquiv.apply_symm_apply]
  let p := Top03Specs.LocalSingular.simplexArrow i.op s
  have h := ConcreteCategory.congr_hom (η.naturality p) (readFace a i (postcompose f s))
  refine Eq.trans ?_ h
  change η.app _ (a (precompose i.op (postcompose f s))) =
    η.app _ (along N i (postcompose f s) ((along N i (postcompose f s)).symm _))
  rw [LinearEquiv.apply_symm_apply]

abbrev Pairing (M : System.{u,v} R X) (K : System.{u,u} R X) (L : System.{u,t} R X) :=
  ∀ x, (M.obj x ⊗[R] K.obj x) →ₗ[R] L.obj x

def prod (c : Pairing M K L) (h : q+r=n) (a : Cochain M q) (b : Cochain K r) :
    Cochain L n := fun s => c ⟨vertex s 0⟩
      (readFace a (intervalInclusion 0 q n (by omega)) s ⊗ₜ[R]
        readFace b (intervalInclusion q r n h.le) s)

lemma pull_prod (f : X ⟶ Y) (η : pullback f N ⟶ M) (β : pullback f H ⟶ K)
    (γ : pullback f J ⟶ L) (c : Pairing M K L) (e : Pairing N H J)
    (hc : ∀ x a b, γ.app x (e ⟨f x.as⟩ (a ⊗ₜ[R] b)) =
      c x (η.app x a ⊗ₜ[R] β.app x b))
    {r' : ℕ} (hr : r = r') (h : q+r=n) (h' : q+r'=n) (a : Cochain N q)
    (b : Cochain H r') (b' : Cochain K r)
    (hb : b' = cast (congrArg (Cochain K) hr.symm) (pull f (K := H) β r' b)) :
    pull f (K := J) γ n (prod e h' a b) = prod c h (pull f (K := N) η q a) b' := by
  subst r'
  subst b'
  rw [cast_eq]
  funext s
  change γ.app _ (prod e h' a b (postcompose f s)) = _
  unfold prod
  rw [read_pull, read_pull]
  exact hc ⟨vertex s 0⟩ _ _

lemma pull_heq (f : X ⟶ Y) (η : pullback f N ⟶ M) (β : pullback f H ⟶ K)
    (γ : pullback f J ⟶ L) (c : Pairing M K L) (e : Pairing N H J)
    (hc : ∀ x a b, γ.app x (e ⟨f x.as⟩ (a ⊗ₜ[R] b)) =
      c x (η.app x a ⊗ₜ[R] β.app x b))
    {r' : ℕ} (hr : r = r') (a : Cochain N q)
    (b : Cochain H r') (b' : Cochain K r)
    (hb : b' = cast (congrArg (Cochain K) hr.symm) (pull f (K := H) β r' b)) :

    HEq (pull f (K := J) γ _ (prod e rfl a b)) (prod c rfl (pull f (K := N) η q a) b') := by
  subst r'
  exact heq_of_eq (pull_prod f η β γ c e hc rfl rfl rfl a b b' hb)

end Formula

open P202Specs.LocalOrientation
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {R : Type u} [CommRing R]
  {M : System.{u,v} R X} {N : System.{u,v} R Y}

lemma induced_exists (f : TopCat.of X ⟶ TopCat.of Y) (η : pullback f N ⟶ M) :
    ∃ l : ∀ k, Coh N k →ₗ[R] Coh M k, ∀ k, Induced f (K := N) η k (l k) := by
  let i : base X ⟶ base Y := ⟨f, fun _ h => h.elim⟩
  exact ⟨ThomIso.onH (P := base X) (Q := base Y) i (K := N) (L := M) η, fun k x =>
    ⟨ThomIso.onCycles (P := base X) (Q := base Y) i (K := N) (L := M) η k x,rfl,rfl⟩⟩

def mixed (f : TopCat.of X ⟶ TopCat.of Y) (η : pullback f N ⟶ M)
    {L : System.{u,u} R X} {K : System.{u,u} R Y} (β : pullback f K ⟶ L) :
    pullback f (tensor (X := TopCat.of Y) N K) ⟶ tensor (X := TopCat.of X) M L where
  app x := ModuleCat.ofHom (TensorProduct.map (η.app x).hom (β.app x).hom)
  naturality := by
    intro x y p
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact congrArg₂ (fun r s => r ⊗ₜ[R] s)
      (ConcreteCategory.congr_hom (η.naturality p) a)
      (ConcreteCategory.congr_hom (β.naturality p) b)

variable (V : VBundle ℝ X) (g : V.Metric) (O : Orientation V)
  (W : VBundle ℝ Y) (j : W.Metric) (B : Orientation W)
  (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
  (hc : Continuous (fun p : V.Total => (⟨f p.1,a p.1 p.2⟩ : W.Total)))
  (hi : ∀ x v, j.inner (f x) (a x v) (a x v) = g.inner x v v)
  (hr : V.rank = W.rank)
  (η : pullback (TopCat.ofHom f) N ⟶ M)
  (ι : O.system ≅ pullback (TopCat.ofHom f) B.system)
  (hι : ∀ x z, ι.hom.app ⟨x⟩ (O.fiber x z) = B.fiber (f x) (homologyMap V W f a hr x z))

abbrev back (R : Type u) [CommRing R] :
    pullback (TopCat.ofHom f) (line W B R) ⟶ line V O R :=
  (Functor.isoWhiskerRight ι (ModuleCat.extendScalars (Int.castRingHom R))).inv

include hι in
lemma back_image (R : Type u) [CommRing R] (x : X) (z : H V x) :
    (back V O W B f ι R).app ⟨x⟩ (image W B R (f x) (homologyMap V W f a hr x z)) =
      image V O R x z := by
  have e : ι.inv.app ⟨x⟩ (B.fiber (f x) (homologyMap V W f a hr x z)) = O.fiber x z := by
    rw [← hι]
    exact (ι.app ⟨x⟩).toLinearEquiv.symm_apply_apply _
  exact congrArg (scalarMap R (O.system.obj ⟨x⟩)) e

include hι in
/-- Check the double contraction on the square of a generator, then extend by linearity. -/
lemma commute (c : contraction V O M) (d : contraction W B N)
    (C : Canonical V O M c) (D' : Canonical W B N d)
    (x : X) (z : (T W B N).obj ⟨f x⟩) (b : (line W B R).obj ⟨f x⟩) :
    η.app ⟨x⟩ (d (f x) (z ⊗ₜ[R] b)) =
      c x ((mixed (TopCat.ofHom f) (N := N) η (K := line W B R)
        (back V O W B f ι R)).app ⟨x⟩ z ⊗ₜ[R] (back V O W B f ι R).app ⟨x⟩ b) := by
  let v := BundleOrientation.chosen V x
  have hv := BundleOrientation.chosen_gen V x
  let w := homologyMap V W f a hr x v
  have hw : IsGenerator ℤ w := by
    have E := BundleOrientation.send_gen (B.fiber (f x)).symm
      (BundleOrientation.send_gen (ι.app ⟨x⟩).toLinearEquiv
        (BundleOrientation.send_gen (O.fiber x) hv))
    change IsGenerator ℤ ((B.fiber (f x)).symm (ι.hom.app ⟨x⟩ (O.fiber x v))) at E
    rw [hι,LinearEquiv.symm_apply_apply] at E
    exact E
  have gen := BundleOrientation.image_gen W B R (f x) w hw
  have E := back_image V O W B f a hr ι hι R x v
  change (back V O W B f ι R).app ⟨x⟩ (image W B R (f x) w) = _ at E
  change N.obj ⟨f x⟩ ⊗[R] (line W B R).obj ⟨f x⟩ at z
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,TensorProduct.add_tmul,h,k]
  | tmul m l =>
    change η.app ⟨x⟩ (d (f x) ((m ⊗ₜ[R] l) ⊗ₜ[R] b)) =
      c x ((η.app ⟨x⟩ m ⊗ₜ[R] (back V O W B f ι R).app ⟨x⟩ l) ⊗ₜ[R] _)
    obtain ⟨s,rfl⟩ := gen.2 l
    obtain ⟨t,rfl⟩ := gen.2 b
    simp only [map_smul,TensorProduct.tmul_smul,TensorProduct.smul_tmul,E,C x v hv,D' (f x) w hw]

include hc hi in
def diskMap : (diskPair V g).space ⟶ (diskPair W j).space :=
  TopCat.ofHom ⟨fun p => ⟨⟨f p.val.1,a _ p.val.2⟩,
    (hi _ _).le.trans p.property⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩

include hc hi in
def sphereMap : TopCat.of (Space V g) ⟶ TopCat.of (Space W j) :=
  TopCat.ofHom ⟨fun p => ⟨diskMap V g W j f a hc hi p.val,
    (hi _ _).trans p.property⟩,
    ((diskMap V g W j f a hc hi).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

abbrev overTotal {L : System.{u,v} R X} {K : System.{u,v} R Y}
    (b : pullback (TopCat.ofHom f) K ⟶ L) :
    pullback (totalMap V W f a hc).map (pullback (projection W) K) ⟶
      pullback (projection V) L :=
  { app := fun x => b.app ⟨x.as.1⟩
    naturality := by
      rintro x y ⟨p⟩
      exact b.naturality ((FundamentalGroupoid.map (projection V).hom).map (Quotient.mk'' p)) }

include hι in
/-- Integral and extended pullbacks use the same preimage in local homology. -/
lemma reduction (θ : coeff V O ≅ pullback (totalMap V W f a hc).map (coeff W B))
    (hθ : ∀ (p : V.Total) z, θ.hom.app ⟨p⟩ (image V O ℤ p.1 z) =
          image W B ℤ (f p.1) (homologyMap V W f a hr p.1 z))
    {m n : ℕ} (e : m = n)
    (u : RelativeCochain (punctured W) (coeff W B) n)
    (b : Cochain (twist W R B.system) n)
    (h : ∀ s, ∃ z, u.val s = image W B ℤ (W.proj (vertex s 0)) z ∧
      b s = image W B R (W.proj (vertex s 0)) z)
    (u' : RelativeCochain (punctured V) (coeff V O) m)
    (b' : Cochain (twist V R O.system) m)
    (hu : u' = cast (congrArg (fun k => RelativeCochain (punctured V) (coeff V O) k) e.symm)
      (relativePull (totalMap V W f a hc) (K := coeff W B) θ.inv n u))
    (hb : b' = cast (congrArg (Cochain (twist V R O.system)) e.symm)
      (pull (totalMap V W f a hc).map (K := twist W R B.system)
        (overTotal V W f a hc (K := line W B R) (back V O W B f ι R)) n b)) :
    ∀ s, ∃ z, u'.val s = image V O ℤ (V.proj (vertex s 0)) z ∧
      b' s = image V O R (V.proj (vertex s 0)) z := by
  subst n u' b'
  rw [cast_eq,cast_eq]
  intro s
  let p := vertex s 0
  let x := V.proj p
  let t := postcompose (totalMap V W f a hc).map s
  obtain ⟨z,hz,ez⟩ := h t
  let E := ((O.fiber x).trans (ι.app ⟨x⟩).toLinearEquiv).trans (B.fiber (f x)).symm
  obtain ⟨y,hy⟩ := E.surjective z
  have ey : homologyMap V W f a hr x y = z := by
    change (B.fiber (f x)).symm (ι.hom.app ⟨x⟩ (O.fiber x y)) = z at hy
    rwa [hι,LinearEquiv.symm_apply_apply] at hy
  refine ⟨y,?_,?_⟩
  · change θ.inv.app ⟨p⟩ (u.val t) = _
    rw [hz,← ey]
    exact (congrArg (fun r => θ.inv.app ⟨p⟩ r) (hθ p y).symm).trans
      ((θ.app ⟨p⟩).toLinearEquiv.symm_apply_apply _)
  · change (back V O W B f ι R).app ⟨x⟩ (b t) = _
    rw [ez,← ey]
    exact back_image V O W B f a hr ι hι R x y

namespace Formula
variable {U P : TopCat.{w}} {L : System.{u,v} R U} {J : System.{u,v} R P}

lemma signed (i : U ⟶ P) (γ : pullback i J ⟶ L)
    {m n k : ℕ} (h : m = k+1) (e : n = k+1)
    (z : Cochain J k) (b : Cochain J n) (b' : Cochain L m) (s : ℤ)
    (hz : cast (congrArg (Cochain J) e.symm) (coboundary J k z) = s • b)
    (hb : HEq (pull i (K := J) γ n b) b') :
    cast (congrArg (Cochain L) h.symm) (coboundary L k (pull i (K := J) γ k z)) =
      s • b' := by
  subst m n
  rw [cast_eq] at hz ⊢
  rw [(((Compare.maps (K := J) (L := L) i k).2 γ).1).2, hz, map_zsmul,eq_of_heq hb]

lemma cl_heq {A : System.{u,v} R X} {m n : ℕ} (h : m = n)
    {x : Z A m} {y : Z A n} (e : HEq x.val.val y.val.val) : HEq (cl x) (cl y) := by
  subst n
  obtain rfl : x = y := Subtype.ext (Subtype.ext (eq_of_heq e))
  rfl
end Formula

abbrev diskCoeff : pullback (diskMap V g W j f a hc hi) (D W j N) ⟶ D V g M where
  app x := η.app ⟨x.as.val.1⟩
  naturality := by
    rintro x y ⟨p⟩
    exact η.naturality ((FundamentalGroupoid.map ((diskIn V g).map ≫ projection V).hom).map
      (Quotient.mk'' p))

abbrev sphereCoeff : pullback (sphereMap V g W j f a hc hi) (S W j N) ⟶ S V g M where
  app x := η.app ⟨x.as.val.val.1⟩
  naturality := by
    rintro x y ⟨p⟩
    exact η.naturality ((FundamentalGroupoid.map (piS V g).hom).map (Quotient.mk'' p))

abbrev tau : pullback (TopCat.ofHom f) (T W B N) ⟶ T V O M :=
  mixed (TopCat.ofHom f) (N := N) η (K := line W B R) (back V O W B f ι R)

abbrev pairing (c : contraction V O M) :
    Formula.Pairing (X := TopCat.of X) (T V O M) (line V O R) M :=
  fun x => (c x.as).toLinearMap

abbrev pairingTotal (c : contraction V O M) :
    Formula.Pairing (X := (punctured V).space) (pullback (projection V) (T V O M))
      (twist V R O.system) (pullback (projection V) M) :=
  fun p => (c p.as.1).toLinearMap

lemma restrict_heq {L : System.{u,v} R X} {m n : ℕ}
    {b : Cochain (pullback (projection V) L) m}
    {b' : Cochain (pullback (projection V) L) n}
    (e : m = n) (h : HEq b b') :
    HEq (CupCapSpec.restrictAlong (diskIn V g).map (A := pullback (projection V) L) b)
      (CupCapSpec.restrictAlong (diskIn V g).map (A := pullback (projection V) L) b') := by
  subst n
  cases h
  rfl

lemma pulledCycle {P Q : Pair.{w}} {L : System.{u,v} R P.space} {K : System.{u,v} R Q.space}
    (i : P ⟶ Q) (β : pullback i.map K ⟶ L) {m n : ℕ} (e : m = n)
    (b : cycles R Q K n) :
    ∃ b' : cycles R P L m, b'.val.val = cast (congrArg (Cochain L) e.symm)
      (pull i.map (K := K) β n b.val.val) := by
  subst n
  exact ⟨ThomIso.onCycles (P := P) (Q := Q) i (K := K) (L := L) β m b,rfl⟩

variable {A : Maps V g O M} {F : Maps W j B N}
  (l : ∀ k, Coh N k →ₗ[R] Coh M k)
  (t : ∀ k, Coh (T W B N) k →ₗ[R] Coh (T V O M) k)
  (p : ∀ k, Coh (S W j N) k →ₗ[R] Coh (S V g M) k)
  (hl : ∀ k, Induced (TopCat.ofHom f) (K := N) η k (l k))
  (ht : ∀ k, Induced (TopCat.ofHom f) (K := T W B N) (tau V O W B f η ι) k (t k))
  (hp : ∀ k, Induced (sphereMap V g W j f a hc hi) (K := S W j N)
    (sphereCoeff V g W j f a hc hi η) k (p k))
  (c : contraction V O M) (d : contraction W B N)
  (compat : ∀ x z b, η.app ⟨x⟩ (d (f x) (z ⊗ₜ[R] b)) =
    c x ((tau V O W B f η ι).app ⟨x⟩ z ⊗ₜ[R] (back V O W B f ι R).app ⟨x⟩ b))

include hl hp in
lemma res_square
    (hA : ∀ k, Induced (piS V g) (K := M) (𝟙 _) k (A.res k))
    (hF : ∀ k, Induced (piS W j) (K := N) (𝟙 _) k (F.res k)) :
    ∀ k x, p k (F.res k x) = A.res k (l k x) := by
  intro k x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y,hy,ey⟩ := hF k b
  obtain ⟨z,hz,ez⟩ := hl k b
  obtain ⟨u,hu,eu⟩ := hp k y
  obtain ⟨v,hv,ev⟩ := hA k z
  rw [ey,ez,eu,ev]
  have h : u = v := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hu,hv,hy,hz]
    rfl
  rw [h]

include hl ht compat in
lemma mul_square (r : 0 < V.rank)
    (hA : EulerMap V g O M A r c) (hF : EulerMap W j B N F (hr ▸ r) d)
    (e : EulerLawsSpec.pulls f (B := line W B R)
      (Functor.isoWhiskerRight ι (ModuleCat.extendScalars (Int.castRingHom R)))
      hr (euler V O R r) (euler W B R (hr ▸ r))) :
    ∀ q y, HEq (l _ (F.mul q y)) (A.mul q (t q y)) := by
  obtain ⟨b',b,eb',eb,hb⟩ := e
  intro q y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x',hx,ex⟩ := ht q x
  obtain ⟨z,hz,ez⟩ := hF q x b eb
  obtain ⟨u,hu,eu⟩ := hl _ z
  obtain ⟨v,hv,ev⟩ := hA q x' b' eb'
  rw [ez,ex,eu,ev]
  apply Formula.cl_heq (congrArg (q+·) hr.symm)
  rw [hu,hv,hz,hx]
  exact Formula.pull_heq (TopCat.ofHom f) (N := T W B N) (H := line W B R) (J := N)
    (tau V O W B f η ι) (back V O W B f ι R) η (pairing V O c) (pairing W B d)
    (fun x => compat x.as) hr x.val.val b.val.val b'.val.val hb

include ht hp compat in
lemma push_square
    (G : Graph V g O M A) (C : Canonical V O M c) (P : Parallel V O M c)
    (e : Lift V) (he : ∀ x, LiftCompatible V x (e x))
    (u : cycles ℤ (punctured V) (coeff V O) V.rank)
    (hu : normalized V O e (Submodule.Quotient.mk u))
    (b : cycles R (punctured W) (twist W R B.system) W.rank)
    (b' : cycles R (punctured V) (twist V R O.system) V.rank)
    (red : ThomIsoSpec.reduces V O R u b')
    (hb : b'.val.val = cast (congrArg (Cochain (twist V R O.system)) hr.symm)
      (pull (totalMap V W f a hc).map (K := twist W R B.system)
        (overTotal V W f a hc (K := line W B R) (back V O W B f ι R)) W.rank b.val.val))
    (conn : Connecting W j B N F d b) :
    ∀ k q h x, t q (F.push k q h x) = A.push k q (by omega) (p k x) := by
  intro k q h x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z,w,ez,hw,dw⟩ := conn k q h y
  obtain ⟨y',hy,ey⟩ := hp k y
  obtain ⟨z',hz,ez'⟩ := ht q z
  rw [ez,ey,ez']
  symm
  -- Use the graph with the pulled Thom representative, keeping the target sign.
  apply (G c e u b' C P he hu red k q _ y' z').mpr
  let i := diskMap V g W j f a hc hi
  let γ := diskCoeff V g W j f a hc hi η
  refine ⟨pull i (K := D W j N) γ k w,?_,?_⟩
  · intro s
    rw [hy]
    exact congrArg (fun r => η.app ⟨(vertex s 0).val.val.1⟩ r)
      (hw (postcompose (sphereMap V g W j f a hc hi) s))
  · apply Formula.signed i (J := D W j N) γ (by omega) h w _ _ _ dw
    rw [hz]
    have H := Formula.pull_heq (totalMap V W f a hc).map
      (N := pullback (projection W) (T W B N)) (H := twist W R B.system)
      (J := pullback (projection W) N)
      (overTotal V W f a hc (K := T W B N) (tau V O W B f η ι))
      (overTotal V W f a hc (K := line W B R) (back V O W B f ι R))
      (overTotal V W f a hc (K := N) η)
      (pairingTotal V O c) (pairingTotal W B d)
      (fun x => compat x.as.1) hr (CupCapSpec.restrictAlong (projection W)
        (A := T W B N) z.val.val) b.val.val b'.val.val hb
    exact restrict_heq V g (L := M) (congrArg (q+·) hr.symm) H

theorem natural_conditional : SphereNaturalSpec.naturalType.{u,v,w} := by
  intro X Y _ _ R _ V g O M A W j B N F hA G hF _ f a hc hi hr η
  obtain ⟨r,_,resA,c,e,_,_,C,P,mulA,he,_,_,_⟩ := hA
  obtain ⟨_,_,resF,d,e',u,b,D',_,mulF,he',hu,red,conn⟩ := hF
  obtain ⟨ι,hι,θ,hθ,H⟩ := ThomClass.natural V O W B f a hc hr r
  obtain ⟨u',hu',hn⟩ := H e e' he he' u hu
  obtain ⟨b',hb⟩ := pulledCycle (totalMap V W f a hc) (K := twist W R B.system)
    (L := twist V R O.system)
    (overTotal V W f a hc (K := line W B R) (back V O W B f ι R)) hr b
  have hred : ThomIsoSpec.reduces V O R u' b' :=
    reduction V O W B f a hc hr ι hι θ hθ hr u.val b.val.val red u'.val b'.val.val hu' hb
  obtain ⟨ι',hι',_,eu⟩ := EulerLaws.natural V O W B f a hc hr r R
  -- Both orientation comparisons agree on every local homology element.
  have same : ι' = ι := by
    apply Iso.ext
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := (O.fiber x.as).surjective z
    exact (hι' x.as y).trans (hι x.as y).symm
  subst ι'
  have comm := commute V O W B f a hr η ι hι c d C D'
  let s := sphereMap V g W j f a hc hi
  let σ := sphereCoeff V g W j f a hc hi η
  let τ := tau V O W B f η ι
  obtain ⟨l,hl⟩ := induced_exists (TopCat.ofHom f) (N := N) η
  obtain ⟨t,ht⟩ := induced_exists (TopCat.ofHom f) (N := T W B N) τ
  obtain ⟨p,hp⟩ := induced_exists s (N := S W j N) σ
  refine ⟨s,σ,τ,fun _ => rfl,fun _ => HEq.rfl,?_,l,t,p,fun k => ⟨hl k,ht k,hp k⟩,?_,?_,?_⟩
  · intro x m z
    exact congrArg (fun y => η.app ⟨x⟩ m ⊗ₜ[R] y) (back_image V O W B f a hr ι hι R x z)
  · exact res_square V g O W j B f a hc hi η l p hl hp resA resF
  · exact mul_square V g O W j B f hr η ι l t hl ht c d comm r mulA mulF eu
  · exact push_square V g O W j B f a hc hi hr η ι t p ht hp c d comm G C P e he u' hn b b'
      hred hb conn

end JointTopology.SphereNatural

universe v8_closure_6f2c67e6bcdccd96_u0 v8_closure_6f2c67e6bcdccd96_u1 v8_closure_6f2c67e6bcdccd96_u2
theorem _root_.«JointTopology».«SphereNatural».«natural» : _root_.«JointTopology».«SphereNaturalSpec».«naturalType».{v8_closure_6f2c67e6bcdccd96_u0, v8_closure_6f2c67e6bcdccd96_u1, v8_closure_6f2c67e6bcdccd96_u2} :=
  @_root_.«JointTopology».«SphereNatural».«natural_conditional».{v8_closure_6f2c67e6bcdccd96_u0, v8_closure_6f2c67e6bcdccd96_u1, v8_closure_6f2c67e6bcdccd96_u2}
