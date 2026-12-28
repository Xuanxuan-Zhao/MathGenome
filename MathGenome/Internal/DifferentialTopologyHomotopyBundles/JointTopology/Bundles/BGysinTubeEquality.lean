import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGysinTubeEquality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTubeTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_3

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2500000
open CategoryTheory P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (postcompose vertex)
namespace JointTopology.GysinTubeEquality
open EmbeddingSpec ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
open SmoothManifolds hiding Euclidean
open ModelData AtlasData BundleOperationsData AbstractTubularData
  BundleMetricData TubeContracts Set
attribute [local instance] normalTopology
universe u v w
variable {R : Type u} [CommRing R] {m n : ℕ} {P M : Type w}
  [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  {i : C(P,M)} (N : NormalBundle T S i)

section Excision
open LocalHomology
lemma exciseOpen (Q : Pair.{w}) (L : System.{u,v} R Q.space)
    (U : Set Q.space) (hu : IsOpen U) (ha : IsOpen Q.subspace)
    (hs : Q.subspaceᶜ ⊆ U) (k : ℕ) :
    ∃ E : localH R Q L k ≃ₗ[R] localH R (cut Q U) (LocalHomology.res Q L U) k,
      ∀ c : cycles R Q L k, ∃ d : cycles R (cut Q U) (LocalHomology.res Q L U) k,
        d.val.val = CupCapSpec.restrictAlong (incl Q U).map (A := L) c.val.val ∧
        E (Submodule.Quotient.mk c) = Submodule.Quotient.mk d := by
  have sub : closure Uᶜ ⊆ interior Q.subspace := by
    rw [hu.isClosed_compl.closure_eq, ha.interior_eq]
    exact compl_subset_comm.mp hs
  have h := (LocalHomology.excision Compare.pairs Q L Uᶜ sub).2
  rw [← compl_compl U]
  exact ThomIso.restriction_of_quasi (incl Q Uᶜᶜ) L h k
end Excision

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
section Pairing
open scoped TensorProduct
variable {X : TopCat.{w}} (A : System.{u,v} R X) (B : System.{u,u} R X)
  (e : tensor B B ≅ constLine R X)

def cancelLine (x : FundamentalGroupoid X) :
    (tensor (tensor A B) B).obj x ≃ₗ[R] A.obj x :=
  (TensorProduct.assoc R (A.obj x) (B.obj x) (B.obj x)).trans
    ((TensorProduct.congr (LinearEquiv.refl R (A.obj x)) (e.app x).toLinearEquiv).trans
      (TensorProduct.rid R (A.obj x)))

lemma cancelPure (x : FundamentalGroupoid X) (a : A.obj x) (b c : B.obj x) :
    cancelLine A B e x ((a ⊗ₜ[R] b) ⊗ₜ[R] c) =
      (show R from e.hom.app x (b ⊗ₜ[R] c)) • a := by
  rfl

lemma cancelNatural {x y : FundamentalGroupoid X} (p : x ⟶ y)
    (z : (tensor (tensor A B) B).obj x) :
    cancelLine A B e y ((tensor (tensor A B) B).map p z) =
      A.map p (cancelLine A B e x z) := by
  change TensorProduct R (TensorProduct R (A.obj x) (B.obj x)) (B.obj x) at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul t c =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,hx,hy]
    | tmul a b =>
      have h : (show R from e.hom.app y (B.map p b ⊗ₜ[R] B.map p c)) =
          (show R from e.hom.app x (b ⊗ₜ[R] c)) :=
        congrArg (fun g : (tensor B B).obj x ⟶ (constLine R X).obj y => g (b ⊗ₜ[R] c))
          (e.hom.naturality p)
      change cancelLine A B e y (((A.map p a) ⊗ₜ[R] (B.map p b)) ⊗ₜ[R] (B.map p c)) = _
      rw [cancelPure,cancelPure,map_smul,h]
end Pairing
lemma chartComplement (A : TubularNeighborhood N) (z : A.domain) :
    chartMap i N A z ∈ (supportPair i).subspace ↔ z.val.snd ≠ 0 := by
  change (A.homeomorph z).val ∉ range i ↔ _
  apply not_congr
  constructor
  · rintro ⟨p,hp⟩
    have hz : z = ⟨normalZero N p,A.zero_mem p⟩ :=
      A.homeomorph.injective (Subtype.ext (hp.symm.trans (A.zero_eq p).symm))
    subst z
    rfl
  · intro hv
    have he : z = ⟨normalZero N z.val.proj,A.zero_mem _⟩ :=
      Subtype.ext (congrArg (fun t => (⟨z.val.proj,t⟩ : NormalTotal N)) hv)
    exact ⟨z.val.proj,(A.zero_eq _).symm.trans (congrArg (fun z => (A.homeomorph z).val) he.symm)⟩

def chartPair (A : TubularNeighborhood N) : tubePair i N A ⟶ supportPair i :=
  ⟨chartMap i N A, fun z hz => (chartComplement N A z).mpr hz⟩
namespace CoefficientChange
universe t
variable {Q : Pair.{w}} {A : System.{u,v} R Q.space} {B : System.{u,t} R Q.space}
  (η : ∀ x, A.obj x ≃ₗ[R] B.obj x)
  (hn : ∀ x y (p : x ⟶ y) a, η y (A.map p a) = B.map p (η x a))

def rel (Q : Pair.{w}) {A : System.{u,v} R Q.space} {B : System.{u,t} R Q.space}
    (η : ∀ x, A.obj x ≃ₗ[R] B.obj x) (q : ℕ) :
    RelativeCochain Q A q ≃ₗ[R] RelativeCochain Q B q := by
  let E : Cochain A q ≃ₗ[R] Cochain B q :=
    LinearEquiv.piCongrRight (fun s => η ⟨vertex s 0⟩)
  apply E.ofSubmodules
  ext c
  obtain ⟨a,rfl⟩ := E.surjective c
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  exact ⟨fun ha s hs => (congrArg (η _) (ha s hs)).trans (map_zero _),
    fun hb s hs => (η _).injective ((hb s hs).trans (map_zero _).symm)⟩

include hn in
lemma rel_d (q : ℕ) (a : RelativeCochain Q A q) :
    relativeCoboundary Q B q (rel Q (A := A) (B := B) η q a) =
      rel Q (A := A) (B := B) η (q+1) (relativeCoboundary Q A q a) := by
  apply Subtype.ext
  funext s
  change coboundary B q _ s = η _ (coboundary A q a.val s)
  rw [CupCap.d_read,CupCap.d_read,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg
  let f := SimplexCategory.δ j
  apply (CupCapSpec.along B f s).injective
  rw [CupCapSpec.readFace,LinearEquiv.apply_symm_apply]
  exact (congrArg (η _) ((CupCapSpec.along A f s).apply_symm_apply
    (a.val (Top03Specs.LocalSingular.precompose f.op s)))).symm.trans
      (hn _ _ (Top03Specs.LocalSingular.simplexArrow f.op s) _)

end CoefficientChange
variable (D : Comparison.Presentation (normalBundle N)) (O : Orientation D.V) (L : System.{u,v} R M)


def radialHomotopy (A : TubularNeighborhood N)
    (j : (tubePair i N A).space ⟶ (punctured D.V).space)
    (hj : ∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) :
    ContinuousMap.Homotopy (j ≫ projection D.V ≫ TopCat.ofHom i).hom (chartMap i N A).hom where
  toFun x := (A.homeomorph ⟨normalScale N x.1.val x.2.val,
    A.star x.2.val x.2.property x.1.val x.1.property⟩).val
  continuous_toFun := continuous_subtype_val.comp (A.homeomorph.continuous.comp
    (((BundleTubularGlobalization.bundle_scale_continuous (normalBundle N)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
  map_zero_left z := by
    change _ = i (j z : D.V.Total).proj
    rw [hj,← A.zero_eq]
    apply congrArg (fun a => (A.homeomorph a).val)
    apply Subtype.ext
    change normalScale N 0 z.val = normalZero N z.val.proj
    simp [normalScale,normalZero]
  map_one_left z := by
    change _ = (A.homeomorph z).val
    apply congrArg (fun a => (A.homeomorph a).val)
    apply Subtype.ext
    change normalScale N 1 z.val = z.val
    simp [normalScale]


open ThomIso
open scoped TensorProduct
abbrev plain := pullback (projection D.V) (EmbeddingSpec.res i L)

variable (e : tensor (X := TopCat.of P) (line D.V O R) (line D.V O R) ≅ constLine R P)
def contraction (x : FundamentalGroupoid (punctured D.V).space) :
    (output i L N D O).obj x ≃ₗ[R] (plain N D L).obj x :=
  cancelLine (EmbeddingSpec.res i L) (line D.V O R) e ⟨x.as.proj⟩

lemma contractCycle {k : ℕ} (c : cycles R (punctured D.V) (output i L N D O) k) :
    ∃ d : cycles R (punctured D.V) (plain N D L) k, ∀ s,
      d.val.val s = contraction N D O L e ⟨vertex s 0⟩ (c.val.val s) := by
  let η := contraction N D O L e
  have hn : ∀ x y (p : x ⟶ y) a, η y ((output i L N D O).map p a) =
      (plain N D L).map p (η x a) := by
    intro x y p a
    exact cancelNatural (EmbeddingSpec.res i L) (line D.V O R) e
      ((FundamentalGroupoid.map (projection D.V).hom).map p) a
  let U := CoefficientChange.rel (punctured D.V) (A := output i L N D O)
    (B := plain N D L) η
  refine ⟨⟨U k c.val,LinearMap.mem_ker.mpr ?_⟩,fun _ => rfl⟩
  rw [CoefficientChange.rel_d (A := output i L N D O) (B := plain N D L) η hn,
    LinearMap.mem_ker.mp c.property,map_zero]

abbrev normalizedSquare := ∀ x (a : H D.V x), P202Specs.LocalOrientation.IsGenerator ℤ a →
  e.hom.app ⟨x⟩ (BundleOrientationSpec.image D.V O R x a ⊗ₜ[R]
    BundleOrientationSpec.image D.V O R x a) = (1 : R)

/-- Contraction is injective, so a tensor is recovered by adjoining two copies
    of a single generator to its contraction. This works over any coefficient ring. -/
lemma scale_eq (he : normalizedSquare N D O e) (x : D.V.Total) (y : M)
    (p : Path (i x.proj) y)
    (s : (output i L N D O).obj ⟨x⟩ ≃ₗ[R] L.obj ⟨y⟩)
    (hs : ∀ a : H D.V x.proj, P202Specs.LocalOrientation.IsGenerator ℤ a →
      ∀ b : L.obj ⟨i x.proj⟩, let o := BundleOrientationSpec.image D.V O R x.proj a
      s ((b ⊗ₜ[R] o) ⊗ₜ[R] o) = transport (X := TopCat.of M) L (.mk p) b)
    (z : (output i L N D O).obj ⟨x⟩) :
    s z = transport (X := TopCat.of M) L (.mk p) (contraction N D O L e ⟨x⟩ z) := by
  let a := BundleOrientation.chosen D.V x.proj
  have ha := BundleOrientation.chosen_gen D.V x.proj
  let o := BundleOrientationSpec.image D.V O R x.proj a
  let C := contraction N D O L e ⟨x⟩
  have hz : ((C z ⊗ₜ[R] o) ⊗ₜ[R] o) = z := by
    apply C.injective
    exact (cancelPure (EmbeddingSpec.res i L) (line D.V O R) e ⟨x.proj⟩ (C z) o o).trans
      ((congrArg (fun r : R => r • C z) (he _ a ha)).trans (one_smul R _))
  exact (congrArg s hz.symm).trans (hs a ha (C z))

abbrev restrictH {X Y : Pair.{w}} (f : X ⟶ Y) (K : System.{u,v} R Y.space) (k : ℕ) :=
  onH f (K := K) (𝟙 _) k

lemma restrict_eq {X Y : Pair.{w}} (f : X ⟶ Y) (K : System.{u,v} R Y.space) (k : ℕ)
    (B : localH R Y K k ≃ₗ[R] localH R X (pullback f.map K) k)
    (hb : ∀ c : cycles R Y K k, ∃ d : cycles R X (pullback f.map K) k,
        d.val.val = CupCapSpec.restrictAlong f.map (A := K) c.val.val ∧
        B (Submodule.Quotient.mk c) = Submodule.Quotient.mk d)
    (x : localH R Y K k) : restrictH f K k x = B x := by
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨d,hd,h⟩ := hb c
  rw [h]
  exact congrArg Submodule.Quotient.mk (show onCycles f (K := K) (𝟙 _) k c = d from
    Subtype.ext (Subtype.ext hd.symm))

lemma restrict_comp {X Y Z : Pair.{w}} (r : X ⟶ Y) (f : Y ⟶ Z)
    (K : System.{u,v} R Z.space) (k : ℕ) (x : localH R Z K k) :
    restrictH (r ≫ f) K k x =
    onH r (K := pullback f.map K) (Compare.compIso r.map f.map K).hom k
      (restrictH f K k x) := by
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

variable {A : TubularNeighborhood N}
  {j : (tubePair i N A).space ⟶ (punctured D.V).space}
  {k : ℕ} {E : localH R (punctured D.V) (output i L N D O) k ≃ₗ[R] localH R (supportPair i) L k}

lemma chart_inj (hm : matching i L N D O A j k E) :
    Function.Injective (restrictH (chartPair N A) L k) := by
  obtain ⟨_,_,B,hB,_⟩ := hm
  intro x y h
  apply B.injective
  rwa [restrict_eq (chartPair N A) L k B hB,restrict_eq (chartPair N A) L k B hB] at h

def normalMap (A : TubularNeighborhood N)
    (j : (tubePair i N A).space ⟶ (punctured D.V).space)
    (hj : ∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) :
    tubePair i N A ⟶ punctured D.V :=
  ⟨j, by
    intro z hz
    rw [hj]
    exact (not_congr (D.e z.val.proj).map_eq_zero_iff).mpr hz⟩

abbrev foot := projection D.V ≫ TopCat.ofHom i

def radial {X : Pair.{w}} (f : X ⟶ punctured D.V) (h : X ⟶ supportPair i)
    (G : ContinuousMap.Homotopy (f.map ≫ foot N D).hom h.map.hom) :
    pullback f.map (plain N D L) ⟶ pullback h.map L :=
  Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom)
    (Compare.compIso (projection D.V) (TopCat.ofHom i) L).hom ≫
  (Compare.compIso f.map (foot N D) L).hom ≫
    (homotopyIso (f := f.map ≫ foot N D) (g := h.map) G L).hom

/-- Read a matching equivalence after pulling back along a map into the tube.
    The normal class has already been contracted over the full bundle. -/
lemma match_disk (he : normalizedSquare N D O e)
    (hm : matching i L N D O A j k E)
    (hj : ∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩)
    {X : Pair.{w}} (r : X ⟶ tubePair i N A) (h : X ⟶ supportPair i)
    (hh : r ≫ chartPair N A = h)
    (G : ContinuousMap.Homotopy ((r ≫ normalMap N D A j hj).map ≫ foot N D).hom h.map.hom)
    (hG : ∀ t z, G (t,z) = radialHomotopy N D A j hj (t,r.map z))
    (c : cycles R (punctured D.V) (output i L N D O) k)
    (d : cycles R (punctured D.V) (plain N D L) k)
    (hd : ∀ s, d.val.val s = contraction N D O L e ⟨vertex s 0⟩ (c.val.val s)) :
    restrictH h L k (E (Submodule.Quotient.mk c)) =
      onH (r ≫ normalMap N D A j hj) (K := plain N D L)
        (radial N D L (r ≫ normalMap N D A j hj) h G) k (Submodule.Quotient.mk d) := by
  subst h
  obtain ⟨s,hs,B,hB,hE⟩ := hm
  obtain ⟨b,hb,heq⟩ := hE c
  refine (restrict_comp r (chartPair N A) L k _).trans ?_
  refine (congrArg (onH r (K := pullback (chartMap i N A) L)
    (Compare.compIso r.map (chartMap i N A) L).hom k)
    ((restrict_eq (chartPair N A) L k B hB _).trans heq)).trans ?_
  refine congrArg Submodule.Quotient.mk (show
    onCycles r (K := pullback (chartMap i N A) L)
      (Compare.compIso r.map (chartMap i N A) L).hom k b =
    onCycles (r ≫ normalMap N D A j hj) (K := plain N D L)
      (radial N D L (r ≫ normalMap N D A j hj) (r ≫ chartPair N A) G) k d from ?_)
  apply Subtype.ext
  apply Subtype.ext
  funext σ
  let z := vertex σ 0
  let a := r.map z
  obtain ⟨p,hp,hs'⟩ := hs a
  have ep : p = G.evalAt z := by
    ext t
    exact (hp t).choose_spec.trans (hG t z).symm
  change b.val.val (postcompose r.map σ) =
    transport (X := TopCat.of M) L (.mk (G.evalAt z))
      (d.val.val (postcompose (r.map ≫ j) σ))
  refine (hb (postcompose r.map σ)).trans ?_
  refine Eq.trans ?_ (congrArg (transport (X := TopCat.of M) L (.mk (G.evalAt z)))
    (hd (postcompose (r.map ≫ j) σ)).symm)
  subst p
  exact scale_eq N D O L e he (j a) (chartMap i N A a) (G.evalAt z) (s a) hs' _

lemma path_triangle {x y z x' y' z' : M}
    (a : Path x z) (b : Path y z) (c : Path x y)
    (a' : Path x' z') (b' : Path y' z') (c' : Path x' y')
    (ha : ∀ t, a t = a' t) (hb : ∀ t, b t = b' t) (hc : ∀ t, c t = c' t)
    (h : Path.Homotopic.Quotient.mk a' = .mk (c'.trans b')) :
    Path.Homotopic.Quotient.mk a = .mk (c.trans b) := by
  have hx := a.source.symm.trans ((ha 0).trans a'.source)
  have hy := b.source.symm.trans ((hb 0).trans b'.source)
  have hz := a.target.symm.trans ((ha 1).trans a'.target)
  subst x' y' z'
  rwa [show a = a' by ext t; exact ha t, show b = b' by ext t; exact hb t,
    show c = c' by ext t; exact hc t]

lemma transport_triangle {x y z : M} (a : Path x z) (b : Path y z) (c : Path x y)
    (h : Path.Homotopic.Quotient.mk a = .mk (c.trans b))
    (v : L.obj ⟨x⟩) :
    transport (X := TopCat.of M) L (.mk a) v =
      transport (X := TopCat.of M) L (.mk b) (transport (X := TopCat.of M) L (.mk c) v) := by
  rw [h]
  exact ConcreteCategory.congr_hom (L.map_comp (FundamentalGroupoid.fromPath (.mk c))
    (FundamentalGroupoid.fromPath (.mk b))) v

lemma compare_radial {X : Pair.{w}} (f g : X ⟶ punctured D.V) (h : X ⟶ supportPair i)
    (F : ContinuousMap.Homotopy f.map.hom g.map.hom)
    (G : ContinuousMap.Homotopy (f.map ≫ foot N D).hom h.map.hom)
    (G' : ContinuousMap.Homotopy (g.map ≫ foot N D).hom h.map.hom)
    (hp : ∀ x, Path.Homotopic.Quotient.mk (G.evalAt x) =
      .mk (((F.evalAt x).map (foot N D).hom.continuous).trans (G'.evalAt x))) :
    radial N D L f h G = (homotopyIso F (plain N D L)).hom ≫ radial N D L g h G' := by
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact transport_triangle L _ _ _ (hp x.as) v

open LocalHomology (incl cut)
/-- Restrict inside the first tube. The ambient chart restriction is injective
    by matching, and the smaller open set still contains every zero vector. -/
lemma disk_inj (hc : IsClosed (range i)) (hm : matching i L N D O A j k E)
    (U : Set (NormalTotal N)) (hu : IsOpen U) (hz : ∀ p, normalZero N p ∈ U) :
    Function.Injective (restrictH (incl (tubePair i N A) (Subtype.val ⁻¹' U) ≫ chartPair N A) L k) := by
  let V : Set (tubePair i N A).space := Subtype.val ⁻¹' U
  have ho : IsOpen (tubePair i N A).subspace := by
    have he : (tubePair i N A).subspace = chartMap i N A ⁻¹' (range i)ᶜ :=
      Set.ext fun z => (chartComplement N A z).symm
    rw [he]
    exact hc.isOpen_compl.preimage (chartMap i N A).hom.continuous
  have hs : (tubePair i N A).subspaceᶜ ⊆ V := by
    intro z h
    have h0 : z.val.snd = 0 := not_not.mp h
    change z.val ∈ U
    have he : z.val = normalZero N z.val.proj := by unfold normalZero; rw [← h0]
    exact he.symm ▸ hz _
  let K := pullback (chartMap i N A) L
  obtain ⟨B,hB⟩ := exciseOpen (tubePair i N A) K V (hu.preimage continuous_subtype_val) ho hs k
  intro x y eq
  apply chart_inj N D O L hm
  apply B.injective
  rw [← restrict_eq (incl (tubePair i N A) V) K k B hB,
    ← restrict_eq (incl (tubePair i N A) V) K k B hB]
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h := congrArg (onH (𝟙 (cut (tubePair i N A) V))
    (K := pullback ((incl (tubePair i N A) V ≫ chartPair N A).map) L)
    ((Compare.unitIso _).inv ≫ (Compare.compIso (incl (tubePair i N A) V).map
      (chartMap i N A) L).inv) k) eq
  exact h

def alongDisk {X : Pair.{w}} (r : X ⟶ tubePair i N A) (h : X ⟶ supportPair i)
    (hh : r ≫ chartPair N A = h)
    (hj : ∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) :
    ContinuousMap.Homotopy ((r ≫ normalMap N D A j hj).map ≫ foot N D).hom h.map.hom where
  toFun x := radialHomotopy N D A j hj (x.1,r.map x.2)
  continuous_toFun := (radialHomotopy N D A j hj).continuous.comp
    (continuous_fst.prodMk (r.map.hom.continuous.comp continuous_snd))
  map_zero_left x := (radialHomotopy N D A j hj).apply_zero (r.map x)
  map_one_left x := by subst h; exact (radialHomotopy N D A j hj).apply_one (r.map x)

/-- Independence of the normalized tubular neighborhood, before forgetting support. -/
theorem unique : uniqueType.{u,v,w} := by
  intro m n P M _ _ T S i hi hc N D hr O R _ L metric A B ha hb k j j' E E' hj hj' hm hm'
  obtain ⟨ρ,d,F,H,_,_,hu,hz,sub,star,hF,hd,hH,ht,_,paths⟩ :=
    TubeTransition.comparison hi hc N A B ha hb metric
  let U := {z : NormalTotal N | metric.form z.proj z.snd z.snd < ρ z.proj ^ 2}
  let V : Set (tubePair i N A).space := Subtype.val ⁻¹' U
  let X := cut (tubePair i N A) V
  let r := incl (tubePair i N A) V
  let h := r ≫ chartPair N A
  let Z : X.space → NormalTotal N := fun z => z.val.val
  have hZ (x : X.space) : Z x ∈ U := x.property
  have cont : Continuous (fun p : unitInterval × X.space => H (p.1,Z p.2)) :=
    hH.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))) (fun p => ⟨trivial,hZ _⟩)
  have cd : Continuous (fun x => d (Z x)) := by
    rw [show (fun x => d (Z x)) = fun x => H (1,Z x) from
      funext fun x => (ht _ (hZ x)).2.1.symm]
    exact cont.comp (continuous_const.prodMk continuous_id)
  let r' : X ⟶ tubePair i N B :=
    ⟨TopCat.ofHom ⟨fun x => ⟨d (Z x),(hd _ (hZ x)).1⟩,cd.subtype_mk _⟩, by
      intro x hx
      change (d (Z x)).snd ≠ 0
      rw [← (ht _ (hZ x)).2.1]
      exact (not_congr ((ht _ (hZ x)).2.2 1).2).mpr hx⟩
  have hh : r' ≫ chartPair N B = h := by
    apply PairMap.ext
    ext x
    exact (hF (r'.map x)).symm.trans ((hd _ (hZ x)).2 (r.map x).property)
  let f := r ≫ normalMap N D A j hj
  let g := r' ≫ normalMap N D B j' hj'
  let G := alongDisk N D r h rfl hj
  let G' := alongDisk N D r' h hh hj'
  let J : NormalTotal N → D.V.Total := fun z => ⟨z.proj,D.e z.proj z.snd⟩
  have cJ : Continuous J := by
    obtain ⟨l,hl⟩ := D.total
    rw [show J = l from funext fun z => (hl z.proj z.snd).symm]
    exact l.continuous
  let W : ContinuousMap.Homotopy f.map.hom g.map.hom :=
    { toFun := fun p => J (H (p.1,Z p.2))
      continuous_toFun := cJ.comp cont
      map_zero_left := fun x => (congrArg J (ht _ (hZ x)).1).trans (hj (r.map x)).symm
      map_one_left := fun x => (congrArg J (ht _ (hZ x)).2.1).trans (hj' (r'.map x)).symm }
  have hw : ∀ t (x : X.subspace), W (t,x.val) ∈ (punctured D.V).subspace := by
    intro t x
    let q := H (t,Z x.val)
    change D.e q.proj q.snd ≠ 0
    exact (not_congr (D.e q.proj).map_eq_zero_iff).mpr
      ((not_congr ((ht _ (hZ x.val)).2.2 t).2).mpr x.property)
  have hp : radial N D L f h G = (homotopyIso W (plain N D L)).hom ≫ radial N D L g h G' := by
    refine compare_radial N D L f g h W G G' ?_
    intro x
    obtain ⟨a,b,c,pa,pb,pc,eq⟩ := paths _ (hZ x)
    refine path_triangle (G.evalAt x) (G'.evalAt x)
      ((W.evalAt x).map (foot N D).hom.continuous) a b c ?_ ?_ ?_ eq
    · intro t
      exact ((hd _ (star _ (hZ x) t)).2 (A.star _ (r.map x).property t.val t.property)).symm.trans
        (pa t).symm
    · intro t
      exact (hF ⟨_,B.star _ (r'.map x).property t.val t.property⟩).symm.trans (pb t).symm
    · exact fun t => (pc t).symm
  obtain ⟨e,he⟩ := (BundleOrientation.scalar D.V O R).2
  apply LinearEquiv.ext
  intro x
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b,hb⟩ := contractCycle N D O L e c
  apply disk_inj N D O L hc hm U hu hz
  refine (match_disk N D O L e he hm hj r h rfl G (fun _ _ => rfl) c b hb).trans
    (Eq.trans ?_ (match_disk N D O L e he hm' hj' r' h hh G' (fun _ _ => rfl) c b hb).symm)
  change onH f (K := plain N D L) (radial N D L f h G) k (Submodule.Quotient.mk b) =
    onH g (K := plain N D L) (radial N D L g h G') k (Submodule.Quotient.mk b)
  exact LinearMap.congr_fun ((congrArg
    (fun a : pullback f.map (plain N D L) ⟶ pullback h.map L =>
      onH f (K := plain N D L) a k) hp).trans
      (homotopyPull (pullback h.map L) (plain N D L) f g W hw (radial N D L g h G') k)) _

end JointTopology.GysinTubeEquality
