import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiagonal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
import Mathlib.LinearAlgebra.Isomorphisms

namespace JointTopology.DDiagonal
open Diagonal SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.ProductData SmoothManifolds.FiniteRegularityData
open LinearMap hiding id
noncomputable section
set_option linter.style.haveILetI false
universe u v w
variable {m n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Manifold m a X} {B : Manifold n b Y} {T : Manifold k c Z}
  {P : Manifold (m+n) .euclidean (X × Y)}
  {Q : Manifold (k+k) .euclidean (Z × Z)}
  {R : Manifold k .euclidean (Set.diagonal Z)}

theorem products : productsType.{u,v} := by
  intro m n a b X Y _ _ A B ha hb
  obtain ⟨U,V,i,j,l,r,C,P,_,h,hp⟩ := exists_product_boundaryless A B ha hb
  exact ⟨P,⟨U,V,i,j,l,r,C,h⟩,hp⟩

private theorem fiber (A : Manifold m a X) (x : X) : Nonempty (Fiber A x) :=
  FiniteRegularity.fiberModel_exists ⊤ le_top _ A.smoothStructure.property.1 x

private theorem unique {f : X → Y} (hf : IsSmooth A B f) (x : X)
    (F : Fiber A x) (G : Fiber B (f x)) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∀ {L K}, HasDifferential A B f x F G L → HasDifferential A B f x F G K → L = K :=
  fun h j => (DCoordinates.differential A B f hf x).2 F G |>.unique h j

private theorem did (A : Manifold m a X) (x : X) (F : Fiber A x) :
    letI := F.group; letI := F.module
    HasDifferential A A id x F F LinearMap.id :=
  ⟨manifoldContDiff_of_le ⊤ 1 _ _ _ le_top
    (manifoldContDiff_id ⊤ _ A.smoothStructure.property.1) x,
    FiniteRegularity.coordinateDifferential_id ⊤ le_top _ A.smoothStructure.property.1 x F⟩

private theorem changeModel {U : Manifold m b X} (i : IsSmooth A U id)
    (j : IsSmooth U A id) (x : X) (F : Fiber A x) (G : Fiber U x) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∃ E : Tangent U x ≃ₗ[ℝ] Tangent A x, HasDifferential U A id x G F E.toLinearMap := by
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  obtain ⟨L,hL,_⟩ := (DCoordinates.differential A U id i x).2 F G
  obtain ⟨K,hK,_⟩ := (DCoordinates.differential U A id j x).2 G F
  have p := DCoordinates.chain A U A id id i j
  have q := DCoordinates.chain U A U id id j i
  have e := unique p.1 x F F (p.2 x F G F L K hL hK) (did A x F)
  have d := unique q.1 x G G (q.2 x G F G K L hK hL) (did U x G)
  exact ⟨LinearEquiv.ofLinearMap K L e d,hK⟩

theorem projections (p : Product A B P) : IsSmooth P A Prod.fst ∧ IsSmooth P B Prod.snd := by
  obtain ⟨U,V,_,j,_,r,C,h⟩ := p
  have t := DCoordinates.product.{u,v,0} U V C P h
  exact ⟨(DCoordinates.chain P U A _ id t.1 j).1,
    (DCoordinates.chain P V B _ id t.2.1 r).1⟩

theorem pair (p : Product A B P) {f : Z → X} {g : Z → Y}
    (hf : IsSmooth T A f) (hg : IsSmooth T B g) : IsSmooth T P (fun z => (f z,g z)) := by
  obtain ⟨U,V,i,_,l,_,C,h⟩ := p
  exact (DCoordinates.product.{u,v,w} U V C P h).2.2.2.1 T f g
    (DCoordinates.chain T A U f id hf i).1 (DCoordinates.chain T B V g id hg l).1

set_option maxHeartbeats 800000 in
theorem splitting (p : Product A B P) (x : X) (y : Y)
    (U : Fiber A x) (V : Fiber B y) (W : Fiber P (x,y)) :
    letI := U.group; letI := U.module; letI := V.group; letI := V.module
    letI := W.group; letI := W.module
    ∃ E : Tangent P (x,y) ≃ₗ[ℝ] Tangent A x × Tangent B y,
      HasDifferential P A Prod.fst (x,y) W U ((fst ℝ _ _).comp E.toLinearMap) ∧
      HasDifferential P B Prod.snd (x,y) W V ((snd ℝ _ _).comp E.toLinearMap) := by
  obtain ⟨S,D,i,j,l,r,C,h⟩ := p
  obtain ⟨F⟩ := fiber S x
  obtain ⟨G⟩ := fiber D y
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  letI := U.group; letI := U.module; letI := V.group; letI := V.module
  letI := W.group; letI := W.module
  obtain ⟨L,hL⟩ := changeModel i j x U F
  obtain ⟨K,hK⟩ := changeModel l r y V G
  have t := DCoordinates.product.{u,v,0} S D C P h
  obtain ⟨E,e,d⟩ := t.2.2.2.2 (x,y) F G W
  exact ⟨E.trans (L.prodCongr K),
    (DCoordinates.chain P S A _ id t.1 j).2 _ W F U _ _ e hL,
    (DCoordinates.chain P D B _ id t.2.1 r).2 _ W G V _ _ d hK⟩

private theorem transport (T : Manifold k .euclidean Z) (e : Z ≃ₜ X) :
    ∃ D : Manifold k .euclidean X, IsSmooth T D e ∧ IsSmooth D T e.symm := by
  letI := T.topologicalManifold.hausdorff
  letI := T.topologicalManifold.secondCountable
  let L := MapData.transportAtlas e T.smoothStructure.val
  have h := T.smoothStructure.property.1
  have hl := transportAtlas_isContDiffAtlas ⊤ _ e h
  let D : Manifold k .euclidean X :=
    ⟨⟨e.t2Space,e.symm.secondCountableTopology,L,hl.1⟩,⟨_,maximalExtension_isMaximal hl⟩⟩
  have he := T.smoothStructure.property.2 _ (maximalExtension_isMaximal h).1
    (subset_maximalExtension h)
  have t := transportAtlas_maps ⊤ _ e h
  have i := (manifoldContDiff_maximalExtension_iff ⊤ _ _ h hl e).mpr t.1
  have j := (manifoldContDiff_maximalExtension_iff ⊤ _ _ hl h e.symm).mpr t.2
  rw [he] at i j
  exact ⟨D,i,j⟩

private theorem onto {S : Manifold k a X} (x : X) (z : Z) (F : Fiber S x) (G : Fiber T z) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∀ L : Tangent S x →ₗ[ℝ] Tangent T z, Function.Injective L → Function.Surjective L := by
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  obtain ⟨d,hd,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨e,he,hz⟩ := T.smoothStructure.property.1.1 z
  let U := F.coordinates d hd hx
  let V := G.coordinates e he hz
  letI := FiniteDimensional.of_injective U.toLinearMap U.injective
  letI := FiniteDimensional.of_injective V.toLinearMap V.injective
  intro L h
  exact (injective_iff_surjective_of_finrank_eq_finrank
    (U.finrank_eq.trans V.finrank_eq.symm)).mp h

set_option maxHeartbeats 800000 in
private theorem diagonalDerivative (p : Product T T Q) (i : IsSmooth T R point)
    (j : IsSmooth R Q Subtype.val) (z : Z) (F : Fiber T z) (G : Fiber Q (z,z))
    (H : Fiber R (point z)) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module
    ∀ I, HasDifferential R Q Subtype.val (point z) H G I →
    Function.Injective I ∧
    ∃ E : Tangent Q (z,z) ≃ₗ[ℝ] Tangent T z × Tangent T z,
      HasDifferential Q T Prod.fst (z,z) G F ((fst ℝ _ _).comp E.toLinearMap) ∧
      HasDifferential Q T Prod.snd (z,z) G F ((snd ℝ _ _).comp E.toLinearMap) ∧
      ∀ v, v ∈ range I ↔ (E v).1 = (E v).2 := by
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module
  intro I hi
  obtain ⟨E,e,d⟩ := splitting p z z F F G
  obtain ⟨L,hL,_⟩ := (DCoordinates.differential T R point i z).2 F H
  have t := DCoordinates.chain T R Q point Subtype.val i j
  have l := t.2 z F H G L I hL hi
  have u := DCoordinates.chain T Q T _ Prod.fst t.1 (projections p).1
  have v := DCoordinates.chain T Q T _ Prod.snd t.1 (projections p).2
  have a := unique u.1 z F F (u.2 z F G F _ _ l e) (did T z F)
  have b := unique v.1 z F F (v.2 z F G F _ _ l d) (did T z F)
  have h (x : Tangent T z) : E (I (L x)) = (x,x) :=
    Prod.ext (DFunLike.congr_fun a x) (DFunLike.congr_fun b x)
  have inj : Function.Injective (fun x => I (L x)) := by
    intro x y he
    exact congrArg Prod.fst ((h x).symm.trans ((congrArg E he).trans (h y)))
  have sur := onto (S := T) (T := R) z (point z) F H L (fun _ _ he => inj (congrArg I he))
  refine ⟨?_,E,e,d,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    exact fun he => congrArg L (inj he)
  · intro w
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := sur x
      rw [h]
    · intro he
      exact ⟨L (E w).1,E.injective ((h _).trans (Prod.ext rfl he))⟩

private def homeo (Z : Type w) [TopologicalSpace Z] : Z ≃ₜ Set.diagonal Z where
  toFun := point
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property)
  continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

theorem embedded : embeddedType.{w} := by
  intro k c Z _ T ht
  letI := T.topologicalManifold.hausdorff
  refine ⟨isClosed_diagonal,?_⟩
  intro Q p
  obtain ⟨S,u,v⟩ := exists_boundaryless_euclidean_smoothManifold T ht
  obtain ⟨R,i,j⟩ := transport S (homeo Z)
  have hi : IsSmooth T R point := (DCoordinates.chain T S R id _ u i).1
  have hj : IsSmooth R T (fun x => x.val.1) := (DCoordinates.chain R S T _ id j v).1
  have he : (fun x : Set.diagonal Z => (x.val.1,x.val.1)) = Subtype.val :=
    funext fun x => Prod.ext rfl x.property
  have hv := pair p hj hj
  rw [he] at hv
  refine ⟨R,intrinsicBoundary_euclidean R,⟨hv,Subtype.val_injective,?_,
    Topology.IsEmbedding.subtypeVal.toHomeomorph,fun _ => rfl⟩,hi⟩
  rintro ⟨⟨z,t⟩,h⟩
  change z = t at h
  subst t
  obtain ⟨F⟩ := fiber T z
  obtain ⟨G⟩ := fiber Q (z,z)
  obtain ⟨H⟩ := fiber R (point z)
  obtain ⟨I,hI,_⟩ := (DCoordinates.differential R Q Subtype.val hv (point z)).2 H G
  exact ⟨hI.1,H,G,I,hI.2,(diagonalDerivative p hi hv z F G H I hI).1⟩

private theorem quotient {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (E : V ≃ₗ[ℝ] W × W) (S : Submodule ℝ V)
    (h : ∀ v, v ∈ S ↔ (E v).1 = (E v).2) :
    ∃ D : (V ⧸ S) ≃ₗ[ℝ] W, ∀ v, D (S.mkQ v) = (E v).1 - (E v).2 := by
  let L := (fst ℝ W W - snd ℝ W W).comp E.toLinearMap
  have hs : Function.Surjective L := by
    intro w
    refine ⟨E.symm (w,0),?_⟩
    change (E (E.symm (w,0))).1 - (E (E.symm (w,0))).2 = w
    rw [E.apply_symm_apply,sub_zero]
  have hk : S = ker L := by
    ext v
    rw [h,mem_ker]
    exact sub_eq_zero.symm
  subst S
  exact ⟨L.quotKerEquivOfSurjective hs,fun _ => rfl⟩

theorem normal : normalType.{w} := by
  intro k c Z _ T Q R p s z F G H
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module
  intro I hi
  obtain ⟨_,E,e,d,h⟩ := diagonalDerivative p s.2.2 s.2.1.1 z F G H I hi
  exact ⟨E,e,d,quotient E _ h⟩

private theorem atMatch (q : Product T T Q) (s : Structure T Q R)
    (z t : Z) (h : z = t) (F : Fiber T z) (G : Fiber Q (z,t))
    (H : Fiber R ⟨(z,t),h⟩) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module
    letI := (move T h F).group; letI := (move T h F).module
    ∀ I, HasDifferential R Q Subtype.val ⟨(z,t),h⟩ H G I →
      ∃ L K, HasDifferential Q T Prod.fst (z,t) G F L ∧
        HasDifferential Q T Prod.snd (z,t) G (move T h F) K ∧
        ∃ D : (Tangent Q (z,t) ⧸ range I) ≃ₗ[ℝ] Tangent T z,
          ∀ v, D ((range I).mkQ v) = L v - back T h F (K v) := by
  subst t
  intro I hi
  obtain ⟨E,e,d,D,r⟩ := normal T Q R q s z F G H I hi
  exact ⟨_,_,e,d,D,r⟩

private theorem difference {U V W J N : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup J] [Module ℝ J]
    [AddCommGroup N] [Module ℝ N]
    (E : J ≃ₗ[ℝ] U × V) (D : N ≃ₗ[ℝ] W) (A : U →ₗ[ℝ] W) (B : V →ₗ[ℝ] W)
    (L : J →ₗ[ℝ] N) (h : ∀ v, D (L v) = A (E v).1 - B (E v).2) :
    Function.Surjective L ↔ range A ⊔ range B = ⊤ := by
  constructor
  · intro hl
    apply top_unique
    intro w _
    obtain ⟨n,rfl⟩ := D.surjective w
    obtain ⟨v,rfl⟩ := hl n
    rw [h,sub_eq_add_neg]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,rfl⟩,_,⟨-(E v).2,map_neg B _⟩,rfl⟩
  · intro hs n
    have hn : D n ∈ range A ⊔ range B := by rw [hs]; trivial
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,he⟩ := Submodule.mem_sup.mp hn
    refine ⟨E.symm (u,-v), D.injective ?_⟩
    rw [h,E.apply_symm_apply]
    simpa using he

set_option maxHeartbeats 1200000 in
private theorem criterion (p : Product A B P) (q : Product T T Q) (s : Structure T Q R)
    (f : X → Z) (g : Y → Z) (hf : IsSmooth A T f) (hg : IsSmooth B T g)
    (hm : IsSmooth P Q (Prod.map f g)) (x : X) (y : Y) (h : f x = g y)
    (U : Fiber A x) (V : Fiber B y) (F : Fiber T (f x))
    (W : Fiber P (x,y)) (G : Fiber Q (f x,g y)) (H : Fiber R ⟨(f x,g y),h⟩) :
    letI := U.group; letI := U.module; letI := V.group; letI := V.module
    letI := F.group; letI := F.module
    letI := (move T h F).group; letI := (move T h F).module
    letI := W.group; letI := W.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module
    ∀ L K M I, HasDifferential A T f x U F L → HasDifferential B T g y V (move T h F) K →
      HasDifferential P Q (Prod.map f g) (x,y) W G M →
      HasDifferential R Q Subtype.val ⟨(f x,g y),h⟩ H G I →
      (Function.Surjective ((range I).mkQ.comp M) ↔
        range L ⊔ range ((back T h F).toLinearMap.comp K) = ⊤) := by
  letI := U.group; letI := U.module; letI := V.group; letI := V.module
  letI := F.group; letI := F.module
  letI := (move T h F).group; letI := (move T h F).module
  letI := W.group; letI := W.module; letI := G.group; letI := G.module
  letI := H.group; letI := H.module
  intro L K M I hl hk hd hi
  obtain ⟨E,e,d⟩ := splitting p x y U V W
  obtain ⟨J,N,j,n,D,r⟩ := atMatch q s _ _ h F G H I hi
  have a := DCoordinates.chain P Q T _ Prod.fst hm (projections q).1
  have b := DCoordinates.chain P Q T _ Prod.snd hm (projections q).2
  have c := DCoordinates.chain P A T Prod.fst f (projections p).1 hf
  have l := DCoordinates.chain P B T Prod.snd g (projections p).2 hg
  have h₁ := unique a.1 (x,y) W F (a.2 _ W G F M J hd j) (c.2 _ W U F _ L e hl)
  have h₂ := unique b.1 (x,y) W (move T h F) (b.2 _ W G _ M N hd n) (l.2 _ W V _ _ K d hk)
  apply difference E D
  intro v
  exact (r (M v)).trans (congrArg₂ (· - ·) (DFunLike.congr_fun h₁ v)
    (congrArg (back T h F) (DFunLike.congr_fun h₂ v)))

set_option maxHeartbeats 1000000 in
theorem test : testType.{u,v,w} := by
  intro m n k a b c X Y Z _ _ _ A B T P Q R p q s f g hf hg
  have hm : IsSmooth P Q (Prod.map f g) :=
    pair q (DCoordinates.chain P A T Prod.fst f (projections p).1 hf).1
      (DCoordinates.chain P B T Prod.snd g (projections p).2 hg).1
  have atPair (x : X) (y : Y) :
      IsTransverseAt P Q R (Prod.map f g) (x,y) ↔ SumAt A B T f g x y := by
    constructor
    · intro ht h
      obtain ⟨W,G,H,M,I,hd,hi,hs⟩ := ht h
      obtain ⟨U⟩ := fiber A x
      obtain ⟨V⟩ := fiber B y
      obtain ⟨F⟩ := fiber T (f x)
      obtain ⟨L,hl,_⟩ := (DCoordinates.differential A T f hf x).2 U F
      obtain ⟨K,hk,_⟩ := (DCoordinates.differential B T g hg y).2 V (move T h F)
      exact ⟨U,V,F,L,K,hl,hk,(criterion p q s f g hf hg hm x y h U V F W G H
        L K M I hl hk hd hi).mp hs⟩
    · intro ht h
      change f x = g y at h
      obtain ⟨U,V,F,L,K,hl,hk,hs⟩ := ht h
      obtain ⟨W⟩ := fiber P (x,y)
      obtain ⟨G⟩ := fiber Q (f x,g y)
      obtain ⟨H⟩ := fiber R ⟨(f x,g y),h⟩
      obtain ⟨M,hd,_⟩ := (DCoordinates.differential P Q _ hm (x,y)).2 W G
      obtain ⟨I,hi,_⟩ := (DCoordinates.differential R Q _ s.2.1.1 ⟨(f x,g y),h⟩).2 H G
      exact ⟨W,G,H,M,I,hd,hi,(criterion p q s f g hf hg hm x y h U V F W G H
        L K M I hl hk hd hi).mpr hs⟩
  exact ⟨hm,atPair,fun ht x y => (atPair x y).mp (ht (x,y)),
    fun ht z => (atPair z.1 z.2).mpr (ht z.1 z.2)⟩

end
end JointTopology.DDiagonal
