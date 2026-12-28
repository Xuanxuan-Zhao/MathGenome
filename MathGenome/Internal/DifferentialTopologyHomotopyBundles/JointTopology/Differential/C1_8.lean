import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiagonal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Transverse

namespace JointTopology.FiberProduct
open Diagonal SmoothManifolds SmoothManifolds.ModelData LinearMap
noncomputable section
set_option linter.style.haveILetI false
universe u v
variable {m n k : ℕ} {a b c : ModelKind} {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem dimension (A : Manifold m a X) (x : X) (F : Fiber A x) :
    letI := F.group; letI := F.module
    FiniteDimensional ℝ (Tangent A x) ∧ Module.finrank ℝ (Tangent A x) = m := by
  letI := F.group; letI := F.module
  obtain ⟨d,hd,hx⟩ := A.smoothStructure.property.1.1 x
  let E := F.coordinates d hd hx
  exact ⟨FiniteDimensional.of_injective E.toLinearMap E.injective,
    E.finrank_eq.trans (by simp [ModelData.Euclidean])⟩

private theorem equalDifferentials (A : Manifold m a X) (T : Manifold k c Z)
    (f g : X → Z) (hf : IsSmooth A T f) (e : f = g) (x : X) (h : f x = g x)
    (U : Fiber A x) (F : Fiber T (f x)) :
    letI := U.group; letI := U.module; letI := F.group; letI := F.module
    letI := (move T h F).group; letI := (move T h F).module
    ∀ L K, HasDifferential A T f x U F L → HasDifferential A T g x U (move T h F) K →
      ∀ t, L t = back T h F (K t) := by
  subst g
  intro L K hl hk t
  exact DFunLike.congr_fun (((DCoordinates.differential A T f hf x).2 U F).unique hl hk) t

private theorem imageCriterion {U V W H : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (L : U →ₗ[ℝ] W) (K : V →ₗ[ℝ] W) (J : H →ₗ[ℝ] U × V)
    (hs : range L ⊔ range K = ⊤) (hi : Function.Injective J)
    (hd : Module.finrank ℝ H = Module.finrank ℝ U + Module.finrank ℝ V - Module.finrank ℝ W)
    (he : ∀ t, L (J t).1 = K (J t).2) :
    ∀ v w, (v,w) ∈ range J ↔ L v = K w := by
  let D := L.comp (fst ℝ U V) - K.comp (snd ℝ U V)
  have sur : Function.Surjective D := by
    intro z
    have hz : z ∈ range L ⊔ range K := by rw [hs]; trivial
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,h⟩ := Submodule.mem_sup.mp hz
    refine ⟨(x,-y),?_⟩
    change L x - K (-y) = z
    simpa using h
  have eq : range J = ker D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨t,rfl⟩
      exact mem_ker.mpr (sub_eq_zero.mpr (he t))
    · have h := D.finrank_range_add_finrank_ker
      rw [range_eq_top.mpr sur, finrank_top, Module.finrank_prod] at h
      rw [finrank_range_of_inj hi, hd]
      omega
  intro v w
  rw [eq,mem_ker]
  exact sub_eq_zero

set_option maxHeartbeats 1200000 in
private theorem tangent (A : Manifold m a X) (B : Manifold n b Y) (T : Manifold k c Z)
    (f : X → Z) (g : Y → Z) (P : Manifold (m+n) .euclidean (X × Y))
    (S : Manifold (m+n-k) .euclidean (locus f g))
    (hf : IsSmooth A T f) (hg : IsSmooth B T g) (hs : ∀ x y, SumAt A B T f g x y)
    (p : Product A B P) (i : IsSmoothEmbedding S P Subtype.val) :
    tangentFormula A B T f g P S := by
  intro x y h
  let z : locus f g := ⟨(x,y),h⟩
  obtain ⟨U,V,F,L,K,hl,hk,hr⟩ := hs x y h
  obtain ⟨hi,H,W,I,di,inj⟩ := i.2.2.1 z
  letI := U.group; letI := U.module; letI := V.group; letI := V.module
  letI := F.group; letI := F.module
  letI := (move T h F).group; letI := (move T h F).module
  letI := W.group; letI := W.module; letI := H.group; letI := H.module
  obtain ⟨E,e,d⟩ := DDiagonal.splitting p x y U V W
  refine ⟨U,V,F,W,H,E,L,K,I,e,d,hl,hk,⟨hi,di⟩,inj,?_⟩
  letI := (dimension A x U).1
  letI := (dimension B y V).1
  apply imageCriterion L ((back T h F).toLinearMap.comp K) (E.toLinearMap.comp I) hr
    (E.injective.comp inj)
  · rw [(dimension S z H).2,(dimension A x U).2,(dimension B y V).2,
      (dimension T (f x) F).2]
  · have a₁ := DCoordinates.chain S P A Subtype.val Prod.fst i.1 (DDiagonal.projections p).1
    have a₂ := DCoordinates.chain S P B Subtype.val Prod.snd i.1 (DDiagonal.projections p).2
    have b₁ := DCoordinates.chain S A T _ f a₁.1 hf
    have b₂ := DCoordinates.chain S B T _ g a₂.1 hg
    exact equalDifferentials S T _ (g ∘ Prod.snd ∘ Subtype.val) b₁.1
      (funext fun q => q.property) z h H F _ _
      (b₁.2 z H U F _ L (a₁.2 z H W U I _ ⟨hi,di⟩ e) hl)
      (b₂.2 z H V (move T h F) _ K (a₂.2 z H W V I _ ⟨hi,di⟩ d) hk)

set_option maxHeartbeats 1200000 in
/-- TOP02-1.8. Transverse fiber products of boundaryless manifolds. -/
theorem transverse : theoremType.{u,v} := by
  intro m n k a b c X Y Z _ _ _ A B T f g ha hb ht hf hg hs
  obtain ⟨P,p,hp⟩ := DDiagonal.products A B ha hb
  obtain ⟨Q,q,hq⟩ := DDiagonal.products T T ht ht
  obtain ⟨closed,diag⟩ := DDiagonal.embedded T ht
  obtain ⟨R,r⟩ := diag Q q
  obtain ⟨hm,_,test⟩ := DDiagonal.test A B T P Q R p q r f g hf hg
  have bd : IsBoundaryTransverse P Q R (Prod.map f g) := by
    intro x hx
    rw [hp] at hx
    exact False.elim hx
  have pre := Transverse.preimage P Q R (Prod.map f g)
    hq r.1 r.2.1 hm (test.mpr hs) bd
  have hk : k+k-k = k := by omega
  rw [hk] at pre
  obtain ⟨_,_,S,i,_,dim,_⟩ := pre
  refine ⟨closed.preimage (f := Prod.map f g) (continuous_iff_continuousAt.mpr (fun x => (hm x).1)),
    fun h => (dim h).2.2, P,S,p,intrinsicBoundary_euclidean S,i,
    tangent A B T f g P S hf hg hs p i,
    (DCoordinates.chain S P A _ Prod.fst i.1 (DDiagonal.projections p).1).1,
    (DCoordinates.chain S P B _ Prod.snd i.1 (DDiagonal.projections p).2).1,?_⟩
  intro d e D _ C u v hu hv eq
  let l : D → locus f g := fun t => ⟨(u t,v t),eq t⟩
  refine ⟨l,⟨(DTransversality.corestrict C P S l i).mpr (DDiagonal.pair p hu hv),
    fun _ => rfl,fun _ => rfl⟩,?_⟩
  rintro j ⟨_,h₁,h₂⟩
  exact funext fun t => Subtype.ext (Prod.ext (h₁ t) (h₂ t))

end
end JointTopology.FiberProduct
