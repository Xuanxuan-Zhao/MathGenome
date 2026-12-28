import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DEndpointCount
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCount
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DIntervalOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DIntervalBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.BoundaryClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

noncomputable section
namespace JointTopology.Endpoint
open SmoothManifolds ModelData TangentData DetData CountData
open scoped SmoothManifolds.BoundaryConeData
open P202Specs.SingularChains P202.SingularChains
universe u
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem geometry : geometryType.{u} := by
  intro r n k b c X Y _ _ Q T s R F hX dim hs hT hR he hf ht hb
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hf x).1
  refine ⟨(hs.preimage hc).isCompact, ?_⟩
  obtain ⟨_,_,P,hP,hB,_⟩ := Transverse.preimage Q T R F hT hR he hf ht hb
  have hd : 1 + r - (n-k) = 1 := by omega
  have out : ∃ V : Manifold (1+r-(n-k)) .halfSpace (F ⁻¹' s),
      IsSmoothEmbedding V Q Subtype.val ∧ JointTopology.boundary V = Subtype.val ⁻¹' JointTopology.boundary Q := ⟨P,hP,hB⟩
  rw [hd] at out
  exact out

theorem Bounds.sum_zero {K : Type} [CommRing K] {W : Type u} [TopologicalSpace W]
    {B : Set W} [Fintype B] {w : B → K} (h : Bounds K B w) : ∑ p, w p = 0 := by
  obtain ⟨_,_,z,hz,_⟩ := h
  have e := LinearMap.congr_fun (augmentationLinear_boundary K K (TopCat.of W)) z
  have he := congrArg (augmentationLinear K K (TopCat.of W)) hz
  rw [map_sum] at he
  have e := he.symm.trans e
  simpa only [augmentationLinear_single, LinearMap.zero_apply] using e

section
variable {X Y : Type u} {s : Set Y} {F : unitInterval × X → Y} {f g : X → Y}
  {B : Set ↥(F ⁻¹' s)}

theorem splitBoundary
    (hb : ∀ p : F ⁻¹' s, p ∈ B ↔ p.val.1 = 0 ∨ p.val.1 = 1)
    (h0 : ∀ x, F (0,x) = f x) (h1 : ∀ x, F (1,x) = g x) :
    ∃ e : (↥(f ⁻¹' s) ⊕ ↥(g ⁻¹' s)) ≃ B,
      (∀ x, (e (.inl x)).val.val = (0,x.val)) ∧
      (∀ x, (e (.inr x)).val.val = (1,x.val)) := by
  let i : ↥(f ⁻¹' s) → B := fun x =>
    ⟨⟨(0,x.val), show F (0,x.val) ∈ s by rw [h0]; exact x.property⟩, (hb _).mpr (.inl rfl)⟩
  let j : ↥(g ⁻¹' s) → B := fun x =>
    ⟨⟨(1,x.val), show F (1,x.val) ∈ s by rw [h1]; exact x.property⟩, (hb _).mpr (.inr rfl)⟩
  have bij : Function.Bijective (Sum.elim i j) := by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p : B => p.val.val.2) h))
      · exact (zero_ne_one (α := unitInterval) (congrArg (fun p : B => p.val.val.1) h)).elim
      · exact (one_ne_zero (α := unitInterval) (congrArg (fun p : B => p.val.val.1) h)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun p : B => p.val.val.2) h))
    · rintro ⟨⟨⟨t,x⟩,hx⟩,hp⟩
      change F (t,x) ∈ s at hx
      have ht : t = 0 ∨ t = 1 := (hb _).mp hp
      rcases ht with rfl|rfl
      · rw [h0] at hx
        exact ⟨.inl ⟨x,hx⟩,rfl⟩
      · rw [h1] at hx
        exact ⟨.inr ⟨x,hx⟩,rfl⟩
  exact ⟨Equiv.ofBijective _ bij, fun _ => rfl, fun _ => rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y]
  {r n k : ℕ} {a b c : ModelKind} {A : Manifold r a X}
  {T : Manifold n b Y} {R : Manifold k c s}

theorem parity [Fintype B]
    (h : HasFiniteTransversePreimageValue A T R f)
    (l : HasFiniteTransversePreimageValue A T R g)
    (e : (↥(f ⁻¹' s) ⊕ ↥(g ⁻¹' s)) ≃ B) :
    (Fintype.card B : ZMod 2) = modTwoCountValue A T R g l + modTwoCountValue A T R f h := by
  let := h.2.2.2.2.fintype
  let := l.2.2.2.2.fintype
  unfold modTwoCountValue
  rw [← Fintype.card_congr e, Fintype.card_sum, Nat.cast_add, add_comm,
    Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard,
    Set.ncard_eq_toFinset_card _ l.2.2.2.2, Set.ncard_eq_toFinset_card _ h.2.2.2.2]

theorem signed [Fintype B]
    (h : HasFiniteTransversePreimageValue A T R f)
    (l : HasFiniteTransversePreimageValue A T R g)
    (e : (↥(f ⁻¹' s) ⊕ ↥(g ⁻¹' s)) ≃ B)
    (o : SmoothOrientation A)
    {D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val}
    (ν : Coorientation R T Subtype.val D) (w : B → ℤ)
    (h0 : ∀ x, w (e (.inl x)) = -((-1 : ℤ)^r * normalSignValue A T R o ν f h.1 x))
    (h1 : ∀ x, w (e (.inr x)) = (-1 : ℤ)^r * normalSignValue A T R o ν g l.1 x) :
    (∑ p, w p) = (-1 : ℤ)^r * (signedCountValue A T R o ν g l -
      signedCountValue A T R o ν f h) := by
  let := h.2.2.2.2.fintype
  let := l.2.2.2.2.fintype
  rw [← Equiv.sum_comp e w, Fintype.sum_sum_type]
  simp only [h0,h1, Finset.sum_neg_distrib, ← Finset.mul_sum, signedCountValue]
  ring
end


section Relative
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
  P202Specs.LocalOrientation P202Specs.ChainLES
open P202.RelativeFundamentalClass P202.RelativeFundamentalClass.PrismLift
variable {K : Type} [CommRing K] {W : Type u} [TopologicalSpace W]

theorem relLift (P : Pair.{u}) (g : relativeHomology K K P 1) :
    ∃ (p : (ordinaryComplex K K P.space).X 1)
      (hp : (ordinary K K P).d 1 0 ((projection (ordinaryFunctor K K) P).f 1 p) = 0),
      cycleClass (ordinary K K P) 0 (by simp) ((projection (ordinaryFunctor K K) P).f 1 p) hp = g := by
  obtain ⟨z,hz,he⟩ := exists_chain_representative P 1 g
  obtain ⟨p,hp⟩ := (ModuleCat.epi_iff_surjective
    ((projection (ordinaryFunctor K K) P).f (1 : ℤ))).mp inferInstance
      (P202Specs.RelativeFundamentalClass.PrismLift.quotientChain K P 1 z)
  have ex : ∃ h : (ordinary K K P).d 1 ((ComplexShape.down ℤ).next 1)
      ((projection (ordinaryFunctor K K) P).f 1 p) = 0,
      cycleClass (ordinary K K P) _ rfl ((projection (ordinaryFunctor K K) P).f 1 p) h = g :=
    ⟨by rw [hp]; exact hz, (cycleClass_congr _ rfl _ _ _ hz hp).trans he⟩
  refine ⟨p, ?_⟩
  suffices ∀ j (hj : (ComplexShape.down ℤ).next 1 = j), ∃ h : (ordinary K K P).d 1 j
      ((projection (ordinaryFunctor K K) P).f 1 p) = 0,
      cycleClass (ordinary K K P) j hj ((projection (ordinaryFunctor K K) P).f 1 p) h = g from this 0 (by simp)
  rintro _ rfl
  exact ex

theorem liftBoundary (P : Pair.{u})
    (h : DegreewiseShortExact (P202Specs.RelativeSingularChains.sequence (ordinaryFunctor K K) P))
    (p : (ordinaryComplex K K P.space).X 1)
    (hp : (ordinary K K P).d 1 0 ((projection (ordinaryFunctor K K) P).f 1 p) = 0) :
    ∃ (b : (ordinaryComplex K K P.sub).X 0)
      (hb : (ordinaryComplex K K P.sub).d 0 ((ComplexShape.down ℤ).next 0) b = 0),
      (inclusion (ordinaryFunctor K K) P).f 0 b = (ordinaryComplex K K P.space).d 1 0 p ∧
      connecting h 1 0 (by simp)
        (cycleClass (ordinary K K P) 0 (by simp) ((projection (ordinaryFunctor K K) P).f 1 p) hp) =
        cycleClass (ordinaryComplex K K P.sub) ((ComplexShape.down ℤ).next 0) rfl b hb := by
  let S := P202Specs.RelativeSingularChains.sequence (ordinaryFunctor K K) P
  have hg : S.g.f 0 (S.X₂.d 1 0 p) = 0 := by
    have e := congrArg (fun f => f p) (S.g.comm 1 0)
    exact e.symm.trans hp
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp (h 0).exact _ hg
  have hc := (HomologicalComplex.shortExact_of_degreewise_shortExact S h).d_eq_zero_of_f_eq_d_apply
    1 0 p b hb ((ComplexShape.down ℤ).next 0)
  exact ⟨b,hc,hb,P202.ChainLES.lift_formula S h 1 0 (by simp) _ hp p rfl b hb hc⟩

theorem zeroSimplex (σ : Simplex (TopCat.of W) 0) :
    ∃ x : W, σ = vertex W x := by
  refine ⟨simplexEquiv _ _ σ (Convexity.StdSimplex.single 0), ?_⟩
  apply (simplexEquiv _ _).injective
  rw [vertex, Equiv.apply_symm_apply]
  ext t
  rw [P202.ShuffleBoundary.simplex_zero_unique t]
  rfl

def chain0 (X : TopCat.{u}) (b : (ordinaryComplex K K X).X 0) :
    P202Specs.SingularChains.Chains K X 0 := (ordinaryNonnegativeIso K K X 0).hom b

theorem nonzeroLocal [Nontrivial K] (x : W)
    (b : (ordinaryComplex K K (TopCat.of W)).X 0)
    (hb : (ordinaryComplex K K (TopCat.of W)).d 0 ((ComplexShape.down ℤ).next 0) b = 0)
    (h : IsGenerator K (absoluteLocalValues K 0
      (cycleClass (ordinaryComplex K K (TopCat.of W)) ((ComplexShape.down ℤ).next 0) rfl b hb) x)) :
    chain0 (TopCat.of W) b (vertex W x) ≠ 0 := by
  intro hz
  let P := localPair W x
  have hq : (projection (chainFunctor K K) P).f 0
      ((ordinaryNonnegativeIso K K P.space 0).hom b) = 0 := by
    apply (projection_eq_zero_iff_support P 0 _).mpr
    intro σ hσ t
    obtain ⟨y,rfl⟩ := zeroSimplex (W := W) σ
    change simplexEquiv (TopCat.of W) 0 (vertex W y) t ≠ x
    rw [vertex, Equiv.apply_symm_apply]
    change y ≠ x
    rintro rfl
    exact Finsupp.mem_support_iff.mp hσ hz
  have hp : (projection (ordinaryFunctor K K) P).f 0 b = 0 := by
    apply (ModuleCat.mono_iff_injective (ordinaryDegreeIso K K P 0).hom).mp inferInstance
    rw [map_zero]
    exact (congrArg (fun f => f b) (P202.RelativeSingularChains.ordinary_degree K K P 0)).trans hq
  rw [CollarLocalization.absoluteLocalValues_eq_projection] at h
  have em := cycleClass_map (projection (ordinaryFunctor K K) P) rfl b hb
  have h' : IsGenerator K _ := em ▸ (show IsGenerator K ((homologyMap
    (projection (ordinaryFunctor K K) P) 0) (cycleClass (ordinaryComplex K K P.space) _ rfl b hb)) from h)
  have hzero : ∀ (z : (ordinary K K P).X 0) (hz : (ordinary K K P).d 0 ((ComplexShape.down ℤ).next 0) z = 0),
      z = 0 → cycleClass (ordinary K K P) ((ComplexShape.down ℤ).next 0) rfl z hz = 0 := by
    rintro _ h' rfl
    let C := ordinary K K P
    have hz : C.cyclesMk (i := 0) 0 ((ComplexShape.down ℤ).next 0) rfl h' = 0 := by
      apply (ModuleCat.mono_iff_injective (C.iCycles 0)).mp inferInstance
      change (forget₂ (ModuleCat K) Ab).map (C.iCycles 0) _ = (forget₂ (ModuleCat K) Ab).map (C.iCycles 0) _
      rw [i_cyclesMk, map_zero]
    unfold cycleClass
    rw [hz, map_zero]
  have e := hzero _ (by rw [hp, map_zero]) hp
  apply zero_ne_one (α := K)
  apply h'.1
  change (0 : K) • (_ : (ordinary K K P).homology 0) = (1 : K) • _
  rw [zero_smul, one_smul]
  exact e.symm

theorem vertexExpansion [Fintype W] (z : P202Specs.SingularChains.Chains K (TopCat.of W) 0) :
    z = ∑ x : W, Finsupp.single (vertex W x) (z (vertex W x)) := by
  classical
  have hi : Function.Injective (vertex W) := by
    intro x y h
    have e := congrArg (fun s => simplexEquiv (TopCat.of W) 0 s (Convexity.StdSimplex.single 0)) h
    simpa [vertex] using e
  ext σ
  obtain ⟨x,rfl⟩ := zeroSimplex σ
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hn
    exact Finsupp.single_eq_of_ne (hi.ne hn.symm)
  · simp

theorem boundaryExpansion (B : Set W) [Fintype B]
    (p : (ordinaryComplex K K (TopCat.of W)).X 1)
    (b : (ordinaryComplex K K (TopCat.of B)).X 0)
    (e : (inclusion (ordinaryFunctor K K) (boundaryPair W B)).f 0 b =
      (ordinaryComplex K K (TopCat.of W)).d 1 0 p) :
    P202Specs.SingularChains.boundary K K (TopCat.of W) 0
      ((ordinaryNonnegativeIso K K (TopCat.of W) 1).hom p) =
      ∑ x : B, Finsupp.single (vertex W x.val) (chain0 (TopCat.of B) b (vertex B x)) := by
  let P := boundaryPair W B
  have hd := P202.SingularChains.ordinary_boundary K K P.space 0
  have ei : (ordinaryNonnegativeIso K K P.space 1).inv
      ((ordinaryNonnegativeIso K K P.space 1).hom p) = p := by simp
  have ed := congrArg (fun f => f ((ordinaryNonnegativeIso K K P.space 1).hom p)) hd
  change (ordinaryNonnegativeIso K K P.space 0).hom ((ordinaryComplex K K P.space).d 1 0
    ((ordinaryNonnegativeIso K K P.space 1).inv _)) = _ at ed
  rw [ei] at ed
  refine ed.symm.trans ((congrArg (ordinaryNonnegativeIso K K (TopCat.of W) 0).hom e.symm).trans ?_)
  refine (congrArg (fun f => f b) (ordinary_inclusion_degree K K P 0)).trans ?_
  change ((chainMap K K P.inclusion).f 0).hom (chain0 (TopCat.of B) b) = _
  conv_lhs => rw [vertexExpansion (chain0 (TopCat.of B) b)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [P202.SingularChains.chainMap_single]
  congr 1

theorem fundamentalWeights [Nontrivial K] (B : Set W) [Fintype B]
    (A : P202Specs.LocalOrientation.Manifold 1 (Interior B)) (o : P202Specs.LocalOrientation.Orientation K A)
    (h : DegreewiseShortExact (P202Specs.RelativeSingularChains.sequence
      (ordinaryFunctor K K) (boundaryPair W B)))
    (hg : HasInteriorValues K B 1 o.val (fundamentalClass K B 1 o.val))
    (ho : ∀ x, IsGenerator K (connectingLocalValues K B h 0
      (fundamentalClass K B 1 o.val) x)) :
    ∃ w : B → K, Bounds K B w ∧ ∀ x, w x ≠ 0 := by
  let P := boundaryPair W B
  obtain ⟨p,hp,ep⟩ := relLift P (fundamentalClass K B 1 o.val)
  obtain ⟨b,hb,eb,ec⟩ := liftBoundary P h p hp
  refine ⟨fun x => chain0 (TopCat.of B) b (vertex B x), ?_, ?_⟩
  · let z := (ordinaryNonnegativeIso K K P.space 1).hom p
    refine ⟨A,o,z,boundaryExpansion B p b eb,?_⟩
    have eq : (ordinaryNonnegativeIso K K P.space 1).inv z = p := by simp [z]
    dsimp only
    rw [eq]
    refine ⟨hp, ?_⟩
    rw [← ep] at hg
    exact hg
  · intro x
    apply nonzeroLocal x b hb
    have hh := ho x
    unfold connectingLocalValues at hh
    rw [CollarLocalization.boundaryHomSucc_eq_connecting, ← ep] at hh
    exact (congrArg (fun y => IsGenerator K (absoluteLocalValues K 0 y x)) ec).mp hh

theorem modTwoBounds (P : JointTopology.Manifold 1 .halfSpace W)
    [Fintype (JointTopology.boundary P)] (hc : IsCompact (Set.univ : Set W)) :
    Bounds (ZMod 2) (JointTopology.boundary P) (fun _ => 1) := by
  let B := JointTopology.boundary P
  let := P.topologicalManifold.hausdorff
  obtain ⟨hB,⟨A⟩,⟨T,_⟩,⟨c,_⟩,_⟩ := BoundaryClass.geometry 1 W P
  obtain ⟨o,ho,_⟩ := (BoundaryClass.canonical 1 _ A).2
  let u : P202Specs.LocalOrientation.Orientation (ZMod 2) A := ⟨o,ho⟩
  let AB := forgetSmooth T
  let h := P202.RelativeSingularChains.sequence_shortExact
    (ordinaryFunctor (ZMod 2) (ZMod 2)) (boundaryPair W B)
  have hg := (BoundaryClass.positive (ZMod 2) 0 W B hB (BoundarySpec.underlying c) A AB u hc).1
  have hg' := BoundaryGenerator.connectingLocalValues_isOrientation (ZMod 2)
    (BoundarySpec.underlying c) hB 0 A u AB h _ hg
  obtain ⟨w,hw,hn⟩ := fundamentalWeights B A u h hg hg'.1
  have he : w = fun _ => 1 := by
    funext x
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) (w x) (hn x)
  exact he ▸ hw
end Relative

theorem endpointParity :
  ∀ {r n k : ℕ} {a b c : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (A : JointTopology.Manifold r a X)
    (Q : JointTopology.Manifold (1+r) .halfSpace (unitInterval × X))
    (T : JointTopology.Manifold n b Y) {s : Set Y} (R : JointTopology.Manifold k c s)
    (F : unitInterval × X → Y) (f g : X → Y)
    (h : HasFiniteTransversePreimageValue A T R f)
    (l : HasFiniteTransversePreimageValue A T R g),
    IsClosedManifold A → Cylinder A Q → IsClosed s → IsBoundaryless T → IsBoundaryless R →
    IsSmooth Q T F → IsTransverse Q T R F → IsBoundaryTransverse Q T R F →
    (∃ δ : ℝ, 0 < δ ∧ ∀ t : unitInterval, ∀ x,
      (t.val < δ → F (t,x) = f x) ∧ (1-δ < t.val → F (t,x) = g x)) →
    IsCompact (F ⁻¹' s) ∧ ∃ P : JointTopology.Manifold 1 .halfSpace (F ⁻¹' s),
      IsSmoothEmbedding P Q Subtype.val ∧
      JointTopology.boundary P = Subtype.val ⁻¹' JointTopology.boundary Q ∧
      ∃ _fin : Fintype (JointTopology.boundary P),
      let B := JointTopology.boundary P
      Bounds (ZMod 2) B (fun _ => 1) ∧
      (Fintype.card B : ZMod 2) = modTwoCountValue A T R g l + modTwoCountValue A T R f h ∧
      (Fintype.card B : ZMod 2) = 0 ∧
      ∃ e : (↥(f ⁻¹' s) ⊕ ↥(g ⁻¹' s)) ≃ B,
        (∀ x, (e (.inl x)).val.val = (0,x.val)) ∧
        (∀ x, (e (.inr x)).val.val = (1,x.val)) := by
  intro r n k a b c X Y _ _ A Q T s R F f g h l hX hQ hs hT hR hf ht hb hc
  obtain ⟨hcomp,P,hP,hB⟩ := geometry Q T R F hX.1 h.1 hs hT hR h.2.1 hf ht hb
  let B := JointTopology.boundary P
  have hmem : ∀ p : F ⁻¹' s, p ∈ B ↔ p.val.1 = 0 ∨ p.val.1 = 1 := by
    intro p
    unfold B
    rw [hB, hQ.2]
    rfl
  obtain ⟨δ,hδ,he⟩ := hc
  obtain ⟨e,e₀,e₁⟩ := splitBoundary (f := f) (g := g) hmem
    (fun x => (he 0 x).1 hδ) (fun x => (he 1 x).2 (by change 1 - δ < (1 : ℝ); linarith))
  let := h.2.2.2.2.fintype
  let := l.2.2.2.2.fintype
  let fin : Fintype B := Fintype.ofEquiv _ e
  have hw := modTwoBounds P (isCompact_iff_compactSpace.mp hcomp |>.isCompact_univ)
  refine ⟨hcomp,P,hP,hB,fin,hw,parity h l e,?_,?_⟩
  · simpa using hw.sum_zero
  · exact ⟨e,e₀,e₁⟩

section Oriented
open PullbackOrientation DifferentialData OrientationData Module
variable {m r n k : ℕ} {a b c : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {Q : Manifold m a X} {T : Manifold n b Y} {s : Set Y} {R : Manifold k c s} {F : X → Y}

theorem orientFiber (hT : IsBoundaryless T) (hR : IsBoundaryless R)
    (hf : IsSmooth Q T F) (ht : IsTransverse Q T R F) (dim : n-k+1=m)
    {d : ℕ} (hd : d = m - (n-k)) (P : Manifold d a (F ⁻¹' s)) (hP : IsSmoothEmbedding P Q Subtype.val)
    (O : SmoothOrientation Q)
    (D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val)
    (ν : Coorientation R T Subtype.val D) :
    ∃ z : SmoothOrientation P, ∀ p : F ⁻¹' s,
      ∃ (L : TangentData.TangentSpace Q p.val →ₗ[ℝ] TangentData.TangentSpace T (F p.val))
        (J : TangentData.TangentSpace P p →ₗ[ℝ] TangentData.TangentSpace Q p.val),
        IsDifferential Q T F p.val L ∧ IsDifferential P Q Subtype.val p J ∧
        let y : s := ⟨F p.val,p.property⟩
        NormalFirst J ((LinearMap.range (D y)).mkQ.comp L) (ν.val y) (z.val p) (O.val p.val) := by
  subst d
  have he := ν.property.1.1
  have transv := (DTransversality.p104 Q T R F hf he).mp ht
  have oriented : ∀ p : F ⁻¹' s, ∃ z : DeterminantRay P p,
      ∃ (L : TangentData.TangentSpace Q p.val →ₗ[ℝ] TangentData.TangentSpace T (F p.val))
        (J : TangentData.TangentSpace P p →ₗ[ℝ] TangentData.TangentSpace Q p.val),
        IsDifferential Q T F p.val L ∧ IsDifferential P Q Subtype.val p J ∧
        let y : s := ⟨F p.val,p.property⟩
        NormalFirst J ((LinearMap.range (D y)).mkQ.comp L) (ν.val y) z (O.val p.val) := by
    intro p
    let y : s := ⟨F p.val,p.property⟩
    obtain ⟨L,hL,_⟩ := differential_exists Q T F hf p.val
    obtain ⟨J,hJ,_⟩ := differential_exists P Q Subtype.val hP.1 p
    have hD := coorientation_differential T R D ν y
    obtain ⟨hi,hk⟩ := TransversePreimage.transverse_preimage_tangent Q T s R F
      hT hR he hf transv P hP p L (D y) J hL hD hJ
    let q := (LinearMap.range (D y)).mkQ.comp L
    have hs : Function.Surjective q := by
      unfold q
      rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]
      exact transv p.val p.property L (D y) hL hD
    have hj : LinearMap.range J = LinearMap.ker q := by
      rw [hk,show LinearMap.ker q = _ from LinearMap.ker_comp _ _,Submodule.ker_mkQ]
    obtain ⟨_,dx⟩ := tangent_dimension Q p.val
    obtain ⟨_,dy⟩ := tangent_dimension T y.val
    obtain ⟨_,ds⟩ := tangent_dimension R y
    obtain ⟨_,dz⟩ := tangent_dimension P p
    have dq : finrank ℝ (NormalFiber R T Subtype.val D y) = n-k := by
      unfold NormalFiber
      rw [Submodule.finrank_quotient,LinearMap.finrank_range_of_inj (ν.property.1.2 y).1,dy,ds]
    obtain ⟨z,hz⟩ := exists_normalFirst dx dq dz (by omega) hi hj hs (ν.val y) (O.val p.val)
    exact ⟨z,L,J,hL,hJ,hz⟩
  choose z hz using oriented
  suffices IsContinuousRayField z from ⟨⟨z,this⟩,hz⟩
  apply patch Q T R F O D ν P hf ht hP z
  intro p
  obtain ⟨L,J,hL,hJ,H⟩ := hz p
  exact ⟨L,J,hL,hJ,H,fun e => by omega⟩

theorem orientEnds {W : Type u} [TopologicalSpace W] {P : Manifold 1 .halfSpace W}
    (z : SmoothOrientation P) :
    ∃ (U : Manifold 0 .euclidean (JointTopology.boundary P)) (d : SmoothOrientation U)
      (w : JointTopology.boundary P → ℤ), IsBoundaryOrientation z d ∧
      ∀ p, (w p = 1 ∨ w p = -1) ∧ IsPositive (d.val p)
          ((exteriorPower.zeroEquiv ℝ (TangentData.TangentSpace U p)).symm (w p : ℝ)) := by
  obtain ⟨⟨U,hU⟩,H⟩ := BoundaryOrientations.boundary_orientation (n := 0) P z
  obtain ⟨d,⟨hd,_⟩,_⟩ := H U hU
  have signs := fun p : JointTopology.boundary P =>
    letI := (tangent_dimension U p).1
    signed_unit (d.val p)
  choose w hw using signs
  exact ⟨U,d,w,⟨hU,hd⟩,hw⟩
end Oriented

section Oriented
open PullbackOrientation DifferentialData OrientationData Module
variable {m r n k : ℕ} {a b c : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Manifold r a X} {T : Manifold n b Y} {s : Set Y} {R : Manifold k c s} {f : X → Y}
open TangentBundleData
theorem normalSign_eq_one_iff (o : SmoothOrientation A)
    {D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val}
    (ν : Coorientation R T Subtype.val D) (hf : IsSmooth A T f)
    (dim : k+r=n) (x : f ⁻¹' s)
    (L : TangentData.TangentSpace A x.val →ₗ[ℝ] TangentData.TangentSpace T (f x.val))
    (hL : IsDifferential A T f x.val L) :
    normalSignValue A T R o ν f dim x = 1 ↔
      positiveNormalMap A T R Subtype.val o ν dim x.val ⟨f x.val,x.property⟩ L := by
  have eqn (U : FiberCoordinates A) (V : FiberCoordinates T)
      (e : ModelData.ModelChart r a X) (he : e ∈ A.smoothStructure.val)
      (d : ModelData.ModelChart n b Y) (hd : d ∈ T.smoothStructure.val)
      (hx : x.val ∈ e.source) (hy : f x.val ∈ d.source) :
      (V.equiv d hd (f x.val) hy).symm.toLinearMap.comp
        ((FiniteRegularityData.chartDerivative e d f x.val).toLinearMap.comp
          (U.equiv e he x.val hx).toLinearMap) = L := by
    apply LinearMap.ext
    intro v
    apply (V.equiv d hd (f x.val) hy).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact (FiniteRegularity.smooth_jacobian_coordinateDerivative A T f hf x.val L hL
      e d he hd hx hy _ _ (U.isCoordinates e he x.val hx)
      (V.isCoordinates d hd (f x.val) hy) v).symm
  unfold normalSignValue
  dsimp only
  split
  next h =>
    obtain ⟨U,V,e,he,d,hd,hx,hy,H⟩ := h
    rw [eqn U V e he d hd hx hy] at H
    exact iff_of_true rfl H
  next h =>
    refine iff_of_false (by decide) fun H => h ?_
    obtain ⟨U⟩ := TangentBundle.fiberCoordinates_exists A
    obtain ⟨V⟩ := TangentBundle.fiberCoordinates_exists T
    obtain ⟨e,he,hx⟩ := A.smoothStructure.property.1.1 x.val
    obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (f x.val)
    exact ⟨U,V,e,he,d,hd,hx,hy, (eqn U V e he d hd hx hy).symm ▸ H⟩

theorem negativeSign {V : Type u} [AddCommGroup V] [Module ℝ V]
    {z : Module.Ray ℝ V} (v : V) (hv : v ≠ 0)
    (hz : z = -rayOfNeZero ℝ v hv) : IsPositive z ((-1 : ℝ) • v) := by
  rw [neg_one_smul]
  exact ⟨neg_ne_zero.mpr hv,hz.symm⟩

set_option maxHeartbeats 1600000 in
theorem normalDerivativeSign (o : SmoothOrientation A)
    {D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val}
    (ν : Coorientation R T Subtype.val D)
    (h : HasFiniteTransversePreimageValue A T R f) (x : f ⁻¹' s)
    (L : TangentData.TangentSpace A x.val →ₗ[ℝ] TangentData.TangentSpace T (f x.val))
    (hL : IsDifferential A T f x.val L) :
    let y : s := ⟨f x.val,x.property⟩
    let q := (LinearMap.range (D y)).mkQ.comp L
    let ε := normalSignValue A T R o ν f h.1 x
    Function.Bijective q ∧ (ε = 1 ∨ ε = -1) ∧
    ∃ ξ, IsPositive (o.val x.val) ξ ∧ IsPositive (ν.val y)
      ((ε : ℝ) • exteriorPower.map (n-k) q (BoundaryOrientationData.castExterior
        (show r = n-k by have := h.1; omega) ξ)) := by
  intro y q ε
  obtain ⟨_,dx⟩ := tangent_dimension A x.val
  obtain ⟨_,dy⟩ := tangent_dimension T y.val
  obtain ⟨_,ds⟩ := tangent_dimension R y
  have dq : finrank ℝ (NormalFiber R T Subtype.val D y) = n-k := by
    unfold NormalFiber
    rw [Submodule.finrank_quotient,LinearMap.finrank_range_of_inj (ν.property.1.2 y).1,dy,ds]
  have hd : r = n-k := by have := h.1; omega
  have hs : Function.Surjective q := by
    unfold q
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]
    exact (DTransversality.p104 A T R f h.2.2.1 h.2.1).mp h.2.2.2.1 x.val x.property
      L (D y) hL (coorientation_differential T R D ν y)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (dx.trans (hd.trans dq.symm)) (f := q)).mpr hs
  have hu : ε = 1 ∨ ε = -1 := by
    unfold ε normalSignValue
    dsimp only
    split <;> simp
  refine ⟨⟨hi,hs⟩,hu,?_⟩
  have hp := normalSign_eq_one_iff o ν h.2.2.1 h.1 x L hL
  rcases hu with he|he
  · obtain ⟨ξ,hξ,hpos⟩ := hp.mp he
    refine ⟨ξ,hξ,?_⟩
    rw [he, Int.cast_one,one_smul]
    exact hpos
  let ξ := (o.val x.val).someVector
  have hξ : IsPositive (o.val x.val) ξ := ⟨(o.val x.val).someVector_ne_zero,(o.val x.val).someVector_ray⟩
  let v := exteriorPower.map (n-k) q (BoundaryOrientationData.castExterior hd ξ)
  have hv : v ≠ 0 := by
    apply (map_ne_zero_iff _ (exteriorPower.map_injective_field hi)).mpr
    have nonzero : ∀ d (e : r = d), BoundaryOrientationData.castExterior e ξ ≠ 0 := by
      rintro _ rfl
      exact hξ.1
    exact nonzero _ hd
  have hdim : finrank ℝ (⋀[ℝ]^(n-k) (NormalFiber R T Subtype.val D y)) = 1 := by
    simp [exteriorPower.finrank_eq,dq]
  rcases OrientationProducts.rays_eq_or_neg hdim (ν.val y) (rayOfNeZero ℝ v hv) with e|e
  · have contra : ε = 1 := hp.mpr ⟨ξ,hξ,hv,e.symm⟩
    omega
  refine ⟨ξ,hξ,?_⟩
  change IsPositive (ν.val y) ((ε : ℝ) • v)
  rw [he,Int.cast_neg,Int.cast_one]
  exact negativeSign v hv e
end Oriented

section
open BoundaryOrientationData OrientationData PullbackOrientation
variable {V N Z : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup Z] [Module ℝ Z] {r : ℕ}

theorem moveTime (v : ⋀[ℝ]^r V) (t : ⋀[ℝ]^1 V) :
    castExterior (Nat.add_comm r 1) (exteriorPower.wedge ℝ V r 1 v t) =
      (-1 : ℝ)^r • (exteriorPower.wedge ℝ V 1 r t v) := by
  apply Subtype.ext
  rw [BoundaryOrientations.coe_castExterior]
  have he := ExteriorAlgebraResults.homogeneous_anticomm V r 1 v t
  rw [Nat.mul_one] at he
  exact he

theorem collarSign {J : Z →ₗ[ℝ] V} {q : V →ₗ[ℝ] N}
    {normal : Module.Ray ℝ (⋀[ℝ]^r N)}
    {tangent : Module.Ray ℝ (⋀[ℝ]^1 Z)}
    {ambient : Module.Ray ℝ (⋀[ℝ]^(1+r) V)}
    (hn : NormalFirst J q normal tangent ambient)
    (lift : N →ₗ[ℝ] V) (hl : q.comp lift = LinearMap.id)
    (v : ⋀[ℝ]^r V) (t : ⋀[ℝ]^1 V)
    (ht : IsPositive ambient (exteriorPower.wedge ℝ V 1 r t v))
    (ξ : ⋀[ℝ]^r N) (η : ⋀[ℝ]^1 Z)
    (hξ : IsPositive normal ξ) (hη : IsPositive tangent η)
    (ε w τ : ℤ) (hε : ε = 1 ∨ ε = -1) (hw : w = 1 ∨ w = -1) (hτ : τ = 1 ∨ τ = -1)
    (hv : exteriorPower.map r lift ξ = (ε : ℝ) • v)
    (he : exteriorPower.map 1 J η = ((w : ℝ) * (τ : ℝ)) • t) :
    w = τ * (-1 : ℤ)^r * ε := by
  obtain ⟨_,_,_,hd,h⟩ := hn
  have hpos := h lift hl ξ η hξ hη
  rw [hv, he, map_smul, map_smul, LinearMap.smul_apply,
    BoundaryOrientations.castExterior_smul, BoundaryOrientations.castExterior_smul,
    moveTime, smul_smul, smul_smul] at hpos
  obtain ⟨a,ha,ea⟩ := scale_of_positive ht hpos
  have ha' := (smul_left_injective ℝ ht.1 ea).symm ▸ ha
  have hm : (-1 : ℤ)^r = 1 ∨ (-1 : ℤ)^r = -1 := by
    rcases Nat.even_or_odd r with hr|hr
    · exact .inl hr.neg_one_pow
    · exact .inr hr.neg_one_pow
  have ha'' : 0 < (w * τ) * ε * (-1 : ℤ)^r := by
    exact_mod_cast ha'
  rcases hε with rfl|rfl <;> rcases hw with rfl|rfl <;> rcases hτ with rfl|rfl <;>
    rcases hm with h|h <;> rw [h] at ha'' ⊢ <;> norm_num <;> norm_num at ha''

theorem outwardMap {B : Type u} [AddCommGroup B] [Module ℝ B]
    (J : Z →ₗ[ℝ] V) (i : B →ₗ[ℝ] Z) (u : Z) (t : V) (w τ : ℝ)
    (hu : J u = τ • t) :
    exteriorPower.map 1 J (normalWedge i u ((exteriorPower.zeroEquiv ℝ B).symm w)) =
      (w * τ) • exteriorPower.ιMulti ℝ 1 (fun _ => t) := by
  have hw : (exteriorPower.zeroEquiv ℝ B).symm w =
      w • exteriorPower.ιMulti ℝ 0 (fun _ => 0 : Fin 0 → B) := by
    apply (exteriorPower.zeroEquiv ℝ B).injective
    simp
  apply Subtype.ext
  rw [hw, exteriorPower.coe_map, BoundaryOrientations.coe_normalWedge]
  simp [ExteriorAlgebra.ιMulti_zero_apply, hu, mul_smul]

theorem localSign {d : ℕ} (hr : r = d) {B X : Type u} [AddCommGroup B] [Module ℝ B] [AddCommGroup X] [Module ℝ X]
    {J : Z →ₗ[ℝ] V} {q : V →ₗ[ℝ] N}
    {normal : Module.Ray ℝ (⋀[ℝ]^d N)}
    {tangent : Module.Ray ℝ (⋀[ℝ]^1 Z)}
    {ambient : Module.Ray ℝ (⋀[ℝ]^(1+r) V)}
    (hn : NormalFirst J q normal tangent ambient)
    (i : B →ₗ[ℝ] Z) (u : Z) (t : V) (j : X →ₗ[ℝ] V)
    (e : X ≃ₗ[ℝ] N) (he : q.comp j = e.toLinearMap)
    (x : ⋀[ℝ]^r X)
    (ht : IsPositive ambient (exteriorPower.wedge ℝ V 1 r
      (exteriorPower.ιMulti ℝ 1 (fun _ => t)) (exteriorPower.map r j x)))
    (ε w τ : ℤ) (hε : ε = 1 ∨ ε = -1) (hw : w = 1 ∨ w = -1) (hτ : τ = 1 ∨ τ = -1)
    (hu : J u = (τ : ℝ) • t)
    (hx : IsPositive normal ((ε : ℝ) • exteriorPower.map d e.toLinearMap (castExterior hr x)))
    (hz : IsPositive tangent (normalWedge i u ((exteriorPower.zeroEquiv ℝ B).symm (w : ℝ)))) :
    w = τ * (-1 : ℤ)^r * ε := by
  subst d
  let l := j.comp e.symm.toLinearMap
  have hl : q.comp l = LinearMap.id := by
    rw [show q.comp l = (q.comp j).comp e.symm.toLinearMap from rfl, he]
    ext y
    simp
  apply collarSign hn l hl _ _ ht _ _ hx hz ε w τ hε hw hτ _ (outwardMap J i u t w τ hu)
  have el : l.comp e.toLinearMap = j := by ext y; simp [l]
  rw [map_smul, ← LinearMap.comp_apply, ← exteriorPower.map_comp, el]
  rfl
end

section Evaluate
open DifferentialData BoundaryOrientationData OrientationData Filter
open private right_derivative_nonneg from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.BoundaryCones
open private smoothGermPullback smoothGermPullback_rep from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

variable {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  {r n k : ℕ} {a b c : ModelKind} {Q : Manifold (1+r) .halfSpace (unitInterval × X)}
  {A : Manifold r a X} {T : Manifold n b Y} {s : Set Y} {R : Manifold k c s}

theorem outwardFromTime {P : Manifold 1 .halfSpace W} (p : JointTopology.boundary P)
    (f : W → unitInterval × X) (hf : IsSmooth P Q f)
    (J : TangentData.TangentSpace P p.val →ₗ[ℝ] TangentData.TangentSpace Q (f p.val))
    (hJ : IsDifferential P Q f p.val J)
    (t : TangentData.SmoothGerm Q (f p.val))
    (ht : Germ.ofFun (fun z : unitInterval × X => z.1.val) = t.val)
    (u : TangentData.TangentSpace P p.val)
    (hu : ((f p.val).1 = 0 ∧ (J u).val t = -1) ∨ ((f p.val).1 = 1 ∧ (J u).val t = 1)) :
    IsOutward P p u := by
  obtain ⟨e,he,hp⟩ := P.smoothStructure.property.1.1 p.val
  let E := coordinateDerivationEquiv P p.val e he hp
  have hE := coordinateDerivationEquiv_isChartCoordinates P p.val e he hp
  refine ⟨e,he,hp,E,hE,?_⟩
  rw [map_neg, Pi.neg_apply, neg_pos]
  by_contra! hn
  obtain ⟨γ,hγ⟩ := (boundary_curve_cones (n := 0) P p e he hp E hE .forward u).mpr hn
  have hd := (differential_curve P Q f hf p.val J hJ .forward γ u hγ).2 t _ ht
  let g : ℝ → ℝ := fun y => (f (γ y)).1.val
  change HasDerivWithinAt g ((J u).val t) (Set.Ici 0) 0 at hd
  rcases hu with ⟨h0,hu⟩|⟨h1,hu⟩
  · have h : g 0 = 0 := by simp [g,hγ.1.1,h0]
    have := right_derivative_nonneg (fun y => (f (γ y)).1.property.1) h hd
    linarith
  · have h : 1 - g 0 = 0 := by simp [g,hγ.1.1,h1]
    have := right_derivative_nonneg (f := fun y => 1 - g y)
      (fun y => sub_nonneg.mpr (f (γ y)).1.property.2) h (hd.const_sub 1)
    linarith

theorem sliceTime {x : X} {i : unitInterval}
    (j : TangentData.TangentSpace A x →ₗ[ℝ] TangentData.TangentSpace Q (i,x))
    (hj : IsDifferential A Q (fun y => (i,y)) x j)
    (t : TangentData.SmoothGerm Q (i,x))
    (ht : Germ.ofFun (fun z : unitInterval × X => z.1.val) = t.val)
    (v : TangentData.TangentSpace A x) : (j v).val t = 0 := by
  exact (hj v t (algebraMap ℝ (TangentData.SmoothGerm A x) i.val) _ ht rfl).trans
    (derivation_kills_constants _ v i.val)

theorem sliceDerivative {x : X} {i : unitInterval} {F : unitInterval × X → Y}
    (hF : IsSmooth Q T F)
    (j : TangentData.TangentSpace A x →ₗ[ℝ] TangentData.TangentSpace Q (i,x))
    (hj : IsDifferential A Q (fun y => (i,y)) x j)
    (L : TangentData.TangentSpace Q (i,x) →ₗ[ℝ] TangentData.TangentSpace T (F (i,x)))
    (hL : IsDifferential Q T F (i,x) L) :
    IsDifferential A T (fun y => F (i,y)) x (L.comp j) := by
  intro v h k g hg hk
  let t := smoothGermPullback (@mem_smoothGermAlgebra_iff.{u}) Q T F hF (i,x) h
  have ht := (smoothGermPullback_rep (@mem_smoothGermAlgebra_iff.{u}) Q T F hF (i,x) h g hg).symm
  exact (hL (j v) h t g hg ht).trans (hj v t k (g ∘ F) ht hk)

theorem adjustTime {V N Z : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup Z] [Module ℝ Z]
    (J : Z →ₗ[ℝ] V) (q : V →ₗ[ℝ] N) (hr : LinearMap.range J = LinearMap.ker q)
    {L : Type u} [AddCommGroup L] [Module ℝ L]
    (j : L →ₗ[ℝ] V) (hs : Function.Surjective (q.comp j)) (v : V) (τ : ℝ) :
    ∃ (x : L) (u : Z), J u = τ • (v + j x) := by
  obtain ⟨x,hx⟩ := hs (-q v)
  refine ⟨x,?_⟩
  change τ • (v + j x) ∈ LinearMap.range J
  rw [hr,LinearMap.mem_ker,map_smul,map_add,show q (j x) = _ from hx,add_neg_cancel,smul_zero]

theorem shiftWedge {V L : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    (hd : Module.finrank ℝ L = r) (j : L →ₗ[ℝ] V) (v : V) (x : L) (ξ : ⋀[ℝ]^r L) :
    exteriorPower.wedge ℝ V 1 r (exteriorPower.ιMulti ℝ 1 (fun _ => v + j x))
      (exteriorPower.map r j ξ) =
    exteriorPower.wedge ℝ V 1 r (exteriorPower.ιMulti ℝ 1 (fun _ => v))
      (exteriorPower.map r j ξ) := by
  have eq := BoundaryOrientations.normalWedge_add j v (j x) ξ
  rw [BoundaryOrientations.normalWedge_tangent hd,add_zero] at eq
  apply Subtype.ext
  exact (BoundaryOrientations.coe_castExterior _ _).symm.trans
    ((congrArg Subtype.val eq).trans (BoundaryOrientations.coe_castExterior _ _))

set_option maxHeartbeats 1600000 in
theorem weightAt {F : unitInterval × X → Y} (hf : IsSmooth Q T F)
    {P : Manifold 1 .halfSpace (F ⁻¹' s)} (hP : IsSmoothEmbedding P Q Subtype.val)
    (o : SmoothOrientation A) (O : SmoothOrientation Q) (hO : TimeFirst o O)
    (D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val)
    (ν : Coorientation R T Subtype.val D)
    (z : SmoothOrientation P)
    (hz : ∀ p : F ⁻¹' s, ∃ (L : TangentData.TangentSpace Q p.val →ₗ[ℝ] TangentData.TangentSpace T (F p.val))
        (J : TangentData.TangentSpace P p →ₗ[ℝ] TangentData.TangentSpace Q p.val),
        IsDifferential Q T F p.val L ∧ IsDifferential P Q Subtype.val p J ∧
        let y : s := ⟨F p.val,p.property⟩
        NormalFirst J ((LinearMap.range (D y)).mkQ.comp L) (ν.val y) (z.val p) (O.val p.val))
    {U : Manifold 0 .euclidean (JointTopology.boundary P)} (d : SmoothOrientation U)
    (hd : IsBoundaryOrientation z d) (p : JointTopology.boundary P)
    (w τ : ℤ) (hw : (w = 1 ∨ w = -1) ∧ IsPositive (d.val p)
          ((exteriorPower.zeroEquiv ℝ (TangentData.TangentSpace U p)).symm (w : ℝ)))
    (hτ : (p.val.val.1 = 0 ∧ τ = -1) ∨ (p.val.val.1 = 1 ∧ τ = 1))
    (h : HasFiniteTransversePreimageValue A T R (fun x => F (p.val.val.1,x))) :
    w = τ * (-1 : ℤ)^r * normalSignValue A T R o ν (fun x => F (p.val.val.1,x))
      h.1 ⟨p.val.val.2,p.val.property⟩ := by
  obtain ⟨t,v,j,ht,hv,hj,hprod⟩ := hO p.val.val
  obtain ⟨L,J,hL,hJ,hn⟩ := hz p.val
  let y : s := ⟨F p.val.val,p.val.property⟩
  let q := (LinearMap.range (D y)).mkQ.comp L
  let x : ↥((fun x => F (p.val.val.1,x)) ⁻¹' s) := ⟨p.val.val.2,p.val.property⟩
  obtain ⟨hbij,hε,ξ,hξ,hpos⟩ := normalDerivativeSign o ν h x (L.comp j)
    (sliceDerivative hf j hj L hL)
  have bij : Function.Bijective (q.comp j) := hbij
  obtain ⟨b,u,hu⟩ := adjustTime J q hn.2.1 j bij.2 v τ
  have ht' : (J u).val t = (τ : ℝ) := by
    rw [hu]
    change (τ : ℝ) * (v.val t + (j b).val t) = _
    rw [hv,sliceTime j hj t ht,add_zero,mul_one]
  have hout : IsOutward P p u := by
    apply outwardFromTime p Subtype.val hP.1 J hJ t ht u
    rcases hτ with ⟨hp,rfl⟩|⟨hp,rfl⟩
    · exact .inl ⟨hp,by simpa using ht'⟩
    · exact .inr ⟨hp,by simpa using ht'⟩
  obtain ⟨i,hi,_⟩ := differential_exists U P Subtype.val hd.1.1 p
  have hbound := (hd.2 p i hi u hout _).mp hw.2
  obtain ⟨_,dim⟩ := tangent_dimension A p.val.val.2
  have hprod' := hprod ξ hξ
  rw [← shiftWedge dim j v b ξ] at hprod'
  have he : τ = 1 ∨ τ = -1 := hτ.elim (fun h => .inr h.2) (fun h => .inl h.2)
  have hk := h.1
  exact localSign (show r = n-k by omega) hn i u (v + j b) j
    (LinearEquiv.ofBijective (q.comp j) bij) rfl ξ hprod' _ w τ hε hw.1 he hu hpos hbound

theorem normalSign_congr (o : SmoothOrientation A)
    {D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val}
    (ν : Coorientation R T Subtype.val D) {f g : X → Y} (he : f = g)
    {dim : k+r=n} (x : f ⁻¹' s) (y : g ⁻¹' s) (h : x.val = y.val) :
    normalSignValue A T R o ν f dim x = normalSignValue A T R o ν g dim y := by
  subst g
  rw [Subtype.ext h]
end Evaluate

section Time
open OrientationData OrientationProductData OrientationProducts ProductData
  TransverseHomotopyData TransverseHomotopy TangentBundleData DifferentialData
  Filter Set Module
local notation "Euc" => ModelData.Euclidean
local notation "TS" => TangentData.TangentSpace
local notation "Chart" => ModelData.ModelChart
local notation "SG" => TangentData.SmoothGerm

variable {X : Type u} [TopologicalSpace X] {r : ℕ} {a : ModelKind}
  {A : Manifold r a X} {E : Manifold r .euclidean X}
  {Q : Manifold (1+r) .halfSpace (unitInterval × X)}
  {I : Manifold 1 .halfSpace unitInterval}
  {C : ProductCoordinates 1 .halfSpace r .euclidean .halfSpace}

theorem sliceSmooth (hQ : Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
    (productAtlas C I.smoothStructure.val E.smoothStructure.val)) (t : unitInterval) :
    IsSmooth E Q (fun x => (t,x)) := by
  have ht : IsSmooth E I (fun _ => t) := by
    intro x
    refine ⟨continuousAt_const,?_⟩
    intro e _ d _ _ _
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (d t).val,contDiffOn_const,Eventually.of_forall fun _ => rfl⟩
  exact (DCoordinates.product.{0,u,u} I E C Q hQ).2.2.2.1 E (fun _ => t) id ht
    (manifoldContDiff_id _ _ E.smoothStructure.property.1)

theorem sliceCoord (t : unitInterval) (x : X)
    (hf : IsSmooth E Q (fun y => (t,y)))
    (j : TS E x →ₗ[ℝ] TS Q (t,x)) (hj : IsDifferential E Q (fun y => (t,y)) x j)
    (d : Chart r .euclidean X) (hd : d ∈ E.smoothStructure.val) (hx : x ∈ d.source)
    (c : Chart 1 .halfSpace unitInterval)
    (he : productChart C c d ∈ Q.smoothStructure.val)
    (hp : (t,x) ∈ (productChart C c d).source)
    (K : FiberCoordinates E) (H : FiberCoordinates Q) (v : TS E x) :
    H.equiv _ he (t,x) hp (j v) = C.linearEquiv (0,K.equiv d hd x hx v) := by
  let B : Euc r →L[ℝ] Euc (1+r) := C.linearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Euc 1) (Euc r))
  let b := C.linearEquiv ((c t).val,0)
  have eq : ∀ y : X, B (d y).val + b = (productChart C c d (t,y)).val := by
    intro y
    rw [productChart_val]
    change C.linearEquiv (0,(d y).val) + C.linearEquiv ((c t).val,0) = _
    rw [← map_add]; simp
  have h := differential_jacobian E Q (fun y => (t,y)) hf x j hj d (productChart C c d)
    hd he hx hp _ _ (K.isCoordinates _ hd x hx) (H.isCoordinates _ he (t,x) hp)
    univ (fun y => B y + b) isOpen_univ (mem_univ _)
    (B.contDiff.add contDiff_const).contDiffOn (Eventually.of_forall eq) v
  rw [(B.hasFDerivAt.add_const b).fderiv] at h
  exact h

theorem timeAffine (c : Chart 1 .halfSpace unitInterval) (hc : c ∈ intervalAtlas) :
    ∃ σ b : ℝ, σ * σ = 1 ∧ ∀ t : unitInterval, σ * (c t).val 0 + b = t.val := by
  rcases hc with h|h
  · subst c
    exact ⟨1,0,by norm_num,fun t => by simp⟩
  · have he : c = intervalRightChart := h
    subst c
    exact ⟨-1,1,by norm_num,fun t => by simp⟩

theorem timeInChart (p : unitInterval × X) (d : Chart r .euclidean X)
    (c : Chart 1 .halfSpace unitInterval)
    (he : productChart C c d ∈ Q.smoothStructure.val)
    (hp : p ∈ (productChart C c d).source)
    (H : FiberCoordinates Q) (σ b : ℝ) (hc : ∀ t : unitInterval, σ * (c t).val 0 + b = t.val) :
    ∃ t : SG Q p, Germ.ofFun (fun z : unitInterval × X => z.1.val) = t.val ∧
      ∀ v : TS Q p, v.val t = σ * (C.linearEquiv.symm (H.equiv _ he p hp v)).1 0 := by
  let e := productChart C c d
  let L : Euc (1+r) →L[ℝ] ℝ :=
    σ • ((ContinuousLinearMap.proj (φ := fun _ : Fin 1 => ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Euc 1) (Euc r)).comp C.linearEquiv.symm.toContinuousLinearMap))
  let f := fun x => L x + b
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := L.contDiff.add contDiff_const
  let h := show ∃ U, IsOpen U ∧ (e p).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U from
    ⟨univ,isOpen_univ,mem_univ _,hf.contDiffOn⟩
  let t := germOfChart Q p e he hp f h
  refine ⟨t,?_,?_⟩
  · change _ = Germ.ofFun (fun z => f (e z).val)
    congr 1
    funext z
    change z.1.val = σ * (C.linearEquiv.symm (productChart C c d z).val).1 0 + b
    rw [productChart_val,ContinuousLinearEquiv.symm_apply_apply,hc]
  · intro v
    have eq := derivation_coordinate_formula Q p e he hp v t f ⟨h,rfl⟩
    have hd : fderiv ℝ f (e p).val = L := (L.hasFDerivAt.add_const b).fderiv
    have hv : H.equiv e he p hp v = ∑ i, v.val (coordinateGerm Q p e he hp i) •
        Pi.single i (1 : ℝ) := by
      rw [chartCoordinates_eq Q p e he hp _ (H.isCoordinates e he p hp)]
      ext i
      simp [Pi.single_apply]
      rfl
    change v.val t = L (H.equiv e he p hp v)
    rw [eq,hv,map_sum]
    simp only [hd,map_smul,smul_eq_mul]

def timeRay (σ : ℝ) (hσ : σ * σ = 1) : Ray ℝ (⋀[ℝ]^1 (Euc 1)) :=
  rayOfNeZero ℝ (exteriorPower.ιMulti ℝ 1 (fun _ _ => σ)) (by
    intro h
    have e := congrArg (fun x => exteriorPower.oneEquiv ℝ (Euc 1) x 0) h
    simp at e
    rw [e] at hσ
    norm_num at hσ)

def productSign (C : ProductCoordinates 1 .halfSpace r .euclidean .halfSpace)
    (σ : ℝ) (hσ : σ * σ = 1) (s : Ray ℝ (⋀[ℝ]^r (Euc r))) :
    Ray ℝ (⋀[ℝ]^(1+r) (Euc (1+r))) :=
  Ray.map (determinantMap (1+r) C.linearEquiv.toLinearEquiv)
    (orderedProductRay (by simp) (by simp) (timeRay σ hσ) s)

theorem productSign_pos {V L : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    (dim : finrank ℝ L = r) (σ : ℝ) (hσ : σ * σ = 1)
    (H : V ≃ₗ[ℝ] Euc (1+r)) (G : L ≃ₗ[ℝ] Euc r) (v : V) (j : L →ₗ[ℝ] V)
    (hv : σ * (C.linearEquiv.symm (H v)).1 0 = 1)
    (hj : ∀ x, H (j x) = C.linearEquiv (0,G x))
    (s : Ray ℝ (⋀[ℝ]^r (Euc r))) (ξ : ⋀[ℝ]^r L)
    (hξ : IsPositive s (determinantMap r G ξ)) :
    IsPositive (productSign C σ hσ s)
      (determinantMap (1+r) H (exteriorPower.wedge ℝ V 1 r
        (exteriorPower.ιMulti ℝ 1 (fun _ => v)) (exteriorPower.map r j ξ))) := by
  let a := G.symm (-(C.linearEquiv.symm (H v)).2)
  have hv' : H (v + j a) = C.linearEquiv ((fun _ => σ),0) := by
    apply C.linearEquiv.symm.injective
    rw [map_add,hj,map_add,ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    apply Prod.ext
    · ext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      change (C.linearEquiv.symm (H v)).1 0 + 0 = σ
      rw [add_zero]
      exact mul_left_cancel₀ (show σ ≠ 0 by intro h; rw [h] at hσ; norm_num at hσ)
        (hv.trans hσ.symm)
    · simp [a]
  rw [← shiftWedge dim j v a ξ]
  have hi : H.toLinearMap.comp j = C.linearEquiv.toLinearEquiv.toLinearMap.comp
      ((LinearMap.inr ℝ (Euc 1) (Euc r)).comp G.toLinearMap) :=
    LinearMap.ext hj
  have hh : IsPositive (timeRay σ hσ)
      (exteriorPower.ιMulti ℝ 1 (fun _ _ => σ : Fin 1 → Euc 1)) := ⟨_,rfl⟩
  have h := isPositive_map (determinantMap (1+r) C.linearEquiv.toLinearEquiv)
    (orderedProductRay_positive (by simp) (by simp) _ _ hh hξ)
  refine (congrArg (IsPositive (productSign C σ hσ s)) ?_).mp h
  apply Subtype.ext
  simp only [determinantMap,LinearEquiv.ofBijective_apply,orderedWedge,LinearMap.compl₁₂_apply,
    exteriorPower.coe_map, exteriorPower.wedge, DirectSum.gMulLHom_apply_apply,
    SetLike.coe_gMul, map_mul, BoundaryOrientations.exteriorMap_comp_apply,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one,ExteriorAlgebra.map_apply_ι,LinearEquiv.coe_coe,hv',hi]
  rfl

variable (hQ : Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
    (productAtlas C I.smoothStructure.val E.smoothStructure.val))
  (hI : I.smoothStructure.val = maximalExtension (⊤ : ℕ∞) intervalAtlas)

include hQ hI in
theorem timeCharts :
    productAtlas C intervalAtlas E.smoothStructure.val ⊆ Q.smoothStructure.val := by
  rintro e ⟨c,hc,d,hd,rfl⟩
  rw [hQ]
  exact subset_maximalExtension (productAtlas_isContDiffAtlas C _ _ _
    I.smoothStructure.property.1 E.smoothStructure.property.1)
    ⟨c,intervalAtlas_subset I hI hc,d,hd,rfl⟩

theorem timeCover (E : Manifold r .euclidean X) (C : ProductCoordinates 1 .halfSpace r .euclidean .halfSpace)
    (p : unitInterval × X) :
    ∃ e ∈ productAtlas C intervalAtlas E.smoothStructure.val, p ∈ e.source := by
  obtain ⟨c,hc,hp⟩ := intervalAtlas_isContDiffAtlas.1 p.1
  obtain ⟨d,hd,hx⟩ := E.smoothStructure.property.1.1 p.2
  exact ⟨productChart C c d,⟨c,hc,d,hd,rfl⟩,by rw [productChart_source]; exact ⟨hp,hx⟩⟩

include hQ hI in
theorem timeVector (p : unitInterval × X) :
    ∃ (t : SG Q p) (v : TS Q p),
      Germ.ofFun (fun z : unitInterval × X => z.1.val) = t.val ∧ v.val t = 1 := by
  obtain ⟨_,⟨c,hc,d,hd,rfl⟩,hp⟩ := timeCover E C p
  have he := timeCharts hQ hI (show productChart C c d ∈ productAtlas C intervalAtlas
    E.smoothStructure.val from ⟨c,hc,d,hd,rfl⟩)
  obtain ⟨σ,b,hσ,ha⟩ := timeAffine c hc
  obtain ⟨H⟩ := TangentBundle.fiberCoordinates_exists Q
  obtain ⟨t,ht,ht'⟩ := timeInChart p d c he hp H σ b ha
  refine ⟨t,(H.equiv _ he p hp).symm (C.linearEquiv ((fun _ => σ),0)),ht,?_⟩
  rw [ht',LinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact hσ

include hQ in
set_option maxHeartbeats 1600000 in
theorem chartPositive (o : SmoothOrientation E)
    (p : unitInterval × X) (d : Chart r .euclidean X) (hd : d ∈ E.smoothStructure.val)
    (hx : p.2 ∈ d.source) (c : Chart 1 .halfSpace unitInterval)
    (he : productChart C c d ∈ Q.smoothStructure.val)
    (hp : p ∈ (productChart C c d).source) (H : FiberCoordinates Q)
    (K : FiberCoordinates E) (σ b : ℝ) (hσ : σ * σ = 1)
    (hc : ∀ t : unitInterval, σ * (c t).val 0 + b = t.val)
    (t : SG Q p) (v : TS Q p)
    (ht : Germ.ofFun (fun z : unitInterval × X => z.1.val) = t.val)
    (hv : v.val t = 1) (j : TS E p.2 →ₗ[ℝ] TS Q p)
    (hj : IsDifferential E Q (fun x => (p.1,x)) p.2 j)
    (ξ : DeterminantLine E p.2) (hξ : IsPositive (o.val p.2) ξ) :
    IsPositive (productSign C σ hσ
      (Ray.map (determinantMap r (K.equiv d hd p.2 hx)) (o.val p.2)))
      (determinantMap (1+r) (H.equiv _ he p hp)
        (exteriorPower.wedge ℝ _ 1 r (exteriorPower.ιMulti ℝ 1 (fun _ => v))
          (exteriorPower.map r j ξ))) := by
  obtain ⟨t',ht',htv⟩ := timeInChart p d c he hp H σ b hc
  have et : t' = t := Subtype.ext (ht'.symm.trans ht)
  subst t'
  obtain ⟨_,dim⟩ := tangent_dimension E p.2
  exact productSign_pos (C := C) dim σ hσ (H.equiv _ he p hp) (K.equiv d hd p.2 hx) v j
    ((htv v).symm.trans hv)
    (sliceCoord p.1 p.2 (sliceSmooth hQ p.1) j hj d hd hx c he hp K H)
    _ ξ (isPositive_map (determinantMap r (K.equiv d hd p.2 hx)) hξ)

include hQ hI in
set_option maxHeartbeats 1800000 in
theorem euclideanTimeFirst (o : SmoothOrientation E) : ∃ O : SmoothOrientation Q, TimeFirst o O := by
  choose t v ht hv using timeVector hQ hI
  have hdiff (p : unitInterval × X) := differential_exists E Q (fun x => (p.1,x))
    (sliceSmooth hQ p.1) p.2
  choose j hj using fun p => (hdiff p).exists
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists E
  obtain ⟨H⟩ := TangentBundle.fiberCoordinates_exists Q
  let w (p : unitInterval × X) (ξ : DeterminantLine E p.2) : DeterminantLine Q p :=
    exteriorPower.wedge ℝ _ 1 r (exteriorPower.ιMulti ℝ 1 (fun _ => v p))
      (exteriorPower.map r (j p) ξ)
  have exist (p : unitInterval × X) : ∃ y : DeterminantRay Q p, ∀ ξ,
      IsPositive (o.val p.2) ξ → IsPositive y (w p ξ) := by
    obtain ⟨_,⟨c,hc,d,hd,rfl⟩,hp⟩ := timeCover E C p
    have he := timeCharts hQ hI (show productChart C c d ∈ productAtlas C intervalAtlas
      E.smoothStructure.val from ⟨c,hc,d,hd,rfl⟩)
    have hx : p.2 ∈ d.source := (show p ∈ c.source ×ˢ d.source by
      rwa [← productChart_source C c d]).2
    obtain ⟨σ,b,hσ,ha⟩ := timeAffine c hc
    let L := determinantMap (1+r) (H.equiv _ he p hp)
    let s := productSign C σ hσ (Ray.map (determinantMap r (K.equiv d hd p.2 hx)) (o.val p.2))
    refine ⟨Ray.map L.symm s,?_⟩
    intro ξ hξ
    have hpos : IsPositive s (L (w p ξ)) := chartPositive hQ o p d hd hx c he hp H K
      σ b hσ ha (t p) (v p) (ht p) (hv p) (j p) (hj p) ξ hξ
    have h := isPositive_map L.symm hpos
    rw [L.symm_apply_apply] at h
    exact h
  choose y hy using exist
  suffices hh : IsContinuousRayField (S := Q) y from
    ⟨⟨y,hh⟩,fun p => ⟨t p,v p,j p,ht p,hv p,hj p,hy p⟩⟩
  apply isContinuousRayField_of_cover _ (timeCharts hQ hI) (timeCover E C)
  intro U e he
  rcases he with ⟨c,hc,d,hd,rfl⟩
  let f (p : (productChart C c d).source) : d.source :=
    ⟨p.val.2,(show p.val ∈ c.source ×ˢ d.source by
      rw [← productChart_source C c d]; exact p.property).2⟩
  have hf : Continuous f := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  obtain ⟨σ,b,hσ,ha⟩ := timeAffine c hc
  have hl := ((o.property K d hd).comp_continuous (f := f) hf).comp (productSign C σ hσ)
  have he := timeCharts hQ hI (show productChart C c d ∈ productAtlas C intervalAtlas
      E.smoothStructure.val from ⟨c,hc,d,hd,rfl⟩)
  have eq : (fun p : (productChart C c d).source =>
      Ray.map (determinantCoordinates U _ he p) (y p.val)) =
      (fun p => productSign C σ hσ (Ray.map (determinantCoordinates K d hd (f p)) (o.val p.val.2))) := by
    funext p
    let ξ := (o.val p.val.2).someVector
    have hξ : IsPositive (o.val p.val.2) ξ :=
      ⟨(o.val p.val.2).someVector_ne_zero,(o.val p.val.2).someVector_ray⟩
    exact positive_ray_eq (isPositive_map (determinantCoordinates U _ he p) (hy p.val ξ hξ))
      (chartPositive hQ o p.val d hd (f p).property c he p.property U K σ b hσ ha
        (t p.val) (v p.val) (ht p.val) (hv p.val) (j p.val) (hj p.val) ξ hξ)
  rw [eq]
  exact hl

theorem timeFirstExists (h : Cylinder A Q) (o : SmoothOrientation A) :
    ∃ O : SmoothOrientation Q, TimeFirst o O := by
  obtain ⟨⟨E,I,C,hAE,hEA,hI,hQ⟩,_⟩ := h
  obtain ⟨G,hG,hGi⟩ := identity_differential_equiv A E hAE hEA
  let o' : SmoothOrientation E := ⟨fun p => Ray.map (determinantMap r (G p)) (o.val p), by
    simpa only [LinearEquiv.symm_symm,id_eq] using
      pullbackRayField_continuous E A id hEA o (fun p => (G p).symm) hGi⟩
  obtain ⟨O,hO⟩ := euclideanTimeFirst hQ hI o'
  refine ⟨O,?_⟩
  intro p
  obtain ⟨t,v,j,ht,hv,hj,hw⟩ := hO p
  refine ⟨t,v,j.comp (G p.2).toLinearMap,ht,hv,?_,?_⟩
  · exact differential_comp A E Q id (fun x => (p.1,x)) hAE (sliceSmooth hQ p.1)
      p.2 _ _ (hG p.2) hj
  · intro ξ hξ
    rw [exteriorPower.map_comp,LinearMap.comp_apply]
    exact hw _ (isPositive_map (determinantMap r (G p.2)) hξ)
end Time

namespace Arc
set_option maxHeartbeats 700000
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
  P202Specs.LocalOrientation P202Specs.ChainLES P202Specs.RelativeFundamentalClass.PrismLift
open P202.RelativeFundamentalClass P202.RelativeFundamentalClass.PrismLift
open P202.SingularChains
local notation "C₁" => P202Specs.SingularChains.Chains ℤ
local notation "H₁" => relativeHomologyFunctor ℤ ℤ 1
local notation "∂₁" => P202Specs.SingularChains.boundary ℤ ℤ
variable {W : Type u} [TopologicalSpace W]

open IntervalOrientation (Rep repOfCycle value)

lemma value_vertex (f : W → ℤ) (x : W) (a : ℤ) :
    value (TopCat.of W) f (Finsupp.single (vertex W x) a) = f x * a := by
  simp [value,vertex]

lemma localRep (B : Set W) (x : Interior B)
    (o : LocalChoice ℤ 1 (Interior B))
    (p : (ordinaryComplex ℤ ℤ (TopCat.of W)).X 1)
    (hp : (ordinary ℤ ℤ (boundaryPair W B)).d 1 0
      ((projection (ordinaryFunctor ℤ ℤ) (boundaryPair W B)).f 1 p) = 0)
    (hg : HasInteriorValues ℤ B 1 o (cycleClass (ordinary ℤ ℤ (boundaryPair W B))
      0 (by simp) _ hp)) :
    Rep (localPair W x.val) ((ordinaryNonnegativeIso ℤ ℤ (TopCat.of W) 1).hom p)
      (((H₁).map (interiorLocalInclusion B x)) (o x)) := by
  let P := boundaryPair W B
  let z := (ordinaryNonnegativeIso ℤ ℤ P.space 1).hom p
  have he : (projection (ordinaryFunctor ℤ ℤ) P).f 1 p = quotientChain ℤ P 1 z := by
    apply (ModuleCat.mono_iff_injective (ordinaryDegreeIso ℤ ℤ P 1).hom).mp inferInstance
    rw [quotientChain_coordinates]
    exact congrArg (fun f => f p) (P202.RelativeSingularChains.ordinary_degree ℤ ℤ P 1)
  have hz : (ordinary ℤ ℤ P).d 1 0 (quotientChain ℤ P 1 z) = 0 := by rw [← he]; exact hp
  have hr := repOfCycle P z 0 (by simp) hz
  have ec := cycleClass_congr (ordinary ℤ ℤ P) (show (ComplexShape.down ℤ).next 1 = 0 by simp)
    _ _ hp hz he
  rw [← ec] at hr
  have h := hr.map (interiorPointMap B x)
  dsimp only [interiorPointMap] at h
  rw [P202.SingularChains.chainMap_id] at h
  exact (hg x) ▸ h

def Detects (B : Set W) (w : B → ℤ)
    {A : P202Specs.LocalOrientation.Manifold 1 (Interior B)}
    (o : P202Specs.LocalOrientation.Orientation ℤ A) : Prop :=
  ∀ p : B, ∃ (x : Interior B) (f : W → ℤ) (y : C₁ (TopCat.of W) 1),
      IsLocallyConstant (fun t : (localPair W x.val).subspace => f t.val) ∧
      f p.val = 1 ∧ (∀ q : B, q ≠ p → f q.val = 0) ∧
      Rep (localPair W x.val) y (((H₁).map (interiorLocalInclusion B x)) (o.val x)) ∧
      value (TopCat.of W) f (∂₁ (TopCat.of W) 0 y) = w p

/-- Compare a relative fundamental cycle with each of the local representatives.
The detecting function selects exactly one coefficient of the boundary chain. -/
theorem boundsOfLocal (B : Set W) [Fintype B] (w : B → ℤ)
    (A : P202Specs.LocalOrientation.Manifold 1 (Interior B))
    (o : P202Specs.LocalOrientation.Orientation ℤ A)
    (hg : HasInteriorValues ℤ B 1 o.val (fundamentalClass ℤ B 1 o.val))
    (hs : Detects B w o) : Bounds ℤ B w := by
  let P := boundaryPair W B
  let h := P202.RelativeSingularChains.sequence_shortExact (ordinaryFunctor ℤ ℤ) P
  obtain ⟨p,hp,ep⟩ := relLift P (fundamentalClass ℤ B 1 o.val)
  obtain ⟨b,hb,eb,ec⟩ := liftBoundary P h p hp
  rw [← ep] at hg
  let z := (ordinaryNonnegativeIso ℤ ℤ P.space 1).hom p
  refine ⟨A,o,z,?_,?_⟩
  · have he := boundaryExpansion B p b eb
    change ∂₁ (TopCat.of W) 0 ((ordinaryNonnegativeIso ℤ ℤ (TopCat.of W) 1).hom p) = _
    rw [he]
    apply Finset.sum_congr rfl
    intro t _
    obtain ⟨x,f,y,hf,ht,hq,hy,hv⟩ := hs t
    have hu := (localRep B x o.val p hp hg).compare hy f hf
    change value (TopCat.of W) f (∂₁ (TopCat.of W) 0
      ((ordinaryNonnegativeIso ℤ ℤ (TopCat.of W) 1).hom p)) = _ at hu
    rw [he,map_sum,Finset.sum_eq_single t,value_vertex,ht,one_mul] at hu
    · rw [hu.trans hv]
    · intro q _ hn
      rw [value_vertex,hq q hn,zero_mul]
    · simp
  · have eq : (ordinaryNonnegativeIso ℤ ℤ P.space 1).inv z = p := by simp [z]
    dsimp only
    rw [eq]
    exact ⟨hp,hg⟩

open SmoothManifolds.OrientationData SmoothManifolds.BoundaryOrientationData

variable {P : JointTopology.Manifold 1 .halfSpace W}
    {U : JointTopology.Manifold 0 .euclidean (JointTopology.boundary P)}

theorem integralBounds [Fintype (JointTopology.boundary P)]
    (hc : IsCompact (Set.univ : Set W))
    (z : SmoothOrientation P) (d : SmoothOrientation U)
    (w : JointTopology.boundary P → ℤ) (hd : IsBoundaryOrientation z d)
    (hw : ∀ p, (w p = 1 ∨ w p = -1) ∧ IsPositive (d.val p)
          ((exteriorPower.zeroEquiv ℝ (TangentData.TangentSpace U p)).symm (w p : ℝ))) :
    Bounds ℤ (JointTopology.boundary P) w := by
  let B := JointTopology.boundary P
  let := P.topologicalManifold.hausdorff
  obtain ⟨hB,⟨A⟩,⟨T,_⟩,⟨c,_⟩,_⟩ := BoundaryClass.geometry 1 W P
  obtain ⟨o,ho⟩ := IntervalBoundary.detection W P z U d w hd hw A
  have hg := (BoundaryClass.positive ℤ 0 W B hB (BoundarySpec.underlying c) A
    (forgetSmooth T) o hc).1
  exact boundsOfLocal B w A o hg ho

end Arc

theorem endpoint : endpointType.{u} := by
  intro r n k a b c X Y _ _ A Q T s R F f g h l hX hQ hs hT hR hf ht hb hc
  obtain ⟨hcomp,P,hP,hB,fin,hw,he,hz,e,e₀,e₁⟩ :=
    endpointParity A Q T R F f g h l hX hQ hs hT hR hf ht hb hc
  refine ⟨hcomp,P,hP,hB,fin,hw,he,hz,?_⟩
  intro o D ν
  have dim := h.1
  obtain ⟨O,hO⟩ := timeFirstExists hQ o
  obtain ⟨z,hz'⟩ := orientFiber hT hR hf ht (by omega) (by omega) P hP O D ν
  obtain ⟨U,d,w,hd,hsign⟩ := orientEnds z
  have bound : Bounds ℤ (JointTopology.boundary P) w :=
    Arc.integralBounds (isCompact_iff_compactSpace.mp hcomp |>.isCompact_univ) z d w hd hsign
  refine ⟨O,z,U,d,w,hO,hz',hd,hsign,bound,?_,bound.sum_zero⟩
  obtain ⟨δ,hδ,hcoll⟩ := hc
  apply signed h l e o ν w
  · intro x
    have hf0 : (fun y => F ((e (.inl x)).val.val.1,y)) = f := by
      rw [e₀]
      exact funext fun y => (hcoll 0 y).1 hδ
    have h0 := weightAt hf hP o O hO D ν z hz' d hd (e (.inl x)) _ (-1)
      (hsign _) (.inl ⟨congrArg Prod.fst (e₀ x),rfl⟩) (hf0.symm ▸ h)
    rw [normalSign_congr o ν hf0 _ x (congrArg Prod.snd (e₀ x))] at h0
    simpa only [neg_one_mul,neg_mul,one_mul] using h0
  · intro x
    have hf1 : (fun y => F ((e (.inr x)).val.val.1,y)) = g := by
      rw [e₁]
      exact funext fun y => (hcoll 1 y).2 (by change 1 - δ < (1 : ℝ); linarith)
    have h1 := weightAt hf hP o O hO D ν z hz' d hd (e (.inr x)) _ 1
      (hsign _) (.inr ⟨congrArg Prod.fst (e₁ x),rfl⟩) (hf1.symm ▸ l)
    rw [normalSign_congr o ν hf1 _ x (congrArg Prod.snd (e₁ x))] at h1
    simpa only [one_mul] using h1
end JointTopology.Endpoint
