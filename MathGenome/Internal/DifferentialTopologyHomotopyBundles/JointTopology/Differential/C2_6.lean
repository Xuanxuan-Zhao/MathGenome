import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DEndpointCount
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Approx
import Mathlib.Topology.Homotopy.Basic

namespace JointTopology.Differential
open SmoothManifolds ModelData TangentData OrientationData BoundaryOrientationData DetData CountData
  SmoothManifolds.TransverseHomotopy Set Topology
open scoped SmoothManifolds.BoundaryConeData
universe u
variable {r n k : ℕ} {a b c : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Manifold r a X} {T : Manifold n b Y} {s : Set Y} {R : Manifold k c s}

private theorem finiteFiber (hA : IsClosedManifold A) (dim : k + r = n)
    (hs : IsClosed s) (hT : IsBoundaryless T) (hR : IsBoundaryless R)
    (he : IsSmoothEmbedding R T Subtype.val) (f : X → Y) (hf : IsSmooth A T f)
    (ht : IsTransverse A T R f) : (f ⁻¹' s).Finite := by
  have hb : IsBoundaryTransverse A T R f := by
    intro x hx
    rw [hA.2] at hx
    exact False.elim hx
  obtain ⟨_,_,P,_⟩ := Transverse.preimage A T R f hT hR he hf ht hb
  rw [show r - (n-k) = 0 by omega] at P
  have : DiscreteTopology ↥(f ⁻¹' s) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro p
    obtain ⟨e,_,hp⟩ := P.smoothStructure.property.1.1 p
    have h : e.source = {p} := by
      ext q
      refine ⟨fun hq => e.injOn hq hp ?_, ?_⟩
      · exact Subtype.ext (Subsingleton.elim _ _)
      · rintro rfl
        exact hp
    exact h ▸ e.open_source
  have := hA.1
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  have := isCompact_iff_compactSpace.mp (hs.preimage hc).isCompact
  exact finite_coe_iff.mp (finite_of_compact_of_discrete)

private theorem compareCounts (hA : IsClosedManifold A)
    (hs : IsClosed s) (hT : IsBoundaryless T) (hR : IsBoundaryless R)
    (f g : X → Y) (h : HasFiniteTransversePreimageValue A T R f)
    (l : HasFiniteTransversePreimageValue A T R g) (H : unitInterval × X → Y)
    (hc : Continuous H) (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x) :
    modTwoCountValue A T R f h = modTwoCountValue A T R g l ∧
    ∀ (o : SmoothOrientation A) (D : ∀ y : s, TangentData.TangentSpace R y →ₗ[ℝ] TangentData.TangentSpace T y.val)
      (ν : Coorientation R T Subtype.val D),
      signedCountValue A T R o ν f h = signedCountValue A T R o ν g l := by
  -- Approximation only requires smooth extensions of the restrictions.
  obtain ⟨K,hK,eqK,_⟩ := Approx.collarApproximation A T {0} {1} f g H univ
    hA.2 hT isClosed_singleton isClosed_singleton (disjoint_singleton.mpr zero_ne_one)
    h.2.2.1 l.2.2.1 hc (by rintro t rfl; exact h0) (by rintro t rfl; exact h1)
    isOpen_univ (fun _ => mem_univ _)
  have hk : IsSmoothHomotopy A T f g K :=
    ⟨hK, fun x => (eqK (show (0,x) ∈ _ from Or.inl rfl)).trans (h0 x),
      fun x => (eqK (show (1,x) ∈ _ from Or.inr rfl)).trans (h1 x)⟩
  obtain ⟨E,I,C,Q,ae,ea,hi,hq,G,_,⟨δ,pos,col⟩,sm,tr,bt,_⟩ :=
    fixedEndpointTransversality A T R hA.1 hA.2 hT hs hR h.2.1 f g K hk h.2.2.2.1 l.2.2.2.1
  have cyl : Endpoint.Cylinder A Q := by
    refine ⟨⟨E,I,C,ae,ea,hi,hq⟩, (cylinder_boundary E I C Q hi hq).trans ?_⟩
    ext z
    simp
  obtain ⟨_,P,_,_,fin,_,par,even,sgn⟩ :=
    Endpoint.endpoint A Q T R G f g h l hA cyl hs hT hR sm tr bt
      ⟨δ,pos, fun t x => ⟨fun ht => (col t x).1 ht.le, fun ht => (col t x).2 ht.le⟩⟩
  constructor
  · exact ((eq_neg_of_add_eq_zero_left (par.symm.trans even)).trans
      (ZMod.neg_eq_self_mod_two _)).symm
  · intro o D ν
    obtain ⟨_,_,_,_,_,_,_,_,_,_,signs,zero⟩ := sgn o D ν
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (signs.symm.trans zero)).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))).symm

private theorem joinRepresentatives {f g j : X → Y}
    (hf : IsSmooth A T f) (hg : IsSmooth A T g) (hj : IsSmooth A T j)
    {H K : unitInterval × X → Y} (hc : Continuous H)
    (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x)
    (hk : IsSmoothHomotopy A T f j K) :
    ∃ L : unitInterval × X → Y, Continuous L ∧ (∀ x, L (0,x) = g x) ∧
      (∀ x, L (1,x) = j x) := by
  let F : C(X,Y) := ⟨f,continuous_iff_continuousAt.mpr fun x => (hf x).1⟩
  let G : C(X,Y) := ⟨g,continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
  let J : C(X,Y) := ⟨j,continuous_iff_continuousAt.mpr fun x => (hj x).1⟩
  let U : F.Homotopy G := ⟨⟨H,hc⟩,h0,h1⟩
  let V : F.Homotopy J := ⟨⟨K,hk.1.1⟩,hk.2.1,hk.2.2⟩
  let L := U.symm.trans V
  exact ⟨L,L.continuous,L.map_zero_left,L.map_one_left⟩

theorem countInvariance : countInvarianceType.{u} := by
  intro r n k a b c X Y _ _ A T s R hA dim hs hT hR he
  have fin := finiteFiber hA dim hs hT hR he
  have inv := compareCounts (R := R) hA hs hT hR
  refine ⟨fin,inv,?_⟩
  intro f hf
  have pert : ∀ W ∈ @nhds _ (smoothTopology A T) (show SmoothMaps A T from ⟨f,hf⟩),
      ∃ g : SmoothMaps A T, g ∈ W ∧ HasFiniteTransversePreimageValue A T R g.val ∧
        ∃ H, IsSmoothHomotopy A T f g.val H := by
    intro W hw
    obtain ⟨g,gw,gt,_,_,_,_,_,H,hH,_⟩ :=
      relativeTransversality A T R hA.1 hT hs hR he f hf ∅ isClosed_empty
        (fun _ hx => False.elim hx) (fun _ hx => False.elim hx) W hw
    exact ⟨g,gw,⟨dim,he,g.property,gt,fin _ g.property gt⟩,H,hH⟩
  obtain ⟨j,_,hj,K,hK⟩ := pert univ Filter.univ_mem
  refine ⟨pert,?_,?_⟩
  · refine ⟨_,⟨j.val,hj,K,hK.1.1,hK.2.1,hK.2.2,rfl⟩,?_⟩
    rintro z ⟨g,hg,H,hc,h0,h1,rfl⟩
    obtain ⟨L,hl,l0,l1⟩ := joinRepresentatives hf hg.2.2.1 j.property hc h0 h1 hK
    exact (inv g j.val hg hj L hl l0 l1).1
  · intro o D ν
    refine ⟨_,⟨j.val,hj,K,hK.1.1,hK.2.1,hK.2.2,rfl⟩,?_⟩
    rintro z ⟨g,hg,H,hc,h0,h1,rfl⟩
    obtain ⟨L,hl,l0,l1⟩ := joinRepresentatives hf hg.2.2.1 j.property hc h0 h1 hK
    exact (inv g j.val hg hj L hl l0 l1).2 o D ν

end JointTopology.Differential
