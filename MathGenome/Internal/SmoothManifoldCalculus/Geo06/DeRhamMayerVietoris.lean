import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamMayerVietoris
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence

/-! The Mayer–Vietoris long exact sequence on ordinary de Rham cohomology. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo06.DeRhamMayerVietoris

open CategoryTheory
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.DeRhamData SmoothManifolds.MayerVietorisData
open Specs.Geo06.DeRhamMayerVietoris

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

private theorem productHEquiv_class (A B : Cochain.{u}) (k : ℕ) (y : (A.prod B).closed k) :
    A.productHEquiv B k ((A.prod B).classOf k y) = pairClass A B k y := rfl

theorem sequence_exists : sequence_existsType.{u} := by
  intro n a M _ S C B K O D
  let e := D.onU.complex.productHEquiv D.onV.complex
  let s := D.sequence
  refine ⟨{
    restriction := fun k => (e k).toLinearMap.comp (s.r.onH k)
    difference := fun k => (s.q.onH k).comp (e k).symm.toLinearMap
    connecting := s.delta
    restriction_class := fun k x => productHEquiv_class _ _ k (s.r.onClosed k x)
    difference_class := ?_
    connecting_class := s.delta_connecting
    injective_zero := fun _ _ h => s.initial_injective ((e 0).injective h)
    exact_middle := ?_
    exact_overlap := ?_
    exact_global := ?_ }⟩
  · intro k y
    change s.q.onH k ((e k).symm (pairClass _ _ k y)) = _
    rw [← productHEquiv_class, LinearEquiv.symm_apply_apply, ChainMap.onH_class]
  · intro k y
    change s.q.onH k ((e k).symm y) = 0 ↔ ∃ x, e k (s.r.onH k x) = y
    rw [s.exact_at_middle]
    exact exists_congr (fun x => (e k).toEquiv.eq_symm_apply)
  · intro k z
    change s.delta k z = 0 ↔ ∃ y, s.q.onH k ((e k).symm y) = z
    rw [s.exact_at_right]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨e k y, by simpa only [LinearEquiv.symm_apply_apply] using hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨(e k).symm y, hy⟩
  · intro k x
    change e (k+1) (s.r.onH (k+1) x) = 0 ↔ ∃ z, s.delta k z = x
    rw [← map_zero (e (k+1)), (e (k+1)).injective.eq_iff]
    exact s.exact_at_left k x

theorem cover_long_exact : cover_long_exactType.{u} := by
  intro n a M _ S O
  obtain ⟨C, B, ⟨K⟩⟩ := Geo06.DeRhamComplex.manifold_calculus_exists S
  obtain ⟨D, _⟩ := Geo06.DeRhamCoverExactSequence.cover_exists K O
  exact ⟨C, B, K, D, sequence_exists D⟩

theorem connecting_lift : connecting_liftType.{u} := by
  intro n a M _ S C B K O D L k γ
  refine ⟨D.sequence.surjective k γ.val, ?_⟩
  intro b hb
  have hzero : D.sequence.q.map (k+1) ((D.onU.complex.prod D.onV.complex).d k b) = 0 := by
    rw [← D.sequence.q.comm, hb]
    exact γ.property
  obtain ⟨θ, hθ⟩ := (D.sequence.exact (k+1) _).mp hzero
  have hclosed : K.d (k+1) θ = 0 := by
    change (globalComplex K).d (k+1) θ = 0
    apply D.sequence.injective (k+2)
    rw [map_zero, ← D.sequence.r.comm, hθ, Cochain.square]
  let ω : K.closed (k+1) := ⟨θ, hclosed⟩
  refine ⟨ω, ⟨hθ, L.connecting_class k γ b ω hb hθ⟩, ?_⟩
  intro η hη
  exact Subtype.ext (D.sequence.injective (k+1) (hη.1.trans hθ.symm))

private theorem onH_bijective {A B : Cochain.{u}} (f : ChainMap A B)
    (hf : ∀ k, Function.Bijective (f.map k)) (k : ℕ) : Function.Bijective (f.onH k) := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := A.class_surjective k x
    obtain ⟨y, rfl⟩ := A.class_surjective k y
    apply (A.class_eq_iff k x y).mpr
    have hxy := (B.class_eq_iff k _ _).mp h
    change f.map k x.val - f.map k y.val ∈ B.exact k at hxy
    rw [← map_sub] at hxy
    change x.val - y.val ∈ A.exact k
    cases k with
    | zero =>
      have hzero : f.map 0 (x.val - y.val) = 0 := hxy
      exact (hf 0).injective (hzero.trans (map_zero _).symm)
    | succ k =>
      obtain ⟨z, hz⟩ := hxy
      obtain ⟨w, rfl⟩ := (hf k).surjective z
      exact ⟨w, (hf (k+1)).injective ((f.comm k w).symm.trans hz)⟩
  · intro y
    obtain ⟨y, rfl⟩ := B.class_surjective k y
    obtain ⟨x, hx⟩ := (hf k).surjective y.val
    have hclosed : A.d k x = 0 := by
      apply (hf (k+1)).injective
      rw [map_zero, ← f.comm, hx]
      exact y.property
    exact ⟨A.classOf k ⟨x, hclosed⟩, congrArg (B.classOf k) (Subtype.ext hx)⟩

theorem open_cohomology_comparison : open_cohomology_comparisonType.{u} := by
  intro n a M _ S C B K U R C' B' J D
  obtain ⟨P, hP, hfield⟩ := Geo06.DeRhamCoverExactSequence.open_comparison K U R C' B' J D
  exact ⟨P, hP, hfield, fun k => LinearEquiv.ofBijective (P.onH k) (onH_bijective P hP k),
    P.onH_induced⟩

private theorem exact_of_subsingleton {X Y Z : ModuleCat.{u} ℝ} [Subsingleton Y]
    (f : X ⟶ Y) (g : Y ⟶ Z) : Function.Exact f.hom g.hom := by
  intro y
  rw [Subsingleton.elim y 0]
  exact ⟨fun _ => ⟨0, map_zero f.hom⟩, fun _ => map_zero g.hom⟩

theorem integer_exact : integer_exactType.{u} := by
  intro n a M _ S C B K O D L i
  cases i with
  | ofNat k =>
    exact ⟨L.exact_middle k, L.exact_overlap k, L.exact_global k⟩
  | negSucc j =>
    have : Subsingleton (middleTerm D (.negSucc j)) :=
      inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℝ))
    have : Subsingleton (cohomologyTerm D.onOverlap.complex (.negSucc j)) :=
      inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℝ))
    refine ⟨exact_of_subsingleton _ _, exact_of_subsingleton _ _, ?_⟩
    cases j with
    | zero =>
      intro x
      change L.restriction 0 x = 0 ↔ x ∈ Set.range (fun _ : ULift.{u} (Fin 0) → ℝ => 0)
      exact ⟨fun h => ⟨0, (L.injective_zero (h.trans (map_zero _).symm)).symm⟩,
        fun ⟨_, hx⟩ => hx ▸ map_zero _⟩
    | succ j =>
      have h : Subsingleton (Specs.Geo06.DeRhamComplex.cohomologyTerm K (.negSucc j)) :=
        inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℝ))
      exact @exact_of_subsingleton _ _ _ h _ _

theorem naturality : naturalityType.{u} := by
  intro n m a b M N _ _ S T C A B E K J O Q D G L L' f hf hU hV P
  let F := P.morphism
  let e := D.onU.complex.productHEquiv D.onV.complex
  let e' := G.onU.complex.productHEquiv G.onV.complex
  let middle (k : ℕ) := (e k).toLinearMap.comp
    ((F.middle.onH k).comp (e' k).symm.toLinearMap)
  have middle_class (k : ℕ) (x : (G.onU.complex.prod G.onV.complex).closed k) :
      middle k (pairClass G.onU.complex G.onV.complex k x) =
        pairClass D.onU.complex D.onV.complex k (F.middle.onClosed k x) := by
    change e k (F.middle.onH k ((e' k).symm (pairClass _ _ k x))) = _
    rw [← productHEquiv_class, LinearEquiv.symm_apply_apply, ChainMap.onH_class,
      productHEquiv_class]
  refine ⟨{
    global := F.left.onH
    middle := middle
    overlap := F.right.onH
    global_class := F.left.onH_induced
    middle_class := middle_class
    overlap_class := F.right.onH_induced
    restriction_comm := ?_
    difference_comm := ?_
    connecting_comm := ?_ }⟩
  · intro k x
    obtain ⟨x, rfl⟩ := (J.boundaries k).mkQ_surjective x
    calc
      _ = middle k (pairClass G.onU.complex G.onV.complex k (G.sequence.r.onClosed k x)) :=
        congrArg (middle k) (L'.restriction_class k x)
      _ = pairClass D.onU.complex D.onV.complex k (F.middle.onClosed k (G.sequence.r.onClosed k x)) :=
        middle_class k _
      _ = pairClass D.onU.complex D.onV.complex k (D.sequence.r.onClosed k (F.left.onClosed k x)) :=
        congrArg (pairClass _ _ k) (Subtype.ext (F.comm_r k x.val))
      _ = _ := (L.restriction_class k (F.left.onClosed k x)).symm
  · intro k y
    obtain ⟨x, hx⟩ := (G.onU.complex.prod G.onV.complex).class_surjective k ((e' k).symm y)
    have hy : y = pairClass G.onU.complex G.onV.complex k x := by
      rw [← productHEquiv_class, hx, LinearEquiv.apply_symm_apply]
    rw [hy]
    calc
      _ = F.right.onH k (G.onOverlap.complex.classOf k (G.sequence.q.onClosed k x)) :=
        congrArg (F.right.onH k) (L'.difference_class k x)
      _ = D.onOverlap.complex.classOf k (D.sequence.q.onClosed k (F.middle.onClosed k x)) :=
        congrArg (D.onOverlap.complex.classOf k) (Subtype.ext (F.comm_q k x.val))
      _ = L.difference k (pairClass D.onU.complex D.onV.complex k (F.middle.onClosed k x)) :=
        (L.difference_class k _).symm
      _ = _ := congrArg (L.difference k) (middle_class k x).symm
  · intro k z
    rw [G.sequence.connecting_unique L'.connecting L'.connecting_class,
      D.sequence.connecting_unique L.connecting L.connecting_class]
    exact F.delta_natural k z

theorem naturality_exists : naturality_existsType.{u} := by
  intro n m a b M N _ _ S T C A B E K J O Q D G L L' f hf hU hV
  obtain ⟨P⟩ := Geo06.DeRhamCoverExactSequence.pullback_exists D G f hf hU hV
  exact ⟨P, naturality L L' f hf hU hV P⟩

theorem integer_naturality : integer_naturalityType.{u} := by
  intro n m a b M N _ _ S T C A B E K J O Q D G L L' f hf hU hV P F i
  cases i with
  | ofNat k =>
    exact ⟨ModuleCat.hom_ext (LinearMap.ext (F.restriction_comm k)),
      ModuleCat.hom_ext (LinearMap.ext (F.difference_comm k)),
      ModuleCat.hom_ext (LinearMap.ext (F.connecting_comm k))⟩
  | negSucc j =>
    simp only [LongExactSequence.restrictionZ, LongExactSequence.differenceZ,
      LongExactSequence.connectingZ, Natural.globalZ, Natural.middleZ, Natural.overlapZ,
      Limits.zero_comp, and_self]

end Geo06.DeRhamMayerVietoris
