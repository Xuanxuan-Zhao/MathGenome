import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricDuality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.DualRealization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GlobalReflections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CurvatureHolonomy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricTypeSigns
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

namespace GeoEleven.SymmetricDuality

open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.EffectiveSymmetricAlgebra Specs.GeoEleven.GlobalSymmetryDefs
open Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.D01.SymmetricTypeSigns (PointwiseSigns)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open private agrees_on_normal_ball from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GlobalReflections
open private pointwiseSigns from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricTypeSigns

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V} {S : W →ₗ[ℝ] W →ₗ[ℝ] Module.End ℝ W}
  {g : V → V → ℝ} {h : W → W → ℝ}

private theorem effectiveEquiv (A : Model R g) (B : Model S h) (t : V ≃ₗ[ℝ] W)
    (ht : ∀ x y z, S (t x) (t y) (t z) = t (R x y z)) :
    letI := A.lieRing
    letI := A.lieAlgebra
    letI := B.lieRing
    letI := B.lieAlgebra
    ∃ e : (A.isotropy × V) ≃ₗ⁅ℝ⁆ (B.isotropy × W),
      (∀ a, (e a).2 = t a.2) ∧
      (∀ a x, (e a).1.val (t x) = t (a.1.val x)) ∧
      (∀ a, e (A.involution a) = B.involution (e a)) := by
  letI := A.lieRing
  letI := A.lieAlgebra
  letI := B.lieRing
  letI := B.lieAlgebra
  let k := t.conj
  have hk (P : Module.End ℝ V) (x : V) : k P (t x) = t (P x) := by
    simp [k, LinearEquiv.conj_apply_apply]
  have hR (x y : V) : k (R x y) = S (t x) (t y) := by
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := t.surjective w
    exact (hk _ _).trans (ht _ _ _).symm
  have hspan : A.isotropy.toSubmodule.map k.toLinearMap = B.isotropy.toSubmodule := by
    simp only [A.span_eq, B.span_eq, curvatureSpan, Submodule.map_span]
    congr 1
    ext P
    constructor
    · rintro ⟨_, ⟨⟨x, y⟩, rfl⟩, rfl⟩
      exact ⟨(t x, t y), (hR x y).symm⟩
    · rintro ⟨⟨x, y⟩, rfl⟩
      obtain ⟨x, rfl⟩ := t.surjective x
      obtain ⟨y, rfl⟩ := t.surjective y
      exact ⟨R x y, ⟨(x, y), rfl⟩, hR x y⟩
  let f : A.isotropy ≃ₗ[ℝ] B.isotropy :=
    k.ofSubmodules A.isotropy.toSubmodule B.isotropy.toSubmodule hspan
  have hf (a : A.isotropy) : (f a).val = k a.val := rfl
  let e : (A.isotropy × V) ≃ₗ[ℝ] (B.isotropy × W) := f.prodCongr t
  have he (a b : A.isotropy × V) : e (A.bracket a b) = B.bracket (e a) (e b) := by
    apply Prod.ext
    · apply Subtype.ext
      change (f (A.bracket a b).1).val = (B.bracket (f a.1, t a.2) (f b.1, t b.2)).1.val
      rw [hf, A.bracket_first, B.bracket_first, hf, hf, map_sub, hR]
      exact congrArg (fun P : Module.End ℝ W ↦ P - S (t a.2) (t b.2))
        (t.lieConj.map_lie a.1.val b.1.val)
    · change t (A.bracket a b).2 = (B.bracket (f a.1, t a.2) (f b.1, t b.2)).2
      rw [A.bracket_second, B.bracket_second, hf, hf, hk, hk, map_sub]
  let E : (A.isotropy × V) ≃ₗ⁅ℝ⁆ (B.isotropy × W) :=
    { e with map_lie' := fun {a b} ↦ he a b }
  refine ⟨E, fun _ ↦ rfl, fun a x ↦ ?_, fun a ↦ ?_⟩
  · change (f a.1).val (t x) = t (a.1.val x)
    rw [hf, hk]
  · exact Prod.ext rfl (map_neg t a.2)

end Algebra

section Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "Metric" => RiemannianMetricData (M := M) I
local notation "Conn" => AffineConnectionValue (M := M) I
local notation "Curv" => CurvatureTensorData (M := M) I

private theorem parallel_of_symmetric {g : Metric} {C : Conn} {R : Curv}
    (hC : IsLeviCivitaValue g C) (hR : RepresentsAffineCurvatureValue C R)
    (hSym : IsGloballySymmetricValue g) : HasParallelCurvatureValue C R := by
  apply (GlobalReflections.localCriterion g C R hC hR).mp
  intro p
  obtain ⟨s, hs⟩ := hSym p
  obtain ⟨r, b, hr, hsource, hzero, hcenter, hb⟩ := GeoEleven.NormalCoordinates.normalBall g C hC p
  refine ⟨r, b, s.val, hr, hsource, hzero, hcenter, hb,
    agrees_on_normal_ball hC hs r b hsource hb, s.val.contMDiff.contMDiffOn, ?_⟩
  intro q _ v w
  exact congrArg (fun B : TangentBilinearForm (M := M) I => B q v w) s.property

private theorem representedCurvature {g : Metric} {C : Conn} (hC : IsLeviCivitaValue g C) :
    ∃ R : Curv, RepresentsAffineCurvatureValue C R ∧
      ∀ (p : M) (x : TangentSpace I p), ∃ X : SmoothVectorFieldValue (M := M) I, X p = x := by
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, F, _, _, _, hF, _, _, _, hComp⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨R, hR⟩ := hComp g C hC
  refine ⟨R, hR.represents, fun p x ↦ ?_⟩
  exact ⟨F.symm (fieldLift p (L p x)), (L p).injective (by
    rw [← hF, F.apply_symm_apply, fieldLift_value])⟩

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local notation "J" => 𝓘(ℝ, F)

private theorem ricci_reversed (R : Curv) (S : CurvatureTensorData (M := N) J) (p : M) (o : N)
    (t : TangentSpace I p ≃ₗ[ℝ] TangentSpace J o)
    (ht : ∀ x y z, S.val o (t x) (t y) (t z) = t (-(R.val p x y z))) :
    ∀ y z, ricciValue S o (t y) (t z) = -ricciValue R p y z := by
  intro y z
  let A := ((R.val p).flip y).flip z
  let B := ((S.val o).flip (t y)).flip (t z)
  have hB : B = t.conj (-A) := by
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := t.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact ht x y z
  change LinearMap.trace ℝ _ B = -LinearMap.trace ℝ _ A
  rw [hB, LinearMap.trace_conj', map_neg]

variable [SimplyConnectedSpace M] [SimplyConnectedSpace N]

private theorem irreducible_of_reversed
    {g : Metric} {C : Conn} {R : Curv} (hC : IsLeviCivitaValue g C)
    (hR : RepresentsAffineCurvatureValue C R) (hpR : HasParallelCurvatureValue C R)
    {h : RiemannianMetricData (M := N) J} {D : AffineConnectionValue (M := N) J}
    {S : CurvatureTensorData (M := N) J} (hD : IsLeviCivitaValue h D)
    (hS : RepresentsAffineCurvatureValue D S) (hpS : HasParallelCurvatureValue D S)
    (p : M) (o : N) (t : TangentSpace I p ≃ₗ[ℝ] TangentSpace J o)
    (ht : ∀ x y z, S.val o (t x) (t y) (t z) = t (-(R.val p x y z)))
    (hIrr : HolonomyIrreducibleAtValue g C hC p) :
    HolonomyIrreducibleAtValue h D hD o := by
  refine ⟨t.finrank_eq ▸ hIrr.1, fun W hW ↦ ?_⟩
  have hstable := (CurvatureHolonomy.holonomyInvariant_iff_curvature_stable
    h D (show IsLeviCivitaConnectionValue h D from hD) S hS hpS o W).mp hW
  let U := W.comap t.toLinearMap
  have hU : HolonomyInvariantValue g C hC p U := by
    apply (CurvatureHolonomy.holonomyInvariant_iff_curvature_stable
      g C (show IsLeviCivitaConnectionValue g C from hC) R hR hpR p U).mpr
    intro x y z hz
    change t z ∈ W at hz
    change t (R.val p x y z) ∈ W
    have hn := hstable (t x) (t y) (t z) hz
    rw [ht, map_neg] at hn
    exact (Submodule.neg_mem_iff W).mp hn
  have he := hIrr.2 U hU
  rw [show U = W.map t.symm.toLinearMap from Submodule.comap_equiv_eq_map_symm t W,
    Submodule.map_eq_bot_iff, Submodule.map_eq_top_iff] at he
  exact he

private theorem oppositeType
    {g : Metric} {C : Conn} {R : Curv} (hC : IsLeviCivitaValue g C)
    (hR : RepresentsAffineCurvatureValue C R) (hpR : HasParallelCurvatureValue C R)
    {h : RiemannianMetricData (M := N) J} {D : AffineConnectionValue (M := N) J}
    {S : CurvatureTensorData (M := N) J} (hD : IsLeviCivitaValue h D)
    (hS : RepresentsAffineCurvatureValue D S) (hpS : HasParallelCurvatureValue D S)
    (p : M) (o : N) (t : TangentSpace I p ≃ₗ[ℝ] TangentSpace J o)
    (hReverse : ∀ x y z, S.val o (t x) (t y) (t z) = t (-(R.val p x y z)))
    (hmetric : ∀ x y, h.inner o (t x) (t y) = g.inner p x y)
    (hIrr : HolonomyIrreducibleAtValue g C hC p)
    (c₀ : ℝ) (hc₀ : c₀ ≠ 0) (hRic : ∀ x y, ricciValue R p x y = c₀ * g.inner p x y) :
    ¬ IsFlatValue S ∧ HolonomyIrreducibleAtValue h D hD o ∧
    (∀ q x y, ricciValue S q x y = -c₀ * h.inner q x y) ∧
    ∀ q, ∃ A : Model (S.val q) (fun x y ↦ h.inner q x y),
      PointwiseSigns h S q (-c₀) A := by
  have hRic' (x y : TangentSpace 𝓘(ℝ, E) p) :
      ricciValue S o (t x) (t y) = -c₀ * h.inner o (t x) (t y) := by
    rw [ricci_reversed R S p o t hReverse, hRic, hmetric, neg_mul]
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hIrr.1
  have hdiag := hRic' x x
  have hpos : 0 < h.inner o (t x) (t x) :=
    h.pos o _ (fun h ↦ hx (t.injective (h.trans t.map_zero.symm)))
  have hNonflat' : ¬ IsFlatValue S := by
    intro hflat
    have hzero : ((S.val o).flip (t x)).flip (t x) = 0 := by
      apply LinearMap.ext
      intro w
      simp [hflat o]
    have htrace : ricciValue S o (t x) (t x) = 0 := by
      change LinearMap.trace ℝ _ (((S.val o).flip (t x)).flip (t x)) = 0
      rw [hzero, map_zero]
    exact mul_ne_zero (neg_ne_zero.mpr hc₀) hpos.ne' (hdiag.symm.trans htrace)
  have hIrr' := irreducible_of_reversed hC hR hpR hD hS hpS p o t hReverse hIrr
  obtain ⟨d, hd, hRicAll, hSigns⟩ :=
    D01.SymmetricTypeSigns.classification h D S hD hS hpS hNonflat' o hIrr'
  have hdEq : d = -c₀ := by
    have hmul := ((hRicAll o (t x) (t x)).symm.trans hdiag)
    exact (mul_left_inj' hpos.ne').mp hmul
  subst d
  exact ⟨hNonflat', hIrr', hRicAll, hSigns⟩

end Geometry

theorem duality : Specs.GeoEleven.SymmetricDuality.dualityType := by
  intro E M _ _ _ _ _ _ _ _ _ g C R hC hR hSym hNonflat p hIrr
  have hpR := parallel_of_symmetric hC hR hSym
  obtain ⟨c₀, hc₀, hRic, _⟩ := D01.SymmetricTypeSigns.classification g C R hC hR hpR hNonflat p hIrr
  obtain ⟨original, dual, heq, F, G, nF, sF, fF, gG, tG, t2G, s2G, scG, cG, mG, lG,
    mark, σ, hσinv, hσ, hmark, H, hH, hclosed, hSC, hT2, hSecond, B, c, m, hπ, act,
    metric, t, ht, hmetric, hSym', D, hD, hCurv⟩ :=
    DualRealization.realization g C R hC hR hpR p
  letI := hSC
  letI := hT2
  letI := hSecond
  letI := c
  letI := m
  let o : G ⧸ H := QuotientGroup.mk (1 : G)
  have hComplete := SymmetricComplete.complete hSym'
  obtain ⟨S, hS, hfields⟩ := representedCurvature hD
  have hpS := parallel_of_symmetric hD hS hSym'
  have hReverse (x y z : TangentSpace 𝓘(ℝ, E) p) :
      S.val o (t x) (t y) (t z) = t (-(R.val p x y z)) := by
    obtain ⟨X, hX⟩ := hfields o (t x)
    obtain ⟨Y, hY⟩ := hfields o (t y)
    obtain ⟨Z, hZ⟩ := hfields o (t z)
    rw [← hX, ← hY, ← hZ, hS X Y Z o]
    exact hCurv x y z X Y Z hX hY hZ
  obtain ⟨hNonflat', hIrr', hRicAll, hSigns⟩ :=
    oppositeType hC hR hpR hD hS hpS p o t hReverse hmetric hIrr c₀ hc₀ (hRic p)
  obtain ⟨A, hA⟩ := hSigns o
  refine ⟨c₀, hc₀, hRic, original, dual, pointwiseSigns g R p c₀ original hc₀ (hRic p),
    heq, F, G, nF, sF, fF, gG, tG, t2G, s2G, scG, cG, mG, lG,
    mark, σ, hσinv, hσ, hmark, H, hH, hclosed, hSC, hT2, hSecond, B, c, m, hπ, act,
    metric, t, ht, hmetric, hSym', hComplete, D, S, hD, hS, hpS, hNonflat', hIrr',
    hReverse, hRicAll, hSigns, A, hA, ?_⟩
  exact effectiveEquiv dual A t hReverse

end

end GeoEleven.SymmetricDuality
