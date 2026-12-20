import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.MorseJumps
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.EndpointDerivative
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.InertiaCrossing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Geo0702.Index.MorseJumps

open Set Filter
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
  P202.GeodesicData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.ShortJacobi Specs.Geo0702.Index.NodalReduction
  Specs.Geo0702.Index.EndpointDerivative Specs.Geo0702.Index.MorseJumps
open Specs.Geo0702.Index.FormIndex (radical)

universe u v

/-- Differentiating the matrix coefficients defines a bilinear form even
when the vector space is given without a choice of basis. -/
private noncomputable def derivativeForm {X : Type v} [AddCommGroup X] [Module ℝ X]
    (Q : ℝ → LinearMap.BilinForm ℝ X) (r : ℝ)
    (h : ∀ x y, DifferentiableAt ℝ (fun t => Q t x y) r) :
    LinearMap.BilinForm ℝ X :=
  LinearMap.mk₂ ℝ (fun x y => deriv (fun t => Q t x y) r)
    (fun x z y => by
      simpa only [LinearMap.map_add, LinearMap.add_apply] using deriv_fun_add (h x y) (h z y))
    (fun c x y => by
      simpa only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] using
        deriv_const_mul c (h x y))
    (fun x y z => by
      simpa only [LinearMap.map_add] using deriv_fun_add (h x y) (h x z))
    (fun c x y => by
      simpa only [LinearMap.map_smul, smul_eq_mul] using deriv_const_mul c (h x y))

private theorem crossingOnOpen {X : Type v} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (Q : ℝ → LinearMap.BilinForm ℝ X) {O : Set ℝ}
    {r : ℝ} (hO : IsOpen O) (hr : r ∈ O)
    (hs : ∀ t ∈ O, (Q t).IsSymm)
    (hd : ∀ x y, ContDiffOn ℝ ∞ (fun t => Q t x y) O)
    (hn : ∀ x ∈ (Q r).ker, x ≠ 0 → deriv (fun t => Q t x x) r < 0) :
    ∀ᶠ t in 𝓝[O] r,
      (t ≠ r → radical (Q t) = ⊥) ∧
      (t < r → Specs.Geo0702.Index.FormIndex.index (Q t) = Specs.Geo0702.Index.FormIndex.index (Q r)) ∧
      (r < t → Specs.Geo0702.Index.FormIndex.index (Q t) =
        Specs.Geo0702.Index.FormIndex.index (Q r) + (Module.finrank ℝ (radical (Q r)) : ℕ∞)) := by
  have hdiff (x y : X) : DifferentiableAt ℝ (fun t => Q t x y) r :=
    ((hd x y).contDiffAt (hO.mem_nhds hr)).differentiableAt (by simp)
  exact Geo0702.Index.InertiaCrossing.crossing Q (derivativeForm Q r hdiff) O r hr hs
    (fun x y => (hd x y).of_le (by simp))
    (fun x y => (hdiff x y).hasDerivAt.hasDerivWithinAt) hn

section Geometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)}

private theorem nodalCounts (g : RiemannianMetric S) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    {t : ℝ} (γ : Segment C 0 t) (P : Partition 0 t)
    (hp : ∀ i, PositiveFixedIndex g R (pieceSegment γ P i))
    {X : Type v} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (j : X ≃ₗ[ℝ] brokenJacobi γ P R) (Q : LinearMap.BilinForm ℝ X)
    (hs : Q.IsSymm)
    (hQ : ∀ x y, Q x y = fixedIndexForm g R γ ⊤ le_top (j x).val (j y).val) :
    fixedIndex g R γ ⊤ le_top = Specs.Geo0702.Index.FormIndex.index Q ∧
      multiplicity γ R = (Module.finrank ℝ (radical Q) : Cardinal.{u}) := by
  obtain ⟨e, -, -, -, -, hsymm, hi, hn, -, -⟩ :=
    Geo0702.Index.NodalReduction.nodalReduction g C hC R hR γ P hp
  let E := e.trans j.symm
  let B := nodalForm γ P g R ((brokenJacobi γ P R).subtype.comp e.toLinearMap)
  let : FiniteDimensional ℝ (NodalValues γ P) := .of_injective E.toLinearMap E.injective
  have he (x y : NodalValues γ P) : Q (E x) (E y) = B x y := by
    rw [hQ]
    change fixedIndexForm g R γ ⊤ le_top (j (j.symm (e x))).val (j (j.symm (e y))).val = _
    rw [j.apply_symm_apply, j.apply_symm_apply]
    rfl
  obtain ⟨hi', hn'⟩ := @Geo0702.Index.FiniteInertia.congruence.{u,v}
    (NodalValues γ P) X Pi.addCommGroup (Pi.module _ _ ℝ) ‹AddCommGroup X› ‹Module ℝ X›
    ‹FiniteDimensional ℝ (NodalValues γ P)› ‹FiniteDimensional ℝ X› B Q E
    (LinearMap.BilinForm.isSymm_iff.mp hsymm) (LinearMap.BilinForm.isSymm_iff.mp hs) he
  refine ⟨hi.trans hi', ?_⟩
  have hdim : Specs.Geo0702.Index.FormIndex.nullity Q = (Module.finrank ℝ (radical Q) : Cardinal.{v}) :=
    (Module.finrank_eq_rank ℝ (radical Q)).symm
  rw [hdim, Cardinal.lift_natCast] at hn'
  rw [← Geo0702.Index.IndexRadical.nullityMultiplicity g C hC R hR γ, hn]
  exact Cardinal.lift_injective (hn'.trans (Cardinal.lift_natCast.{v, u} _).symm)

end Geometry

theorem localJumps : LocalJumps.{u} := by
  intro n M _ S g C hC R hR b Γ r hr
  obtain ⟨I, q, hI, hq, hphase⟩ := Γ.extends_geodesic
  have hb := Γ.ordered
  have hΓ : Γ = restrictSegmentValue C I q hq hb hI := by
    cases Γ with
    | mk ordered phase _ =>
      dsimp [restrictSegmentValue] at hphase ⊢
      congr 1
      exact funext fun t => (hphase t).symm
  subst Γ
  obtain ⟨h, P, O, F, hh, hO, hrO, hleft, hpos, hsub, j, Q, U, hU, hdiff, hdata, hneg, hend⟩ :=
    Geo0702.Index.EndpointDerivative.movingEndpoint g C hC R hR I q hq hb hI r hr
  have hsymm t ht := (hdata t ht).2.1
  have hcounts (t : ℝ) (ht : t ∈ O) (htb : t ∈ Ioc 0 b) :
      fixedIndex g R (initialSegment (restrictSegmentValue C I q hq hb hI) htb)
        ⊤ le_top = Specs.Geo0702.Index.FormIndex.index (Q t) ∧
      multiplicity (initialSegment (restrictSegmentValue C I q hq hb hI) htb) R =
        (Module.finrank ℝ (radical (Q t)) : Cardinal.{u}) :=
    nodalCounts g hC R hR
      (restrictSegmentValue C I q hq (hpos t ht) (hsub t ht))
      (moveRight P (hleft t ht)) (fun i => ((hdata t ht).1 i).2)
      (j t ht) (Q t) (hsymm t ht) (fun x y => ((hdata t ht).2.2 x y).2.2.1)
  have hcross := eventually_nhdsWithin_iff.mp (crossingOnOpen Q hO hrO hsymm hdiff hneg)
  have ⟨hir, hmr⟩ := hcounts r hrO hr
  dsimp only
  rw [hmr]
  refine ⟨Cardinal.natCast_lt_aleph0, ?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hO.mem_nhds hrO, hcross] with t ht hc htb _
  obtain ⟨hit, hmt⟩ := hcounts t ht htb
  rw [hmt]
  refine ⟨fun hne => ?_, fun hlt => ?_, fun hgt => ?_⟩
  · rw [(hc ht).1 hne, finrank_bot, Nat.cast_zero]
  · exact hit.trans (((hc ht).2.1 hlt).trans hir.symm)
  · simpa only [hit, hir, Cardinal.toNat_natCast] using (hc ht).2.2 hgt

theorem finiteConjugateInstants : FiniteConjugateInstants.{u} := by
  classical
  intro n M _ S g C hC R hR b γ
  let T := {t : ℝ | ∃ ht : t ∈ Ioc 0 b, conjugate (initialSegment γ ht) R}
  change T.Finite
  by_contra hfin
  have hsub : T ⊆ Icc 0 b := fun _ ⟨ht, _⟩ => ⟨ht.1.le, ht.2⟩
  obtain ⟨r, hr, hacc⟩ := (show T.Infinite from hfin).exists_accPt_of_subset_isCompact
    isCompact_Icc hsub
  have hnear : ∀ᶠ t in 𝓝 r, t ≠ r → t ∉ T := by
    rcases hr.1.eq_or_lt with heq | hr₀
    · subst r
      obtain ⟨h, hh, hshort⟩ := Geo0702.Index.ShortJacobi.uniformPositivity g C hC R hR γ
      filter_upwards [Iio_mem_nhds hh] with t ht _ ⟨htb, J, hJ⟩
      have hp : PositiveFixedIndex g R (initialSegment γ htb) :=
        hshort htb.1 (Icc_subset_Icc le_rfl htb.2) (by simpa using (show t < h from ht).le)
      exact hJ ((Geo0702.Index.ShortJacobi.endpointInterpolation g C hC R hR _ hp).1 J)
    · have hl := eventually_nhdsWithin_iff.mp
        (localJumps g C hC R hR γ ⟨hr₀, hr.2⟩).2
      filter_upwards [hl] with t ht hne ⟨htb, J, hJ⟩
      have hz := (ht htb htb).1 hne
      let δ := initialSegment γ htb
      let W := jacobiFields δ R
      let K := fixedEndpoints δ W
      let fieldGroup : AddCommGroup δ.Field :=
        @Pi.addCommGroup _ _ fun s =>
          Submodule.addCommGroup (pointDerivations (germEvaluation S (δ.phase s).1))
      let fieldModule : @Module ℝ δ.Field _ fieldGroup.toAddCommMonoid :=
        @Pi.module _ _ ℝ _ _ fun s =>
          Submodule.module (pointDerivations (germEvaluation S (δ.phase s).1))
      let jacobiGroup : AddCommGroup W := @Submodule.addCommGroup ℝ δ.Field _ fieldGroup fieldModule W
      let jacobiModule : @Module ℝ W _ jacobiGroup.toAddCommMonoid :=
        @Submodule.module ℝ δ.Field _ fieldGroup.toAddCommMonoid fieldModule W
      let : AddCommGroup K := @Submodule.addCommGroup ℝ W _ jacobiGroup jacobiModule K
      let : Module ℝ K := @Submodule.module ℝ W _ jacobiGroup.toAddCommMonoid jacobiModule K
      exact hJ ((rank_zero_iff_forall_zero (R := ℝ) (M := K)).mp hz J)
  exact (accPt_iff_frequently.mp hacc) (hnear.mono fun _ h ht => h ht.1 ht.2)

end Geo0702.Index.MorseJumps
