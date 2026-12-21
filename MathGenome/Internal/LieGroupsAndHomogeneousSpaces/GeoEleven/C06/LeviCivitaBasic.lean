import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GenomeMetrics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConnectionForms

open Bundle Filter
open scoped ContDiff Manifold Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.ConnectionData P202.TorsionMetricData P202.MetricData
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GenomeMetrics
open Specs.GeoEleven.LeviCivitaBasic

namespace GeoEleven.LeviCivitaBasic

open GenomeAtlas GenomeTangent

abbrev IsLeviCivita : IsLeviCivitaType := @IsLeviCivitaValue

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E]

local notation "I" => 𝓘(ℝ, E)
local notation "V" => SmoothVectorField (M := M) I
local notation "Conn" => AffineConnection (M := M) I
local notation "Metric" => RiemannianMetricData (M := M) I

variable [T2Space M] [SecondCountableTopology M]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem comparison {n : ℕ} (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M) (hS : Matches a S) :
    ∃ (L : FiberComparison E S) (F : V ≃ₗ[ℝ] Field S)
      (D : Conn ≃ Connection (tangentBundle S))
      (e : Metric ≃ P202.MetricData.RiemannianMetric S),
      (∀ p, Evaluates p (L p)) ∧
      (∀ X p, (F X).val p = L p (X p)) ∧
      (∀ C X Y, F (C.cov X Y) = (D C).cov (F X) (F Y)) ∧
      (∀ g, PairingsAgree L g (e g)) ∧
      (∀ g C, IsLeviCivitaValue g C ↔ P202.LeviCivitaData.IsLeviCivita (e g) (D C)) ∧
      (∀ g C, IsLeviCivitaValue g C → ∀ (X Y Z : V) (p : M),
        2 * g.inner p (C.cov X Y p) (Z p) =
          (show ℝ from mfderiv I 𝓘(ℝ) (fun q => g.inner q (Y q) (Z q)) p (X p)) +
          (show ℝ from mfderiv I 𝓘(ℝ) (fun q => g.inner q (Z q) (X q)) p (Y p)) -
          (show ℝ from mfderiv I 𝓘(ℝ) (fun q => g.inner q (X q) (Y q)) p (Z p)) -
          g.inner p (X p) (smoothFieldBracketValue Y Z p) +
          g.inner p (Y p) (smoothFieldBracketValue Z X p) +
          g.inner p (Z p) (smoothFieldBracketValue X Y p)) := by
  obtain ⟨L, F, A, D, hL, hF, hA, _, hact, hb, hcov, ht, _⟩ :=
    GenomeAffine.connectionComparison a S hS
  obtain ⟨K, e, hK, he, _⟩ := GenomeMetrics.metricEquivalence a S hS
  have hLK (p : M) (v : TangentSpace I p) : K p v = L p v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    obtain ⟨r, hr⟩ : ∃ r : M → ℝ, Germ.ofFun r = u.val := Quotient.exists_rep u.val
    exact (hK p v u r hr).trans (hL p v u r hr).symm
  have hpairs (g : Metric) : PairingsAgree L g (e g) := by
    intro p v w
    rw [← hLK p v, ← hLK p w]
    exact he g p v w
  have hp (g : Metric) (Y Z : V) (p : M) :
      pairing (e g) p ((F Y).val p) ((F Z).val p) = g.inner p (Y p) (Z p) := by
    rw [hF, hF]
    exact hpairs g p (Y p) (Z p)
  have hd (g : Metric) (X Y Z : V) (p : M) :
      scalarDerivative S (fun q => pairing (e g) q ((F Y).val q) ((F Z).val q))
        p ((F X).val p) =
      mfderiv I 𝓘(ℝ) (fun q => g.inner q (Y q) (Z q)) p (X p) := by
    let B := P202.Geometry.LeviCivita.fieldPairing (e g) (F Y) (F Z)
    let f := A.symm B
    have hf : A f = B := A.apply_symm_apply B
    have hfun : (f : M → ℝ) = fun q => g.inner q (Y q) (Z q) := by
      funext q
      rw [← hA f q, hf]
      exact hp g Y Z q
    rw [← hfun]
    change scalarDerivative S B.val p ((F X).val p) = _
    rw [P202.Geometry.ConnectionForms.scalarDerivative_global, ← hf, ← hact, hA]
    rfl
  have hLC (g : Metric) (C : Conn) :
      IsLeviCivitaValue g C ↔ P202.LeviCivitaData.IsLeviCivita (e g) (D C) := by
    have htor (X Y : V) :
        affineTorsionValue C X Y = 0 ↔ torsion (D C) (F X) (F Y) = 0 := by
      rw [← ht, ← map_zero F]
      exact F.injective.eq_iff.symm
    have hmetric (X Y Z : V) (p : M) :
        (mfderiv I 𝓘(ℝ) (fun q => g.inner q (Y q) (Z q)) p (X p) =
          g.inner p (C.cov X Y p) (Z p) + g.inner p (Y p) (C.cov X Z p)) ↔
        scalarDerivative S (fun q => pairing (e g) q ((F Y).val q) ((F Z).val q))
          p ((F X).val p) =
          pairing (e g) p (((D C).cov (F X) (F Y)).val p) ((F Z).val p) +
          pairing (e g) p ((F Y).val p) (((D C).cov (F X) (F Z)).val p) := by
      rw [hd, ← hcov, ← hcov, hp, hp]
      rfl
    constructor
    · rintro ⟨hT, hM⟩
      constructor
      · intro X Y
        obtain ⟨X, rfl⟩ := F.surjective X
        obtain ⟨Y, rfl⟩ := F.surjective Y
        exact (htor X Y).mp (hT X Y)
      · intro X Y Z p
        obtain ⟨X, rfl⟩ := F.surjective X
        obtain ⟨Y, rfl⟩ := F.surjective Y
        obtain ⟨Z, rfl⟩ := F.surjective Z
        exact (hmetric X Y Z p).mp (hM X Y Z p)
    · rintro ⟨hT, hM⟩
      exact ⟨fun X Y => (htor X Y).mpr (hT (F X) (F Y)),
        fun X Y Z p => (hmetric X Y Z p).mpr (hM (F X) (F Y) (F Z) p)⟩
  refine ⟨L, F, D, e, hL, hF, hcov, hpairs, hLC, ?_⟩
  intro g C hC X Y Z p
  have hk := Geo0701.C0103.koszul_formula (e g) (D C) ((hLC g C).mp hC)
    (F X) (F Y) (F Z) p
  rw [hd g X Y Z p, hd g Y Z X p, hd g Z X Y p] at hk
  simpa only [← hcov, ← hb, hp] using hk

/-- Every smooth metric admits one metric-compatible, torsion-free connection. -/
theorem existsUnique : existsUniqueType := by
  intro E M _ _ _ _ _ _ _ _ g
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨_, _, D, e, _, _, _, _, hLC, _⟩ := comparison a S hS
  obtain ⟨C, hC, huniq⟩ := Geo0701.C0103.exists_unique (e g)
  refine ⟨D.symm C, (hLC g _).mpr ?_, ?_⟩
  · rwa [D.apply_symm_apply]
  · intro B hB
    apply D.injective
    rw [D.apply_symm_apply]
    exact huniq (D B) ((hLC g B).mp hB)

/-- The pointwise Koszul identity for the Levi-Civita connection. -/
theorem koszulFormula : koszulFormulaType := by
  intro E M _ _ _ _ _ _ _ _ g C hC X Y Z p
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨_, _, _, _, _, _, _, _, _, hk⟩ := comparison a S hS
  exact hk g C hC X Y Z p

/-- The geometric comparison sends the Levi-Civita connection to the
canonical choice used in Geo0702. -/
theorem canonicalComparison : canonicalComparisonType := by
  intro E M _ _ _ _ _ _ _ _ n a S hS
  obtain ⟨L, F, D, e, hL, hF, hcov, he, hLC, _⟩ := comparison a S hS
  refine ⟨L, F, D, e, hL, hF, hcov, he, fun g C => (hLC g C).trans ?_⟩
  let h := Geo0701.C0103.exists_unique (e g)
  let B := Specs.Geo0702.Core.Geodesics.leviCivitaConnectionValue (e g)
  have hB : P202.LeviCivitaData.IsLeviCivita (e g) B := Classical.choose_spec h.exists
  obtain ⟨K, _, hK⟩ := h
  constructor
  · intro hC
    exact (hK (D C) hC).trans (hK B hB).symm
  · intro hEq
    rw [hEq]
    exact hB

end
end GeoEleven.LeviCivitaBasic
