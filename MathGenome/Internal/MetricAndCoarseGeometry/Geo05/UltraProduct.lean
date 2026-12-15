import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ProductMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Ultralimit

open Filter
open scoped BigOperators Topology

namespace Geo05.UltraProduct

open ProductMetric

universe u v

variable {J : Type u} [Fintype J] {X : ℕ → J → Type v} [∀ i j, MetricSpace (X i j)]
variable (o : ∀ i j, X i j)

local notation "Y" => (fun i => FiniteProduct (X i))
local notation "p" => (fun i => finitePoint (o i))

theorem admissibleIff (x : ∀ i, FiniteProduct (X i)) :
    (∃ B : ℝ, ∀ i, dist (x i) (finitePoint (o i)) ≤ B) ↔
      (∀ j, ∃ B : ℝ, ∀ i, dist (x i j) (o i j) ≤ B) := by
  constructor
  · rintro ⟨B, hB⟩ j
    exact ⟨B, fun i => (PiLp.dist_apply_le (x i) (finitePoint (o i)) j).trans (hB i)⟩
  · intro h
    choose B hB using h
    refine ⟨Real.sqrt (∑ j, B j ^ (2 : ℕ)), fun i => ?_⟩
    rw [finiteDist]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun j _ =>
      (sq_le_sq₀ dist_nonneg (dist_nonneg.trans (hB j i))).2 (hB j i)

private def projectSequence (x : AdmissibleSequence Y p) (j : J) :
    AdmissibleSequence (fun i => X i j) (fun i => o i j) :=
  ⟨fun i => x.val i j, (admissibleIff o x.val).1 x.property j⟩

variable (ω : Ultrafilter ℕ)

local notation "U" => (fun j => Ultralimit ω (fun i => X i j) (fun i => o i j))

private noncomputable def tupleOfClasses (x : AdmissibleSequence Y p) : FiniteProduct U :=
  finitePoint (fun j => ultralimitMk ω (projectSequence o x j))

private theorem dist_tupleOfClasses (x y : AdmissibleSequence Y p) :
    dist (tupleOfClasses o ω x) (tupleOfClasses o ω y) = ultraDist ω x y := by
  have hs : Tendsto (fun i => ∑ j, dist (x.val i j) (y.val i j) ^ (2 : ℕ)) ω.toFilter
      (𝓝 (∑ j, ultraDist ω (projectSequence o x j) (projectSequence o y j) ^ (2 : ℕ))) :=
    tendsto_finsetSum Finset.univ fun j _ =>
      (tendstoUltraDist ω (projectSequence o x j) (projectSequence o y j)).pow 2
  have hprod := tendstoUltraDist ω x y
  simp only [finiteDist] at hprod
  rw [finiteDist]
  change Real.sqrt (∑ j, dist (ultralimitMk ω (projectSequence o x j))
    (ultralimitMk ω (projectSequence o y j)) ^ (2 : ℕ)) = ultraDist ω x y
  simp only [ultralimitDistMk]
  exact tendsto_nhds_unique hs.sqrt hprod

private noncomputable def productMap : Ultralimit ω Y p → FiniteProduct U :=
  letI := ultraPseudoMetricSpace (X := Y) (o := p) ω
  SeparationQuotient.lift (tupleOfClasses o ω) fun x y h => by
    apply dist_eq_zero.mp
    rw [dist_tupleOfClasses]
    exact (ultralimitMkEqIff ω x y).1 (SeparationQuotient.mk_eq_mk.2 h)

private theorem productMap_mk (x : AdmissibleSequence Y p) :
    productMap o ω (ultralimitMk ω x) = tupleOfClasses o ω x :=
  rfl

private theorem productMapIsometry : Isometry (productMap o ω) := by
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨x, rfl⟩ := ultralimitMkSurjective p ω a
  obtain ⟨y, rfl⟩ := ultralimitMkSurjective p ω b
  rw [productMap_mk, productMap_mk, dist_tupleOfClasses, ultralimitDistMk]

private theorem productMapSurjective : Function.Surjective (productMap o ω) := by
  intro b
  have hb (j : J) : ∃ a : AdmissibleSequence (fun i => X i j) (fun i => o i j),
      ultralimitMk ω a = b j :=
    ultralimitMkSurjective (fun i => o i j) ω (b j)
  choose a ha using hb
  let x : ∀ i, FiniteProduct (X i) := fun i => finitePoint (fun j => (a j).val i)
  let z : AdmissibleSequence Y p :=
    ⟨x, (admissibleIff o x).2 (fun j => (a j).property)⟩
  refine ⟨ultralimitMk ω z, ?_⟩
  rw [productMap_mk]
  apply PiLp.ext
  intro j
  change ultralimitMk ω (projectSequence o z j) = b j
  rw [← ha j]
  exact congrArg (ultralimitMk ω) (Subtype.ext rfl)

/-- The pointed isometric equivalence is induced by taking coordinate classes. -/
theorem pointedIsometry (_hω : FreeUltrafilter ω) :
    ∃ e : Ultralimit ω Y p ≃ᵢ FiniteProduct U,
      e (ultralimitOrigin ω p) =
        finitePoint (fun j => ultralimitOrigin ω (fun i => o i j)) ∧
      ∀ x : AdmissibleSequence Y p,
        ∃ a : ∀ j, AdmissibleSequence (fun i => X i j) (fun i => o i j),
          (∀ j i, (a j).val i = x.val i j) ∧
          e (ultralimitMk ω x) = finitePoint (fun j => ultralimitMk ω (a j)) := by
  let hi := productMapIsometry o ω
  let e : Ultralimit ω Y p ≃ᵢ FiniteProduct U :=
    ⟨Equiv.ofBijective (productMap o ω) ⟨hi.injective, productMapSurjective o ω⟩, hi⟩
  refine ⟨e, ?_, fun x => ⟨projectSequence o x, fun _ _ => rfl, productMap_mk o ω x⟩⟩
  change productMap o ω (ultralimitMk ω (admissibleOrigin p)) = _
  rw [productMap_mk]
  apply PiLp.ext
  intro j
  exact congrArg (ultralimitMk ω) (Subtype.ext rfl)

end Geo05.UltraProduct
