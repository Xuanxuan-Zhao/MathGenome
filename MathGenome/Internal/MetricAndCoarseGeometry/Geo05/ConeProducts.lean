import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraProduct
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ConeProducts

open Filter
open scoped BigOperators

namespace Geo05.ConeProducts

open ProductMetric

universe u v

/-- A family of pointed isometries carries admissible sequences to admissible
sequences, with inverse given by the coordinatewise inverse isometries. -/
private def admissibleCongr {A : ℕ → Type*} {B : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, MetricSpace (B i)]
    {a : ∀ i, A i} {b : ∀ i, B i} (f : ∀ i, A i ≃ᵢ B i)
    (hf : ∀ i, f i (a i) = b i) : AdmissibleSequence A a ≃ AdmissibleSequence B b where
  toFun x := ⟨fun i => f i (x.val i), by
    obtain ⟨M, hM⟩ := x.property
    exact ⟨M, fun i => by rw [← hf i, (f i).dist_eq]; exact hM i⟩⟩
  invFun y := ⟨fun i => (f i).symm (y.val i), by
    obtain ⟨M, hM⟩ := y.property
    exact ⟨M, fun i => by
      rw [← (f i).symm_apply_apply (a i), hf i, (f i).symm.dist_eq]
      exact hM i⟩⟩
  left_inv x := Subtype.ext (funext fun i => (f i).symm_apply_apply (x.val i))
  right_inv y := Subtype.ext (funext fun i => (f i).apply_symm_apply (y.val i))

private theorem ultralimitCongr {A : ℕ → Type*} {B : ℕ → Type*}
    [∀ i, MetricSpace (A i)] [∀ i, MetricSpace (B i)]
    {a : ∀ i, A i} {b : ∀ i, B i} (f : ∀ i, A i ≃ᵢ B i)
    (hf : ∀ i, f i (a i) = b i) (ω : Ultrafilter ℕ) :
    ∃ e : Ultralimit ω A a ≃ᵢ Ultralimit ω B b,
      ∀ x : AdmissibleSequence A a, e (ultralimitMk ω x) =
        ultralimitMk ω (admissibleCongr f hf x) := by
  let g := admissibleCongr f hf
  have hd (x y : AdmissibleSequence A a) : ultraDist ω (g x) (g y) = ultraDist ω x y := by
    unfold ultraDist
    congr 1
    funext i
    exact (f i).dist_eq _ _
  let _ := ultraPseudoMetricSpace (X := A) (o := a) ω
  let F : Ultralimit ω A a → Ultralimit ω B b :=
    SeparationQuotient.lift (fun x => ultralimitMk ω (g x)) fun x y h =>
      (ultralimitMkEqIff ω _ _).2
        ((hd x y).trans ((ultralimitMkEqIff ω x y).1 (SeparationQuotient.mk_eq_mk.2 h)))
  have hm (x : AdmissibleSequence A a) : F (ultralimitMk ω x) = ultralimitMk ω (g x) := rfl
  have hi : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨x, rfl⟩ := ultralimitMkSurjective a ω x
    obtain ⟨y, rfl⟩ := ultralimitMkSurjective a ω y
    rw [hm, hm, ultralimitDistMk, ultralimitDistMk, hd]
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨y, rfl⟩ := ultralimitMkSurjective b ω y
    obtain ⟨x, hx⟩ := g.surjective y
    exact ⟨ultralimitMk ω x, (hm x).trans (congrArg (ultralimitMk ω) hx)⟩
  exact ⟨⟨Equiv.ofBijective F ⟨hi.injective, hs⟩, hi⟩, hm⟩

variable {J : Type u} [Fintype J] {X : J → Type v} [∀ j, MetricSpace (X j)]

/-- The identity on the underlying tuple commutes with positive rescaling. -/
private def scaledProduct (r : ℝ) (hr : 0 < r) :
    Scaled (FiniteProduct X) r hr ≃ᵢ FiniteProduct (fun j => Scaled (X j) r hr) where
  toEquiv :=
    ((Scaled.equiv (FiniteProduct X) r hr).symm.trans (WithLp.equiv 2 _)).trans
      ((Equiv.piCongrRight (fun j => Scaled.equiv (X j) r hr)).trans (WithLp.equiv 2 _).symm)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [finiteDist, Scaled.dist_eq, finiteDist]
    change Real.sqrt (∑ j, (dist (x.unscaled j) (y.unscaled j) / r) ^ (2 : ℕ)) = _
    simp only [div_pow, ← Finset.sum_div, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]

local notation "p" o => (fun i => finitePoint (o i))

/-- A finite product of cones at common scales is the cone of the square-sum
product, with the equivalence induced by projecting sequences. -/
theorem pointedIsometry (o : ℕ → ∀ j, X j) (ω : Ultrafilter ℕ)
    (hω : FreeUltrafilter ω) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop) :
    ∃ e : Cone ω (FiniteProduct X) (p o) r hω hr hrInf ≃ᵢ
        FiniteProduct (fun j => Cone ω (X j) (fun i => o i j) r hω hr hrInf),
      e (coneOrigin ω (p o) hω hr hrInf) =
        finitePoint (fun j => coneOrigin ω (fun i => o i j) hω hr hrInf) ∧
      ∀ x : ConeSequence (FiniteProduct X) (p o) r,
        ∃ a : ∀ j, ConeSequence (X j) (fun i => o i j) r,
          (∀ j i, (a j).val i = x.val i j) ∧
          e (coneMk ω hω hr hrInf x) = finitePoint (fun j => coneMk ω hω hr hrInf (a j)) := by
  let b (i : ℕ) (j : J) := Scaled.equiv (X j) (r i) (hr i) (o i j)
  let f (i : ℕ) := scaledProduct (X := X) (r i) (hr i)
  have hf (i : ℕ) :
      f i (Scaled.equiv (FiniteProduct X) (r i) (hr i) (finitePoint (o i))) =
        finitePoint (b i) := rfl
  obtain ⟨e₁, he₁⟩ := ultralimitCongr f hf ω
  obtain ⟨e₂, he₂o, he₂⟩ := UltraProduct.pointedIsometry b ω hω
  refine ⟨e₁.trans e₂, ?_, ?_⟩
  · have hbase :
        admissibleCongr f hf
            (admissibleOrigin (fun i =>
              Scaled.equiv (FiniteProduct X) (r i) (hr i) (finitePoint (o i)))) =
          admissibleOrigin (fun i => finitePoint (b i)) :=
      Subtype.ext (funext hf)
    change e₂ (e₁ (ultralimitMk ω (admissibleOrigin _))) = _
    rw [he₁, hbase]
    exact he₂o
  · intro x
    let z := coneSequenceEquiv hr x
    obtain ⟨a, ha, hea⟩ := he₂ (admissibleCongr f hf z)
    refine ⟨fun j => (coneSequenceEquiv hr).symm (a j), ?_, ?_⟩
    · intro j i
      exact congrArg Scaled.unscaled (ha j i)
    · change e₂ (e₁ (ultralimitMk ω z)) = _
      rw [he₁, hea]
      apply PiLp.ext
      intro j
      change ultralimitMk ω (a j) =
        ultralimitMk ω (coneSequenceEquiv hr ((coneSequenceEquiv hr).symm (a j)))
      rw [Equiv.apply_symm_apply]

end Geo05.ConeProducts
