import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_RECTIFIABLE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BoundaryOfSet

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace A056.RectifiableCurrents

/-- Specialize the countable point sum to one family and identify the
resulting current by uniqueness of its values on test forms. -/
theorem pointMass : RectifiableCurrentsSpec.pointMass := by
  intro N U b T w hu hc hw ht
  let a : ℕ → E N → ℝ := fun i => if i = 0 then w else 0
  have ha (i) : Function.support (a i) ⊆ U ∧ (Function.support (a i)).Countable := by
    by_cases hi : i = 0
    · simpa [a, hi] using And.intro hu hc
    · simp [a, hi]
  have hz (hb : b = true) (i : ℕ) (x : E N) : ∃ z : ℤ, a i x = z := by
    subst b
    by_cases hi : i = 0
    · simpa [a, hi] using hw.1 x
    · exact ⟨0, by simp [a, hi]⟩
  have hl (K : Set (E N)) (hk : IsCompact K) (hku : K ⊆ U) :
      (∑' i, ∑' x : K, ENNReal.ofReal |a i x|) < ⊤ := by
    have hs : Summable (fun x : K => ‖w x‖) := by
      cases b
      · simpa only [Real.norm_eq_abs] using hw K hk hku
      · apply summable_of_hasFiniteSupport
        apply ((hw.2 K hk hku).preimage (f := fun x : K => x.val)
          Subtype.val_injective.injOn).subset
        intro x hx
        exact ⟨x.property, fun he => hx (by simp [he])⟩
    rw [tsum_eq_single 0 (fun i hi => by simp [a, hi])]
    apply lt_top_iff_ne_top.mpr
    simpa only [a, if_true, ← Real.norm_eq_abs, ofReal_norm] using
      (tsum_enorm_ne_top_iff_summable_norm (f := fun x : K => w x)).mpr hs
  obtain ⟨v,S,hv,_,hs,hm⟩ := OrientedSuperposition.points (U := U) (b := b) a ha hz hl
  have he : v = w := by
    funext x
    apply (hv x).unique
    simpa [a, ite_apply] using hasSum_ite_eq (0 : ℕ) (w x)
  subst v
  have hst : S = T := ContinuousLinearMap.ext fun α => (hs α).1.unique (ht α)
  subst S
  exact hm

theorem finiteMass : RectifiableCurrentsSpec.finiteMass := by
  intro N U m b T h
  rcases h with rfl | ⟨rfl,w,hu,hc,hw,ht⟩ | ⟨M,θ,ξ,hc,rfl⟩
  · intro V _ _
    simp [currentMassOn]
  · exact (pointMass (b := b) hu hc hw ht).choose
  · exact (OrientedSuperposition.mass hc).choose

theorem integral : RectifiableCurrentsSpec.integral := by
  intro N U m T
  exact ⟨fun h => h.2, fun h => ⟨⟨finiteMass h.1, finiteMass h.2⟩, h⟩⟩

theorem representation : RectifiableCurrentsSpec.representation :=
  ⟨fun {_ _ _} => Or.inl rfl, current_outside, currentBoundary_degreeZero,
    fun {_ _ _ _} => ⟨Iff.rfl, Iff.rfl⟩, orientedCurrent_apply, OrientedSuperposition.mass,
    pointMass, finiteMass, integral⟩

theorem signedSums : RectifiableCurrentsSpec.signedSums :=
  ⟨OrientedSuperposition.orientation, OrientedSuperposition.superposition,
    OrientedSuperposition.points⟩

theorem perimeter : RectifiableCurrentsSpec.perimeter := by
  refine ⟨BoundaryOfSet.top, BoundaryOfSet.boundary, ?_⟩
  intro N s hs
  obtain ⟨ht, _, hzero⟩ := BoundaryOfSet.top hs.2.1
  refine integral.mpr ⟨ht, ?_⟩
  cases N with
  | zero => exact Or.inl (hzero rfl)
  | succ k =>
    obtain ⟨⟨μ,ν,hν⟩,hb⟩ := BoundaryOfSet.boundary hs
    obtain ⟨ξ,_,_,_,hr,_⟩ := hb hν
    exact hr

end A056.RectifiableCurrents
