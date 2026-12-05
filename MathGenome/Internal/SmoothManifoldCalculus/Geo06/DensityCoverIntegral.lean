import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityCoverIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TwistedFormsOnOrientationCover
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DensityIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldTopology
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UrysohnsLemma

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Geo06.DensityCoverIntegral

open SmoothManifolds (ModelKind SmoothManifold)
open SmoothManifolds.ModelData SmoothManifolds.TangentData
open SmoothManifolds.TangentBundleData (FiberCoordinates)
open SmoothManifolds.ExteriorData SmoothManifolds.BundleOperationsData SmoothManifolds.CoveringData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationCoverData
  SmoothManifolds.OrientationProductData SmoothManifolds.MetricVolumeData
  SmoothManifolds.DensityIntegrationData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.GlobalIntegrationData
open SmoothManifolds.OrientationCover (coordinateLocal negateLocal lifted_chart_mem)
open Specs.Geo06.TwistedFormsOnOrientationCover
open Specs.Geo06.DensityCoverIntegral
open Set MeasureTheory
open scoped Classical

open private projection_surjective sheetBranch sheetChart_target chart_jacobian
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TwistedFormsOnOrientationCover

universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The support on a pair of disjoint open sets splits into closed pieces. A
continuous weight equal to one and zero on these pieces separates the form. -/
private theorem split_form [NormalSpace M] (α : CompactTopForm S)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hcover : sectionSupport α.field ⊆ U ∪ V) :
    ∃ β γ : CompactTopForm S,
      sectionSupport β.field ⊆ U ∧ sectionSupport γ.field ⊆ V ∧
      (∀ x ∈ U, β.field x = α.field x) ∧ (∀ x ∈ V, γ.field x = α.field x) ∧
      α.field = β.field + γ.field := by
  let K := sectionSupport α.field
  have hK : IsClosed K := isClosed_closure
  have hKU : K ∩ U = K ∩ Vᶜ := by
    ext x
    exact ⟨fun ⟨hx, hu⟩ => ⟨hx, fun hv => disjoint_left.mp hd hu hv⟩,
      fun ⟨hx, hv⟩ => ⟨hx, (hcover hx).resolve_right hv⟩⟩
  have hKV : K ∩ V = K ∩ Uᶜ := by
    ext x
    exact ⟨fun ⟨hx, hv⟩ => ⟨hx, fun hu => disjoint_left.mp hd hu hv⟩,
      fun ⟨hx, hu⟩ => ⟨hx, (hcover hx).resolve_left hu⟩⟩
  have hclosedU : IsClosed (K ∩ U) := hKU ▸ hK.inter hV.isClosed_compl
  have hclosedV : IsClosed (K ∩ V) := hKV ▸ hK.inter hU.isClosed_compl
  obtain ⟨g, hgV, hgU, _⟩ := exists_continuous_zero_one_of_isClosed hclosedV hclosedU
    (disjoint_left.mpr fun _ hv hu => disjoint_left.mp hd hu.2 hv.2)
  let β := SmoothManifolds.GlobalIntegrationResults.weightForm (fun x => g x) g.continuous α
  let γ := SmoothManifolds.GlobalIntegrationResults.weightForm (fun x => 1 - g x)
    (continuous_const.sub g.continuous) α
  have hzero {x : M} (hx : x ∉ K) : α.field x = 0 :=
    not_not.mp fun hn => hx (subset_closure hn)
  refine ⟨β, γ, ?_, ?_, ?_, ?_, ?_⟩
  · refine (closure_minimal (s := {x | β.field x ≠ 0}) ?_ hclosedU).trans inter_subset_right
    intro x hx
    have hα : α.field x ≠ 0 := fun hz => hx (by simp [β, SmoothManifolds.GlobalIntegrationResults.weightForm, hz])
    have hk : x ∈ K := subset_closure hα
    refine ⟨hk, (hcover hk).resolve_right ?_⟩
    intro hv
    have hg : g x = 0 := hgV ⟨hk, hv⟩
    exact hx (by simp [β, SmoothManifolds.GlobalIntegrationResults.weightForm, hg])
  · refine (closure_minimal (s := {x | γ.field x ≠ 0}) ?_ hclosedV).trans inter_subset_right
    intro x hx
    have hα : α.field x ≠ 0 := fun hz => hx (by simp [γ, SmoothManifolds.GlobalIntegrationResults.weightForm, hz])
    have hk : x ∈ K := subset_closure hα
    refine ⟨hk, (hcover hk).resolve_left ?_⟩
    intro hu
    have hg : g x = 1 := hgU ⟨hk, hu⟩
    exact hx (by simp [γ, SmoothManifolds.GlobalIntegrationResults.weightForm, hg])
  · intro x hx
    change g x • α.field x = α.field x
    by_cases hk : x ∈ K
    · rw [show g x = 1 from hgU ⟨hk, hx⟩, one_smul]
    · rw [hzero hk, smul_zero]
  · intro x hx
    change (1 - g x) • α.field x = α.field x
    by_cases hk : x ∈ K
    · rw [show g x = 0 from hgV ⟨hk, hx⟩, sub_zero, one_smul]
    · rw [hzero hk, smul_zero]
  · funext x
    change α.field x = g x • α.field x + (1 - g x) • α.field x
    rw [← add_smul, add_sub_cancel, one_smul]

private def liftDensity (C : CotangentBundle S) (P : Cover S) (A : CotangentBundle P.manifold)
    (e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p))
    (he : ∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
      IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v)
    (ρ : CompactDensity S) : CompactTopForm P.manifold where
  field := liftValue P (fun p => e p (ρ.field p))
  continuous := (Geo06.OrientedIntegration.continuous_top_form_iff A _).mpr
    ((Geo06.TwistedFormsOnOrientationCover.density_top_forms S e he C P A ρ.field).2.mp ρ.continuous)
  compact_support := by
    have hs := Geo06.TwistedFormsOnOrientationCover.support S P n (fun p => e p (ρ.field p))
    change IsCompact (Specs.Geo06.DifferentialForms.supportValue _)
    apply hs.2.mpr
    convert ρ.compact_support using 1
    unfold twistedSupport sectionSupport
    congr 1
    ext p
    change e p (ρ.field p) ≠ 0 ↔ ρ.field p ≠ 0
    rw [← (e p).map_zero, (e p).injective.ne_iff]

private theorem liftDensity_support (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold)
    (e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p))
    (he : ∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
      IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v)
    (ρ : CompactDensity S) :
    sectionSupport (liftDensity C P A e he ρ).field = projection S ⁻¹' sectionSupport ρ.field := by
  have hs := (Geo06.TwistedFormsOnOrientationCover.support S P n (fun p => e p (ρ.field p))).1
  change sectionSupport (liftValue P (fun p => e p (ρ.field p))) = _
  rw [show sectionSupport (liftValue P (fun p => e p (ρ.field p))) =
    Specs.Geo06.DifferentialForms.supportValue (liftValue P (fun p => e p (ρ.field p))) from rfl, hs]
  congr 1
  unfold twistedSupport sectionSupport
  congr 1
  ext p
  change e p (ρ.field p) ≠ 0 ↔ ρ.field p ≠ 0
  rw [← (e p).map_zero, (e p).injective.ne_iff]

private theorem determinant_coordinateVector (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (q : OpenPartialHomeomorph (Space S) M)
    (hq : EqOn q (projection S) q.source) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (z : Space S)
    (hz : z ∈ (q.trans c).source) (hp : z.1 ∈ c.source) :
    determinantMap n (P.tangent z)
      (coordinateVector A.tangent.fiberCoordinates (q.trans c)
        (lifted_chart_mem P.manifold P.covering q hq c hc) ⟨z, hz⟩) =
      coordinateVector C.tangent.fiberCoordinates c hc ⟨z.1, hp⟩ := by
  let hd := lifted_chart_mem P.manifold P.covering q hq c hc
  let E := A.tangent.fiberCoordinates.equiv (q.trans c) hd z hz
  let F := C.tangent.fiberCoordinates.equiv c hc z.1 hp
  change exteriorPower.map n (P.tangent z).toLinearMap
      (exteriorPower.ιMulti ℝ n (fun j => E.symm ((Pi.basisFun ℝ (Fin n)) j))) =
    exteriorPower.ιMulti ℝ n (fun j => F.symm ((Pi.basisFun ℝ (Fin n)) j))
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext j
  apply F.injective
  change F (P.tangent z (E.symm ((Pi.basisFun ℝ (Fin n)) j))) = _
  rw [chart_jacobian C P A q hq c hc z hz hp]
  exact (E.apply_symm_apply _).trans (F.apply_symm_apply _).symm

private theorem pairing_lift (P : Cover S) (ω : TwistedField S n) (z : Space S)
    (v : DeterminantLine P.manifold z) :
    pairing (S := P.manifold) z (liftValue P ω z) v =
      pairing (S := S) z.1 ((ω z.1).val z.2)
        (determinantMap (V := TangentSpace P.manifold z) (W := TangentSpace S z.1)
          n (P.tangent z) v) := by
  let L : TangentSpace P.manifold z →ₗ[ℝ] TangentSpace S z.1 := (P.tangent z).toLinearMap
  let ξ : Fiber (TangentSpace S z.1) n := (ω z.1).val z.2
  let G := SmoothManifolds.FormPullbackData.fiberPullback
    (V := TangentSpace P.manifold z) (W := TangentSpace S z.1) n L
  change ((exteriorPower.pairingDual ℝ (TangentSpace P.manifold z) n).comp G) ξ v =
    exteriorPower.pairingDual ℝ (TangentSpace S z.1) n ξ (exteriorPower.map n L v)
  have h := SmoothManifolds.FormPullbackResults.pairing_natural
    (V := TangentSpace P.manifold z) (W := TangentSpace S z.1) n L
  change (exteriorPower.pairingDual ℝ (TangentSpace P.manifold z) n).comp G = _ at h
  rw [h]
  rfl

/-- In projection coordinates the signed coefficient is the evaluation of
the density on a coordinate determinant with the canonical positive sign. -/
private theorem signed_lift_coefficient (C : CotangentBundle S) (P : Cover S)
    (A : CotangentBundle P.manifold) (o : Orientation P.manifold)
    (ho : IsTautologicalOrientation P.manifold o)
    (s : SignedCharts P.manifold) (hs : RepresentsSignedCharts o.val s)
    (e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p))
    (he : ∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
      IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v)
    (ρ : DensityField S) (q : OpenPartialHomeomorph (Space S) M)
    (hq : EqOn q (projection S) q.source) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (z : Space S)
    (hz : z ∈ (q.trans c).source) (hp : z.1 ∈ c.source)
    (β : Field P.manifold n) (hβ : β z = liftValue P (fun p => e p (ρ p)) z)
    (K : FiberCoordinates S) :
    let hd := lifted_chart_mem P.manifold P.covering q hq c hc
    signValue (s.sign (q.trans c) hd ⟨z, hz⟩) *
      SmoothManifolds.FormPullbackData.topCoefficient A.tangent.fiberCoordinates (q.trans c) hd z hz β =
      densityCoefficient K c hc ⟨z.1, hp⟩ (ρ z.1) := by
  dsimp only
  let d := q.trans c
  let hd := lifted_chart_mem P.manifold P.covering q hq c hc
  let ε := signValue (s.sign d hd ⟨z, hz⟩)
  let v := coordinateVector A.tangent.fiberCoordinates d hd ⟨z, hz⟩
  let w := coordinateVector C.tangent.fiberCoordinates c hc ⟨z.1, hp⟩
  let D := determinantMap (V := TangentSpace P.manifold z)
    (W := TangentSpace S z.1) n (P.tangent z)
  have hD : D v = w := determinant_coordinateVector C P A q hq c hc z hz hp
  have hpos : IsPositive z.2 (D (ε • v)) := by
    have h := SmoothManifolds.OrientationProducts.isPositive_map D
      (hs A.tangent.fiberCoordinates d hd ⟨z, hz⟩)
    rw [ho P.tangent P.differential z] at h
    exact h
  let ω : Fiber (TangentSpace S z.1) n := (e z.1 (ρ z.1)).val z.2
  have hpair : pairing (S := P.manifold) z (β z) (ε • v) =
      pairing (S := S) z.1 ω (D (ε • v)) := by
    calc
      _ = pairing (S := P.manifold) z (liftValue P (fun p => e p (ρ p)) z) (ε • v) :=
        congrArg (fun ξ : Fiber (TangentSpace P.manifold z) n =>
          pairing (S := P.manifold) z ξ (ε • v)) hβ
      _ = _ := pairing_lift P (fun p => e p (ρ p)) z (ε • v)
  have htop : SmoothManifolds.FormPullbackData.topCoefficient A.tangent.fiberCoordinates d hd z hz β =
      pairing z (β z) v := by
    unfold SmoothManifolds.FormPullbackData.topCoefficient
    rw [SmoothManifolds.FormPullbackResults.evaluate_eq_pairing]
    simp only [pairing, v, coordinateVector, Pi.basisFun_apply]
    rfl
  have habs : |ε| = 1 := by
    dsimp [ε, signValue]
    split <;> simp
  calc
    _ = pairing z (β z) (ε • v) := by
      change ε * SmoothManifolds.FormPullbackData.topCoefficient _ d hd z hz β = _
      rw [htop]
      simp only [pairing, map_smul, smul_eq_mul]
    _ = pairing z.1 ((e z.1 (ρ z.1)).val z.2) (D (ε • v)) := hpair
    _ = (ρ z.1).val (D (ε • v)) := he z.1 (ρ z.1) z.2 _ hpos
    _ = (ρ z.1).val w := by
      rw [map_smul, hD, (ρ z.1).property, habs, one_mul]
    _ = _ := congrArg (ρ z.1).val
      (SmoothManifolds.OrientationResults.coordinateVector_independent
        C.tangent.fiberCoordinates K c hc ⟨z.1, hp⟩)

private theorem sheetBranch_projection [Nonempty (Space S)] (L : LocalOrientation S) :
    EqOn (sheetBranch L) (projection S) (sheetBranch L).source := by
  intro z hz
  rfl

private theorem sheet_coordinateIntegral [Nonempty (Space S)]
    (C : CotangentBundle S) (P : Cover S) (A : CotangentBundle P.manifold)
    (o : Orientation P.manifold) (ho : IsTautologicalOrientation P.manifold o)
    (s : SignedCharts P.manifold) (hs : RepresentsSignedCharts o.val s)
    (e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p))
    (he : ∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
      IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v)
    (ρ : DensityField S) (L : LocalOrientation S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (hL : L.domain = c.source)
    (β : Field P.manifold n) (K : FiberCoordinates S)
    (hβ : ∀ z ∈ ((sheetBranch L).trans c).source,
      β z = liftValue P (fun p => e p (ρ p)) z) :
    let q := sheetBranch L
    let hq : EqOn q (projection S) q.source := sheetBranch_projection L
    let hd := lifted_chart_mem P.manifold P.covering q hq c hc
    SmoothManifolds.LocalIntegrationData.coordinateIntegral s A.tangent.fiberCoordinates (q.trans c) hd β =
      SmoothManifolds.DensityIntegrationData.coordinateIntegral K c hc ρ := by
  dsimp only
  let q := sheetBranch L
  let hq : EqOn q (projection S) q.source := sheetBranch_projection L
  let d := q.trans c
  let hd := lifted_chart_mem P.manifold P.covering q hq c hc
  have htarget : d.target = c.target := sheetChart_target L c hL
  let f : ModelSpace n a → ℝ := fun y => if hy : y ∈ c.target then
    densityCoefficient K c hc ⟨c.symm y, c.map_target hy⟩ (ρ (c.symm y)) else 0
  have hmodel : modelSignedCoefficient s A.tangent.fiberCoordinates d hd β = f := by
    funext y
    by_cases hy : y ∈ c.target
    · have hdy : y ∈ d.target := htarget.symm ▸ hy
      let z := d.symm y
      have hz : z ∈ d.source := d.map_target hdy
      have hzq : z ∈ q.source ∩ q ⁻¹' c.source := by
        rw [← OpenPartialHomeomorph.trans_source]
        exact hz
      have hzp : z.1 ∈ c.source := by
        change projection S z ∈ c.source
        rw [← hq hzq.1]
        exact hzq.2
      have hcoord : c (q z) = y := d.right_inv hdy
      rw [hq hzq.1] at hcoord
      have hinv : z.1 = c.symm y := (c.left_inv hzp).symm.trans (congrArg c.symm hcoord)
      unfold modelSignedCoefficient f
      rw [dite_eq_left hdy, dite_eq_left hy]
      exact (signed_lift_coefficient C P A o ho s hs e he ρ q hq c hc
        z hz hzp β (hβ z hz) K).trans (congrArg (fun p : c.source =>
          densityCoefficient K c hc p (ρ p.val)) (Subtype.ext hinv))
    · have hdy : y ∉ d.target := htarget.symm ▸ hy
      have hleft : modelSignedCoefficient s A.tangent.fiberCoordinates d hd β y = 0 :=
        dite_eq_right hdy
      have hright : f y = 0 := dite_eq_right hy
      exact hleft.trans hright.symm
  change (∫ x, extendModel (modelSignedCoefficient s A.tangent.fiberCoordinates d hd β) x) =
    ∫ x, extendModel f x
  rw [hmodel]

private theorem sheetChart_source [Nonempty (Space S)] (L : LocalOrientation S)
    (c : ModelChart n a M) (hL : L.domain = c.source) :
    ((sheetBranch L).trans c).source = range L.lift := by
  rw [OpenPartialHomeomorph.trans_source]
  ext z
  constructor
  · exact fun h => h.1
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p, rfl⟩, hL ▸ p.property⟩

private theorem sheet_disjoint (L : LocalOrientation S) :
    Disjoint (range L.lift) (range (negateLocal L).lift) := by
  apply disjoint_left.mpr
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have he : q = p := Subtype.ext (congrArg (projection S) hq)
  subst q
  exact Module.Ray.ne_neg_self (L.ray p) (eq_of_heq (Sigma.mk.inj hq).2).symm

private theorem sheet_union (L : LocalOrientation S) :
    range L.lift ∪ range (negateLocal L).lift = projection S ⁻¹' L.domain := by
  ext z
  constructor
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> exact p.property
  · intro hz
    obtain ⟨⟨p, b⟩, hp⟩ := (SmoothManifolds.OrientationCover.sheetPairEquiv L).surjective
      ⟨z, hz⟩
    have he := congrArg Subtype.val hp
    cases b
    · exact Or.inr ⟨p, he⟩
    · exact Or.inl ⟨p, he⟩

private theorem chart_integral_lift [Nonempty (Space S)] [NormalSpace (Space S)]
    (C : CotangentBundle S) (P : Cover S) (A : CotangentBundle P.manifold)
    (o : Orientation P.manifold) (ho : IsTautologicalOrientation P.manifold o)
    (s : SignedCharts P.manifold) (hs : RepresentsSignedCharts o.val s)
    (e : ∀ p, DensityLine S p ≃ₗ[ℝ] ↥(twistedFiberValue S n p))
    (he : ∀ p (ρ : DensityLine S p) (r : DeterminantRay S p) (v : DeterminantLine S p),
      IsPositive r v → pairing p ((e p ρ).val r) v = ρ.val v)
    (ρ : CompactDensity S) (K : FiberCoordinates S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (hρ : sectionSupport ρ.field ⊆ c.source) :
    let α := liftDensity C P A e he ρ
    (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue o α =
      SmoothManifolds.DensityIntegrationData.coordinateIntegral K c hc ρ.field := by
  let α := liftDensity C P A e he ρ
  let L := coordinateLocal K c hc
  have hL : L.domain = c.source := rfl
  have hL' : (negateLocal L).domain = c.source := rfl
  have hcover : sectionSupport α.field ⊆ range L.lift ∪ range (negateLocal L).lift := by
    rw [liftDensity_support C P A e he ρ, sheet_union L, hL]
    exact preimage_mono hρ
  obtain ⟨β, γ, hb, hg, hb_eq, hg_eq, hα⟩ := split_form α
    (SmoothManifolds.OrientationCover.isOpen_range_lift L)
    (SmoothManifolds.OrientationCover.isOpen_range_lift (negateLocal L)) (sheet_disjoint L) hcover
  have hJ := Geo06.OrientedIntegration.integral_spec o
  have hlocal (Q : LocalOrientation S) (hQ : Q.domain = c.source)
      (δ : CompactTopForm P.manifold) (hδ : sectionSupport δ.field ⊆ range Q.lift)
      (hδ_eq : ∀ z ∈ range Q.lift, δ.field z = α.field z) :
      Specs.Geo06.OrientedIntegration.integralValue o δ = SmoothManifolds.DensityIntegrationData.coordinateIntegral K c hc ρ.field := by
    let q := sheetBranch Q
    let hq : EqOn q (projection S) q.source := sheetBranch_projection Q
    let hd := lifted_chart_mem P.manifold P.covering q hq c hc
    have hsource : (q.trans c).source = range Q.lift := sheetChart_source Q c hQ
    calc
      _ = SmoothManifolds.LocalIntegrationData.coordinateIntegral s A.tangent.fiberCoordinates (q.trans c) hd δ.field :=
        hJ.2.2 s hs A.tangent.fiberCoordinates (q.trans c) hd δ (hsource.symm ▸ hδ)
      _ = _ := sheet_coordinateIntegral C P A o ho s hs e he ρ.field Q c hc hQ δ.field K
        (fun z hz => hδ_eq z (hsource ▸ hz))
  change (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue o α = _
  rw [hJ.1 β γ α hα, hlocal L hL β hb hb_eq, hlocal _ hL' γ hg hg_eq]
  ring

theorem integral_eq_half_cover : integral_eq_half_coverType.{u} := by
  intro n a M _ S P o ho e he I hI ρ
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  obtain ⟨A⟩ := Geo06.CotangentBundles.exists_cotangent P.manifold
  let L := liftDensity C P A e he
  refine ⟨L ρ, rfl, ?_⟩
  have hJ := Geo06.OrientedIntegration.integral_spec o
  cases isEmpty_or_nonempty (Space S) with
  | inl h =>
    let := h
    have hzero : ρ.field = (0 : ℝ) • ρ.field := by
      funext p
      obtain ⟨z, _⟩ := projection_surjective S p
      exact isEmptyElim z
    rw [Geo06.OrientedIntegration.empty_integral P.manifold o _ hJ (L ρ), mul_zero,
      hI.2.1 0 ρ ρ hzero, zero_mul]
  | inr h =>
    let := h
    let := P.manifold.topologicalManifold.secondCountable
    let := Geo06.ManifoldTopology.regularSpace P.manifold.topologicalManifold
    obtain ⟨s, hs, _⟩ :=
      (SmoothManifolds.OrientationResults.signed_charts P.manifold o.val).mp o.property
    let J : CompactDensity S → ℝ := fun σ => (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue o (L σ)
    have hnorm : IsDensityIntegral J := by
      refine ⟨?_, ?_, ?_⟩
      · intro σ τ υ hυ
        have heq : (L υ).field = (L σ).field + (L τ).field := by
          funext z
          simp [L, liftDensity, liftValue, hυ, Pi.add_apply, map_add]
        change (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue o (L υ) = _
        rw [hJ.1 (L σ) (L τ) (L υ) heq, mul_add]
      · intro t σ τ hτ
        have heq : (L τ).field = t • (L σ).field := by
          funext z
          simp [L, liftDensity, liftValue, hτ, Pi.smul_apply, map_smul]
        change (1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue o (L τ) =
          t * ((1 / 2 : ℝ) * Specs.Geo06.OrientedIntegration.integralValue o (L σ))
        rw [hJ.2.1 t (L σ) (L τ) heq, mul_left_comm]
      · intro K c hc σ hσ
        exact chart_integral_lift C P A o ho s hs e he σ K c hc hσ
    obtain ⟨F, _, hF⟩ := Geo06.DensityIntegration.integral_exists_unique S
    exact congrFun ((hF I hI).trans (hF J hnorm).symm) ρ

end Geo06.DensityCoverIntegral
