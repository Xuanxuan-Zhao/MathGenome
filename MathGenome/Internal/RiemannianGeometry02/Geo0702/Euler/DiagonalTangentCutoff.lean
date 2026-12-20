import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTangentCutoff
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace Geo0702.Euler.DiagonalTangentCutoff

open Set Bundle TopologicalSpace
open SmoothManifolds.BundleMetricData
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.OrientationData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.ConvexNormalData
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.PfaffianAlgebra Specs.Geo0702.Euler.AngularForm
open Specs.Geo0702.Euler.AngularPeriod Specs.Geo0702.Euler.DiagonalForm

universe u

private def radialCutoff (a b r : ℝ) : ℝ :=
  Real.smoothTransition ((b^2 - r^2) / (b^2 - a^2))

private theorem radialCutoff_properties {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ (⊤ : ℕ∞) (radialCutoff a b) ∧
      (∀ r, 0 ≤ radialCutoff a b r ∧ radialCutoff a b r ≤ 1) ∧
      (∀ r, 0 ≤ r → r ≤ a → radialCutoff a b r = 1) ∧
      (∀ r ≥ b, radialCutoff a b r = 0) := by
  have hb : 0 < b := ha.trans hab
  have hab₂ : a^2 < b^2 := (sq_lt_sq₀ ha.le hb.le).2 hab
  have hd : 0 < b^2 - a^2 := sub_pos.mpr hab₂
  refine ⟨?_, fun r => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  · intro r hr hra
    unfold radialCutoff
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hd, one_mul]
    exact sub_le_sub_left ((sq_le_sq₀ hr ha.le).2 hra) _
  · intro r hbr
    unfold radialCutoff
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((sq_le_sq₀ hb.le (hb.le.trans hbr)).2 hbr)) hd.le)

private theorem radialCutoff_form {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (a b : ℝ) :
    let T := (tangentBundle S).totalManifold
    ∃ ρ : smoothFormValue T 0,
      (_root_.Specs.Geo06.DifferentialForms.scalarEquivValue T).toFun ρ.val =
        radialCutoff a b ∘ radius g := by
  intro T
  let f := radialCutoff a b ∘ radius g
  let E := _root_.Specs.Geo06.DifferentialForms.scalarEquivValue T
  let field := E.symm f
  refine ⟨⟨field, ((canonicalCalculusValue T).val.mem_forms 0 field).mpr ?_⟩,
    E.apply_symm_apply f⟩
  apply (_root_.Geo06.DifferentialForms.scalar_smooth
    (cotangentValue T) (formBundleValue T 0) field).mpr
  change SmoothManifolds.PartitionData.ScalarSmooth T.smoothStructure.val (E field)
  rw [E.apply_symm_apply]
  intro w
  let sq : TotalSpace (Euclidean n) (TangentSpace S) → ℝ :=
    fun z => pairing g z.1 z.2 z.2
  let κ : ℝ → ℝ := fun t => Real.smoothTransition ((b^2 - t) / (b^2 - a^2))
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hf : f = κ ∘ sq := by
    funext z
    change Real.smoothTransition ((b^2 - (tangentNorm g z.1 z.2)^2) / (b^2 - a^2)) =
      Real.smoothTransition ((b^2 - pairing g z.1 z.2 z.2) / (b^2 - a^2))
    rw [P202.Geometry.SmoothMetrics.tangentNorm_sq]
  rw [hf]
  have hs : SmoothManifolds.FrameData.VectorSmoothAt T.smoothStructure.val sq w :=
    SmoothManifolds.FrameData.VectorSmoothAt.comp
      (g := fun z : TotalSpace (Euclidean n) (TangentSpace S) => (⟨z.1,z.2⟩ : Phase S))
      (phaseManifold S).smoothStructure.property.1.1
      (P202.Geometry.ConvexNormalNeighborhoods.squaredNorm_smooth g (⟨w.1,w.2⟩ : Phase S))
      ((tangentRealization S).smooth_to_original w)
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
  refine ⟨hκ.continuous.continuousAt.comp hs.1, ?_⟩
  intro c hc hw
  obtain ⟨W, hW, hwW, F, hF, hgerm⟩ := hs.2 c hc hw
  refine ⟨W, hW, hwW, κ ∘ F, hκ.comp_contDiffOn hF, ?_⟩
  exact hgerm.mono (fun z hz => congrArg κ hz)

private theorem top_form_closed {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (e : smoothFormValue S n) :
    (exteriorDerivativeValue S n).toFun e = 0 := by
  apply Subtype.ext
  funext p
  exact SmoothManifolds.ExteriorAlgebraResults.fields_above_dimension (cotangentValue S)
    (n+1) (Nat.lt_succ_self n) ((exteriorDerivativeValue S n).toFun e).val p

section LocalForm

variable {n : ℕ} {a : SmoothManifolds.ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem valueAt_cast {k l : ℕ} (x : M) (h : k = l) (ω : smoothFormValue S k) :
    valueAt x (cast (congrArg (smoothFormValue S) h) ω) = valueAt x ω := by
  cases h
  rfl

private theorem valueAt_neg {k : ℕ} (x : M) (ω : smoothFormValue S k) :
    valueAt x (-ω) = -valueAt x ω := rfl

private theorem valueAt_sub {k : ℕ} (x : M) (α β : smoothFormValue S k) :
    valueAt x (α - β) = valueAt x α - valueAt x β := rfl

private theorem valueAt_wedge {k l : ℕ} (x : M) (α : smoothFormValue S k)
    (β : smoothFormValue S l) :
    valueAt x (wedgeValue α β) = valueAt x α * valueAt x β := rfl

/-- The cut-off expression on the punctured bundle is the negative
derivative of the product of the scalar cutoff and the angular form. -/
private theorem cutoff_formula_exact {q : ℕ} (ρ : smoothFormValue S 0)
    (ψ : smoothFormValue S q) (α : smoothFormValue S (q+1))
    (hψ : (exteriorDerivativeValue S q).toFun ψ = -α) :
    cast (congrArg (smoothFormValue S) (Nat.zero_add (q+1))) (wedgeValue ρ α) -
        cast (congrArg (smoothFormValue S) (Nat.add_comm 1 q))
          (wedgeValue ((exteriorDerivativeValue S 0).toFun ρ) ψ) =
      -cast (congrArg (smoothFormValue S) (congrArg Nat.succ (Nat.zero_add q)))
        ((exteriorDerivativeValue S (0+q)).toFun (wedgeValue ρ ψ)) := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change valueAt x (cast (congrArg (smoothFormValue S) (Nat.zero_add (q+1))) (wedgeValue ρ α) -
    cast (congrArg (smoothFormValue S) (Nat.add_comm 1 q))
      (wedgeValue ((exteriorDerivativeValue S 0).toFun ρ) ψ)) =
    valueAt x (-cast (congrArg (smoothFormValue S) (congrArg Nat.succ (Nat.zero_add q)))
      ((exteriorDerivativeValue S (0+q)).toFun (wedgeValue ρ ψ)))
  rw [valueAt_sub, valueAt_neg, valueAt_cast, valueAt_cast, valueAt_cast] <;> try omega
  simp only [valueAt_wedge]
  let K := (canonicalCalculusValue S).val
  have h := K.axioms.leibniz 0 q ρ.val ψ.val
    ((K.mem_forms _ _).mp ρ.property) ((K.mem_forms _ _).mp ψ.property) x
  change valueAt x ((exteriorDerivativeValue S (0+q)).toFun (wedgeValue ρ ψ)) =
    valueAt x (wedgeValue ((exteriorDerivativeValue S 0).toFun ρ) ψ) +
      (-1 : ℝ)^0 • valueAt x (wedgeValue ρ ((exteriorDerivativeValue S q).toFun ψ)) at h
  have hψx := congrArg (fun ω : smoothFormValue S (q+1) => valueAt x ω) hψ
  change valueAt x ((exteriorDerivativeValue S q).toFun ψ) = valueAt x (-α) at hψx
  simp only [pow_zero, one_smul, valueAt_wedge] at h
  let A := valueAt x ρ
  let B := valueAt x α
  let C := valueAt x ((exteriorDerivativeValue S 0).toFun ρ) * valueAt x ψ
  let D := valueAt x ((exteriorDerivativeValue S (0+q)).toFun (wedgeValue ρ ψ))
  change A * B - C = -D
  have hD : D = C + A * (-B) :=
    h.trans (congrArg (fun t => C + A * t) (hψx.trans (valueAt_neg x α)))
  calc
    A * B - C = -(C + A * (-B)) := by rw [mul_neg]; abel
    _ = -D := congrArg Neg.neg hD.symm

private theorem exteriorDerivative_cast {k l : ℕ} (h : k = l) (ω : smoothFormValue S k) :
    (exteriorDerivativeValue S l).toFun (cast (congrArg (smoothFormValue S) h) ω) =
      cast (congrArg (smoothFormValue S) (congrArg Nat.succ h))
        ((exteriorDerivativeValue S k).toFun ω) := by
  cases h
  rfl

private theorem exteriorDerivative_square {k : ℕ} (ω : smoothFormValue S k) :
    (exteriorDerivativeValue S (k+1)).toFun ((exteriorDerivativeValue S k).toFun ω) = 0 := by
  apply Subtype.ext
  let K := (canonicalCalculusValue S).val
  exact K.axioms.square k ω.val ((K.mem_forms _ _).mp ω.property)

/-- On the punctured bundle, the transgression equation makes the cutoff
expression exact and therefore closed. -/
private theorem cutoff_formula_closed {q : ℕ} (ρ : smoothFormValue S 0)
    (ψ : smoothFormValue S q) (α : smoothFormValue S (q+1))
    (hψ : (exteriorDerivativeValue S q).toFun ψ = -α) :
    (exteriorDerivativeValue S (q+1)).toFun
      (cast (congrArg (smoothFormValue S) (Nat.zero_add (q+1))) (wedgeValue ρ α) -
        cast (congrArg (smoothFormValue S) (Nat.add_comm 1 q))
          (wedgeValue ((exteriorDerivativeValue S 0).toFun ρ) ψ)) = 0 := by
  have h0 : (0+q)+1 = q+1 := congrArg Nat.succ (Nat.zero_add q)
  have hz : cast (congrArg (smoothFormValue S) (congrArg Nat.succ h0)) 0 = 0 := by
    generalize (0+q)+1 = p at h0 ⊢
    cases h0
    rfl
  rw [cutoff_formula_exact ρ ψ α hψ]
  let d := exteriorDerivativeValue S (q+1)
  let η := (exteriorDerivativeValue S (0+q)).toFun (wedgeValue ρ ψ)
  let β := cast (congrArg (smoothFormValue S) h0) η
  have he : d.toFun β = 0 :=
    (exteriorDerivative_cast h0 η).trans
      ((congrArg (cast (congrArg (smoothFormValue S) (congrArg Nat.succ h0)))
        (exteriorDerivative_square (wedgeValue ρ ψ))).trans hz)
  have hn : d.toFun (-β) = -d.toFun β :=
    @LinearMap.map_neg ℝ ℝ (smoothFormValue S (q+1)) (smoothFormValue S ((q+1)+1))
      _ _ _ _ _ _ (RingHom.id ℝ) d β
  calc
    d.toFun (-β) = -d.toFun β := hn
    _ = -0 := congrArg Neg.neg he
    _ = 0 := @neg_zero (smoothFormValue S ((q+1)+1)) inferInstance

end LocalForm

section ScalarForms

open Filter SmoothManifolds.ExteriorData SmoothManifolds.CovectorData
open SmoothManifolds.FormPullbackData SmoothManifolds.ExteriorDerivativeResults
open _root_.Specs.Geo06.DifferentialForms (scalarEquivValue)
open scoped Topology

variable {n l : ℕ} {a b : SmoothManifolds.ModelKind}
  {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold l b N}

private theorem pullback_closed (f : M → N) (hf : IsSmoothMap S T f)
    {k : ℕ} (α : smoothFormValue T k) (hα : (exteriorDerivativeValue T k).toFun α = 0) :
    (exteriorDerivativeValue S k).toFun ((pullbackValue f hf k).toFun α) = 0 := by
  let P := _root_.Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
    (canonicalCalculusValue T) f hf
  change _ = 0
  exact (P.comm k α).symm.trans
    ((congrArg (P.forms (k+1)).toFun hα).trans ((P.forms (k+1)).map_zero))

private theorem pullback_comp_forms
    {l' : ℕ} {b' : SmoothManifolds.ModelKind} {P : Type u} [TopologicalSpace P]
    {U : SmoothManifold l' b' P}
    (f : M → N) (hf : IsSmoothMap S T f)
    (g : N → P) (hg : IsSmoothMap T U g)
    (hgf : IsSmoothMap S U (g ∘ f)) {k : ℕ} (α : smoothFormValue U k) :
    (pullbackValue (g ∘ f) hgf k).toFun α =
      (pullbackValue f hf k).toFun ((pullbackValue g hg k).toFun α) := by
  apply Subtype.ext
  exact _root_.Geo06.FormPullback.pullback_comp S T U f g hf hg _ _ _
    (_root_.Geo06.TangentDifferential.differential_spec S T f hf)
    (_root_.Geo06.TangentDifferential.differential_spec T U g hg)
    (_root_.Geo06.TangentDifferential.differential_spec S U (g ∘ f) hgf) k α.val

private theorem pullback_scalar (f : M → N) (hf : IsSmoothMap S T f)
    (ρ : smoothFormValue T 0) (x : M) :
    scalarEquivValue S (((pullbackValue f hf 0).toFun ρ).val) x =
      scalarEquivValue T ρ.val (f x) := by
  let D := _root_.Specs.Geo06.TangentDifferential.differentialValue S T f hf x
  change exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace S x))
      ((exteriorPower.map 0 D.dualMap) (ρ.val (f x))) =
    exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace T (f x))) (ρ.val (f x))
  exact LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality D.dualMap) (ρ.val (f x))

private theorem scalar_derivative_of_eventually_constant (ρ : smoothFormValue S 0)
    (x : M) (c : ℝ) (h : ∀ᶠ y in 𝓝 x, scalarEquivValue S ρ.val y = c) :
    ((exteriorDerivativeValue S 0).toFun ρ).val x = 0 := by
  let C := cotangentValue S
  let B := formBundleValue S
  let K := canonicalCalculusValue S
  let η := scalarField S (fun _ => c)
  have hη : IsForm (B 0) η :=
    scalarField_form C (B 0) _ (SmoothManifolds.scalarContDiff_const ⊤ _ c)
  have he : ∀ᶠ y in 𝓝 x, ρ.val y = η y := h.mono fun y hy => by
    apply (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace S y))).injective
    exact hy.trans ((exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace S y))).apply_symm_apply c).symm
  have hd : K.val.D 0 η = 0 := axioms_constant C B K.val.D K.val.axioms c
  have hloc := _root_.Geo06.ExteriorDerivative.locality C 0 ρ.val η
    (smooth_regular C 0 (B 0) ρ.val 1 ((K.val.mem_forms _ _).mp ρ.property))
    (smooth_regular C 0 (B 0) η 1 hη) x he
  change K.val.D 0 ρ.val x = 0
  rw [K.property, hloc, ← K.property, hd]
  rfl

private theorem cast_form_eval {i j : ℕ} (h : i = j) (ω : smoothFormValue S i) (x : M) :
    (cast (congrArg (smoothFormValue S) h) ω).val x =
      cast (congrArg (fun d => ↥(Fiber (TangentSpace S x) d)) h) (ω.val x) := by
  cases h
  rfl

private theorem scalar_mul_exterior {X : Type u} [AddCommGroup X] [Module ℝ X]
    (c : ℝ) (z : ExteriorAlgebra ℝ X) :
    ((exteriorPower.zeroEquiv ℝ X).symm c).val * z = c • z := by
  simp only [exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul]
  change (c • ExteriorAlgebra.ιMulti ℝ 0 _) * z = _
  rw [ExteriorAlgebra.ιMulti_zero_apply, smul_mul_assoc, one_mul]

private theorem cutoff_eval {k q : ℕ} (h : 1+q = k)
    (ρ : smoothFormValue S 0) (α : smoothFormValue S k) (ψ : smoothFormValue S q)
    (x : M) (c : ℝ) (hc : ∀ᶠ y in 𝓝 x, scalarEquivValue S ρ.val y = c) :
    (cast (congrArg (smoothFormValue S) (Nat.zero_add k)) (wedgeValue ρ α) -
       cast (congrArg (smoothFormValue S) h)
         (wedgeValue ((exteriorDerivativeValue S 0).toFun ρ) ψ)).val x = c • α.val x := by
  have hρ := hc.self_of_nhds
  have hd := scalar_derivative_of_eventually_constant ρ x c hc
  let X := TangentSpace S x
  let E := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ X)
  have ha : ρ.val x = E.symm c := E.eq_symm_apply.mpr hρ
  have hz : (cast (congrArg (smoothFormValue S) h)
      (wedgeValue ((exteriorDerivativeValue S 0).toFun ρ) ψ)).val x = 0 := by
    rw [cast_form_eval h]
    change cast (congrArg (fun d => ↥(Fiber X d)) h)
      (exteriorPower.wedge ℝ (Module.Dual ℝ X) 1 q
        (((exteriorDerivativeValue S 0).toFun ρ).val x) (ψ.val x)) = 0
    rw [hd, map_zero, LinearMap.zero_apply]
    cases h
    rfl
  change (cast (congrArg (smoothFormValue S) (Nat.zero_add k)) (wedgeValue ρ α)).val x -
    (cast (congrArg (smoothFormValue S) h)
      (wedgeValue ((exteriorDerivativeValue S 0).toFun ρ) ψ)).val x = _
  rw [hz, sub_zero]
  apply Subtype.ext
  change valueAt x (cast (congrArg (smoothFormValue S) (Nat.zero_add k)) (wedgeValue ρ α)) =
    c • valueAt x α
  rw [valueAt_cast x (Nat.zero_add k), valueAt_wedge]
  change (ρ.val x).val * (α.val x).val = c • (α.val x).val
  rw [ha]
  exact scalar_mul_exterior c (α.val x).val

private theorem cutoff_closed_in_degree {q k : ℕ} (h : q+1 = k)
    (ρ : smoothFormValue S 0) (α : smoothFormValue S k) (ψ : smoothFormValue S q)
    (hψ : cast (congrArg (smoothFormValue S) h)
      ((exteriorDerivativeValue S q).toFun ψ) = -α) :
    (exteriorDerivativeValue S k).toFun
      (cast (congrArg (smoothFormValue S) (Nat.zero_add k)) (wedgeValue ρ α) -
        cast (congrArg (smoothFormValue S) ((Nat.add_comm 1 q).trans h))
          (wedgeValue ((exteriorDerivativeValue S 0).toFun ρ) ψ)) = 0 := by
  subst k
  exact cutoff_formula_closed ρ ψ α hψ

end ScalarForms

section Gluing

open SmoothManifolds.ExteriorData SmoothManifolds.MayerVietorisData
open _root_.Geo06.DeRhamCoverExactSequence (openFieldEquiv)
open private openFieldEquiv_smooth_reflect openFieldEquiv_apply
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence

variable {n : ℕ} {a : SmoothManifolds.ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- Recover the actual ambient exterior field of a form on an open subset. -/
private def ambientRestriction (W : Opens M) (k : ℕ)
    (α : smoothFormValue (frameDomainValue S W W.isOpen).manifold k) :
    RestrictedField S W k :=
  let R := frameDomainValue S W W.isOpen
  (openFieldEquiv R (cotangentValue S) (cotangentValue R.manifold) k).symm α.val

private theorem pullback_eq_on_open_iff {W : Opens M} {k : ℕ}
    (α : smoothFormValue S k)
    (β : smoothFormValue (frameDomainValue S W W.isOpen).manifold k) :
    let R := frameDomainValue S W W.isOpen
    (pullbackValue (S := R.manifold) (T := S) Subtype.val R.smooth_inclusion k).toFun α = β ↔
      ∀ x : W, α.val x.val = ambientRestriction W k β x := by
  intro R
  let E := openFieldEquiv R (cotangentValue S) (cotangentValue R.manifold) k
  have hpull : ((pullbackValue (S := R.manifold) (T := S)
      Subtype.val R.smooth_inclusion k).toFun α).val = E (fun x => α.val x.val) := by
    funext x
    exact (openFieldEquiv_apply R (cotangentValue S) (cotangentValue R.manifold) k
      (fun x => α.val x.val) x).symm
  constructor
  · intro h
    have he : E (fun x => α.val x.val) = β.val := hpull.symm.trans (congrArg Subtype.val h)
    intro x
    exact congrFun (E.eq_symm_apply.mpr he) x
  · intro h
    apply Subtype.ext
    rw [hpull]
    exact E.eq_symm_apply.mp (funext h)

set_option maxHeartbeats 800000 in
/-- A pair of compatible closed forms on an open cover glues to a closed
form, using the actual inverse tangent inclusions on both opens. -/
private theorem glue_closed_forms (Q : OpenCover M) {k : ℕ}
    (α : smoothFormValue (frameDomainValue S Q.U Q.U.isOpen).manifold k)
    (β : smoothFormValue (frameDomainValue S Q.V Q.V.isOpen).manifold k)
    (hα : (exteriorDerivativeValue _ k).toFun α = 0)
    (hβ : (exteriorDerivativeValue _ k).toFun β = 0)
    (h : ∀ (x : M) (hu : x ∈ Q.U) (hv : x ∈ Q.V),
      ambientRestriction Q.U k α ⟨x,hu⟩ = ambientRestriction Q.V k β ⟨x,hv⟩) :
    ∃ θ : smoothFormValue S k, (exteriorDerivativeValue S k).toFun θ = 0 ∧
      (∀ x : Q.U, θ.val x.val = ambientRestriction Q.U k α x) ∧
      (∀ x : Q.V, θ.val x.val = ambientRestriction Q.V k β x) := by
  let C := cotangentValue S
  let B := formBundleValue S
  have hs (W : Opens M)
      (γ : smoothFormValue (frameDomainValue S W W.isOpen).manifold k) :
      IsRestrictedForm (B k) W (ambientRestriction W k γ) := by
    let R := frameDomainValue S W W.isOpen
    let A := cotangentValue R.manifold
    let E := formBundleValue R.manifold
    apply openFieldEquiv_smooth_reflect (B := B) (E := E) R k
    change IsForm (E k) ((openFieldEquiv R C A k)
      ((openFieldEquiv R C A k).symm γ.val))
    rw [LinearEquiv.apply_symm_apply]
    exact ((canonicalCalculusValue R.manifold).val.mem_forms k γ.val).mp γ.property
  let α' := ambientRestriction Q.U k α
  let β' := ambientRestriction Q.V k β
  let θ : smoothFormValue S k := ⟨OpenForms.glueField Q α' β',
    ((canonicalCalculusValue S).val.mem_forms _ _).mpr
      (OpenForms.glueField_smooth (B k) Q α' β' (hs Q.U α) (hs Q.V β) h)⟩
  have hU (x : Q.U) : θ.val x.val = α' x := OpenForms.glueField_U Q α' β' x
  have hV (x : Q.V) : θ.val x.val = β' x := OpenForms.glueField_V Q α' β' h x
  refine ⟨θ, ?_, hU, hV⟩
  have hz (W : Opens M)
      (γ : smoothFormValue (frameDomainValue S W W.isOpen).manifold k)
      (hg : (exteriorDerivativeValue _ k).toFun γ = 0)
      (hθ : ∀ x : W, θ.val x.val = ambientRestriction W k γ x)
      (x : W) : ((exteriorDerivativeValue S k).toFun θ).val x.val = 0 := by
    let R := frameDomainValue S W W.isOpen
    let P := _root_.Geo06.DeRhamComplex.pullback (canonicalCalculusValue R.manifold)
      (canonicalCalculusValue S) Subtype.val R.smooth_inclusion
    have hθγ : (P.forms k).toFun θ = γ := (pullback_eq_on_open_iff θ γ).mpr hθ
    have hd := P.comm k θ
    change (P.forms (k+1)).toFun ((exteriorDerivativeValue S k).toFun θ) =
      (exteriorDerivativeValue R.manifold k).toFun ((P.forms k).toFun θ) at hd
    have hd0 := hd.trans ((congrArg (exteriorDerivativeValue R.manifold k).toFun hθγ).trans hg)
    have hf := (pullback_eq_on_open_iff ((exteriorDerivativeValue S k).toFun θ)
      (0 : smoothFormValue R.manifold (k+1))).mp hd0 x
    exact hf.trans (by
      change (openFieldEquiv R C (cotangentValue R.manifold) (k+1)).symm
        (0 : Field R.manifold (k+1)) x = 0
      exact congrFun (LinearEquiv.map_zero
        (openFieldEquiv R C (cotangentValue R.manifold) (k+1)).symm) x)
  apply Subtype.ext
  funext x
  rcases Q.cover x with hx | hx
  · exact hz Q.U α hα hU ⟨x,hx⟩
  · exact hz Q.V β hβ hV ⟨x,hx⟩

end Gluing

open _root_.Geo06.DeRhamCoverExactSequence (openFieldEquiv)
open Filter
open scoped Topology
open SmoothManifolds.ExteriorData SmoothManifolds.MayerVietorisData
open _root_.Specs.Geo06.DifferentialForms (scalarEquivValue)
open Specs.Geo0702.Euler.DiagonalTangentCutoff (tangentCutoffType)

private theorem ambientRestriction_eq_at {n : ℕ} {a : SmoothManifolds.ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M} (W : Opens M) {k : ℕ}
    (α β : smoothFormValue (frameDomainValue S W W.isOpen).manifold k) (x : W)
    (h : α.val x = β.val x) : ambientRestriction W k α x = ambientRestriction W k β x := by
  let R := frameDomainValue S W W.isOpen
  let E := openFieldEquiv R (cotangentValue S) (cotangentValue R.manifold) k
  change E.symm α.val x = E.symm β.val x
  change ((LinearEquiv.piCongrRight _).symm α.val) x =
    ((LinearEquiv.piCongrRight _).symm β.val) x
  simp only [LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply, h]

private theorem ambientRestriction_zero_at {n : ℕ} {a : SmoothManifolds.ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M} (W : Opens M) (k : ℕ)
    (x : W) :
    ambientRestriction W k (0 : smoothFormValue (frameDomainValue S W W.isOpen).manifold k) x = 0 := by
  let R := frameDomainValue S W W.isOpen
  exact congrFun ((openFieldEquiv R (cotangentValue S) (cotangentValue R.manifold) k).symm.map_zero) x

private theorem radius_continuous {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) :
    Continuous (radius g) := by
  let f : TotalSpace (Euclidean n) (TangentSpace S) → Phase S := fun w => ⟨w.1,w.2⟩
  have hf : Continuous f :=
    continuous_iff_continuousAt.mpr fun w => ((tangentRealization S).smooth_to_original w).1
  exact (P202.Geometry.ConvexNormalNeighborhoods.phaseNorm_continuous g).comp hf

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangentCutoff : tangentCutoffType.{u} := by
  intro m M _ S hm g e h0 hp ψ B T T₀ p hψ r₀ s r₁ hr₀ hrs hsr
  let X := TotalSpace (Euclidean (2*m)) (TangentSpace S)
  let W : Opens (TotalSpace (Euclidean (2*m)) (TangentSpace S)) :=
    ⟨{w | radius g w < r₀}, isOpen_lt (radius_continuous g)
      (continuous_const : Continuous (fun _ : TotalSpace (Euclidean (2*m)) (TangentSpace S) => r₀))⟩
  let V : Opens (TotalSpace (Euclidean (2*m)) (TangentSpace S)) := ⟨nonzeroSet (2*m) (TangentSpace S), h0⟩
  let D := frameDomainValue T W W.isOpen
  let R := frameDomainValue T V V.isOpen
  let k := 2*m
  let q := 2*m-1
  let α : smoothFormValue T k :=
    (pullbackValue (S := T) (T := S) TotalSpace.proj B.projection_smooth k).toFun e
  let αW := (pullbackValue (S := D.manifold) (T := T) Subtype.val D.smooth_inclusion k).toFun α
  let αV := (pullbackValue (S := R.manifold) (T := S) p hp k).toFun e
  have hscalar := radialCutoff_form (S := S) g r₀ s
  let ρ : smoothFormValue T 0 := hscalar.choose
  have hρ : scalarEquivValue T ρ.val = radialCutoff r₀ s ∘ radius g := hscalar.choose_spec
  have hχ := radialCutoff_properties hr₀ hrs
  have hχsmooth := hχ.1
  have hχbounds := hχ.2.1
  have hχone := hχ.2.2.1
  have hχzero := hχ.2.2.2
  let ρV := (pullbackValue (S := R.manifold) (T := T) Subtype.val R.smooth_inclusion 0).toFun ρ
  have hdegree : q+1 = k := by dsimp [q,k]; omega
  let β : smoothFormValue R.manifold k :=
    cast (congrArg (smoothFormValue R.manifold) (Nat.zero_add k)) (wedgeValue (S := R.manifold) ρV αV) -
      cast (congrArg (smoothFormValue R.manifold) ((Nat.add_comm 1 q).trans hdegree))
        (wedgeValue (S := R.manifold) ((exteriorDerivativeValue R.manifold 0).toFun ρV) ψ)
  have hβ : (exteriorDerivativeValue R.manifold k).toFun β = 0 :=
    cutoff_closed_in_degree (S := R.manifold) hdegree ρV αV ψ hψ
  have hαW : (exteriorDerivativeValue D.manifold k).toFun αW = 0 :=
    pullback_closed (S := D.manifold) (T := T) Subtype.val D.smooth_inclusion α
      (pullback_closed (S := T) (T := S) TotalSpace.proj B.projection_smooth e
        (top_form_closed (S := S) e))
  have hαV : (pullbackValue (S := R.manifold) (T := T) Subtype.val R.smooth_inclusion k).toFun α =
      αV := (pullback_comp_forms (S := R.manifold) (T := T) (U := S)
        Subtype.val R.smooth_inclusion TotalSpace.proj B.projection_smooth hp e).symm
  have hρV (x : V) : scalarEquivValue R.manifold ρV.val x = radialCutoff r₀ s (radius g x.val) :=
    (pullback_scalar (S := R.manifold) (T := T) Subtype.val R.smooth_inclusion ρ x).trans (congrFun hρ x.val)
  have hradius : Continuous (fun x : V => radius g x.val) :=
    (radius_continuous g).comp continuous_subtype_val
  have hzero (w : X) (hw : w.2 = 0) : radius g w = 0 := by
    change tangentNorm g w.1 w.2 = 0
    rw [hw]
    exact P202.Geometry.SmoothMetrics.tangentNorm_zero g w.1
  let Q : OpenCover X := ⟨W, V, fun w => by
    by_cases hw : w.2 = 0
    · exact Or.inl ((hzero w hw).trans_lt hr₀)
    · exact Or.inr hw⟩
  have hW := (pullback_eq_on_open_iff (S := T) (W := W) α αW).mp rfl
  have hV := (pullback_eq_on_open_iff (S := T) (W := V) α αV).mp hαV
  have hoverlap (w : X) (hw : w ∈ W) (hv : w ∈ V) :
      ambientRestriction W k αW ⟨w, hw⟩ = ambientRestriction V k β ⟨w, hv⟩ := by
    let x : V := ⟨w, hv⟩
    have hnear : ∀ᶠ y : V in 𝓝 x, radius g y.val < r₀ :=
      (isOpen_lt hradius continuous_const).mem_nhds
        (show x ∈ {y : V | radius g y.val < r₀} from hw)
    have hc : ∀ᶠ y : V in 𝓝 x, scalarEquivValue R.manifold ρV.val y = 1 :=
      hnear.mono fun y hy => (hρV y).trans
        (hχone _ (P202.Geometry.SmoothMetrics.tangentNorm_nonneg g y.val.1 y.val.2) hy.le)
    have he : β.val x = αV.val x := by
      simpa only [one_smul] using
        cutoff_eval (S := R.manifold) ((Nat.add_comm 1 q).trans hdegree) ρV αV ψ x 1 hc
    exact (hW ⟨w, hw⟩).symm.trans ((hV x).trans
      (ambientRestriction_eq_at V αV β x he.symm))
  have hglue := glue_closed_forms (S := T) Q αW β hαW hβ hoverlap
  let θ : smoothFormValue T k := hglue.choose
  have hθ := hglue.choose_spec.1
  have hθW := hglue.choose_spec.2.1
  have hθV := hglue.choose_spec.2.2
  refine ⟨radialCutoff r₀ s, ρ, θ, hχsmooth, hχbounds, hχone, hχzero, hρ, ?_, ?_, ?_, hθ⟩
  · intro w hw
    exact (hθW ⟨w, hw⟩).trans (hW ⟨w, hw⟩).symm
  · intro w hw
    have hv : w ∈ V := fun h => (not_lt_of_ge hw)
      ((hzero w h).trans_lt (hr₀.trans (hrs.trans hsr)))
    let x : V := ⟨w, hv⟩
    have hfar : ∀ᶠ y : V in 𝓝 x, s < radius g y.val :=
      (isOpen_lt continuous_const hradius).mem_nhds
        (show x ∈ {y : V | s < radius g y.val} from hsr.trans_le hw)
    have hc : ∀ᶠ y : V in 𝓝 x, scalarEquivValue R.manifold ρV.val y = 0 :=
      hfar.mono fun y hy => (hρV y).trans (hχzero _ hy.le)
    have he : β.val x = 0 := by
      simpa only [zero_smul] using
        cutoff_eval (S := R.manifold) ((Nat.add_comm 1 q).trans hdegree) ρV αV ψ x 0 hc
    exact (hθV x).trans ((ambientRestriction_eq_at V β 0 x he).trans
      (ambientRestriction_zero_at V k x))
  · exact (pullback_eq_on_open_iff (S := T) (W := V) θ β).mpr hθV

end Geo0702.Euler.DiagonalTangentCutoff
