import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesLocalTransport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.OrientedTopDegree
import Batteries.Tactic.OpenPrivate

/-! Transport of the intrinsic integral under an oriented change of fiber coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace Geo06.FiberStokesLocalTransport

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.DifferentialData SmoothManifolds.TangentData
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationProductData
  SmoothManifolds.FormPullbackData
open Specs.Geo06.FiberStokesLocalTransport
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open SmoothManifolds.OrientedTopDegreeResults.LocalTransport (open_inclusion_differential_equiv)

open private smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private fiber_form_unique from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

universe u

private theorem smooth_comp
    {d e f : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : SmoothManifold d a X} {D : SmoothManifold e b Y} {E : SmoothManifold f c Z}
    {g : X → Y} {h : Y → Z} (hg : IsSmoothMap A D g) (hh : IsSmoothMap D E h) :
    IsSmoothMap A E (h ∘ g) :=
  fun x => SmoothManifolds.manifoldContDiffAt_comp D.smoothStructure.property.1.1
    (hg x) (hh (g x))

private theorem differential_congr_apply
    {d e : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {A : SmoothManifold d a X} {D : SmoothManifold e b Y}
    {f g : X → Y} (h : f = g) (hf : IsSmoothMap A D f) (hg : IsSmoothMap A D g)
    (x : X) (v : TangentSpace A x) :
    HEq (differentialValue A D f hf x v) (differentialValue A D g hg x v) := by
  subst g
  rfl

private theorem cast_tangent_apply
    {n : ℕ} {b : ModelKind} {B : Type u} [TopologicalSpace B]
    {T : SmoothManifold n b B} {y z : B} (h : y = z)
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] TangentSpace T y) (v : E) :
    (Eq.rec (motive := fun t _ => E →ₗ[ℝ] TangentSpace T t) L h) v =
      (Eq.rec (motive := fun t _ => TangentSpace T t) (L v) h) := by
  subst z
  rfl

private theorem cast_of_heq {X : Type u} {P : X → Type u}
    {x y : X} (h : x = y) {v : P x} {w : P y} (hv : HEq v w) :
    (Eq.rec (motive := fun z _ => P z) v h) = w := by
  subst y
  exact eq_of_heq hv

section Chart

variable {m n : ℕ} {a b c : ModelKind} {E B X : Type u}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {W : Set B} {R : SmoothManifold n b W} {Q : SmoothManifold m c X}
  {q : X → W} {hq : IsSmoothMap Q R q} {V' : VerticalTangentBundle Q R q hq}

private def chartFiberEquiv (F : X ≃ (p ⁻¹' W))
    (hover : ∀ x, p (F x).val = (q x).val) (y : W) : fiber q y ≃ fiber p y.val where
  toFun z := ⟨(F z.val).val, (hover z.val).trans (congrArg Subtype.val z.property)⟩
  invFun z :=
    let zA : p ⁻¹' W := ⟨z.val, by change p z.val ∈ W; rw [z.property]; exact y.property⟩
    ⟨F.symm zA, Subtype.ext (by
      have h := (hover (F.symm zA)).symm
      rw [F.apply_symm_apply] at h
      exact h.trans z.property)⟩
  left_inv z := Subtype.ext (F.symm_apply_apply z.val)
  right_inv z := by
    apply Subtype.ext
    let zA : p ⁻¹' W := ⟨z.val, by change p z.val ∈ W; rw [z.property]; exact y.property⟩
    exact congrArg (fun t : p ⁻¹' W => t.val) (F.apply_symm_apply zA)

private def chartFiberDiffeomorph
    {hA : IsOpen (p ⁻¹' W)} {A : SmoothManifold m a (p ⁻¹' W)}
    (hAs : IsOpenRestriction S hA A)
    (e : Diffeomorph Q.smoothStructure.val A.smoothStructure.val)
    (hF : IsSmoothMap Q S (Subtype.val ∘ e.toEquiv))
    (hover : ∀ x, p (e.toEquiv x).val = (q x).val)
    (y : W) (G : FiberGeometry V y.val) (G' : FiberGeometry V' y) :
    Diffeomorph G'.manifold.smoothStructure.val G.manifold.smoothStructure.val := by
  let e₀ := chartFiberEquiv (q := q) e.toEquiv hover y
  refine ⟨e₀, (G.smoothness G'.manifold e₀).mpr ?_,
    (G'.smoothness G.manifold e₀.symm).mpr ?_⟩
  · exact smooth_comp (g := Subtype.val) (h := Subtype.val ∘ e.toEquiv)
      G'.tangent.inclusion_smooth hF
  · let j : fiber p y.val → p ⁻¹' W := fun z =>
      ⟨z.val, by change p z.val ∈ W; rw [z.property]; exact y.property⟩
    have hj : IsSmoothMap G.manifold A j :=
      smooth_into_open hAs j G.tangent.inclusion_smooth
    exact smooth_comp (g := j) (h := e.toEquiv.symm) hj e.contDiff_invFun

/-- The chart differential carries lifts of a base vector to lifts of its image
under the base inclusion. -/
private theorem chart_maps_lifts
    {F : X → E} (hF : IsSmoothMap Q S F) (hj : IsSmoothMap R T Subtype.val)
    (hover : ∀ x, p (F x) = (q x).val)
    (x : X) (y : W) (hy : q x = y) (v : TangentSpace Q x) :
    fiberDifferential (hp := hp)
        (⟨F x, (hover x).trans (congrArg Subtype.val hy)⟩ : fiber p y.val)
        (differentialValue Q S F hF x v) =
      differentialValue R T Subtype.val hj y
        (fiberDifferential (hp := hq) (⟨x, hy⟩ : fiber q y) v) := by
  subst y
  obtain ⟨hpF, h₁⟩ := Geo06.TangentDifferential.differential_comp_eq Q S T F p hF hp x
  obtain ⟨hjq, h₂⟩ := Geo06.TangentDifferential.differential_comp_eq
    Q R T q Subtype.val hq hj x
  have h := differential_congr_apply (f := p ∘ F) (g := Subtype.val ∘ q)
    (funext hover) hpF hjq x v
  have h' := (heq_of_eq (LinearMap.congr_fun h₁ v).symm).trans
    (h.trans (heq_of_eq (LinearMap.congr_fun h₂ v)))
  exact (cast_tangent_apply (T := T) (hover x) (differentialValue S T p hp (F x))
    (differentialValue Q S F hF x v)).trans (cast_of_heq (P := TangentSpace T) (hover x) h')

/-- The tangent map of a chart restricted to a fiber commutes with both
fiber inclusion differentials. -/
private theorem chart_maps_vertical
    {y : W} (G : FiberGeometry V y.val) (G' : FiberGeometry V' y)
    {hA : IsOpen (p ⁻¹' W)} {A : SmoothManifold m a (p ⁻¹' W)}
    (hAs : IsOpenRestriction S hA A)
    (e : Diffeomorph Q.smoothStructure.val A.smoothStructure.val)
    (hF : IsSmoothMap Q S (Subtype.val ∘ e.toEquiv))
    (hover : ∀ x, p (e.toEquiv x).val = (q x).val)
    (z : fiber q y) (L : TangentSpace G'.manifold z ≃ₗ[ℝ]
      TangentSpace G.manifold ((chartFiberDiffeomorph hAs e hF hover y G G').toEquiv z))
    (hL : IsDifferential G'.manifold G.manifold
      (chartFiberDiffeomorph hAs e hF hover y G G').toEquiv z L.toLinearMap)
    (w : TangentSpace G'.manifold z) :
    differentialValue Q S (Subtype.val ∘ e.toEquiv) hF z.val (G'.tangent.equiv z w).val =
      (G.tangent.equiv _ (L w)).val := by
  let F := Subtype.val ∘ e.toEquiv
  let e₀ := chartFiberDiffeomorph hAs e hF hover y G G'
  have h₁ := Geo06.TangentDifferential.differential_comp G'.manifold Q S
    Subtype.val F G'.tangent.inclusion_smooth hF z _ _
    (Geo06.TangentDifferential.differential_spec G'.manifold Q _ G'.tangent.inclusion_smooth z)
    (Geo06.TangentDifferential.differential_spec Q S F hF z.val)
  have h₂ := Geo06.TangentDifferential.differential_comp G'.manifold G.manifold S
    e₀.toEquiv Subtype.val e₀.contDiff_toFun G.tangent.inclusion_smooth z _ _
    hL (Geo06.TangentDifferential.differential_spec G.manifold S _
      G.tangent.inclusion_smooth (e₀.toEquiv z))
  have h := (Geo06.TangentDifferential.differential_exists G'.manifold S
    (F ∘ Subtype.val) (smooth_comp G'.tangent.inclusion_smooth hF) z).unique h₁ h₂
  rw [G'.tangent.equiv_eq, G.tangent.equiv_eq]
  exact LinearMap.congr_fun h w

private theorem regular_smoothPullback
    {F : X → E} (hF : IsSmoothMap Q S F) {k : ℕ} (ω : Field S k)
    (hω : IsRegularField V.source ⊤ k ω) :
    IsRegularField V'.source ⊤ k (smoothPullbackValue Q S F hF ω) :=
  Geo06.FormPullback.pullback_regular Q S V'.source V.source F hF
    (differentialValue Q S F hF) (Geo06.TangentDifferential.differential_spec Q S F hF)
    k ⊤ ω hω

private theorem chart_transports_fiber_form
    {hA : IsOpen (p ⁻¹' W)} {A : SmoothManifold m a (p ⁻¹' W)}
    (hAs : IsOpenRestriction S hA A) (hj : IsSmoothMap R T Subtype.val)
    (e : Diffeomorph Q.smoothStructure.val A.smoothStructure.val)
    (hF : IsSmoothMap Q S (Subtype.val ∘ e.toEquiv))
    (hover : ∀ x, p (e.toEquiv x).val = (q x).val)
    (y : W) (G : FiberGeometry V y.val) (G' : FiberGeometry V' y)
    {l : ℕ} (ω : Field S (l + (m - n))) (v : Fin l → TangentSpace R y)
    (η : Field G.manifold (m - n))
    (hη : IsFiberForm G ω (fun i => differentialValue R T Subtype.val hj y (v i)) η) :
    let e₀ := chartFiberDiffeomorph hAs e hF hover y G G'
    ∀ (L : ∀ z, TangentSpace G'.manifold z ≃ₗ[ℝ] TangentSpace G.manifold (e₀.toEquiv z)),
      (∀ z, IsDifferential G'.manifold G.manifold e₀.toEquiv z (L z).toLinearMap) →
      IsFiberForm G' (smoothPullbackValue Q S (Subtype.val ∘ e.toEquiv) hF ω) v
        (pullbackField G'.manifold G.manifold e₀.toEquiv (fun z => (L z).toLinearMap) η) := by
  intro e₀ L hL z lift w hlift
  let F : X → E := Subtype.val ∘ e.toEquiv
  let dF := differentialValue Q S F hF z.val
  let dd := differentialValue R T Subtype.val hj y
  have hlift₀ (i : Fin l) : fiberDifferential (hp := hp) (e₀.toEquiv z) (dF (lift i)) =
      dd (v i) :=
    (chart_maps_lifts hF hj hover z.val y z.property (lift i)).trans (congrArg dd (hlift i))
  have hvertical (i : Fin (m - n)) :
      dF (G'.tangent.equiv z (w i)).val = (G.tangent.equiv (e₀.toEquiv z) (L z (w i))).val :=
    chart_maps_vertical G G' hAs e hF hover z (L z) (hL z) (w i)
  let vertical (i : Fin (m - n)) := (G'.tangent.equiv z (w i)).val
  let vertical₀ (i : Fin (m - n)) := (G.tangent.equiv (e₀.toEquiv z) (L z (w i))).val
  let t := Fin.append lift vertical
  have htuple : Fin.append (fun i => dF (lift i)) vertical₀ = (fun i => dF (t i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (Fin.append_left (fun i => dF (lift i)) vertical₀ j).trans
        (congrArg dF (Fin.append_left lift vertical j)).symm
    · exact (Fin.append_right (fun i => dF (lift i)) vertical₀ j).trans
        ((hvertical j).symm.trans (congrArg dF (Fin.append_right lift vertical j)).symm)
  have htotal := Geo06.FormPullback.pullback_apply Q S F (differentialValue Q S F hF)
    (l + (m - n)) ω z.val t
  have hfiber := Geo06.FormPullback.pullback_apply G'.manifold G.manifold
    e₀.toEquiv (fun x => (L x).toLinearMap) (m - n) η z w
  have hcontract := hη (e₀.toEquiv z) (fun i => dF (lift i)) (fun i => L z (w i)) hlift₀
  exact hfiber.trans (hcontract.trans
    ((congrArg (fun args => evaluate (TangentSpace S (F z.val)) _ (ω (F z.val)) args) htuple).trans
      htotal.symm))

private theorem chart_fiber_evaluation
    {hA : IsOpen (p ⁻¹' W)} {A : SmoothManifold m a (p ⁻¹' W)}
    (hAs : IsOpenRestriction S hA A) (hj : IsSmoothMap R T Subtype.val)
    (e : Diffeomorph Q.smoothStructure.val A.smoothStructure.val)
    (hF : IsSmoothMap Q S (Subtype.val ∘ e.toEquiv))
    (hover : ∀ x, p (e.toEquiv x).val = (q x).val)
    (o : VerticalOrientation V) (o' : VerticalOrientation V')
    (hor : PreservesFiberRays o o' (Subtype.val ∘ e.toEquiv))
    (H : IsFiberSubmersion S T p) (H' : IsFiberSubmersion Q R q)
    {l : ℕ} (ω : Field S (l + (m - n))) (hω : IsRegularField V.source ⊤ _ ω)
    (y : W) (v : Fin l → TangentSpace R y) :
    evaluate (TangentSpace T y.val) l (fiberIntegralInDegree o ω y.val)
      (fun i => differentialValue R T Subtype.val hj y (v i)) =
    evaluate (TangentSpace R y) l
      (fiberIntegralInDegree o' (smoothPullbackValue Q S (Subtype.val ∘ e.toEquiv) hF ω) y) v := by
  classical
  let F := Subtype.val ∘ e.toEquiv
  let ω' := smoothPullbackValue Q S F hF ω
  let v₀ : Fin l → TangentSpace T y.val := fun i => differentialValue R T Subtype.val hj y (v i)
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V y.val
  obtain ⟨G'⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hq H' V' y
  let e₀ := chartFiberDiffeomorph hAs e hF hover y G G'
  obtain ⟨L, hL, _⟩ := Geo06.OrientedIntegration.diffeomorphism_differential
    G'.manifold G.manifold e₀
  obtain ⟨s, η, hs, hη, _⟩ :=
    (Geo06.OrientedFiberIntegral.fiber_integral_spec o H ω hω).1 y.val G v₀
  have hω' : IsRegularField V'.source ⊤ _ ω' := regular_smoothPullback hF ω hω
  obtain ⟨s', η', hs', hη', heval'⟩ :=
    (Geo06.OrientedFiberIntegral.fiber_integral_spec o' H' ω' hω').1 y G' v
  have hsign (z : fiber q y) : orientationSign s' s (f := e₀.toEquiv) L z = true := by
    have h := hor y G G' e₀ (fun _ => rfl) z (L z) (hL z)
    change (if Module.Ray.map (exteriorEquiv (m - n) (L z)) (s'.val z) =
      s.val (e₀.toEquiv z) then true else false) = true
    simp only [hs, hs', h, ite_true]
  obtain ⟨ξ, hξ, heval⟩ := Geo06.OrientedFiberIntegral.fiber_integral_substitution
    o H ω hω y.val G v₀ s η hs hη G'.manifold e₀ s' L hL hsign
  have hξform : IsFiberForm G' ω' v ξ.field := by
    rw [hξ]
    exact chart_transports_fiber_form hAs hj e hF hover y G G' ω v η.field hη L hL
  have heq : ξ.field = η'.field := fiber_form_unique G' ω' v hξform hη'
  have hξeq : ξ = η' := by
    cases ξ
    cases η'
    cases heq
    rfl
  rw [hξeq] at heval
  exact heval.trans heval'.symm

end Chart

theorem fiber_integral_local_in_degree : fiber_integral_local_in_degreeType.{u} := by
  intro m n a b c E B X _ _ _ S T p hp V W hW R hR hj Q q hq V' o o' H H' F hF hchart l ω hω
  obtain ⟨hover, hor, hA, A, hAs, e, he⟩ := hchart
  have hFe : F = Subtype.val ∘ e.toEquiv := funext fun x => (he x).symm
  subst F
  funext y
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective V'.target y l).injective
  apply AlternatingMap.ext
  intro v
  unfold smoothPullbackValue
  rw [Geo06.FormPullback.pullback_apply]
  exact chart_fiber_evaluation hAs hj e hF hover o o' hor H H' ω hω y v

theorem open_pullback_detects_equality : open_pullback_detects_equalityType.{u} := by
  intro n b B _ T W hW R hR hj w k α β h
  obtain ⟨L, hL⟩ := open_inclusion_differential_equiv T W hW R hR hj w
  have heq := (Geo06.TangentDifferential.differential_exists R T Subtype.val hj w).unique
    (Geo06.TangentDifferential.differential_spec R T Subtype.val hj w) hL
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent T
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective C w.val k).injective
  apply AlternatingMap.ext
  intro v
  let u (i : Fin k) := L.symm (v i)
  have hu : (fun i => differentialValue R T Subtype.val hj w (u i)) = v := by
    funext i
    exact (LinearMap.congr_fun heq (u i)).trans (L.apply_symm_apply _)
  have hval (γ : Field T k) :
      evaluate (TangentSpace R w) k (smoothPullbackValue R T Subtype.val hj γ w) u =
        evaluate (TangentSpace T w.val) k (γ w.val) v :=
    hu ▸ Geo06.FormPullback.pullback_apply R T Subtype.val (differentialValue R T Subtype.val hj)
      k γ w u
  exact (hval α).symm.trans ((congrArg
    (fun θ => evaluate (TangentSpace R w) k θ u) h).trans (hval β))

private theorem cast_smoothPullback
    {d e : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {Q : SmoothManifold d a X} {R : SmoothManifold e b Y}
    {f : X → Y} (hf : IsSmoothMap Q R f)
    {k l : ℕ} (h : k = l) (ω : Field R k) :
    (h ▸ smoothPullbackValue Q R f hf ω : Field Q l) =
      smoothPullbackValue Q R f hf (h ▸ ω) := by
  subst l
  rfl

private theorem cast_regular
    {d : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] {Q : SmoothManifold d a X}
    (C : SmoothManifolds.BundleOperationsData.CotangentBundle Q)
    {k l : ℕ} (h : k = l) (ω : Field Q k) (hω : IsRegularField C ⊤ k ω) :
    IsRegularField C ⊤ l (h ▸ ω) := by
  subst l
  exact hω

private theorem cast_round_trip {A B : Type u} (h : A = B) (b : B) :
    h.mp (h.mpr b) = b := by
  cases h
  rfl

theorem fiber_integral_local : fiber_integral_localType.{u} := by
  intro m n a b c E B X _ _ _ S T p hp V W hW R hR hj Q q hq V' o o' H H' F hF hchart k ω hω
  by_cases h : 0 ≤ (k : ℤ) - ((m - n : ℕ) : ℤ)
  · let l := ((k : ℤ) - ((m - n : ℕ) : ℤ)).toNat
    have hk : k = l + (m - n) := by dsimp [l]; omega
    have hreg := cast_regular V.source hk ω hω
    have hl := fiber_integral_local_in_degree hW hR hj o o' H H' F hF hchart (hk ▸ ω) hreg
    have hd : DegreeField R ((k : ℤ) - ((m - n : ℕ) : ℤ)) = Field R l := ite_eq_left h
    have hdT : DegreeField T ((k : ℤ) - ((m - n : ℕ) : ℤ)) = Field T l := ite_eq_left h
    simp only [degreePullback, fiberIntegral, dite_eq_left h, id, cast_smoothPullback hF hk]
    change hd.mpr (smoothPullbackValue R T Subtype.val hj
      (hdT.mp (hdT.mpr (fiberIntegralInDegree o (hk ▸ ω))))) =
      hd.mpr (fiberIntegralInDegree o' (smoothPullbackValue Q S F hF (hk ▸ ω)))
    rw [cast_round_trip]
    exact congrArg hd.mpr hl
  · have hzero : Subsingleton (DegreeField R ((k : ℤ) - ((m - n : ℕ) : ℤ))) := by
      simpa only [DegreeField, ite_eq_right h] using (inferInstance : Subsingleton PUnit)
    exact hzero.elim _ _

private theorem smoothPullback_congr
    {d e : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {Q : SmoothManifold d a X} {R : SmoothManifold e b Y}
    {f g : X → Y} (h : f = g) (hf : IsSmoothMap Q R f) (hg : IsSmoothMap Q R g)
    {k : ℕ} (ω : Field R k) :
    smoothPullbackValue Q R f hf ω = smoothPullbackValue Q R g hg ω := by
  subst g
  rfl

private theorem smoothPullback_comp
    {d e f : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : SmoothManifold d a X} {D : SmoothManifold e b Y} {E : SmoothManifold f c Z}
    {g : X → Y} {h : Y → Z} (hg : IsSmoothMap A D g) (hh : IsSmoothMap D E h) :
    ∀ {k : ℕ} (ω : Field E k),
      smoothPullbackValue A E (h ∘ g) (smooth_comp hg hh) ω =
        smoothPullbackValue A D g hg (smoothPullbackValue D E h hh ω) :=
  fun {k} ω => Geo06.FormPullback.pullback_comp A D E g h hg hh
    (differentialValue A D g hg) (differentialValue D E h hh)
    (differentialValue A E (h ∘ g) (smooth_comp hg hh))
    (Geo06.TangentDifferential.differential_spec A D g hg)
    (Geo06.TangentDifferential.differential_spec D E h hh)
    (Geo06.TangentDifferential.differential_spec A E (h ∘ g) (smooth_comp hg hh)) k ω

theorem fiber_integral_local_pair : fiber_integral_local_pairType.{u} := by
  intro m n a b c c' d E B K _ _ _ S T p hp V W hW R hR hj K₀ K₁ hK₁
    P P₁ hP hP₁ D hD hp₁ V₁ hq V' hq₁ V₁' o o' o₁ o₁' H H' H₁ H₁'
    F hF F₁ hF₁ hchart hchart₁ hi hpair k ω hω
  refine ⟨fiber_integral_local hW hR hj o o' H H' F hF hchart ω hω, ?_⟩
  have hω₁ : IsRegularField V₁.source ⊤ k (smoothPullbackValue D S Subtype.val hD.1 ω) :=
    Geo06.FormPullback.pullback_regular D S V₁.source V.source Subtype.val hD.1
      (differentialValue D S Subtype.val hD.1)
      (Geo06.TangentDifferential.differential_spec D S Subtype.val hD.1) k ⊤ ω hω
  have heq := fiber_integral_local hW hR hj o₁ o₁' H₁ H₁' F₁ hF₁ hchart₁ _ hω₁
  have hpull :
      smoothPullbackValue P₁ D F₁ hF₁ (smoothPullbackValue D S Subtype.val hD.1 ω) =
        smoothPullbackValue P₁ P (fun z => (z.1, z.2.val)) hi
          (smoothPullbackValue P S F hF ω) :=
    (smoothPullback_comp hF₁ hD.1 ω).symm.trans
      ((smoothPullback_congr (funext hpair) (smooth_comp hF₁ hD.1) (smooth_comp hi hF) ω).trans
        (smoothPullback_comp hi hF ω))
  exact heq.trans (congrArg (fiberIntegral o₁') hpull)

end Geo06.FiberStokesLocalTransport
