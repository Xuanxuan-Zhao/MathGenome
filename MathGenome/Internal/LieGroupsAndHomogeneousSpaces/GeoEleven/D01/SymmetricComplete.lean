import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricBoundaryless
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryRigidity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HopfRinow
import Batteries.Tactic.OpenPrivate

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace GeoEleven.SymmetricComplete

open Specs.GeoEleven.SymmetricComplete
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.GeodesicBasic
open Specs.GeoEleven.GlobalSymmetryDefs Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.NormalCoordinates Specs.GeoEleven.RiemannianDefs

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Transfer

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N]

omit [IsManifold I ∞ M] in
private theorem cast_tangentEnd {p x y : M} (L : E →L[ℝ] E) (he : x = y) :
    cast (congrArg (fun z : M => TangentSpace I p →L[ℝ] TangentSpace I z) he) L = L := by
  subst y
  rfl

private theorem symmetryJet {g : RiemannianMetricData (M := M) I} {p : M}
    {s : RiemannianIsometryValue g g} (hs : IsPointSymmetryValue g p s) :
    s.val p = p ∧ (show E →L[ℝ] E from mfderiv I I s.val p) = -ContinuousLinearMap.id ℝ E := by
  obtain ⟨hp, hd⟩ := hs
  exact ⟨hp, (cast_tangentEnd (I := I) (E := E) (p := p) (mfderiv I I s.val p) hp).symm.trans hd⟩

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem differential_inverse (e : M ≃ₘ^∞⟮I, J⟯ N) (x : M) :
    (mfderiv J I e.symm (e x)).comp (mfderiv I J e x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have h₁ := mfderiv_comp x (e.symm.mdifferentiable (by simp) (e x)) (e.mdifferentiable (by simp) x)
  have h₂ : (⇑e.symm ∘ ⇑e) = (id : M → M) := funext e.symm_apply_apply
  rw [h₂, mfderiv_id] at h₁
  exact h₁.symm

private theorem isometry_pairing {g : RiemannianMetricData (M := M) I}
    {h : RiemannianMetricData (M := N) J} (e : RiemannianIsometryValue g h)
    (x : M) (u v : E) :
    h.inner (e.val x) (mfderiv I J e.val x u) (mfderiv I J e.val x v) = g.inner x u v :=
  congrArg (fun (B : TangentBilinearForm (M := M) I) => B x u v) e.property

private theorem symmetric_of_isometry {g : RiemannianMetricData (M := M) I}
    {h : RiemannianMetricData (M := N) J} (e : RiemannianIsometryValue g h)
    (hh : IsGloballySymmetricValue h) : IsGloballySymmetricValue g := by
  intro p
  obtain ⟨s, hs⟩ := hh (e.val p)
  obtain ⟨hp, hd⟩ := symmetryJet hs
  let f := e.val
  let S := s.val
  let r := (f.trans S).trans f.symm
  let A : M → (E →L[ℝ] F) := fun x => mfderiv I J f x
  let B : N → (F →L[ℝ] F) := fun x => mfderiv J J S x
  let D : N → (F →L[ℝ] E) := fun x => mfderiv J I f.symm x
  have hinv (x : M) : (D (f x)).comp (A x) = ContinuousLinearMap.id ℝ E :=
    differential_inverse f x
  have hright (y : N) : (A (f.symm y)).comp (D y) = ContinuousLinearMap.id ℝ F :=
    differential_inverse f.symm y
  have hcomp (x : M) : S (f x) = f (r x) := (f.apply_symm_apply _).symm
  have dr (x : M) : (show E →L[ℝ] E from mfderiv I I r x) =
      (D (S (f x))).comp ((B (f x)).comp (A x)) := by
    have hfirst : (show E →L[ℝ] F from mfderiv I J (f.trans S) x) = (B (f x)).comp (A x) :=
      mfderiv_comp x (S.mdifferentiable (by simp) (f x)) (f.mdifferentiable (by simp) x)
    calc
      _ = (mfderiv J I f.symm (S (f x))).comp (mfderiv I J (f.trans S) x) :=
        mfderiv_comp x (f.symm.mdifferentiable (by simp) _) ((f.trans S).mdifferentiable (by simp) x)
      _ = _ := congrArg (fun L : E →L[ℝ] F => (D (S (f x))).comp L) hfirst
  have hd_push (x : M) (u : E) : A (r x) (mfderiv I I r x u) = B (f x) (A x u) := by
    have he := congrArg (fun L : E →L[ℝ] E => A (r x) (L u)) (dr x)
    exact he.trans (congrArg (fun L : F →L[ℝ] F => L (B (f x) (A x u))) (hright (S (f x))))
  have hm : pullbackTangentFormValue (I := I) (J := I) r g.inner = g.inner := by
    funext x
    ext u v
    calc
      g.inner (r x) (mfderiv I I r x u) (mfderiv I I r x v) =
          h.inner (f (r x)) (A (r x) (mfderiv I I r x u)) (A (r x) (mfderiv I I r x v)) :=
        (isometry_pairing e (r x) _ _).symm
      _ = h.inner (S (f x)) (B (f x) (A x u)) (B (f x) (A x v)) :=
        (congrArg₂ (fun (a b : F) => h.inner (f (r x)) a b) (hd_push x u) (hd_push x v)).trans
          (congrArg (fun y => h.inner y (B (f x) (A x u)) (B (f x) (A x v))) (hcomp x).symm)
      _ = h.inner (f x) (A x u) (A x v) := isometry_pairing s (f x) _ _
      _ = g.inner x u v := isometry_pairing e x u v
  have hp' : r p = p := (congrArg f.symm hp).trans (f.symm_apply_apply p)
  refine ⟨⟨r, hm⟩, hp', ?_⟩
  refine (cast_tangentEnd (I := I) (E := E) (p := p) (mfderiv I I r p) hp').trans ((dr p).trans ?_)
  have hD : D (S (f p)) = D (f p) := congrArg D hp
  refine (congrArg₂ (fun P Q => P.comp (Q.comp (A p))) hD hd).trans ?_
  apply ContinuousLinearMap.ext
  intro u
  have he := congrArg (fun L : E →L[ℝ] E => L u) (hinv p)
  change D (f p) (A p u) = u at he
  change D (f p) ((-ContinuousLinearMap.id ℝ F) (A p u)) = -u
  rw [neg_apply, ContinuousLinearMap.id_apply, map_neg, he]

end Transfer


section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle I M
local notation "Metric" => RiemannianMetricData (M := M) I
local notation "Conn" => AffineConnectionValue (M := M) I

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem affineVelocity {γ : ℝ → M} {J K : Set ℝ} {t k d : ℝ} {v : TangentSpace I (γ (d + k * t))}
    (h : HasCurveVelocityWithinAtValue γ J (d + k * t) v)
    (hm : MapsTo (fun z : ℝ => d + k * z) K J) :
    HasCurveVelocityWithinAtValue (fun z : ℝ => γ (d + k * z)) K t (k • v) := by
  obtain ⟨A, hA, hv⟩ := h
  have hφ : HasDerivAt (fun z : ℝ => d + k * z) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add d
  let B : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) (d + k * t) :=
    ContinuousLinearMap.toSpanSingleton ℝ k
  have hB : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun z : ℝ => d + k * z) K t B :=
    hφ.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt
  refine ⟨A.comp B, hA.comp t hB hm, ?_⟩
  change A ((1 : ℝ) • k) = k • v
  have he : A (k • (tangentSpaceCastModel 𝓘(ℝ) (d + k * t)).symm 1) = k • v := by
    rw [map_smul, hv]
  change A (k • (1 : ℝ)) = k • v at he
  simpa [smul_eq_mul] using he

omit [T2Space M] [SecondCountableTopology M] in
private theorem affineGeodesic {C : Conn} {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    {J K : Set ℝ} {d k : ℝ} (h : IsGeodesicOnValue C γ V J)
    (hm : MapsTo (fun z : ℝ => d + k * z) K J) :
    IsGeodesicOnValue C (fun z : ℝ => γ (d + k * z)) (fun z => k • V (d + k * z)) K := by
  refine ⟨fun t ht => affineVelocity (h.1 _ (hm ht)) hm, ?_⟩
  intro t ht
  have hφ : HasDerivWithinAt (fun z : ℝ => d + k * z) k K t := by
    apply HasDerivAt.hasDerivWithinAt
    simpa using ((hasDerivAt_id t).const_mul k).const_add d
  have hp := GenomeCurveDerivative.reparam C (φ := fun z => d + k * z) (h.2 _ (hm ht)) hφ hm
  rw [smul_zero] at hp
  obtain ⟨w, hw, U, b, hb, hU, htU, dv, hder, hzero⟩ := hp
  refine ⟨w, hw, U, b, hb, hU, htU, fun i => k * dv i, ?_, ?_⟩
  · intro i
    simpa [Function.comp_def, map_smul, smul_eq_mul] using (hder i).const_mul k
  · have he : frameDerivativeValue C hb w (k • V (d + k * t)) (fun i => k * dv i) =
        k • frameDerivativeValue C hb w (V (d + k * t)) dv := by
      simp [frameDerivativeValue, Finset.smul_sum, smul_add, smul_smul, map_smul, smul_eq_mul, mul_assoc]
    rw [he, ← hzero, smul_zero]

private def affineInterval (J : D13Unified.OpenTimeInterval) (d k : ℝ) {u : ℝ}
    (hu : d + k * u ∈ J.carrier) : D13Unified.OpenTimeInterval where
  carrier := (fun t : ℝ => d + k * t) ⁻¹' J.carrier
  nonempty := ⟨u, hu⟩
  ordConnected := by
    constructor
    intro x hx y hy z hz
    by_cases hk : 0 ≤ k
    · exact J.ordConnected.out hx hy ⟨by dsimp; gcongr; exact hz.1,
          by dsimp; gcongr; exact hz.2⟩
    · have hk' : k ≤ 0 := le_of_not_ge hk
      exact J.ordConnected.out hy hx
        ⟨add_le_add_right (mul_le_mul_of_nonpos_left hz.2 hk') d,
         add_le_add_right (mul_le_mul_of_nonpos_left hz.1 hk') d⟩
  isOpen := J.isOpen.preimage (continuous_const.add (continuous_const.mul continuous_id))
private theorem geodesics_eq_at {C : Conn} {J K : D13Unified.OpenTimeInterval} {q r : ℝ → TM}
    (hq : IsGeodesicOnValue C (fun t => (q t).proj) (fun t => (q t).2) J.carrier)
    (hr : IsGeodesicOnValue C (fun t => (r t).proj) (fun t => (r t).2) K.carrier)
    {a t : ℝ} (haJ : a ∈ J.carrier) (haK : a ∈ K.carrier) (ha : q a = r a)
    (htJ : t ∈ J.carrier) (htK : t ∈ K.carrier) : q t = r t := by
  have h₀ : a + 1 * 0 = a := by ring
  let J' := affineInterval J a 1 (u := 0) (h₀.symm ▸ haJ)
  let K' := affineInterval K a 1 (u := 0) (h₀.symm ▸ haK)
  obtain ⟨F, hF, _⟩ := GeoEleven.GeodesicBasic.family_exists C
  have hq' : IsGeodesicOnValue C (fun t => (q (a + 1 * t)).proj)
      (fun t => (q (a + 1 * t)).2) J'.carrier := by
    simpa only [one_smul] using affineGeodesic hq (K := J'.carrier) (d := a) (k := 1) (fun _ h => h)
  have hr' : IsGeodesicOnValue C (fun t => (r (a + 1 * t)).proj)
      (fun t => (r (a + 1 * t)).2) K'.carrier := by
    simpa only [one_smul] using affineGeodesic hr (K := K'.carrier) (d := a) (k := 1) (fun _ h => h)
  have h0J' : 0 ∈ J'.carrier := show a + 1 * 0 ∈ J.carrier by rwa [h₀]
  have h0K' : 0 ∈ K'.carrier := show a + 1 * 0 ∈ K.carrier by rwa [h₀]
  obtain ⟨_, _, _, hmax⟩ := hF (q a)
  have hqEq := (hmax J' (fun t => q (a + 1 * t)) h0J' (by rw [h₀]) hq').2
  have hrEq := (hmax K' (fun t => r (a + 1 * t)) h0K' (by rw [h₀, ha]) hr').2
  have htime : a + 1 * (t - a) = t := by ring
  have hJ' : t - a ∈ J'.carrier := show a + 1 * (t - a) ∈ J.carrier by rwa [htime]
  have hK' : t - a ∈ K'.carrier := show a + 1 * (t - a) ∈ K.carrier by rwa [htime]
  simpa only [htime] using (hqEq hJ').symm.trans (hrEq hK')
/-- Reflect a phase curve on the whole reflected time interval. -/
private def reflectedPhase {g : Metric} (s : RiemannianIsometryValue g g)
    (b : ℝ) (q : ℝ → TM) (t : ℝ) : TM :=
  let z := q (b + (-1) * t)
  ⟨s.val z.proj, mfderiv I I s.val z.proj ((-1 : ℝ) • z.2)⟩

private theorem reflectedGeodesic {g : Metric} {C : Conn} (hC : IsLeviCivitaValue g C)
    (s : RiemannianIsometryValue g g) (b : ℝ) {q : ℝ → TM} {J K : Set ℝ}
    (hq : IsGeodesicOnValue C (fun t => (q t).proj) (fun t => (q t).2) J)
    (hm : MapsTo (fun t : ℝ => b + (-1) * t) K J) :
    IsGeodesicOnValue C (fun t => (reflectedPhase s b q t).proj)
      (fun t => (reflectedPhase s b q t).2) K :=
  GeodesicNaturality.geodesic hC hC s.val s.property (affineGeodesic hq hm)

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem reflectedPhase_center {g : Metric} {s : RiemannianIsometryValue g g}
    {b a : ℝ} {q : ℝ → TM} (hb : b + (-1) * a = a)
    (hs : IsPointSymmetryValue g (q a).proj s) : reflectedPhase s b q a = q a := by
  obtain ⟨hp, hd⟩ := symmetryJet hs
  unfold reflectedPhase
  dsimp only
  rw [hb]
  apply congrArg₂ (fun (p : M) (v : E) => (⟨p, v⟩ : TM)) hp
  change (show E →L[ℝ] E from mfderiv I I s.val (q a).proj) ((-1 : ℝ) • (q a).2) = _
  rw [hd]
  simp only [neg_apply, ContinuousLinearMap.id_apply, neg_one_smul, neg_neg]


end

theorem pointSymmetry_unique : pointSymmetry_uniqueType := by
  intro E M _ _ _ _ _ _ _ _ _ g p s r hs hr
  obtain ⟨hs₀, hs₁⟩ := symmetryJet hs
  obtain ⟨hr₀, hr₁⟩ := symmetryJet hr
  exact IsometryRigidity.eqOfFirstJet g s r p (hs₀.trans hr₀.symm) (hs₁.trans hr₁.symm)

theorem pointSymmetry_involutive : pointSymmetry_involutiveType := by
  intro E M _ _ _ _ _ _ _ _ _ g p s hs
  obtain ⟨hp, hd⟩ := symmetryJet hs
  have chain (x : M) :
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (s.val.trans s.val) x) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s.val (s.val x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s.val x) :=
    mfderiv_comp x (s.val.mdifferentiable (by simp) (s.val x)) (s.val.mdifferentiable (by simp) x)
  let square : RiemannianIsometryValue g g := ⟨s.val.trans s.val, by
    funext x
    ext u v
    change g.inner (s.val (s.val x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (s.val.trans s.val) x u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (s.val.trans s.val) x v) = g.inner x u v
    have harg (w : E) := congrArg (fun A : E →L[ℝ] E => A w) (chain x)
    exact (congrArg₂ (fun (a b : E) => g.inner (s.val (s.val x)) a b) (harg u) (harg v)).trans
      ((isometry_pairing s (s.val x) _ _).trans (isometry_pairing s x u v))⟩
  let e : RiemannianIsometryValue g g := ⟨Diffeomorph.refl 𝓘(ℝ, E) M ∞, by
    funext x
    ext u v
    change g.inner x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x v) = g.inner x u v
    rw [mfderiv_id]
    rfl⟩
  have hsq := IsometryRigidity.eqOfFirstJet g square e p (by
    change s.val (s.val p) = p
    rw [hp, hp]) (by
    change (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (s.val.trans s.val) p) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id p
    have hc := chain p
    change (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (s.val.trans s.val) p) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s.val (s.val p)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s.val p) at hc
    refine hc.trans ?_
    let D : M → (E →L[ℝ] E) := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s.val x
    have hd' : D (s.val p) = -ContinuousLinearMap.id ℝ E := (congrArg D hp).trans hd
    refine (congrArg₂ (fun A B : E →L[ℝ] E => A.comp B) hd' hd).trans ?_
    refine (ContinuousLinearMap.ext fun v => ?_).trans mfderiv_id.symm
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, neg_neg]
    rfl)
  intro x
  exact congrArg (fun f : RiemannianIsometryValue g g => f.val x) hsq

open private map_expAt from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryRigidity

theorem pointSymmetry_isolated : pointSymmetry_isolatedType := by
  intro E M _ _ _ _ _ _ _ _ g p s hs
  obtain ⟨hp, hd⟩ := symmetryJet hs
  obtain ⟨C, hC, _⟩ := GeoEleven.LeviCivitaBasic.existsUnique g
  obtain ⟨r, b, _, hball, hzero, hcenter, hb⟩ := NormalCoordinates.normalBall g C hC p
  have hpt : p ∈ b.target := hcenter ▸ b.map_source hzero
  filter_upwards [b.open_target.mem_nhds hpt] with q hq hfix
  let u : E := b.symm q
  have hu : u ∈ b.source := b.map_target hq
  have hnu : -u ∈ b.source := by
    rw [hball] at hu ⊢
    simpa [tangentBall] using hu
  obtain ⟨hv, hbu⟩ := hb u hu
  have hbn := (hb (-u) hnu).2
  have hq' : b u = q := b.right_inv hq
  have he : b (-u) = s.val (b u) := by
    rw [hbn, hbu]
    have hm := map_expAt hC s p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm u) hv
    have hdv := congrArg (fun A : E →L[ℝ] E =>
      A ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm u)) hd
    have he := congrArg₂ (fun (q : M) (v : E) => expAt C q v) hp hdv
    simpa only [neg_apply, ContinuousLinearMap.id_apply, map_neg] using he.symm.trans hm
  have hneg : -u = u := b.toOpenPartialHomeomorph.injOn hnu hu (by
    change b (-u) = b u
    rw [he, hq', hfix])
  have h0 : u = 0 := by
    have ht : (2 : ℝ) • u = 0 := by
      calc
        (2 : ℝ) • u = u + u := two_smul ℝ u
        _ = -u + u := congrArg (fun x => x + u) hneg.symm
        _ = 0 := neg_add_cancel u
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  calc
    q = b u := hq'.symm
    _ = p := by simpa only [h0] using hcenter

theorem pointSymmetry_reverses : pointSymmetry_reversesType := by
  intro E M _ _ _ _ _ _ _ _ g C hC γ V J hJ hOrd hγ a ha s hs t ht ht'
  let L : D13Unified.OpenTimeInterval := ⟨⟨J, ⟨a, ha⟩, hOrd⟩, hJ⟩
  let q : ℝ → TangentBundle 𝓘(ℝ, E) M := fun z => ⟨γ z, V z⟩
  have hc : 2 * a + (-1) * a = a := by ring
  let K := affineInterval L (2 * a) (-1) (u := a) (hc.symm ▸ ha)
  have hr := reflectedGeodesic hC s (2 * a) hγ
    (K := K.carrier) (q := q) (fun _ h => h)
  have htime : 2 * a + (-1) * (2 * a - t) = t := by ring
  have haK : a ∈ K.carrier := show 2 * a + (-1) * a ∈ J by rwa [hc]
  have hmem : 2 * a - t ∈ K.carrier := show 2 * a + (-1) * (2 * a - t) ∈ J by rwa [htime]
  have he := geodesics_eq_at (q := q) (r := reflectedPhase s (2 * a) q)
    (J := L) (K := K) hγ hr ha haK (reflectedPhase_center hc hs).symm ht' hmem
  have hp := congrArg TotalSpace.proj he.symm
  change s.val (γ (2 * a + (-1) * (2 * a - t))) = γ (2 * a - t) at hp
  rwa [htime] at hp

theorem geodesicallyComplete : geodesicallyCompleteType := by
  intro E M _ _ _ _ _ _ _ _ g C hC hsym p v
  obtain ⟨F, hF, _⟩ := GeoEleven.GeodesicBasic.family_exists C
  let w : TangentBundle 𝓘(ℝ, E) M := ⟨p, v⟩
  let J := F.interval w
  let q := F.curve w
  obtain ⟨h0, hq0, hq, hmax⟩ := hF w
  change 0 ∈ J.carrier at h0
  -- Reflection about the midpoint of 0 and b gives a second solution through time 0.
  have hsub (b : ℝ) (hb : b ∈ J.carrier) (u : ℝ) (hu : u ∈ J.carrier) :
      b - u ∈ J.carrier := by
    let a := b / 2
    have ha : a ∈ J.carrier := by
      rcases le_total 0 b with h | h
      · exact J.ordConnected.out h0 hb ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
      · exact J.ordConnected.out hb h0 ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hc : b + (-1) * a = a := by dsimp [a]; ring
    obtain ⟨s, hs⟩ := hsym (q a).proj
    let K := affineInterval J b (-1) (u := a) (hc.symm ▸ ha)
    let r := reflectedPhase s b q
    have hr := reflectedGeodesic hC s b hq (q := q) (K := K.carrier) (fun _ h => h)
    have h0K : 0 ∈ K.carrier := by
      change b + (-1) * 0 ∈ J.carrier
      simpa using hb
    have haK : a ∈ K.carrier := show b + (-1) * a ∈ J.carrier by rwa [hc]
    have he := geodesics_eq_at (J := J) (K := K) (q := q) (r := r) hq hr ha haK
      (reflectedPhase_center hc hs).symm h0 h0K
    have hK := (hmax K r h0K (he.symm.trans hq0) hr).1
    apply hK
    change b + (-1) * (b - u) ∈ J.carrier
    have htime : b + (-1) * (b - u) = u := by ring
    simpa only [htime] using hu
  -- Closure under subtraction and openness force the time interval to be all of ℝ.
  have hall : J.carrier = univ := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (J.isOpen.mem_nhds h0)
    have hadd {a b : ℝ} (ha : a ∈ J.carrier) (hb : b ∈ J.carrier) : a + b ∈ J.carrier := by
      have hn := hsub 0 h0 b hb
      have he := hsub a ha (0 - b) hn
      have htime : a - (0 - b) = a + b := by ring
      simpa only [htime] using he
    apply eq_univ_of_forall
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
    have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hε.le) hn
    have hsmall : t / n ∈ J.carrier := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn)
    have hmul (m : ℕ) : (m : ℝ) * (t / n) ∈ J.carrier := by
      induction m with
      | zero => simpa using h0
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        exact hadd ih hsmall
    simpa only [mul_div_cancel₀ t hnpos.ne'] using hmul n
  refine ⟨fun t => (q t).proj, fun t => (q t).2, hall ▸ hq, ?_⟩
  exact hq0

theorem complete : completeType := by
  intro E M _ _ _ _ _ _ _ _ _ g hg
  obtain ⟨C, hC, _⟩ := GeoEleven.LeviCivitaBasic.existsUnique g
  exact (GeoEleven.HopfRinow.hopfRinow g C hC).1.mpr (geodesicallyComplete hC hg)

theorem complete_boundarylessPresentation : complete_boundarylessPresentationType := by
  intro n _ M t _ _ _ c _ g hg
  obtain ⟨d, hd, h, e, he⟩ := GeoEleven.exists_boundarylessPresentation hg
  let := d
  let := hd
  have hh := symmetric_of_isometry e hg
  exact ⟨d, hd, h, e, he, hh, complete hh⟩

end
end GeoEleven.SymmetricComplete
