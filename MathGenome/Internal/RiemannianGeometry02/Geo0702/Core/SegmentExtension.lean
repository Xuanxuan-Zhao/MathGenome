import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.SegmentExtension
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0205

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702

open Set Filter
open scoped Topology
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.GeodesicData
  P202.SecondVariationData P202.CurvatureData P202.JacobiData
open P202.Geometry P202.Geometry.GeodesicCriticalityCorners
open Specs.Geo0702.Core.SegmentExtension

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem velocity_mono {c : ℝ → M} {s d : Set ℝ} {t : ℝ}
    {v : TangentSpace S (c t)} (hv : HasVelocityWithinAt S c d t v) (hs : s ⊆ d) :
    HasVelocityWithinAt S c s t v := by
  obtain ⟨hc, e, he, hp, hd⟩ := hv
  exact ⟨hc.mono hs, e, he, hp, hd.mono hs⟩

private theorem velocity_at_of_mem_nhds {c : ℝ → M} {s : Set ℝ} {t : ℝ}
    {v : TangentSpace S (c t)} (h : HasVelocityWithinAt S c s t v) (hs : s ∈ 𝓝 t) :
    HasVelocityWithinAt S c univ t v := by
  obtain ⟨hc, e, he, hp, hd⟩ := h
  exact ⟨(hc.continuousAt hs).continuousWithinAt, e, he, hp,
    (hd.hasDerivAt hs).hasDerivWithinAt⟩

private theorem velocity_union {c : ℝ → M} {s d : Set ℝ} {t : ℝ}
    {v : TangentSpace S (c t)} (hd : t ∈ d)
    (hv : HasVelocityWithinAt S c s t v) (hw : HasVelocityWithinAt S c d t v) :
    HasVelocityWithinAt S c (s ∪ d) t v := by
  obtain ⟨hc, e, he, hp, hder⟩ := hv
  exact ⟨hc.union hw.1, e, he, hp,
    hder.union (CurveCovariantDerivative.velocity_coordinates hw hd e he hp)⟩

private theorem parallel_union (C : Connection (tangentBundle S))
    {q : ℝ → Phase S} {s d : Set ℝ} {t : ℝ} (ht : t ∈ d)
    (hunique : UniqueDiffWithinAt ℝ d t)
    (hsV : HasVelocityWithinAt S (fun r => (q r).1) s t (q t).2)
    (hdV : HasVelocityWithinAt S (fun r => (q r).1) d t (q t).2)
    (hsD : HasCovariantDerivativeWithinAt C (fun r => (q r).1) (fun r => (q r).2) s t 0)
    (hdD : HasCovariantDerivativeWithinAt C (fun r => (q r).1) (fun r => (q r).2) d t 0)
    (hs : t ∈ s) (hsunique : UniqueDiffWithinAt ℝ s t) :
    HasCovariantDerivativeWithinAt C (fun r => (q r).1) (fun r => (q r).2) (s ∪ d) t 0 := by
  obtain ⟨w, hw, U, hU, f, hp, v', hder, hz⟩ := hsD
  have heq := CurveCovariantDerivative.velocity_unique hs hsunique hw hsV
  subst w
  obtain ⟨w', hder'⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hdD f hp
  have hz' := CurveCovariantDerivative.local_formula C ht hunique hdD f hp hdV hder'
  have hsame : w' = v' := by
    have hEq := congrArg (f.basis ⟨(q t).1, hp⟩).equivFun (hz'.symm.trans hz)
    simp only [frameDerivative, LinearEquiv.apply_symm_apply] at hEq
    exact add_right_cancel hEq
  exact ⟨_, velocity_union ht hsV hdV, U, hU, f, hp, v',
    hder.union (hsame ▸ hder'), hz⟩

private theorem phase_within_congr (C : Connection (tangentBundle S))
    {q r : ℝ → Phase S} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (heq : EqOn q r s)
    (hv : HasVelocityWithinAt S (fun x => (q x).1) s t (q t).2)
    (hd : HasCovariantDerivativeWithinAt C (fun x => (q x).1) (fun x => (q x).2) s t 0) :
    HasVelocityWithinAt S (fun x => (r x).1) s t (r t).2 ∧
      HasCovariantDerivativeWithinAt C (fun x => (r x).1) (fun x => (r x).2) s t 0 := by
  have hb : EqOn (fun x => (q x).1) (fun x => (r x).1) s :=
    fun _ hx => congrArg Sigma.fst (heq hx)
  have hw (x : ℝ) (hx : x ∈ s) : HEq (q x).2 (r x).2 :=
    (Sigma.ext_iff.mp (heq hx)).2
  have hcast : cast (congrArg (TangentSpace S) (hb ht)) (q t).2 = (r t).2 :=
    eq_of_heq ((cast_heq _ _).trans (hw t ht))
  exact ⟨hcast ▸ hasVelocityWithinAt_congr_eqOn ht hb hv,
    parallelWithinAt_congr_eqOn C ht hb hw hd⟩

private theorem local_geodesic_through (C : Connection (tangentBundle S))
    (w : Phase S) (t : ℝ) :
    ∃ (U : Set ℝ) (q : ℝ → Phase S), U ∈ 𝓝 t ∧ q t = w ∧ IsGeodesicOn S C U q := by
  obtain ⟨I, q, hq⟩ := Geo0701.C0105.maximal_exists S C w
  have hmem : t ∈ affineDomain I.carrier 1 (-t) := by
    change 1 * t + -t ∈ I.carrier
    simpa using hq.1
  have hopen : IsOpen (affineDomain I.carrier 1 (-t)) :=
    I.isOpen.preimage ((continuous_const.mul continuous_id).add continuous_const)
  refine ⟨_, _, hopen.mem_nhds hmem, ?_, Geo0701.C0105.affine_geodesic S C _ _ 1 (-t) hq.2.2.1⟩
  simpa [affineCurve] using hq.2.1

theorem affineSegment_extends : AffineSegmentExtends.{u} := by
  intro n M _ S C c a b hab hc
  classical
  let p : ℝ → Phase S := fun t => ⟨c t, segmentTangent S c a b t⟩
  obtain ⟨U₁, q₁, hU₁, hqa, hq₁⟩ := local_geodesic_through C (p a) a
  obtain ⟨U₂, q₂, hU₂, hqb, hq₂⟩ := local_geodesic_through C (p b) b
  obtain ⟨l, l', _, hlmem, hleft⟩ := exists_Icc_mem_subset_of_mem_nhds hU₁
  obtain ⟨r', r, _, hrmem, hright⟩ := exists_Icc_mem_subset_of_mem_nhds hU₂
  have ⟨hl, hl'⟩ : a ∈ Ioo l l' := by
    rw [← interior_Icc, mem_interior_iff_mem_nhds]
    exact hlmem
  have ⟨hr', hr⟩ : b ∈ Ioo r' r := by
    rw [← interior_Icc, mem_interior_iff_mem_nhds]
    exact hrmem
  have hL : Icc l a ⊆ U₁ := (Icc_subset_Icc le_rfl hl'.le).trans hleft
  have hR : Icc b r ⊆ U₂ := (Icc_subset_Icc hr'.le le_rfl).trans hright
  let q : ℝ → Phase S := fun t => if t < a then q₁ t else if b < t then q₂ t else p t
  have eqL : EqOn q₁ q (Icc l a) := by
    intro t ht
    rcases ht.2.lt_or_eq with h | rfl
    · simp [q, h]
    · simpa [q, hab.not_gt] using hqa
  have eqR : EqOn q₂ q (Icc b r) := by
    intro t ht
    rcases ht.1.lt_or_eq with h | rfl
    · simp [q, (hab.trans h).not_gt, h]
    · simpa [q, hab.not_gt] using hqb
  have eqM : EqOn p q (Icc a b) := fun t ht => by simp [q, ht.1.not_gt, ht.2.not_gt]
  have fromOpen {D : Set ℝ} {f : ℝ → Phase S} {s : Set ℝ} (hf : IsGeodesicOn S C D f)
      (hsub : s ⊆ D) (heq : EqOn f q s) (t : ℝ) (ht : t ∈ s) :=
    phase_within_congr C ht heq (velocity_mono (hf t (hsub ht)).1 (subset_univ _))
      (covariantDerivativeWithin_of_at C (hf t (hsub ht)).2)
  have middle (t : ℝ) (ht : t ∈ Icc a b) :=
    phase_within_congr C ht eqM
      (P202.Geometry.FirstVariation.segmentVelocity_spec hc.1 zero_lt_one ht) (hc.2 t ht)
  have hjoin {s d : Set ℝ} {t : ℝ} (hs : t ∈ s) (ht : t ∈ d)
      (hsu : UniqueDiffWithinAt ℝ s t) (hdu : UniqueDiffWithinAt ℝ d t)
      (hn : s ∪ d ∈ 𝓝 t)
      (h₁ : HasVelocityWithinAt S (fun x => (q x).1) s t (q t).2 ∧
        HasCovariantDerivativeWithinAt C (fun x => (q x).1) (fun x => (q x).2) s t 0)
      (h₂ : HasVelocityWithinAt S (fun x => (q x).1) d t (q t).2 ∧
        HasCovariantDerivativeWithinAt C (fun x => (q x).1) (fun x => (q x).2) d t 0) :
      HasVelocityWithinAt S (fun x => (q x).1) univ t (q t).2 ∧
        HasCovariantDerivativeAt C (fun x => (q x).1) (fun x => (q x).2) t 0 :=
    ⟨velocity_at_of_mem_nhds (velocity_union ht h₁.1 h₂.1) hn,
      SecondVariation.hasCovariantDerivativeWithinAt_of_mem_nhds C (parallel_union C ht hdu h₁.1 h₂.1 h₁.2 h₂.2 hs hsu) hn⟩
  refine ⟨D13Unified.OpenTimeInterval.bounded l r (hl.trans (hab.trans hr)), q,
    fun _ ht => ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩, ?_, eqM.symm⟩
  intro t ht
  change t ∈ Ioo l r at ht
  rcases lt_trichotomy t a with hta | hta | hat
  · have h := fromOpen hq₁ hL eqL t ⟨ht.1.le, hta.le⟩
    have hn := Icc_mem_nhds ht.1 hta
    exact ⟨velocity_at_of_mem_nhds h.1 hn, SecondVariation.hasCovariantDerivativeWithinAt_of_mem_nhds C h.2 hn⟩
  · subst t
    have h₁ : a ∈ Icc l a := ⟨hl.le, le_rfl⟩
    have h₂ : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hn : Icc l a ∪ Icc a b ∈ 𝓝 a :=
      mem_of_superset (Icc_mem_nhds hl hab) (fun x hx => by
        by_cases h : x ≤ a
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨le_of_not_ge h, hx.2⟩)
    exact hjoin h₁ h₂ (uniqueDiffOn_Icc hl a h₁) (uniqueDiffOn_Icc hab a h₂)
      hn (fromOpen hq₁ hL eqL a h₁) (middle a h₂)
  · rcases lt_trichotomy t b with htb | htb | hbt
    · have h := middle t ⟨hat.le, htb.le⟩
      have hn := Icc_mem_nhds hat htb
      exact ⟨velocity_at_of_mem_nhds h.1 hn, SecondVariation.hasCovariantDerivativeWithinAt_of_mem_nhds C h.2 hn⟩
    · subst t
      have h₁ : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      have h₂ : b ∈ Icc b r := ⟨le_rfl, hr.le⟩
      have hn : Icc a b ∪ Icc b r ∈ 𝓝 b :=
        mem_of_superset (Icc_mem_nhds hab hr) (fun x hx => by
          by_cases h : x ≤ b
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨le_of_not_ge h, hx.2⟩)
      exact hjoin h₁ h₂ (uniqueDiffOn_Icc hab b h₁) (uniqueDiffOn_Icc hr b h₂)
        hn (middle b h₁) (fromOpen hq₂ hR eqR b h₂)
    · have h := fromOpen hq₂ hR eqR t ⟨hbt.le, ht.2.le⟩
      have hn := Icc_mem_nhds hbt ht.2
      exact ⟨velocity_at_of_mem_nhds h.1 hn, SecondVariation.hasCovariantDerivativeWithinAt_of_mem_nhds C h.2 hn⟩

private theorem restrict_jacobi_jet_iff
    {C : Connection (tangentBundle S)} {R : CurvatureTensor S}
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ I.carrier) (J V : (t : ℝ) → TangentSpace S (q t).1) :
    (GeodesicSegment.restrict C I q hq hab hsub).IsJacobiJet R
      (fun t => J t.val) (fun t => V t.val) ↔
    ∀ t ∈ Icc a b,
      HasCovariantDerivativeWithinAt C (fun s => (q s).1) J (Icc a b) t (V t) ∧
      HasCovariantDerivativeWithinAt C (fun s => (q s).1) V (Icc a b) t
        (-(R.val (q t).1 (J t) (q t).2 (q t).2)) := by
  let seg := GeodesicSegment.restrict C I q hq hab hsub
  let p := seg.phaseRepresentative
  let j := seg.fieldRepresentative (fun t => J t.val)
  let v := seg.fieldRepresentative (fun t => V t.val)
  let f := fun t => -(R.val (q t).1 (J t) (q t).2 (q t).2)
  let f' := fun t => -(R.val (p t).1 (j t) (p t).2 (p t).2)
  have htime (t : ℝ) (ht : t ∈ Icc a b) : (projIcc a b hab.le t).val = t :=
    congrArg Subtype.val (projIcc_of_mem hab.le ht)
  have hb : EqOn (fun t => (q t).1) (fun t => (p t).1) (Icc a b) :=
    fun t ht => congrArg (fun s => (q s).1) (htime t ht).symm
  have hfield (W : (t : ℝ) → TangentSpace S (q t).1) (t : ℝ) (ht : t ∈ Icc a b) :
      HEq (W t) (W (projIcc a b hab.le t).val) := by rw [htime t ht]
  have hj (t : ℝ) (ht : t ∈ Icc a b) : HEq (J t) (j t) := hfield J t ht
  have hv (t : ℝ) (ht : t ∈ Icc a b) : HEq (V t) (v t) := hfield V t ht
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HEq (f t) (f' t) := hfield f t ht
  have transfer {c d : ℝ → M} (he : EqOn c d (Icc a b))
      {X : (t : ℝ) → TangentSpace S (c t)} {Y : (t : ℝ) → TangentSpace S (d t)}
      (hXY : ∀ t ∈ Icc a b, HEq (X t) (Y t)) {t : ℝ} (ht : t ∈ Icc a b)
      {D : TangentSpace S (c t)} {E : TangentSpace S (d t)} (hDE : HEq D E)
      (hD : HasCovariantDerivativeWithinAt C c X (Icc a b) t D) :
      HasCovariantDerivativeWithinAt C d Y (Icc a b) t E := by
    have hcast : cast (congrArg (TangentSpace S) (he ht)) D = E :=
      eq_of_heq ((cast_heq _ D).trans hDE)
    exact hcast ▸ hasCovariantDerivativeWithinAt_congr_eqOn C ht he hXY hD
  change (∀ t ∈ Icc a b, HasCovariantDerivativeWithinAt C (fun s => (p s).1) j (Icc a b) t (v t) ∧
      HasCovariantDerivativeWithinAt C (fun s => (p s).1) v (Icc a b) t (f' t)) ↔ _
  constructor
  · intro h t ht
    exact ⟨transfer hb.symm (fun s hs => (hj s hs).symm) ht (hv t ht).symm (h t ht).1,
      transfer hb.symm (fun s hs => (hv s hs).symm) ht (hf t ht).symm (h t ht).2⟩
  · intro h t ht
    exact ⟨transfer hb hj ht (hv t ht) (h t ht).1, transfer hb hv ht (hf t ht) (h t ht).2⟩

private theorem fields_eq_on_Icc_of_eq_on_Ioo (C : Connection (tangentBundle S))
    {c : ℝ → M} {a b : ℝ} (hab : a < b)
    {F G : (t : ℝ) → TangentSpace S (c t)}
    (hF : ∀ t ∈ Icc a b, ∃ D, HasCovariantDerivativeWithinAt C c F (Icc a b) t D)
    (hG : ∀ t ∈ Icc a b, ∃ D, HasCovariantDerivativeWithinAt C c G (Icc a b) t D)
    (heq : ∀ t ∈ Ioo a b, F t = G t) :
    ∀ t ∈ Icc a b, F t = G t := by
  intro t ht
  obtain ⟨U, hU, hp, ⟨frame⟩⟩ :=
    SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) (c t)
  obtain ⟨D, hD⟩ := hF t ht
  obtain ⟨E, hE⟩ := hG t ht
  obtain ⟨d, hd⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hD frame hp
  obtain ⟨e, he⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hE frame hp
  have hclosure : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  have : NeBot (𝓝[Ioo a b] t) := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hcoeff := tendsto_nhds_unique_of_eventuallyEq
    (hd.continuousWithinAt.mono Ioo_subset_Icc_self)
    (he.continuousWithinAt.mono Ioo_subset_Icc_self)
    (mem_of_superset self_mem_nhdsWithin (fun s hs =>
      show coefficientsAlong frame c F s = coefficientsAlong frame c G s by
        rw [coefficientsAlong]
        split
        · rw [coefficientsAlong, dite_eq_left ‹c s ∈ U›, heq s hs]
        · rw [coefficientsAlong, dite_eq_right ‹c s ∉ U›]))
  rw [CurveCovariantDerivative.coefficientsAlong_of_mem frame c F t hp,
    CurveCovariantDerivative.coefficientsAlong_of_mem frame c G t hp] at hcoeff
  exact (frame.basis ⟨c t, hp⟩).equivFun.injective hcoeff

theorem jacobiJet_extends : JacobiJetExtends.{u} := by
  intro n M _ S g C hC R hR I q hq a b hab hsub J V
  classical
  constructor
  · intro h
    let j : (t : ℝ) → TangentSpace S (q t).1 := fun t => if ht : t ∈ Icc a b then J ⟨t, ht⟩ else 0
    let v : (t : ℝ) → TangentSpace S (q t).1 := fun t => if ht : t ∈ Icc a b then V ⟨t, ht⟩ else 0
    have hj (t : Icc a b) : j t.val = J t := by simp only [j, dite_eq_left t.property]
    have hv (t : Icc a b) : v t.val = V t := by simp only [v, dite_eq_left t.property]
    have hclosed := (restrict_jacobi_jet_iff (R := R) hq hab hsub j v).mp
      ((funext hj).symm ▸ (funext hv).symm ▸ h)
    let K := D13Unified.OpenTimeInterval.bounded a b hab
    have hKI : K.carrier ⊆ I.carrier := Ioo_subset_Icc_self.trans hsub
    have hqK : IsGeodesicOn S C K.carrier q := fun t ht => hq t (hKI ht)
    have hjet t (ht : t ∈ K.carrier) :=
      let h' := hclosed t (Ioo_subset_Icc_self ht)
      let hn := Icc_mem_nhds ht.1 ht.2
      And.intro (SecondVariation.hasCovariantDerivativeWithinAt_of_mem_nhds (J := univ) C h'.1 hn)
        (SecondVariation.hasCovariantDerivativeWithinAt_of_mem_nhds (J := univ) C h'.2 hn)
    obtain ⟨s, hs⟩ := exists_between hab
    obtain ⟨j₀, hj₀, hjinit, hvinit, _⟩ :=
      Geo0701.C0205.exists_unique S g C hC R hR I q hq s (hKI hs) (j s) (v s)
    obtain ⟨v₀, h₀⟩ := hj₀
    obtain ⟨k, _, _, _, huniq⟩ :=
      Geo0701.C0205.exists_unique S g C hC R hR K q hqK s hs (j s) (v s)
    have heq t (ht : t ∈ K.carrier) : j₀ t = j t :=
      (huniq j₀ ⟨v₀, fun r hr => h₀ r (hKI hr)⟩ hjinit hvinit t ht).trans
        (huniq j ⟨v, hjet⟩ rfl (hjet s hs).1 t ht).symm
    have hjeq := fields_eq_on_Icc_of_eq_on_Ioo C hab
      (fun t ht => ⟨v₀ t, covariantDerivativeWithin_of_at C (h₀ t (hsub ht)).1⟩)
      (fun t ht => ⟨v t, (hclosed t ht).1⟩) heq
    have hveq t (ht : t ∈ Icc a b) : v₀ t = v t := by
      have hD := SecondVariation.hasCovariantDerivativeWithinAt_congr_field C ht
        (covariantDerivativeWithin_of_at (J := Icc a b) C (h₀ t (hsub ht)).1) (fun r hr => (hjeq r hr).symm)
      exact CurveCovariantDerivative.covariantDerivative_unique C ht
        (uniqueDiffOn_Icc hab t ht) hD (hclosed t ht).1
    refine ⟨j₀, v₀, h₀, ?_⟩
    intro t
    exact ⟨(hjeq t.val t.property).trans (hj t), (hveq t.val t.property).trans (hv t)⟩
  · rintro ⟨j, v, hjv, heq⟩
    have hr := (restrict_jacobi_jet_iff hq hab hsub j v).mpr fun t ht =>
      ⟨covariantDerivativeWithin_of_at C (hjv t (hsub ht)).1,
        covariantDerivativeWithin_of_at C (hjv t (hsub ht)).2⟩
    have hJ : (fun t : Icc a b => j t.val) = J := funext fun t => (heq t).1
    have hV : (fun t : Icc a b => v t.val) = V := funext fun t => (heq t).2
    exact hJ ▸ hV ▸ hr

end Geo0702
