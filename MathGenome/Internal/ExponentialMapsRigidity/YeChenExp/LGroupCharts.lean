import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LGroupCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAutomorphism

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LTimeGroup
noncomputable section

open Set D12Complex D12Complex.HalfplaneAutomorphisms
open Specs.YeChenExp.Limits Specs.YeChenExp.LReturns
open Specs.YeChenExp.LComponentData
open YeChenExp.Aut (toPlaneMap)

namespace YeChenExp

local notation "ℍ" => D12Complex.upperHalfPlane
private abbrev RHP : Set ℂ := {z : ℂ | 0 < z.re}
private abbrev Sπ : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < Real.pi}

open private upper_to_right upper_to_strip from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DiskAut

private theorem chart_at {A B : Set ℂ} {p q f F : ℂ → ℂ}
    (hp : BiholomorphicPair A B p q) (hf : EqOn (p ∘ f) (F ∘ p) A) :
    EqOn (p ∘ f ∘ q) F B := by
  intro z hz
  have h := hf (hp.2.2.2.1 hz)
  simpa only [Function.comp_apply, hp.2.2.2.2.2 hz] using h

private theorem translation_chart {A S : Set ℂ} {G : Subgroup (Aut A)}
    {p q : ℂ → ℂ} (hp : BiholomorphicPair A S p q) (hS : S.Nonempty)
    (hG : ¬ DiscreteTopology G)
    (h : ∀ H : G, ∃ b : ℝ,
      EqOn (p ∘ toPlaneMap (H : Aut A)) (fun z => p z + (b : ℂ) * Complex.I) A)
    {V : Type} [AddGroup V] (e : Multiplicative V ≃* G) :
    ∃ β : V →+ ℝ, Function.Injective β ∧ ¬ DiscreteTopology (Set.range β) ∧
      ∀ t, EqOn (p ∘ toPlaneMap (e (Multiplicative.ofAdd t) : Aut A) ∘ q)
        (fun z => z + (β t : ℂ) * Complex.I) S := by
  obtain ⟨E, hE, _, hspec⟩ := MAutomorphism.chart_conjugacy hp
  obtain ⟨w, hw⟩ := hS
  let F : G → Aut S := fun H => E (H : Aut A)
  let δ : G → ℝ := fun H => (toPlaneMap (F H) w).im - w.im
  have hF (H : G) : EqOn (toPlaneMap (F H)) (fun z => z + (δ H : ℂ) * Complex.I) S := by
    obtain ⟨b, hb⟩ := h H
    have hf := (hspec (H : Aut A) (fun z => z + (b : ℂ) * Complex.I)).mp hb
    have hδ : δ H = b := by
      change (toPlaneMap (E (H : Aut A)) w).im - w.im = b
      have hval : toPlaneMap (E (H : Aut A)) w = w + (b : ℂ) * Complex.I := hf hw
      rw [hval]
      simp [Complex.add_im, Complex.mul_im]
    simpa only [hδ] using hf
  have hmul (H J : G) : δ (H * J) = δ H + δ J := by
    have hprod : F (H * J) = F H * F J := E.map_mul _ _
    have hval := hF (H * J) hw
    rw [hprod, Aut.mul_apply _ _ hw, hF H (Aut.mapsTo _ hw), hF J hw] at hval
    have him := congrArg Complex.im hval
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] at him
    linarith
  have hi : Function.Injective δ := by
    intro H J heq
    apply Subtype.ext
    apply E.injective
    apply (Aut.ext_iff _ _).mpr
    exact (hF H).trans (heq ▸ (hF J).symm)
  have hc : Continuous δ := by
    have hEval : Continuous (fun K : Aut S => toPlaneMap K w) := by
      let w₀ : S := ⟨w, hw⟩
      have hEval₀ : Continuous (fun K : Aut S => (Aut.toContinuousMap K w₀ : ℂ)) :=
        continuous_subtype_val.comp
          ((continuous_eval_const w₀).comp (Aut.continuous_toContinuousMap (A := S)))
      convert hEval₀ using 1
      exact funext fun K => Aut.toPlaneMap_apply_coe K w₀
    exact ((Complex.continuous_im.comp (hEval.comp (hE.comp continuous_subtype_val))).sub
      continuous_const)
  let β : V →+ ℝ :=
    { toFun := fun t => δ (e (Multiplicative.ofAdd t))
      map_zero' := by
        change δ (e 1) = 0
        rw [map_one]
        have hh := hmul 1 1
        rw [one_mul] at hh
        linarith
      map_add' := by
        intro t u
        change δ (e (Multiplicative.ofAdd t * Multiplicative.ofAdd u)) = _
        rw [map_mul]
        exact hmul _ _ }
  refine ⟨β, fun t u htu => congrArg Multiplicative.toAdd (e.injective (hi htu)), ?_, ?_⟩
  · intro hdisc
    let := hdisc
    have hr (H : G) : δ H ∈ Set.range β :=
      ⟨(e.symm H).toAdd, by change δ (e (e.symm H)) = δ H; rw [e.apply_symm_apply]⟩
    exact hG (DiscreteTopology.of_continuous_injective (hc.subtype_mk hr)
      (fun _ _ h₀ => hi (congrArg Subtype.val h₀)))
  · intro t
    apply chart_at hp
    exact (hspec _ _).mpr (hF (e (Multiplicative.ofAdd t)))

private theorem riemann_chart {A : Set ℂ} {a : ℂ} (ha : a ∈ A)
    (ho : IsOpen A) (hs : IsSimplyConnected A) (h0 : 0 ∉ A) :
    ∃ P Q : ℂ → ℂ, BiholomorphicPair 𝔻 A P Q := by
  have hproper : A ≠ univ := fun h => h0 (h ▸ mem_univ _)
  have hr := isRiemannComponent_of_domain ho hs hproper ha
  have hp := (normalized_riemann_pair hr).2.1
  rw [hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn ha] at hp
  exact ⟨_, _, hp⟩

private theorem commute_conjugate {A B : Set ℂ} {G : Subgroup (Aut A)}
    (hG : ∀ H J : G, H * J = J * H) (E : Aut A ≃* Aut B) (H J : G) :
    Commute (E (H : Aut A)) (E (J : Aut A)) := by
  show E (H : Aut A) * E (J : Aut A) = E (J : Aut A) * E (H : Aut A)
  rw [← map_mul, ← map_mul]
  exact congrArg (fun K : G => E (K : Aut A)) (hG H J)

theorem return_group_charts_conditional
    (hTime : Specs.YeChenExp.LTimeGroup.signedReturnTimes_group_type) :
    Specs.YeChenExp.LGroupCharts.return_group_charts_type := by
  classical
  intro c μ U r d a hd
  dsimp only
  let A := returnComponent c U r d a
  let G := returnGroup c U r A
  rcases hd with ⟨hm, hr, _, _, ha, _, _, hs, hzero, _, hnondisc, _, _, _⟩
  have haA : a ∈ A := mem_connectedComponentIn ha
  have ho : IsOpen A := (returnComponent_isDomain ha).2.1
  obtain ⟨⟨T, hT, e, he⟩, hcomm, _⟩ := hTime hm hr ho ⟨a, haA⟩
  refine ⟨T, hT, e, he, ?_⟩
  have hnontrivial : Nontrivial G := by
    by_contra h
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp h
    exact hnondisc inferInstance
  obtain ⟨D, hD⟩ := exists_ne (1 : G)
  obtain ⟨P₀, Q₀, hp₀⟩ := riemann_chart haA ho hs hzero
  obtain ⟨E₀, _, _, hE₀⟩ := MAutomorphism.chart_conjugacy (pair_symm hp₀)
  have hconj (H : G) :
      EqOn (Q₀ ∘ toPlaneMap (H : Aut A)) (toPlaneMap (E₀ (H : Aut A)) ∘ Q₀) A :=
    (hE₀ _ _).mpr (fun _ _ => rfl)
  have hD₀ : E₀ (D : Aut A) ≠ 1 := by
    intro hD₀
    apply hD
    apply Subtype.ext
    apply E₀.injective
    simpa using hD₀
  rcases MAutomorphism.disk_normal_forms _ hD₀ with
    ⟨p, q, u, hp, hu, hu₁, hDform⟩ | ⟨p, q, b, hp, hb, hDform⟩ |
    ⟨p, q, l, hp, hl, hl₁, hDform⟩
  · obtain ⟨E, _, _, hE⟩ := MAutomorphism.chart_conjugacy hp
    have hDrot := (hE _ (fun z => u * z)).mp hDform
    refine Or.inl ⟨P₀ ∘ q, p ∘ Q₀, pair_comp (pair_symm hp) hp₀, ?_⟩
    intro H
    obtain ⟨v, hv, hrot⟩ :=
      (MAutomorphism.elliptic_centralizer _ _ u hu hu₁ hDrot).mp
        ((commute_conjugate hcomm E₀ H D).map E)
    have h₁ := (hE _ (fun z => v * z)).mpr hrot
    refine ⟨v, hv, chart_at (pair_comp (pair_symm hp₀) hp) (fun z hz => ?_)⟩
    exact (congrArg p (hconj H hz)).trans (h₁ (hp₀.2.2.2.1 hz))
  · obtain ⟨E, _, _, hE⟩ := MAutomorphism.chart_conjugacy hp
    have hDtrans := (hE _ (fun z => z + (b : ℂ))).mp hDform
    let pp := p ∘ Q₀
    let qq := P₀ ∘ q
    have hpair : BiholomorphicPair A ℍ pp qq := pair_comp (pair_symm hp₀) hp
    have hc := pair_comp hpair upper_to_right
    have hfam (H : G) : ∃ b' : ℝ,
        EqOn ((fun z => -Complex.I * z) ∘ pp ∘ toPlaneMap (H : Aut A))
          (fun z => -Complex.I * pp z + (b' : ℂ) * Complex.I) A := by
      obtain ⟨a', ha'⟩ := (MAutomorphism.parabolic_centralizer _ _ b hb hDtrans).mp
        ((commute_conjugate hcomm E₀ H D).map E)
      have h₁ := (hE _ (fun z => z + (a' : ℂ))).mpr ha'
      refine ⟨-a', fun z hz => ?_⟩
      have hz' : pp (toPlaneMap (H : Aut A) z) = pp z + (a' : ℂ) :=
        (congrArg p (hconj H hz)).trans (h₁ (hp₀.2.2.2.1 hz))
      change -Complex.I * pp (toPlaneMap (H : Aut A) z) =
        -Complex.I * pp z + ((-a' : ℝ) : ℂ) * Complex.I
      rw [hz', Complex.ofReal_neg]
      ring
    have hS : (RHP : Set ℂ).Nonempty := ⟨1, by simp⟩
    obtain ⟨β, hi, hn, hβ⟩ := translation_chart hc hS hnondisc hfam e
    refine Or.inr ⟨RHP, _, _, β, Or.inr rfl, pair_symm hc, hi, hn, fun t => ?_⟩
    rw [← he t]
    exact hβ t
  · obtain ⟨E, _, _, hE⟩ := MAutomorphism.chart_conjugacy hp
    have hDdil := (hE _ (fun z => (l : ℂ) * z)).mp hDform
    let pp := p ∘ Q₀
    let qq := P₀ ∘ q
    have hpair : BiholomorphicPair A ℍ pp qq := pair_comp (pair_symm hp₀) hp
    have hc := pair_comp hpair upper_to_strip
    have hfam (H : G) : ∃ b' : ℝ,
        EqOn ((fun z => -Complex.I * Complex.log z) ∘ pp ∘ toPlaneMap (H : Aut A))
          (fun z => -Complex.I * Complex.log (pp z) + (b' : ℂ) * Complex.I) A := by
      obtain ⟨a', hpos, ha'⟩ :=
        (MAutomorphism.hyperbolic_centralizer _ _ l hl hl₁ hDdil).mp
          ((commute_conjugate hcomm E₀ H D).map E)
      have h₁ := (hE _ (fun z => (a' : ℂ) * z)).mpr ha'
      refine ⟨-Real.log a', fun z hz => ?_⟩
      have hz' : pp (toPlaneMap (H : Aut A) z) = (a' : ℂ) * pp z :=
        (congrArg p (hconj H hz)).trans (h₁ (hp₀.2.2.2.1 hz))
      have hz₀ : pp z ≠ 0 := by
        have hpos : 0 < (pp z).im := hpair.2.2.1 hz
        exact fun he => by simp [he] at hpos
      change -Complex.I * Complex.log (pp (toPlaneMap (H : Aut A) z)) =
        -Complex.I * Complex.log (pp z) + ((-Real.log a' : ℝ) : ℂ) * Complex.I
      rw [hz', Complex.log_ofReal_mul hpos hz₀, Complex.ofReal_neg]
      ring
    have hS : (Sπ : Set ℂ).Nonempty :=
      ⟨(Real.pi / 2 : ℝ), by
        change 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
        constructor <;> linarith [Real.pi_pos]⟩
    obtain ⟨β, hi, hn, hβ⟩ := translation_chart hc hS hnondisc hfam e
    refine Or.inr ⟨Sπ, _, _, β, Or.inl rfl, pair_symm hc, hi, hn, fun t => ?_⟩
    rw [← he t]
    exact hβ t

end YeChenExp

theorem _root_.«YeChenExp».«return_group_charts» : _root_.«Specs».«YeChenExp».«LGroupCharts».«return_group_charts_type» :=
  @_root_.«YeChenExp».«return_group_charts_conditional» (@_root_.«YeChenExp».«signedReturnTimes_group»)
