import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveTensors

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven

open Specs.GeoEleven.InvariantTensors Specs.GeoEleven.ReductiveTensors
  Specs.GeoEleven.TensorFields

section Quotient

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Subgroup G} [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

local notation "Q" => (G ⧸ H)
local notation "cosetMk" => (QuotientGroup.mk : G → Q)
local notation "o" => (cosetMk 1)
local notation "J" => 𝓘(ℝ, F)

/-- Transport the fixed subspace and its evaluation equivalence along the change of coordinates. -/
private theorem transportCorrespondence
    (P : ReductivePresentation (E := E) H)
    (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q) (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o) (c : P.m ≃ₗ[ℝ] (E ⧸ A))
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))) (σ : H →* (P.m ≃ₗ[ℝ] P.m))
    (hσ : ∀ h, (σ h).trans c = c.trans (ρ h)) {r s : ℕ}
    (hc : Correspondence H r s hs A e ρ) :
    ComplementTensorCorrespondence P hs (c.trans e) σ r s := by
  obtain ⟨fields, fixed, eval, hfields, hfixed, heval, hext⟩ := hc
  let L : Tensor r s P.m ≃ₗ[ℝ] Tensor r s (E ⧸ A) := tensorTransport c
  have intertwine (h : H) (u : Tensor r s P.m) :
      L (tensorTransport (σ h) u) = tensorTransport (ρ h) (L u) := by
    change tensorTransport c (tensorTransport (σ h) u) = tensorTransport (ρ h) (tensorTransport c u)
    rw [tensorTransport_trans, tensorTransport_trans, hσ]
  let fixedM := fixed.comap L.toLinearMap
  let k : fixedM ≃ₗ[ℝ] fixed :=
    { toFun := fun x => ⟨L x.val, x.property⟩
      invFun := fun y => ⟨L.symm y.val, show L (L.symm y.val) ∈ fixed by
        rw [LinearEquiv.apply_symm_apply]
        exact y.property⟩
      left_inv := fun x => Subtype.ext (L.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (L.apply_symm_apply y.val)
      map_add' := fun _ _ => Subtype.ext (L.map_add _ _)
      map_smul' := fun _ _ => Subtype.ext (L.map_smul _ _) }
  refine ⟨fields, fixedM, eval.trans k.symm, hfields, ?_, ?_, ?_⟩
  · intro u
    change L u ∈ fixed ↔ _
    rw [hfixed]
    constructor
    · intro hu h
      apply L.injective
      rw [intertwine, hu]
    · intro hu h
      rw [← intertwine, hu]
  · intro T
    change L.symm (eval T).val = tensorTransport (c.trans e).symm (T.val o)
    apply L.injective
    rw [LinearEquiv.apply_symm_apply, heval]
    change _ = tensorTransport c (tensorTransport (c.trans e).symm (T.val o))
    rw [tensorTransport_trans]
    have heq : (c.trans e).symm.trans c = e.symm := by
      apply LinearEquiv.ext
      intro v
      exact c.apply_symm_apply (e.symm v)
    rw [heq]
  · intro u g
    change (eval.symm (k u)).val (cosetMk g) = _
    rw [hext]
    change tensorTransport _ (tensorTransport e (tensorTransport c u.val)) = _
    rw [tensorTransport_trans c e]

section BilinearTensors

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private def twoSlots (v w : V) : ∀ i, TensorSlot 0 2 V i :=
  slotArguments Fin.elim0 ![v, w]

private theorem twoSlots_eta (q : ∀ i, TensorSlot 0 2 V i) :
    twoSlots (q (.inr 0)) (q (.inr 1)) = q := by
  funext i
  rcases i with i | i
  · exact Fin.elim0 i
  · fin_cases i <;> rfl

private theorem twoSlots_update_left (v w v' : V) :
    Function.update (twoSlots v w) (.inr 0) v' = twoSlots v' w := by
  funext i
  rcases i with i | i
  · exact Fin.elim0 i
  · fin_cases i
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (show (Sum.inr (1 : Fin 2) : Fin 0 ⊕ Fin 2) ≠ .inr 0 by decide) _ _

private theorem twoSlots_update_right (v w w' : V) :
    Function.update (twoSlots v w) (.inr 1) w' = twoSlots v w' := by
  funext i
  rcases i with i | i
  · exact Fin.elim0 i
  · fin_cases i
    · exact Function.update_of_ne (show (Sum.inr (0 : Fin 2) : Fin 0 ⊕ Fin 2) ≠ .inr 1 by decide) _ _
    · exact Function.update_self _ _ _

private def tensorOfBilin (b : LinearMap.BilinForm ℝ V) : Tensor 0 2 V :=
  MultilinearMap.mk' (fun q => b (q (.inr 0)) (q (.inr 1)))
    (by
      intro q i x y
      rw [← twoSlots_eta q]
      rcases i with i | i
      · exact Fin.elim0 i
      · fin_cases i
        · exact LinearMap.congr_fun (map_add b x y) _
        · exact map_add (b _) x y)
    (by
      intro q i c x
      rw [← twoSlots_eta q]
      rcases i with i | i
      · exact Fin.elim0 i
      · fin_cases i
        · exact LinearMap.congr_fun (map_smul b c x) _
        · exact map_smul (b _) c x)

private theorem tensor_eval_transport (d : V ≃ₗ[ℝ] W) (T : Tensor 0 2 V) (v w : V) :
    tensorTransport d T (twoSlots (d v) (d w)) = T (twoSlots v w) := by
  change T _ = T _
  congr 1
  funext i
  rcases i with i | i
  · exact Fin.elim0 i
  · fin_cases i <;> exact d.symm_apply_apply _

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V]

private def continuousBilinOfTensor (T : Tensor 0 2 V) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap (T.toLinearMap (twoSlots v 0) (.inr 1))
      map_add' := by
        intro v w
        ext z
        change T (Function.update (twoSlots (v + w) 0) (.inr 1) z) =
          T (Function.update (twoSlots v 0) (.inr 1) z) +
          T (Function.update (twoSlots w 0) (.inr 1) z)
        simp only [twoSlots_update_right]
        have h := T.map_update_add (twoSlots 0 z) (.inr 0) v w
        change T (Function.update (twoSlots 0 z) (.inr 0) (v + w : V)) = _ at h
        simpa only [twoSlots_update_left] using h
      map_smul' := by
        intro c v
        ext z
        change T (Function.update (twoSlots (c • v) 0) (.inr 1) z) =
          c • T (Function.update (twoSlots v 0) (.inr 1) z)
        simp only [twoSlots_update_right]
        have h := T.map_update_smul (twoSlots 0 z) (.inr 0) c v
        change T (Function.update (twoSlots 0 z) (.inr 0) (c • v : V)) = _ at h
        simpa only [twoSlots_update_left] using h }

private theorem continuousBilinOfTensor_apply (T : Tensor 0 2 V) (v w : V) :
    continuousBilinOfTensor T v w = T (twoSlots v w) :=
  congrArg T (twoSlots_update_right v 0 w)

end BilinearTensors

private theorem metricCorrespondence [FiniteDimensional ℝ F]
    (P : ReductivePresentation (E := E) H)
    (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q) (e : P.m ≃ₗ[ℝ] TangentSpace J o)
    (σ : H →* (P.m ≃ₗ[ℝ] P.m))
    (hσ : ∀ h : H, (σ h).toLinearMap = P.adjointOnComplement h)
    (hi : ∀ (h : H) (v : P.m),
      e (σ h v) = mfderiv J J (fun x : Q => (h : G) • x) o (e v))
    (hc : ComplementTensorCorrespondence P hs e σ 0 2) :
    ComplementMetricCorrespondence P hs e := by
  let (x : Q) : FiniteDimensional ℝ (TangentSpace J x) :=
    inferInstanceAs (FiniteDimensional ℝ F)
  let D := cosetLeftDerivativeValue H hs
  have coset_base (g : G) : cosetLeftValue H hs g o = cosetMk g := by
    change cosetMk (g * 1) = cosetMk g
    rw [mul_one]
  have metric_eq (b : InvariantMetric hs) (g : G) (v w : TangentSpace J o) :
      b.val.inner (cosetMk g) (D g o v) (D g o w) = b.val.inner o v w := by
    rw [← coset_base g]
    exact b.property g o v w
  let restriction : InvariantMetric hs →
      {B : LinearMap.BilinForm ℝ P.m // P.IsInvariantInnerProduct B} := fun b =>
    ⟨LinearMap.BilinForm.congr e.symm
        (LinearMap.toContinuousLinearMap.symm.toLinearMap.comp (b.val.inner o).toLinearMap), by
      refine ⟨⟨fun _ _ => b.val.symm _ _ _⟩,
        fun v hv => b.val.pos _ _ (fun hz => hv (e.injective (hz.trans (e.map_zero).symm))), ?_⟩
      intro h v w
      have hfix : cosetLeftValue H hs (h : G) o = o :=
        (coset_base h).trans (QuotientGroup.eq.mpr (by simp [H.inv_mem h.property]))
      have hv (u : P.m) : e (P.adjointOnComplement h u) = D (h : G) o (e u) :=
        (congrArg e (LinearMap.congr_fun (hσ h).symm u)).trans (hi h u)
      change b.val.inner o (e (P.adjointOnComplement h v)) (e (P.adjointOnComplement h w)) =
        b.val.inner o (e v) (e w)
      calc
        _ = b.val.inner o (D h o (e v)) (D h o (e w)) :=
          congrArg₂ (fun v w => b.val.inner o v w) (hv v) (hv w)
        _ = b.val.inner (cosetLeftValue H hs h o) (D h o (e v)) (D h o (e w)) :=
          congrArg (fun x : Q => b.val.inner x (D h o (e v)) (D h o (e w))) hfix.symm
        _ = _ := b.property h o _ _⟩
  have restriction_apply (b : InvariantMetric hs) (v w : P.m) :
      (restriction b).val v w = b.val.inner o (e v) (e w) := rfl
  have hinj : Function.Injective restriction := by
    intro b b' h
    have h₀ (v w : TangentSpace J o) : b.val.inner o v w = b'.val.inner o v w := by
      obtain ⟨v, rfl⟩ := e.surjective v
      obtain ⟨w, rfl⟩ := e.surjective w
      exact congrArg (fun C => C.val v w) h
    apply Subtype.ext
    have hi' : b.val.inner = b'.val.inner := by
      funext x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hg := metric_eq b g
      have hg' := metric_eq b' g
      ext v w
      obtain ⟨v, rfl⟩ := (D g o).surjective v
      obtain ⟨w, rfl⟩ := (D g o).surjective w
      exact (hg v w).trans ((h₀ v w).trans (hg' v w).symm)
    cases b with
    | mk b hb =>
      cases b' with
      | mk b' hb' =>
        cases b
        cases b'
        cases hi'
        rfl
  obtain ⟨fields, fixed, ev, hfields, hfixed, hev, hext⟩ := hc
  have hsurj : Function.Surjective restriction := by
    intro b
    -- Extend the corresponding fixed tensor, then recover its continuous bilinear forms.
    let t : fixed := ⟨tensorOfBilin b.val, (hfixed _).mpr fun h => by
      apply MultilinearMap.ext
      intro q
      rw [← twoSlots_eta q]
      obtain ⟨v, hv⟩ := (σ h).surjective (q (.inr 0))
      obtain ⟨w, hw⟩ := (σ h).surjective (q (.inr 1))
      rw [← hv, ← hw]
      calc
        _ = b.val v w := tensor_eval_transport (σ h) (tensorOfBilin b.val) v w
        _ = b.val (P.adjointOnComplement h v) (P.adjointOnComplement h w) :=
          (b.property.2.2 h v w).symm
        _ = _ := congrArg₂ (fun x y => b.val x y)
          (LinearMap.congr_fun (hσ h).symm v) (LinearMap.congr_fun (hσ h).symm w)⟩
    let T := ev.symm t
    let inner : TangentBilinearForm (M := Q) J := fun x => continuousBilinOfTensor (T.val x)
    have pointwise (g : G) (v w : P.m) :
        inner (cosetLeftValue H hs g o) (D g o (e v)) (D g o (e w)) = b.val v w := by
      rw [show inner _ _ _ = T.val (cosetLeftValue H hs g o) (twoSlots (D g o (e v)) (D g o (e w)))
        from continuousBilinOfTensor_apply ..]
      have ht := hext t g
      rw [← coset_base g] at ht
      change T.val (cosetLeftValue H hs g o) = _ at ht
      rw [ht, tensor_eval_transport, tensor_eval_transport]
      rfl
    have hsym : ∀ x v w, inner x v w = inner x w v := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← coset_base g]
      intro v w
      obtain ⟨v, rfl⟩ := (e.trans (D g o)).surjective v
      obtain ⟨w, rfl⟩ := (e.trans (D g o)).surjective w
      exact (pointwise g v w).trans ((b.property.1.eq v w).trans (pointwise g w v).symm)
    have hpos : ∀ x v, v ≠ 0 → 0 < inner x v v := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← coset_base g]
      intro v hv
      obtain ⟨v, rfl⟩ := (e.trans (D g o)).surjective v
      have hn : v ≠ 0 := fun hz => hv (by simp [hz])
      exact (pointwise g v v).symm ▸ b.property.2.1 v hn
    have hsm : inner.Smooth := by
      classical
      let basis := Module.finBasis ℝ F
      refine (TangentBilinearForm.smooth_iff_coefficients basis inner).mpr fun p i j => ?_
      have h := ((hfields _).mp T.property).1 p (twoSlots (basis i) (basis j))
      apply (h.contMDiffAt ((chartAt F p).open_source.mem_nhds (mem_chart_source F p))).congr_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro x
      change continuousBilinOfTensor (T.val x)
        ((trivializationAt F (TangentSpace J) p).symmL ℝ x (basis i))
        ((trivializationAt F (TangentSpace J) p).symmL ℝ x (basis j)) =
          tensorInTangentChartValue T.val p x (twoSlots (basis i) (basis j))
      rw [continuousBilinOfTensor_apply]
      change T.val x _ = T.val x _
      congr 1
      funext a
      rcases a with a | a
      · exact Fin.elim0 a
      · fin_cases a <;> rfl
    have hinv (g : G) (x : Q) (v w : TangentSpace J x) :
        inner (cosetLeftValue H hs g x) (D g x v) (D g x w) = inner x v w := by
      have hT := (tensorFieldInvariantUnder_iff_transport (cosetLeftValue H hs g) T.val).mp
        (((hfields _).mp T.property).2 g) x
      change tensorTransport (D g x) (T.val x) = T.val (cosetLeftValue H hs g x) at hT
      change continuousBilinOfTensor _ _ _ = continuousBilinOfTensor _ _ _
      rw [continuousBilinOfTensor_apply, continuousBilinOfTensor_apply, ← hT, tensor_eval_transport]
    let metric : InvariantMetric hs := ⟨⟨inner, hsym, hpos, hsm⟩, hinv⟩
    refine ⟨metric, ?_⟩
    apply Subtype.ext
    ext v w
    have h := hev T
    rw [ev.apply_symm_apply] at h
    calc
      _ = inner o (e v) (e w) := restriction_apply metric v w
      _ = T.val o (twoSlots (e v) (e w)) := continuousBilinOfTensor_apply _ _ _
      _ = tensorTransport e.symm (T.val o) (twoSlots v w) := by
        simpa only [LinearEquiv.symm_apply_apply] using
          (tensor_eval_transport e.symm (T.val o) (e v) (e w)).symm
      _ = _ := (congrArg (fun u : Tensor 0 2 P.m => u (twoSlots v w)) h).symm
  exact ⟨Equiv.ofBijective restriction ⟨hinj, hsurj⟩, restriction_apply⟩


end Quotient

open Specs.GeoEleven.ReductiveDefs Specs.GeoEleven.Isotropy

/-- The reductive correspondence in the coordinates given by the quotient differential. -/
theorem reductiveTensorCorrespondence : reductiveTensorCorrespondenceType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H P
  obtain ⟨t, s, A, B, hA, _, chart, hm, _, hp, hs, _, _, e, ρ, he, hρ, hint⟩ :=
    exists_cosetIsotropy (E := E) H P.isClosed
  let := t
  let := s
  let := chart
  let := hm
  have hAsub : A = subgroupLieSubmodule (E := E) H :=
    SetLike.coe_injective (hA.trans (subgroupLieSubmodule_eq_directions (E := E) H P.isClosed).symm)
  let M : Submodule ℝ E := P.m
  have hcompl : IsCompl A M := hAsub.symm ▸ P.isCompl
  let c := (A.quotientEquivOfIsCompl M hcompl).symm
  have hc (v : P.m) : c v = A.mkQ v.val := rfl
  let σ : H →* (P.m ≃ₗ[ℝ] P.m) :=
    { toFun := fun h => (c.trans (ρ h)).trans c.symm
      map_one' := by
        apply LinearEquiv.ext
        intro v
        rw [map_one]
        exact c.symm_apply_apply v
      map_mul' := by
        intro a b
        apply LinearEquiv.ext
        intro v
        rw [map_mul]
        change c.symm (ρ a (ρ b (c v))) = c.symm (ρ a (c (c.symm (ρ b (c v)))))
        exact congrArg (fun z => c.symm (ρ a z)) (c.apply_symm_apply _).symm }
  have hσ (h : H) : (σ h).trans c = c.trans (ρ h) := by
    ext v
    change c (c.symm (ρ h (c v))) = ρ h (c v)
    exact c.apply_symm_apply _
  have hact (h : H) : (σ h).toLinearMap = adjointOnComplementValue P h := by
    apply LinearMap.ext
    intro v
    apply c.injective
    exact (LinearEquiv.congr_fun (hσ h) v).trans (hρ h v.val)
  have hbase (h : H) (v : P.m) :
      (c.trans e) (σ h v) =
        mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (fun x : G ⧸ H => (h : G) • x)
          (QuotientGroup.mk (1 : G)) ((c.trans e) v) :=
    (congrArg e (LinearEquiv.congr_fun (hσ h) v)).trans (hint h (c v))
  have ht r s : ComplementTensorCorrespondence P hs (c.trans e) σ r s :=
    transportCorrespondence P hs A e c ρ σ hσ
      (invariantTensorCorrespondence hs A e ρ hp hint r s)
  refine ⟨t, s, B, chart, hm, hp, hs, c.trans e, σ, ?_, hact, hbase, ht, ?_⟩
  · intro v
    exact (congrArg e (hc v)).trans (he v.val)
  · exact metricCorrespondence P hs (c.trans e) σ hact hbase (ht 0 2)

end GeoEleven
