import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApKernels
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace OrdinaryV89.ApKernels

open ApDisintegration.Specs (UniformDomain uniform Disintegrates)

section Transport

variable {X Y K L : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace K] [MeasurableSpace L]

private theorem map_fibers (ν : Measure X) [SFinite ν]
    (κ : Kernel X K) (η : Kernel X L) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (f : X × K → L) (hf : Measurable f)
    (h : ∀ x, (κ x).map (fun k => f (x, k)) = η x) :
    (ν ⊗ₘ κ).map (fun p => (p.1, f p)) = ν ⊗ₘ η := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hF : Measurable (fun p : X × K => (p.1, f p)) := measurable_fst.prodMk hf
  rw [lintegral_map hg hF]
  have hgF : Measurable (fun p : X × K => g (p.1, f p)) := hg.comp hF
  rw [Measure.lintegral_compProd hgF, Measure.lintegral_compProd hg]
  congr with x
  rw [← h x]
  exact (lintegral_map (hg.comp measurable_prodMk_left)
    (hf.comp measurable_prodMk_left)).symm

private theorem map_base (ν : Measure X) [SFinite ν]
    (f : X → Y) (hf : Measurable f) (η : Kernel Y K) [IsSFiniteKernel η] :
    (ν ⊗ₘ η.comap f hf).map (Prod.map f id) = (ν.map f) ⊗ₘ η := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hF : Measurable (Prod.map f (id : K → K)) := hf.prodMap measurable_id
  rw [lintegral_map hg hF]
  have hgF : Measurable (fun p : X × K => g (Prod.map f id p)) := hg.comp hF
  rw [Measure.lintegral_compProd hgF, Measure.lintegral_compProd hg]
  have hgη : Measurable (fun y => ∫⁻ k, g (y, k) ∂η y) :=
    Measurable.lintegral_kernel_prod_right (f := fun y k => g (y, k)) hg
  rw [lintegral_map hgη hf]
  simp only [Kernel.comap_apply, Prod.map_apply, id_eq]

private theorem prod_eq_compProd (κ : Kernel X K) (η : Kernel X L)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    κ ×ₖ η = κ ⊗ₖ η.comap Prod.fst measurable_fst := by
  ext1 x
  apply Measure.ext_of_lintegral
  intro g hg
  rw [Kernel.lintegral_compProd _ _ _ hg, Kernel.prod_apply,
    lintegral_prod _ hg.aemeasurable]
  simp only [Kernel.comap_apply]

private theorem map_two_uniforms (S : X × UniformDomain → K) (T : Y × UniformDomain → L)
    (hS : Measurable S) (hT : Measurable T) (κ : Kernel X K) (η : Kernel Y L)
    (hκ : ∀ x, uniform.map (fun u => S (x, u)) = κ x)
    (hη : ∀ y, uniform.map (fun u => T (y, u)) = η y)
    [IsProbabilityMeasure uniform] (x : X) (y : Y) :
    (uniform.prod uniform).map (fun u => (S (x, u.1), T (y, u.2))) = (κ x).prod (η y) := by
  rw [← hκ x, ← hη y]
  have hs : Measurable (fun u => S (x, u)) := hS.comp measurable_prodMk_left
  have ht : Measurable (fun u => T (y, u)) := hT.comp measurable_prodMk_left
  exact (Measure.map_prod_map _ _ hs ht).symm

end Transport

theorem pairSampling : Specs.PairSampling := by
  intro Ω X K _ _ _ _ μ _ B W κ _ hB hW hLaw
  let : Nonempty K := ⟨W (nonempty_of_isProbabilityMeasure μ).some⟩
  obtain ⟨hU, S, hS, hκ, _⟩ := ApDisintegration.uniformSampling κ
  refine ⟨hU, S, hS, hκ, ?_⟩
  dsimp only
  let ν := μ.map B
  let P := ν.prod (uniform.prod uniform)
  let D : X × UniformDomain × UniformDomain → K × K :=
    fun p => (S (p.1, p.2.1), S (p.1, p.2.2))
  have hD : Measurable D := by fun_prop
  have hP : P.map Prod.fst = ν := by simp [P]
  have hpair : P.map (fun p => (p.1, D p)) = ν ⊗ₘ (κ ×ₖ κ) := by
    change (ν.prod _).map _ = _
    rw [← Measure.compProd_const]
    apply map_fibers _ _ _ D hD
    intro x
    rw [Kernel.const_apply, Kernel.prod_apply]
    exact map_two_uniforms S S hS hS κ κ hκ hκ x x
  have hfirst : P.map (fun p => (p.1, (D p).1)) = ν ⊗ₘ κ := by
    rw [← show (Prod.map (id : X → X) Prod.fst ∘ fun p => (p.1, D p)) =
        (fun p => (p.1, (D p).1)) from rfl, ← Measure.map_map (by fun_prop)
      (measurable_fst.prodMk hD), hpair, ← Measure.compProd_map measurable_fst]
    exact congrArg (ν ⊗ₘ ·) ((Kernel.fst_eq _).symm.trans (Kernel.fst_prod κ κ))
  have hsecond : P.map (fun p => (p.1, (D p).2)) = ν ⊗ₘ κ := by
    rw [← show (Prod.map (id : X → X) Prod.snd ∘ fun p => (p.1, D p)) =
        (fun p => (p.1, (D p).2)) from rfl, ← Measure.map_map (by fun_prop)
      (measurable_fst.prodMk hD), hpair, ← Measure.compProd_map measurable_snd]
    exact congrArg (ν ⊗ₘ ·) ((Kernel.snd_eq _).symm.trans (Kernel.snd_prod κ κ))
  exact ⟨by unfold Disintegrates; rw [hP, hpair],
    by unfold Disintegrates; rw [hP, hfirst],
    by unfold Disintegrates; rw [hP, hsecond],
    hfirst.trans hLaw, hsecond.trans hLaw⟩

theorem productTests : Specs.ProductTests := by
  intro Ω X K 𝕜 _ _ _ _ _ _ _ μ _ B D κ _ hB hD hLaw f g hf hg hfC hgC
  let H : Unit → K × K → 𝕜 := fun _ p => f p.1 * g p.2
  have hH : ∀ i, Measurable (H i) := fun _ => by dsimp [H]; fun_prop
  obtain ⟨C, hC⟩ := hfC
  obtain ⟨E, hE⟩ := hgC
  have hb : ∀ i, ∃ M : ℝ, ∀ p, ‖H i p‖ ≤ M := by
    intro i
    refine ⟨C * E, fun p => ?_⟩
    rw [show H i p = f p.1 * g p.2 from rfl, norm_mul]
    exact mul_le_mul (hC _) (hE _) (norm_nonneg _) ((norm_nonneg _).trans (hC p.1))
  filter_upwards [ApDisintegration.conditionalTests μ B D (κ ×ₖ κ) hB hD hLaw H hH hb]
    with ω hω
  rw [← hω (), Kernel.prod_apply]
  exact integral_prod_mul f g

private theorem readable_fiber {Ω X K A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace K] [MeasurableSpace A] [MeasurableEq A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X) (W : Ω → K)
    (κ : Kernel X K) [IsMarkovKernel κ] (a : K → A) (r : X → A)
    (hB : AEMeasurable B μ) (hW : AEMeasurable W μ) (hLaw : Disintegrates μ B W κ)
    (ha : Measurable a) (hr : Measurable r) (h : (fun ω => a (W ω)) =ᵐ[μ] fun ω => r (B ω)) :
    ∀ᵐ x ∂μ.map B, ∀ᵐ w ∂κ x, a w = r x := by
  have hs : MeasurableSet {p : X × K | a p.2 = r p.1} :=
    measurableSet_eq_fun (ha.comp measurable_snd) (hr.comp measurable_fst)
  apply (Measure.ae_compProd_iff hs).mp
  rw [hLaw]
  exact (ae_map_iff (hB.prodMk hW) hs).mpr h

theorem sharedCoordinates : Specs.SharedCoordinates := by
  intro Ω X K ι _ _ _ _ A _ _ μ _ B W κ _ hB hW hLaw a r ha hr h
  have hcoord := ae_all_iff.mpr (fun i =>
    readable_fiber μ B W κ (a i) (r i) hB.aemeasurable hW hLaw (ha i) (hr i) (h i))
  refine ⟨?_, ?_⟩
  · filter_upwards [hcoord] with x hx i
    rw [Measure.map_congr (hx i), Measure.map_const, measure_univ, one_smul]
  · have hgraph : MeasurableSet {p : X × K × K | ∀ i,
        a i p.2.1 = r i p.1 ∧ a i p.2.2 = r i p.1} := by
      rw [show {p : X × K × K | ∀ i, a i p.2.1 = r i p.1 ∧ a i p.2.2 = r i p.1} =
          ⋂ i, {p | a i p.2.1 = r i p.1 ∧ a i p.2.2 = r i p.1} by ext; simp]
      apply MeasurableSet.iInter
      intro i
      exact (measurableSet_eq_fun (by fun_prop : Measurable fun p : X × K × K => a i p.2.1)
        (by fun_prop : Measurable fun p : X × K × K => r i p.1)).inter
        (measurableSet_eq_fun (by fun_prop : Measurable fun p : X × K × K => a i p.2.2)
          (by fun_prop : Measurable fun p : X × K × K => r i p.1))
    apply (Measure.ae_compProd_iff hgraph).mpr
    filter_upwards [hcoord] with x hx
    apply ae_all_iff.mpr
    intro i
    have hs : MeasurableSet {p : K × K | a i p.1 = r i x ∧ a i p.2 = r i x} :=
      (measurableSet_eq_fun ((ha i).comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun ((ha i).comp measurable_snd) measurable_const)
    rw [Kernel.prod_apply, Measure.ae_prod_iff_ae_ae hs]
    filter_upwards [hx i] with w hw
    filter_upwards [hx i] with w' hw'
    exact ⟨hw, hw'⟩

theorem commonBase : Specs.CommonBase := by
  intro Ω X K _ _ _ μ _ B W κ _ hB hW hLaw
  let τ := Kernel.id ×ₖ κ
  have hτ (x : X) : τ x = (κ x).map (fun k => (x, k)) := by
    change (Kernel.id ×ₖ κ) x = _
    rw [Kernel.prod_apply, Kernel.id_apply]
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg measurable_prodMk_left, lintegral_prod _ hg.aemeasurable,
      lintegral_dirac' x hg.lintegral_prod_right']
  refine ⟨τ, inferInstance, ?_, hτ⟩
  unfold Disintegrates
  rw [← map_fibers (μ.map B) κ τ (fun p => (p.1, p.2)) (by fun_prop) (fun x => (hτ x).symm),
    hLaw, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hB.aemeasurable.prodMk hW)]
  rfl


theorem nestedSampling : Specs.NestedSampling := by
  intro Ω X K A _ _ _ _ _ _ μ _ B W a κ η _ _ hB hW ha hκ hη
  let : Nonempty K := ⟨W (nonempty_of_isProbabilityMeasure μ).some⟩
  obtain ⟨hU, S, hS, hSκ, _⟩ := ApDisintegration.uniformSampling κ
  obtain ⟨_, T, hT, hTη, _⟩ := ApDisintegration.uniformSampling η
  refine ⟨hU, S, T, hS, hT, hSκ, hTη,
    fun x w => map_two_uniforms S T hS hT κ η hSκ hTη x (x, a w), ?_⟩
  dsimp only
  let r : X × K → X × A := fun p => (p.1, a p.2)
  have hr : Measurable r := by fun_prop
  let ν := μ.map B
  let ρ := μ.map (fun ω => (B ω, W ω))
  let σ := μ.map (fun ω => (B ω, a (W ω)))
  let P := ρ.prod (uniform.prod uniform)
  let d₂ : (X × K) × UniformDomain × UniformDomain → K := fun p => S (p.1.1, p.2.1)
  let d₃ : (X × K) × UniformDomain × UniformDomain → K := fun p => T (r p.1, p.2.2)
  have hd₂ : Measurable d₂ := by fun_prop
  have hd₃ : Measurable d₃ := by fun_prop
  let κ₀ : Kernel (X × K) K := κ.comap (Prod.fst : X × K → X) measurable_fst
  let η₀ := η.comap r hr
  -- Draw the third value first so projecting out either copy preserves the input to κ.
  let θ := ρ ⊗ₘ η₀
  let Λ : Measure (((X × K) × K) × K) := θ ⊗ₘ κ₀.comap Prod.fst measurable_fst
  let J : (X × K) × UniformDomain × UniformDomain → ((X × K) × K) × K :=
    fun p => ((p.1, d₃ p), d₂ p)
  have hJ : Measurable J := by fun_prop
  have hRaw : P.map J = Λ := by
    have hUnassoc : P.map (fun p => (p.1, d₃ p, d₂ p)) = ρ ⊗ₘ (η₀ ×ₖ κ₀) := by
      change (ρ.prod _).map _ = _
      rw [← Measure.compProd_const]
      apply map_fibers _ _ _ _ (by fun_prop)
      intro p
      rw [Kernel.const_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
      have h := map_two_uniforms S T hS hT κ η hSκ hTη p.1 (r p)
      have hp : Measurable (fun u => (d₂ (p, u), d₃ (p, u))) :=
        (hd₂.prodMk hd₃).comp measurable_prodMk_left
      calc (uniform.prod uniform).map (fun u => (d₃ (p, u), d₂ (p, u)))
        _ = ((uniform.prod uniform).map (fun u => (d₂ (p, u), d₃ (p, u)))).map Prod.swap :=
          (Measure.map_map measurable_swap hp).symm
        _ = ((κ p.1).prod (η (r p))).map Prod.swap := congrArg (Measure.map Prod.swap) h
        _ = _ := Measure.prod_swap
    change P.map (MeasurableEquiv.prodAssoc.symm ∘ fun p => (p.1, d₃ p, d₂ p)) = _
    have hUnassocMap : Measurable (fun p => (p.1, d₃ p, d₂ p)) :=
      measurable_fst.prodMk (hd₃.prodMk hd₂)
    rw [← Measure.map_map (by fun_prop) hUnassocMap, hUnassoc, prod_eq_compProd,
      Measure.compProd_assoc]
  have hσ : ρ.map r = σ :=
    AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (hB.aemeasurable.prodMk hW)
  have hRefined : θ.map (Prod.map r id) = μ.map (fun ω => ((B ω, a (W ω)), W ω)) :=
    (map_base ρ r hr η).trans (by rw [hσ]; exact hη)
  let G₁ : (X × K) × K → X × K := Prod.fst
  let G₃ : (X × K) × K → X × K := fun p => (p.1.1, p.2)
  have hG₁ : Measurable G₁ := measurable_fst
  have hG₃ : Measurable G₃ := by fun_prop
  have hKeep : θ.map G₁ = ρ := Measure.fst_compProd _ _
  have hReplace : θ.map G₃ = ρ := by
    let π : (X × A) × K → X × K := fun z => (z.1.1, z.2)
    have hπ : Measurable π := by fun_prop
    change θ.map (π ∘ Prod.map r id) = ρ
    have hBW : AEMeasurable (fun ω => ((B ω, a (W ω)), W ω)) μ :=
      (hB.aemeasurable.prodMk (ha.comp_aemeasurable hW)).prodMk hW
    rw [← Measure.map_map hπ (hr.prodMap measurable_id), hRefined,
      AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hBW]
    rfl
  have carry (G : (X × K) × K → X × K) (hG : Measurable G)
      (h₁ : ∀ q, (G q).1 = q.1.1) (hGρ : θ.map G = ρ) :
      P.map (fun p => ((G (J p).1).1, (G (J p).1).2, (J p).2)) = ν ⊗ₘ (κ ×ₖ κ) := by
    have hK : κ₀.comap Prod.fst measurable_fst = κ₀.comap G hG := by
      ext1 q
      simp only [Kernel.comap_apply, κ₀, h₁]
    have hMap : Λ.map (Prod.map G id) = ρ ⊗ₘ κ₀ := by
      change (θ ⊗ₘ κ₀.comap Prod.fst measurable_fst).map _ = _
      rw [hK, map_base θ G hG κ₀, hGρ]
    change P.map (MeasurableEquiv.prodAssoc ∘ Prod.map G id ∘ J) = _
    have hρκ : ρ = ν ⊗ₘ κ := hκ.symm
    rw [← Measure.map_map (by fun_prop) ((hG.prodMap measurable_id).comp hJ),
      ← Measure.map_map (hG.prodMap measurable_id) hJ, hRaw, hMap, hρκ,
      Measure.compProd_assoc', ← prod_eq_compProd]
  let l : X × K → (X × A) × K := fun p => (r p, p.2)
  have hl : Measurable l := by fun_prop
  have hJoint : ρ.map l = σ ⊗ₘ η := by
    rw [hη]
    exact AEMeasurable.map_map_of_aemeasurable hl.aemeasurable (hB.aemeasurable.prodMk hW)
  have hRefinedPair :
      P.map (fun p => (r p.1, p.1.2, d₃ p)) = σ ⊗ₘ (η ×ₖ η) := by
    have hL : θ.map (Prod.map l id) = (σ ⊗ₘ η) ⊗ₘ η.comap Prod.fst measurable_fst := by
      exact (map_base ρ l hl (η.comap Prod.fst measurable_fst)).trans (by rw [hJoint])
    have hFirst : P.map (fun p => (p.1, d₃ p)) = θ := by
      change P.map (Prod.fst ∘ J) = _
      rw [← Measure.map_map measurable_fst hJ, hRaw]
      exact Measure.fst_compProd _ _
    change P.map (MeasurableEquiv.prodAssoc ∘ Prod.map l id ∘ fun p => (p.1, d₃ p)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop : Measurable
      (Prod.map l id ∘ fun p => (p.1, d₃ p))),
      ← Measure.map_map (hl.prodMap measurable_id) (measurable_fst.prodMk hd₃),
      hFirst, hL, Measure.compProd_assoc', ← prod_eq_compProd]
  refine ⟨carry G₁ hG₁ (fun _ => rfl) hKeep, carry G₃ hG₃ (fun _ => rfl) hReplace,
    hRefinedPair, ?_⟩
  have haη := readable_fiber μ (fun ω => (B ω, a (W ω))) W η a Prod.snd
    (hB.aemeasurable.prodMk (ha.comp_aemeasurable hW)) hW hη ha measurable_snd
    (Eventually.of_forall fun _ => rfl)
  have hgraph : MeasurableSet {p : (X × A) × K × K | p.1.2 = a p.2.2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hF : Measurable (fun p => (r p.1, p.1.2, d₃ p)) := by fun_prop
  apply (ae_map_iff hF.aemeasurable hgraph).mp
  rw [hRefinedPair]
  apply (Measure.ae_compProd_iff hgraph).mpr
  filter_upwards [haη] with z hz
  have hset : MeasurableSet {p : K × K | z.2 = a p.2} :=
    measurableSet_eq_fun measurable_const (ha.comp measurable_snd)
  rw [Kernel.prod_apply, Measure.ae_prod_iff_ae_ae hset]
  exact Eventually.of_forall (fun _ => hz.mono fun _ hw => hw.symm)


theorem finitePhaseLaw : Specs.FinitePhaseLaw := by
  classical
  intro Ω X K A _ _ _ _ _ _ μ _ B W a κ _ default hB hW ha hκ
  let C : A → Set K := fun d => a ⁻¹' {d}
  have hC : ∀ d, MeasurableSet (C d) := fun d => ha (measurableSet_singleton d)
  let F : X × A → Measure K := fun p =>
    if κ p.1 (C p.2) = 0 then Measure.dirac default
    else (κ p.1 (C p.2))⁻¹ • (κ p.1).restrict (C p.2)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro d
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hMass : Measurable (fun x => κ x (C d)) := κ.measurable_coe (hC d)
    have hRest : Measurable (fun x => κ x (s ∩ C d)) := κ.measurable_coe (hs.inter (hC d))
    have hEval : (fun x => F (x, d) s) = fun x =>
        if κ x (C d) = 0 then Measure.dirac default s
        else (κ x (C d))⁻¹ * κ x (s ∩ C d) := by
      funext x
      dsimp only [F]
      split_ifs
      · rfl
      · rw [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    rw [hEval]
    exact measurable_const.piecewise (hMass (measurableSet_singleton 0)) (hMass.inv.mul hRest)
  let η : Kernel (X × A) K := ⟨F, hF⟩
  have hfiber (x : X) (d : A) : η (x, d) =
      if κ x (C d) = 0 then Measure.dirac default
      else (κ x (C d))⁻¹ • (κ x).restrict (C d) := rfl
  have hMarkov : IsMarkovKernel η := by
    refine ⟨fun ⟨x, d⟩ => ⟨?_⟩⟩
    rw [hfiber]
    split_ifs with hz
    · simp
    · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hz (measure_ne_top _ _)]
  refine ⟨η, hMarkov, ?_, hfiber⟩
  let ρ := μ.map (fun ω => (B ω, W ω))
  let r : X × K → X × A := fun p => (p.1, a p.2)
  let l : X × K → (X × A) × K := fun p => (r p, p.2)
  have hr : Measurable r := by fun_prop
  have hl : Measurable l := by fun_prop
  have hBW : AEMeasurable (fun ω => (B ω, W ω)) μ := hB.aemeasurable.prodMk hW
  have hR : ρ.map r = μ.map (fun ω => (B ω, a (W ω))) :=
    AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hBW
  have hL : ρ.map l = μ.map (fun ω => ((B ω, a (W ω)), W ω)) :=
    AEMeasurable.map_map_of_aemeasurable hl.aemeasurable hBW
  unfold Disintegrates
  rw [← hR, ← hL]
  rw [← map_base ρ r hr η]
  have hρ : ρ = (μ.map B) ⊗ₘ κ := hκ.symm
  rw [hρ]
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (hr.prodMap measurable_id), lintegral_map hg hl]
  have hgL : Measurable (fun p : (X × K) × K => g (r p.1, p.2)) :=
    hg.comp (hr.prodMap measurable_id)
  have hgR : Measurable (fun p : X × K => g (r p, p.2)) := hg.comp hl
  change (∫⁻ p, g (r p.1, p.2) ∂((μ.map B ⊗ₘ κ) ⊗ₘ η.comap r hr)) =
    ∫⁻ p, g (r p, p.2) ∂(μ.map B ⊗ₘ κ)
  rw [Measure.lintegral_compProd hgL, Measure.lintegral_compProd hgR,
    Measure.lintegral_compProd hgL.lintegral_kernel_prod_right']
  simp only [Kernel.comap_apply]
  congr with x
  have hu : (⋃ d, C d) = univ := by
    ext w
    simp [C]
  have hdisj : Pairwise (fun d e => Disjoint (C d) (C e)) :=
    Set.pairwise_univ.mp (Set.pairwiseDisjoint_fiber a univ)
  -- On each phase cell the extra conditioning value is constant.
  have partition (j : K → ℝ≥0∞) :
      (∫⁻ w, j w ∂κ x) = ∑' d, ∫⁻ w in C d, j w ∂κ x := by
    rw [← lintegral_iUnion hC hdisj, hu, Measure.restrict_univ]
  rw [partition (fun w => ∫⁻ k, g (r (x, w), k) ∂η (r (x, w))),
    partition (fun w => g (r (x, w), w))]
  apply tsum_congr
  intro d
  have hfix : ∀ᵐ w ∂(κ x).restrict (C d), r (x, w) = (x, d) :=
    (ae_restrict_mem (hC d)).mono (fun w hw => Prod.ext rfl (show a w = d from hw))
  have hleft : (fun w => ∫⁻ k, g (r (x, w), k) ∂η (r (x, w))) =ᵐ[(κ x).restrict (C d)]
      fun _ => ∫⁻ k, g ((x, d), k) ∂η (x, d) :=
    hfix.mono fun _ hw => by simp only [hw]
  have hright : (fun w => g (r (x, w), w)) =ᵐ[(κ x).restrict (C d)]
      fun w => g ((x, d), w) := hfix.mono fun _ hw => by simp only [hw]
  rw [lintegral_congr_ae hleft, lintegral_congr_ae hright, lintegral_const,
    Measure.restrict_apply_univ, hfiber]
  by_cases hz : κ x (C d) = 0
  · rw [ite_eq_left hz, hz, mul_zero, Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
  · rw [ite_eq_right hz, lintegral_smul_measure, smul_eq_mul, mul_comm _ (κ x (C d)),
      ← mul_assoc, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_mul]

end OrdinaryV89.ApKernels
