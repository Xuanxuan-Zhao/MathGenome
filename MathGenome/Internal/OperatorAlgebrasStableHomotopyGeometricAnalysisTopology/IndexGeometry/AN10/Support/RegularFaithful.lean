import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RegularFaithful
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IntegrateUnitary
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
namespace IndexGeometry.AN10.RegularFaithful
open MeasureTheory Haar HaarIntegration Filter
open scoped Topology InnerProductSpace
open private kernel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Convolution
universe u
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

private lemma compactAction (f g b : Cc G)
    (hb : ∀ s, b s = ∫ t, f t * g (t⁻¹ * s) ∂μ)
    (x y : ScalarLp μ 2) (hx : ⇑x =ᵐ[μ] ⇑g) (hy : ⇑y =ᵐ[μ] ⇑b) :
    y = ∫ t, f t • leftRegular μ hμ t x ∂μ := by
  have hc : Continuous (fun t => leftRegular μ hμ t x) :=
    (Translations.leftOrbits μ hμ 2 (by simp)).2 x
  have hi := (vectorIntegral.{u,u,0} μ hμ _ (f.continuous.smul hc)
    (f.hasCompactSupport.smul_right (f' := fun t => leftRegular μ hμ t x))).1
  apply ext_inner_left ℂ
  intro z
  induction z using (scalarDense μ hμ 2 (by simp)).induction with
  | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | mem z hz =>
    obtain ⟨k,hk⟩ := hz
    let F := fun p : G × G => (f p.2 * g (p.2⁻¹ * p.1)) * starRingEnd ℂ (k p.1)
    have hF : Continuous F := by unfold F; fun_prop
    have hs := kernel f g F (fun s t h => by simp [F,h])
    have eq := (fubini μ hμ μ hμ F hF hs).2.2.2.2
    have he : ⟪z, ∫ t, f t • leftRegular μ hμ t x ∂μ⟫_ℂ =
        ∫ t, ⟪z, f t • leftRegular μ hμ t x⟫_ℂ ∂μ :=
      ((innerSL ℂ z).integral_comp_comm hi).symm
    rw [he, L2.inner_def]
    refine Eq.trans ?_ (eq.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hy,hk] with s h1 h2
      simp only [RCLike.inner_apply,h1,h2,hb,F,integral_mul_const]
    · apply integral_congr_ae
      filter_upwards with t
      rw [L2.inner_def, leftRegular_apply]
      have hm : MeasurePreserving (fun s => t⁻¹ * s) μ μ :=
        ⟨(continuous_const_mul _).measurable,
          D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
      have ht : ⇑(leftTranslation μ hμ 2 t x) =ᵐ[μ] fun s => g (t⁻¹ * s) :=
        (leftTranslation_ae μ hμ 2 t x).trans (hm.quasiMeasurePreserving.ae_eq_comp hx)
      apply integral_congr_ae
      filter_upwards [hk,ht,Lp.coeFn_smul (f t) (leftTranslation μ hμ 2 t x)]
        with s h1 h2 h3
      simp only [F,RCLike.inner_apply,h3,Pi.smul_apply,h2,h1,smul_eq_mul]

theorem injective : Spec.injective.{u} := by
  intro G _ _ _ _ _ μ hμ
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  obtain ⟨i,c,a,m,j,_,hd,rep,cv,ad,_,_,mi,ji,_,_,_,_,_,w,_,lim⟩ :=
    C04.convolution.2 μ hμ
  have hc : StronglyContinuous (leftRegular μ hμ) :=
    (Translations.leftOrbits μ hμ 2 (by simp)).2
  obtain ⟨R,hr,hcc,_⟩ := IntegrateUnitary.integrate μ hμ i c a m j hd rep cv ad mi ji
    (leftRegular μ hμ) hc
  have agree (f : ScalarLp μ 1) (g : Cc G) (x : ScalarLp μ 2) (hx : ⇑x =ᵐ[μ] ⇑g) :
      ⇑(m f (i g)) =ᵐ[μ] ⇑(R f x) := by
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (hd f)
    have h₁ : Tendsto (fun n => m (s n) (i g)) atTop (𝓝 (m f (i g))) :=
      ((m.continuous.clm_apply continuous_const).tendsto f).comp ht
    have h₂ : Tendsto (fun n => R (s n) x) atTop (𝓝 (R f x)) :=
      ((R.continuous.clm_apply continuous_const).tendsto f).comp ht
    refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp h₁)
      (TendstoInMeasure.congr_left ?_ (tendstoInMeasure_of_tendsto_Lp h₂))
    intro n
    obtain ⟨b,hb⟩ := hs n
    have hm : MemLp (c b g) 2 μ :=
      (c b g).continuous.memLp_of_hasCompactSupport (c b g).hasCompactSupport
    have he : R (i b) x = hm.toLp _ := (hcc b x).trans
      (compactAction μ hμ b g _ (cv b g) x (hm.toLp _) hx hm.coeFn_toLp).symm
    rw [← hb, mi, he]
    exact hm.coeFn_toLp.trans (rep _).symm
  intro f k he
  have hR (x : ScalarLp μ 2) : R f x = R k x :=
    (hr f x).2.trans ((congrFun he x).trans (hr k x).2.symm)
  have eq (g : Cc G) : m f (i g) = m k (i g) := by
    have hm : MemLp g 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
    have h := agree f g (hm.toLp _) hm.coeFn_toLp
    rw [hR] at h
    exact Lp.ext (h.trans (agree k g (hm.toLp _) hm.coeFn_toLp).symm)
  letI : (atTop : Filter (OrderDual {V : Set G // V ∈ 𝓝 (1 : G)})).NeBot := by
    refine atTop_neBot_iff.mpr ⟨⟨OrderDual.toDual ⟨Set.univ, univ_mem⟩⟩, ⟨?_⟩⟩
    intro V W
    exact ⟨OrderDual.toDual ⟨_, inter_mem (OrderDual.ofDual V).property
      (OrderDual.ofDual W).property⟩, Set.inter_subset_left, Set.inter_subset_right⟩
  exact tendsto_nhds_unique ((lim f).2.congr (fun V => eq (w V)))
    (lim k).2

end IndexGeometry.AN10.RegularFaithful
