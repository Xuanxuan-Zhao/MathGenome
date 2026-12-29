import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBisectedPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSteinerSymmetry
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHarmonicMatch
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D01_01
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry
open private ProfileStep.area ProfileStep.slice ProfileStep.body_slice ProfileStep.compact_slice
  ProfileStep.outside from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBMProfileStep
open private section_integral from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSectionProfile
namespace Bisected
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private lemma cut (K : ConvexBody V) (h0 : (0 : V) ∈ interior (K : Set V))
    (u : V) (hu : ‖u‖ = 1) (S : Set ℝ) (hc : IsClosed S) (hv : Convex ℝ S) (hz : 0 ∈ S) :
    (∫ t in S, ProfileStep.area K u t) = volume.real ((K : Set V) ∩ {x | ⟪u,x⟫ ∈ S}) := by
  let L := innerSL ℝ u
  let C : ConvexBody V := ⟨(K : Set V) ∩ L ⁻¹' S,
    K.convex.inter (hv.linear_preimage L.toLinearMap),
    K.isCompact.inter_right (hc.preimage L.continuous),
    ⟨0, interior_subset h0, by simp [hz]⟩⟩
  have e : S.indicator (ProfileStep.area K u) = ProfileStep.area C u := by
    funext t
    have eq (x : (ℝ ∙ u)ᗮ) : L (t • u + (x : V)) = t := by
      change ⟪u,t • u + (x : V)⟫ = t
      rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    by_cases ht : t ∈ S
    · have h : ProfileStep.slice C u t = ProfileStep.slice K u t := by
        ext x
        change (_ ∧ L (t • u + (x : V)) ∈ S) ↔ _
        rw [eq, and_iff_left ht]
        rfl
      rw [indicator_of_mem ht, ProfileStep.area, ProfileStep.area, h]
    · have h : ProfileStep.slice C u t = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        ht ((eq x) ▸ (show L (t • u + (x : V)) ∈ S from hx.2))
      rw [indicator_of_notMem ht, ProfileStep.area, h]
      simp
  rw [← integral_indicator hc.measurableSet, e]
  have m : (∫ t, ProfileStep.area C u t) = volume.real (C : Set V) := by
    simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real, ProfileStep.area, ProfileStep.slice] using
      (section_integral C u hu (fun _ => 1) continuous_const).2
  exact m

omit [MeasurableSpace V] [BorelSpace V] in
private lemma top_pos (K : ConvexBody V) (h0 : (0 : V) ∈ interior (K : Set V))
    (u : V) (hu : ‖u‖ = 1) : 0 < bodySupport K u := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hm : r • u ∈ K := h (by simp [mem_closedBall, norm_smul, hu, abs_of_pos hr])
  have he := inner_le_bodySupport hm u
  simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu] using
    (show 0 < ⟪r • u,u⟫ from by simp [real_inner_smul_left, hu, hr]).trans_le he

local notation "ar" => ProfileStep.area

private lemma profiles (K : ConvexBody V) (h0 : (0 : V) ∈ interior (K : Set V))
    (u : V) (hu : ‖u‖ = 1) :
    HeightProfile (ar K u) (bodySupport K u) ∧
    HeightProfile (fun t => ar K u (-t)) (bodySupport K (-u)) ∧
    (∫ t in Ioi 0, ar K u (-t)) + (∫ t in Ioi 0, ar K u t) = volume.real (K : Set V) := by
  obtain ⟨p,c,i,_,m,_⟩ := section_profile K ⟨0,h0⟩ u hu
  have a := top_pos K h0 u hu
  have b := top_pos K h0 (-u) (by simpa using hu)
  have s : Ioo 0 (bodySupport K u) ⊆ Ioo (-bodySupport K (-u)) (bodySupport K u) :=
    fun x hx => ⟨(neg_neg_of_pos b).trans hx.1,hx.2⟩
  have r : MapsTo (fun x => -x) (Ioo 0 (bodySupport K (-u)))
      (Ioo (-bodySupport K (-u)) (bodySupport K u)) :=
    fun x hx => ⟨neg_lt_neg hx.2,(neg_neg_of_pos hx.1).trans a⟩
  refine ⟨⟨a,fun _ _ => measureReal_nonneg,i.integrableOn,c.mono s,
    fun x hx => p x (s hx),fun x hx => ProfileStep.outside K u hu x (fun h => hx.not_ge h.2)⟩,
    ⟨b,fun _ _ => measureReal_nonneg,?_,c.comp continuous_neg.continuousOn r,
    fun x hx => p _ (r hx),fun x hx => ProfileStep.outside K u hu (-x)
      (fun h => (neg_lt_neg hx).not_ge h.1)⟩,?_⟩
  · exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable i).integrableOn
  · change Integrable (ar K u) at i
    rw [integral_comp_neg_Ioi, neg_zero, intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn]
    exact m

private lemma compare (hn : 2 ≤ Module.finrank ℝ V) (u : V) (hu : ‖u‖ = 1)
    (K L : ConvexBody V) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < ar K u a) (hy : 0 < ar K u (-b))
    (inc : ∀ x y : (ℝ ∙ u)ᗮ, (x : V) + a • u ∈ K → (y : V) + (-b) • u ∈ K →
      (b/(a+b)) • (x : V) + (a/(a+b)) • (y : V) + (2*a*b/(a+b)) • u ∈ L) :
    ar K u a ^ (b/(a+b)) * ar K u (-b) ^ (a/(a+b)) ≤ ar L u (2*a*b/(a+b)) := by
  obtain ⟨X,hX,_⟩ := ProfileStep.body_slice K u a hx
  obtain ⟨Y,hY,_⟩ := ProfileStep.body_slice K u (-b) hy
  let : Fact (Module.finrank ℝ V = (Module.finrank ℝ V - 1) + 1) := ⟨by omega⟩
  have hd : 1 ≤ Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := Module.finrank ℝ V - 1)
      (show u ≠ 0 from norm_ne_zero_iff.mp (by rw [hu]; norm_num))]
    omega
  let p := 1 / (Module.finrank ℝ (ℝ ∙ u)ᗮ : ℝ)
  have hp : 0 < p := by unfold p; positivity
  have hw : b/(a+b) + a/(a+b) = 1 := by field_simp; ring
  have h₁ : 0 ≤ b/(a+b) := by positivity
  have h₂ : 0 ≤ a/(a+b) := by positivity
  have h := (brunn_minkowski hd X Y (a/(a+b)) ⟨h₂, by linarith⟩).1
  rw [show 1-a/(a+b) = b/(a+b) by linarith, hX, hY] at h
  apply (Real.rpow_le_rpow_iff (by positivity) measureReal_nonneg hp).mp
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le,
    ← Real.rpow_mul hy.le, mul_comm _ p, mul_comm (a/(a+b)) p,
    Real.rpow_mul hx.le, Real.rpow_mul hy.le]
  refine (Real.geom_mean_le_arith_mean2_weighted h₁ h₂ (by positivity) (by positivity) hw).trans
    (h.trans (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono ?_ (ProfileStep.compact_slice L u _).measure_lt_top.ne) hp.le))
  rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul, hX, hY]
  rintro _ ⟨_,⟨x,hx',rfl⟩,_,⟨y,hy',rfl⟩,rfl⟩
  change _ + ((_ + _ : (ℝ ∙ u)ᗮ) : V) ∈ L
  rw [add_comm, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
  exact inc x y (by rw [add_comm]; exact hx') (by rw [add_comm]; exact hy')

private lemma even_area (L : ConvexBody V) (u : V) (S : Set V) (hl : (L : Set V) = diamondPolar S)
    (hs : (ℝ ∙ u)ᗮ.reflection '' S = S) :
    (fun t => ar L u (-t)) = ar L u := by
  have h (z : V) (hz : z ∈ L) : (ℝ ∙ u)ᗮ.reflection z ∈ L := by
    change z ∈ (L : Set V) at hz
    change _ ∈ (L : Set V)
    rw [hl] at hz ⊢
    intro x hx
    rw [LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm]
    exact hz _ (hs ▸ (show (ℝ ∙ u)ᗮ.reflection x ∈ (ℝ ∙ u)ᗮ.reflection '' S from ⟨x,hx,rfl⟩))
  have e (t : ℝ) (x : (ℝ ∙ u)ᗮ) (hx : t • u + (x : V) ∈ L) : (-t) • u + (x : V) ∈ L := by
    simpa only [map_add, map_smul, Submodule.reflection_mem_subspace_eq_self x.property,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg, neg_smul] using h _ hx
  funext t
  have he : ProfileStep.slice L u (-t) = ProfileStep.slice L u t := by
    ext x
    exact ⟨fun hx => by simpa only [neg_neg, ProfileStep.slice, mem_setOf_eq] using e (-t) x hx, e t x⟩
  rw [ProfileStep.area, ProfileStep.area, he]

end Bisected
open Bisected

theorem bisectedPolar : BisectedPolarSpec := by
  intro V _ _ _ _ _ hn u hu P hc hv hz A B top areaV bisect
  obtain ⟨sc,sv,sz,_,symm⟩ := GSteinerSymmetry.body u hu P hc hv hz
  obtain ⟨_,_,av,ac,az,_⟩ := diamondPolar_body hc hv hz
  obtain ⟨_,_,bv,bc,bz,_⟩ := diamondPolar_body sc sv sz
  let K : ConvexBody V := ⟨A,av,ac,⟨0,interior_subset az⟩⟩
  let L : ConvexBody V := ⟨B,bv,bc,⟨0,interior_subset bz⟩⟩
  obtain ⟨f,g,m⟩ := profiles K az u hu
  obtain ⟨h,_,n⟩ := profiles L bz u hu
  rw [even_area L u (steiner u P) rfl symm] at n
  let F := ∫ t in Ioi 0, ProfileStep.area K u t
  let G := ∫ t in Ioi 0, ProfileStep.area K u (-t)
  let H := ∫ t in Ioi 0, ProfileStep.area L u t
  change G + F = (volume A).toReal at m
  change H + H = (volume B).toReal at n
  have fg : F = G := by
    unfold F G
    rw [← integral_Ici_eq_integral_Ioi (f := ProfileStep.area K u),
      integral_comp_neg_Ioi, neg_zero, cut K az u hu _ isClosed_Ici (convex_Ici _) (by simp),
      cut K az u hu _ isClosed_Iic (convex_Iic _) (by simp)]
    exact congrArg ENNReal.toReal bisect
  obtain ⟨bound,rigid⟩ := harmonicMatch _ _ _ _ _ _ f g h (fun a ha b hb =>
    Bisected.compare hn u hu K L a b ha.1 hb.1 (f.positive a ha) (g.positive b hb)
      (GSteinerSymmetry.harmonic u hu P hc hv hz a b ha.1 hb.1))
  change 2 / (1/F + 1/G) ≤ H at bound
  have fh : F ≤ H := by
    rw [← fg] at bound
    by_cases hf : F = 0
    · simpa [hf] using bound
    · rwa [show 2 / (1/F + 1/F) = F by field_simp; ring] at bound
  constructor
  · apply (ENNReal.toReal_le_toReal ac.measure_lt_top.ne bc.measure_lt_top.ne).mp
    linarith
  intro eq
  have gh : G = H := by rw [eq] at m; linarith
  obtain ⟨ab,bd,ef,eh⟩ := rigid fg gh
  refine ⟨ab,ab.trans bd,fun a ha => ⟨?_,?_⟩⟩
  · exact (ENNReal.toReal_eq_toReal_iff' (ProfileStep.compact_slice K u a).measure_lt_top.ne
      (ProfileStep.compact_slice K u (-a)).measure_lt_top.ne).mp (ef ha)
  · exact (ENNReal.toReal_eq_toReal_iff' (ProfileStep.compact_slice K u a).measure_lt_top.ne
      (ProfileStep.compact_slice L u a).measure_lt_top.ne).mp (eh ha)

end A056.Geometry
