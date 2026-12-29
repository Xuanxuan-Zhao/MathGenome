import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarStep
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBisectedPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarMinimum
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace A056.Geometry
open private ProfileStep.area ProfileStep.slice ProfileStep.outside from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBMProfileStep
open private interior_height from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSectionProfile
namespace PolarStep
variable {n : ℕ} (K : ConvexBody (E n)) (u : E n)
local notation "C" => (K : Set (E n))

private lemma cutMass (hu : ‖u‖ = 1) (S : Set ℝ) (hs : MeasurableSet S) :
    volume.real (C ∩ {x | ⟪u,x⟫ ∈ S}) = ∫ t in S, ProfileStep.area K u t := by
  let D := C ∩ {x | ⟪u,x⟫ ∈ S}
  have md : MeasurableSet D := K.isCompact.measurableSet.inter
    (hs.preimage (continuous_const.inner continuous_id).measurable)
  let H := D.indicator (fun _ => (1 : ℝ))
  have ih : Integrable H := (integrable_indicator_iff md).mpr
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left K.isCompact.measure_lt_top.ne))
  let L := ℝ ∙ u
  let e : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton u hu
  let G := fun y : L => ∫ x : Lᗮ, H (0 + ((y : E n) + (x : E n)))
  have eq : (∫ t, G (e t)) = ∫ x, H x :=
    (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding G).trans
      (OrthogonalVolumeSplit.fubini L Lᗮ rfl 0 H ih).2.2.symm
  unfold H at eq
  rw [integral_indicator md, setIntegral_const, smul_eq_mul, mul_one] at eq
  rw [← eq, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with t
  let B := ProfileStep.slice K u t
  have mb : MeasurableSet B :=
    (K.isCompact.isClosed.preimage (continuous_const.add continuous_subtype_val)).measurableSet
  have h (x : Lᗮ) : ⟪u,t • u + (x : E n)⟫ = t := by
    rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  change (∫ x : Lᗮ, H (0 + (t • u + (x : E n)))) = _
  by_cases ht : t ∈ S
  · have a : (fun x : Lᗮ => H (0 + (t • u + (x : E n)))) = B.indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : t • u + (x : E n) ∈ K
      · exact (indicator_of_mem (show 0 + (t • u + (x : E n)) ∈ D by rw [zero_add]; exact ⟨hx, show ⟪u,_⟫ ∈ S by rw [h]; exact ht⟩) _).trans (indicator_of_mem (show x ∈ B from hx) (fun _ => (1 : ℝ))).symm
      · have nn : 0 + (t • u + (x : E n)) ∉ D := by rw [zero_add]; exact fun hh => hx hh.1
        exact (indicator_of_notMem nn _).trans (indicator_of_notMem (show x ∉ B from hx) _).symm
    rw [a, integral_indicator mb, setIntegral_const, smul_eq_mul, mul_one, indicator_of_mem ht]
    rfl
  · simp [H, D, indicator, h, ht]

private lemma median (hi : (interior C).Nonempty) (hu : ‖u‖ = 1) :
    let bis := fun m : ℝ => volume (C ∩ {x | m ≤ ⟪u,x⟫}) = volume (C ∩ {x | ⟪u,x⟫ ≤ m})
    ∃ m, bis m ∧ (∀ t, bis t → t = m) ∧ (interior C ∩ {x | ⟪u,x⟫ = m}).Nonempty := by
  intro bis
  let I := Ioo (-bodySupport K (-u)) (bodySupport K u)
  let f := ProfileStep.area K u
  let F := (volume C).toReal
  obtain ⟨pf,cf,ii,_,mass,hk,_⟩ := section_profile K hi u hu
  change Integrable f at ii
  change (∫ t, f t) = F at mass
  have pos : 0 < F := ENNReal.toReal_pos hk.ne' K.isCompact.measure_lt_top.ne
  have ae : I.indicator f =ᵐ[volume] f := by
    refine (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc).trans (Eventually.of_forall fun t => ?_)
    by_cases h : t ∈ Icc (-bodySupport K (-u)) (bodySupport K u)
    · exact indicator_of_mem h _
    · exact (indicator_of_notMem h _).trans (ProfileStep.outside K u hu t h).symm
  have tot : (∫ t in I, f t) = F := by
    rw [← integral_indicator (show MeasurableSet I from measurableSet_Ioo), integral_congr_ae ae, mass]
  have ne : I.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, setIntegral_empty] at tot
    exact pos.ne tot
  obtain ⟨x,_,mx,l,r,_⟩ := inverseMass I f F isOpen_Ioo (by unfold I; infer_instance)
    ne cf pf ii.integrableOn tot pos
  have eq (t : ℝ) : bis t ↔ cumulativeMass I f F t = 1/2 := by
    unfold bis
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top_of_subset inter_subset_left K.isCompact.measure_lt_top.ne)
      (measure_ne_top_of_subset inter_subset_left K.isCompact.measure_lt_top.ne)]
    change volume.real (C ∩ {y | ⟪u,y⟫ ∈ Ici t}) = volume.real (C ∩ {y | ⟪u,y⟫ ∈ Iic t}) ↔ _
    rw [cutMass K u hu _ measurableSet_Ici, cutMass K u hu _ measurableSet_Iic,
      integral_Ici_eq_integral_Ioi, cumulativeMass, integral_congr_ae (ae_restrict_of_ae ae),
      div_eq_iff pos.ne']
    have sum := (intervalIntegral.integral_Iic_add_Ioi (b := t) ii.integrableOn ii.integrableOn).trans mass
    change (∫ y in Ioi t, f y) = (∫ y in Iic t, f y) ↔ _
    constructor <;> intro h <;> linarith
  have half : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  refine ⟨x (1/2), (eq _).mpr (r half), ?_, ?_⟩
  · intro t ht
    have e := (eq t).mp ht
    suffices h : t ∈ I by rw [← e]; exact (l h).symm
    unfold cumulativeMass at e
    rw [div_eq_iff pos.ne', ← integral_indicator measurableSet_Iic] at e
    constructor
    · by_contra! h
      have z : (Iic t).indicator (I.indicator f) = 0 := by
        funext y
        by_cases hy : y ≤ t
        · simp [indicator, hy, I, not_lt.mpr (hy.trans h)]
        · simp [indicator, hy]
      simp only [z, Pi.zero_apply, integral_zero] at e
      linarith
    · by_contra! h
      have z : (Iic t).indicator (I.indicator f) = I.indicator f := by
        funext y
        by_cases hy : y ≤ t
        · exact indicator_of_mem (show y ∈ Iic t from hy) _
        · simp [indicator, hy, I, not_lt.mpr (h.trans (le_of_not_ge hy))]
      rw [z, integral_congr_ae ae, mass] at e
      linarith
  · obtain ⟨y,hy⟩ := interior_height K hi u hu _ (mx half)
    refine ⟨_,hy,?_⟩
    change ⟪u, x (1/2) • u + (y : E n)⟫ = _
    rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring

private lemma vol_image (T : E n ≃ₜ E n) (h : MeasurePreserving T volume volume)
    (D : Set (E n)) : volume (T '' D) = volume D := by
  calc
    _ = (volume.map T) (T '' D) := by rw [h.map_eq]
    _ = _ := by rw [T.measurableEmbedding.map_apply, T.injective.preimage_image]

private lemma polar_iso (T : E n ≃ₗᵢ[ℝ] E n) (D : Set (E n)) :
    T '' diamondPolar D = diamondPolar (T '' D) := by
  ext y
  obtain ⟨x,rfl⟩ := T.surjective y
  rw [T.injective.mem_set_image]
  constructor
  · rintro h _ ⟨w,hw,rfl⟩
    rw [T.inner_map_map]
    exact h w hw
  · intro h w hw
    simpa only [T.inner_map_map] using h (T w) ⟨w,hw,rfl⟩

private lemma moment (hu : ‖u‖ = 1) (P : Set (E n)) (pc : IsCompact P)
    (pv : Convex ℝ P) (pz : (0 : E n) ∈ interior P)
    (h : ∀ v : E n, ⟪u,v⟫ = 0 → ⟪∫ x in P, x,v⟫ = 0) :
    (∫ x in steiner u P, x) = 0 := by
  obtain ⟨sc,_,_,_,sym⟩ := GSteinerSymmetry.body u hu P pc pv pz
  let T := (ℝ ∙ u)ᗮ.reflection
  let M := ∫ x in steiner u P, x
  have i : IntegrableOn (fun x => x) (steiner u P) :=
    continuous_id.continuousOn.integrableOn_compact sc
  have fixM : T M = M := by
    have e := T.measurePreserving.setIntegral_image_emb T.toHomeomorph.measurableEmbedding
      (fun x => x) (steiner u P)
    change T '' steiner u P = steiner u P at sym
    rw [sym] at e
    exact (T.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm i).symm.trans e.symm
  have hm : M ∈ (ℝ ∙ u)ᗮ := (Submodule.reflection_eq_self_iff M).mp fixM
  have a : ⟪M,M⟫ = ⟪M,∫ x in P, x⟫ :=
    ((innerSL ℝ M).integral_comp_comm i).symm.trans
      (((GSteinerSymmetry.moments u hu P pc pv pz).2 ⟨M,hm⟩).trans
        ((innerSL ℝ M).integral_comp_comm (continuous_id.continuousOn.integrableOn_compact pc)))
  exact inner_self_eq_zero.mp (a.trans ((real_inner_comm _ _).trans
    (h M (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm))))

private lemma persist (hu : ‖u‖ = 1) (m : ℝ) (z : E n)
    (hz : z ∈ interior C ∩ {x | ⟪u,x⟫ = m})
    (minz : IsMinOn (polarVolume C) (interior C ∩ {x | ⟪u,x⟫ = m}) z)
    (uniq : ∀ y ∈ interior C ∩ {x | ⟪u,x⟫ = m},
      IsMinOn (polarVolume C) (interior C ∩ {x | ⟪u,x⟫ = m}) y → y = z) :
    let P := diamondPolar ((fun x => x-z) '' C)
    IsCompact P → Convex ℝ P → (0 : E n) ∈ interior P →
    ∀ v : E n, ⟪v,u⟫ = 0 → (ℝ ∙ v)ᗮ.reflection '' C = C →
      (ℝ ∙ v)ᗮ.reflection z = z ∧
      (ℝ ∙ v)ᗮ.reflection '' diamondPolar (steiner u P) = diamondPolar (steiner u P) := by
  intro P pc pv pz v hv hs
  let T := (ℝ ∙ v)ᗮ.reflection
  change T '' C = C at hs
  have tu : T u = u := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv)
  have hp : T '' P = diamondPolar ((fun x => x - T z) '' C) := by
    unfold P
    rw [polar_iso]
    congr 1
    calc
      _ = (fun x => x - T z) '' (T '' C) := by simp only [image_image, map_sub]
      _ = _ := by rw [hs]
  have fixz : T z = z := by
    apply uniq
    · have hi : T '' interior C = interior C :=
        (T.toHomeomorph.image_interior C).trans (congrArg interior hs)
      refine ⟨hi ▸ (show T z ∈ T '' interior C from ⟨_,hz.1,rfl⟩), ?_⟩
      change ⟪u,T z⟫ = m
      rw [← tu, T.inner_map_map]
      exact hz.2
    · have e : polarVolume C (T z) = polarVolume C z := by
        unfold polarVolume
        rw [← hp]
        exact congrArg ENNReal.toReal (vol_image T.toHomeomorph T.measurePreserving P)
      exact isMinOn_iff.mpr fun y hy => e.trans_le (isMinOn_iff.mp minz y hy)
  rw [fixz] at hp
  change T '' P = P at hp
  refine ⟨fixz, ?_⟩
  change T '' diamondPolar (steiner u P) = _
  rw [polar_iso, ← GSteinerSymmetry.equivariant u hu P pc pv pz v hv, hp]

end PolarStep
open PolarStep

theorem polarStep : PolarStepSpec := by
  intro n hn K hi hs u hu C bis sym prod area
  let : NeZero n := ⟨by omega⟩
  obtain ⟨m,bm,um,ne⟩ := median K u hi hu
  refine ⟨m,bm,um,?_⟩
  intro S
  obtain ⟨z,hz,mz,uz,gz⟩ := polarVolume_hyperplane K u m ne
  refine ⟨z,hz,mz,uz,?_⟩
  intro P
  let T := Homeomorph.subRight z
  let A := T '' C
  have ac : IsCompact A := K.isCompact.image T.continuous
  have av : Convex ℝ A := by
    change Convex ℝ ((fun x => x-z) '' C)
    simpa only [C,sub_eq_add_neg,add_comm] using K.convex.translate (-z)
  have az : (0 : E n) ∈ interior A := by
    unfold A
    rw [← T.image_interior]
    exact ⟨z,hz.1,sub_self z⟩
  obtain ⟨_,_,pv,pc,pz,pa⟩ := diamondPolar_body ac av az
  change diamondPolar P = A at pa
  obtain ⟨sc,sv,sz,_,ss⟩ := GSteinerSymmetry.body u hu P pc pv pz
  obtain ⟨_,_,dv,dc,dz,dp⟩ := diamondPolar_body sc sv sz
  let L : ConvexBody (E n) := ⟨_,dv,dc,⟨0,interior_subset dz⟩⟩
  refine ⟨L,?_⟩
  intro D
  change diamondPolar D = steiner u P at dp
  refine ⟨rfl,dz,?_,?_,persist K u hu m z hz mz uz pc pv pz,?_⟩
  · have zero : (∫ x in steiner u P, x) = 0 := by
      apply moment u hu P pc pv pz
      intro v hv
      have h := gz v hv
      rw [(polarVolume_gradient K hz.1).gradient, real_inner_smul_left] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    apply Eq.symm
    apply ((santaloPoint_minimum L ⟨0,dz⟩).2 0 dz).mp
    apply (polarVolume_min_iff_centroid L dz).mpr
    change _ • (∫ y in diamondPolar ((fun x => x - (0 : E n)) '' D), y) = _
    simp only [sub_zero, image_id', dp, zero, smul_zero]
  · change (ℝ ∙ u)ᗮ.reflection '' diamondPolar (steiner u P) = diamondPolar (steiner u P)
    rw [polar_iso,ss]
  have vt := vol_image T (measurePreserving_sub_right volume z)
  have va : volume A = volume C := vt C
  have shift (R : Set ℝ) : volume (A ∩ {x | ⟪u,x⟫ ∈ R}) =
      volume (C ∩ {x | ⟪u,x⟫ - m ∈ R}) := by
    rw [← vt (C ∩ _)]
    congr 1
    ext y
    obtain ⟨x,rfl⟩ := T.surjective y
    unfold A
    rw [mem_inter_iff,T.injective.mem_set_image,T.injective.mem_set_image,mem_inter_iff]
    change (_ ∧ ⟪u,x-z⟫ ∈ R) ↔ (_ ∧ ⟪u,x⟫ - m ∈ R)
    rw [inner_sub_right, show ⟪u,z⟫ = m from hz.2]
  have ba : volume (diamondPolar P ∩ {x | 0 ≤ ⟪u,x⟫}) =
      volume (diamondPolar P ∩ {x | ⟪u,x⟫ ≤ 0}) := by
    rw [pa]
    change volume (A ∩ {x | ⟪u,x⟫ ∈ Ici 0}) = volume (A ∩ {x | ⟪u,x⟫ ∈ Iic 0})
    rw [shift,shift]
    simpa only [mem_Ici,mem_Iic,sub_nonneg,sub_nonpos] using bm
  obtain ⟨le,rigid⟩ := bisectedPolar (V := E n) (by simpa [E] using hn) u hu P pc pv pz ba
  rw [pa,va] at le
  have vd : volume (diamondPolar D) = volume P :=
    (congrArg volume dp).trans (GSteinerSymmetry.moments u hu P pc pv pz).1
  obtain ⟨h0,minK⟩ := santaloPoint_minimum K hi
  rw [hs] at h0
  have min0 := (minK 0 h0).mpr hs.symm
  have p0 : polarVolume C 0 = (volume (diamondPolar C)).toReal := by
    simp [polarVolume,euclideanVolume]
  have fz : polarVolume C z = (volume P).toReal := rfl
  have pw : volume (diamondPolar C) ≤ volume P := by
    apply (ENNReal.toReal_le_toReal (diamondPolar_body K.isCompact K.convex h0).2.2.2.1.measure_lt_top.ne
      pc.measure_lt_top.ne).mp
    rw [← p0]
    exact isMinOn_iff.mp min0 z hz.1
  change volume C * volume (diamondPolar C) ≤ volume D * volume (diamondPolar D) ∧
    (volume C * volume (diamondPolar C) = volume D * volume (diamondPolar D) → _)
  rw [vd]
  have a := mul_le_mul_left le (volume P)
  have b := mul_le_mul_right pw (volume C)
  refine ⟨b.trans a,fun he => ?_⟩
  have cp : 0 < volume C := (isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)
  have pp : 0 < volume P := (isOpen_interior.measure_pos volume ⟨0,pz⟩).trans_le (measure_mono interior_subset)
  have ep := pw.eq_or_lt.resolve_right fun lt =>
    (ENNReal.mul_lt_mul_right cp.ne' K.isCompact.measure_lt_top.ne lt).not_ge (a.trans he.ge)
  have ed := le.eq_or_lt.resolve_right fun lt =>
    (ENNReal.mul_lt_mul_left pp.ne' pc.measure_lt_top.ne lt).not_ge (he.ge.trans b)
  have ez : z = 0 := by
    apply Eq.trans _ hs
    apply (minK z hz.1).mp
    exact isMinOn_iff.mpr fun y hy => by
      rw [fz,← ep,← p0]
      exact isMinOn_iff.mp min0 y hy
  have em : m = 0 := by simpa [ez] using (show ⟪u,z⟫ = m from hz.2).symm
  have eqA : diamondPolar P = C := by
    rw [pa]
    change (fun x => x-z) '' C = C
    simp [ez]
  have e := rigid (by rw [eqA]; exact ed)
  rw [eqA] at e
  exact ⟨ez,em ▸ bm,e⟩

end A056.Geometry
