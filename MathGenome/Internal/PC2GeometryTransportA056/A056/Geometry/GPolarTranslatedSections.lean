import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarTranslatedSections
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarStep
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace
namespace A056.Geometry
open private ProfileStep.area ProfileStep.slice ProfileStep.body_slice from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBMProfileStep
open private Bisected.profiles from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBisectedPolar

open BMInterior in
private lemma half_translate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : 1 ≤ Module.finrank ℝ V) (X Y Z : ConvexBody V)
    (ix : (interior (X : Set V)).Nonempty) (iy : (interior (Y : Set V)).Nonempty)
    (iz : (interior (Z : Set V)).Nonempty)
    (xy : volume (X : Set V) = volume (Y : Set V))
    (xz : volume (X : Set V) = volume (Z : Set V))
    (inc : ∀ x ∈ X, ∀ y ∈ Y, (1/2 : ℝ) • x + (1/2 : ℝ) • y ∈ Z) :
    ∃ w : V, (X : Set V) = (fun x => w + x) '' (Z : Set V) := by
  let M := (1/2 : ℝ) • X + (1/2 : ℝ) • Y
  have sub : (M : Set V) ⊆ (Z : Set V) := by
    unfold M
    rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul]
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact inc x hx y hy
  have ry : R Y = R X := by unfold R Measure.real; rw [xy]
  have rz : R Z = R X := by unfold R Measure.real; rw [xz]
  obtain ⟨le,rig⟩ := brunn_minkowski hd X Y (1/2) (by constructor <;> norm_num)
  have half : (1:ℝ)-1/2 = 1/2 := by norm_num
  rw [half] at le rig
  change (1/2 : ℝ) * R X + 1/2 * R Y ≤ R M at le
  have e : (1/2 : ℝ) * R X + 1/2 * R Y = R X := by rw [ry]; ring
  have upper : R M ≤ R Z :=
    Real.rpow_le_rpow measureReal_nonneg (measureReal_mono sub Z.isCompact.measure_lt_top.ne)
      (by positivity)
  have eq : R M = R X := le_antisymm (upper.trans_eq rz) (e ▸ le)
  have mz : (M : Set V) = (Z : Set V) := by
    apply Subset.antisymm sub
    by_contra h
    have lt := volume_lt_of_ssubset _ M.isCompact M.convex _ Z.isCompact Z.convex ⟨sub,h⟩ iz
    exact (ENNReal.toReal_lt_toReal M.isCompact.measure_lt_top.ne Z.isCompact.measure_lt_top.ne |>.mpr lt).ne
      (BMInterior.inj hd M Z (eq.trans rz.symm))
  obtain ⟨a,ha,b,hb⟩ := ((rig (by constructor <;> norm_num)).1 ix iy).mp (e.trans eq.symm)
  have by' : Y = a • X + pt b := SetLike.ext' (hb.trans (coe_copy X a b).symm)
  rw [by', shift, scale hd X ha.le] at ry
  have pos : 0 < R X := Real.rpow_pos_of_pos (positive X ix) _
  have ea : a = 1 := mul_right_cancel₀ pos.ne' (ry.trans (one_mul _).symm)
  subst a
  simp only [one_smul] at hb
  refine ⟨-((1/2 : ℝ) • b), ?_⟩
  rw [← mz]
  unfold M
  rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul, hb]
  ext x
  constructor
  · intro hx
    refine ⟨_, ⟨_, ⟨x,hx,rfl⟩, _, ⟨x+b,⟨x,hx,rfl⟩,rfl⟩, rfl⟩, ?_⟩
    module
  · rintro ⟨_,⟨_,⟨y,hy,rfl⟩,_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    convert X.convex hy hz (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) using 1
    module

theorem polarTranslatedSections : PolarTranslatedSectionsSpec := by
  intro n hn K C hi hs symm u hu D prod a ha
  let : NeZero n := ⟨by omega⟩
  have h0 := (santaloPoint_minimum K hi).1
  rw [hs] at h0
  let P := diamondPolar C
  obtain ⟨_,_,pv,pc,pz,pa⟩ := diamondPolar_body K.isCompact K.convex h0
  change diamondPolar P = C at pa
  obtain ⟨sc,sv,sz,_⟩ := GSteinerSymmetry.body u hu P pc pv pz
  obtain ⟨_,_,dv,dc,dz,dp⟩ := diamondPolar_body sc sv sz
  change diamondPolar D = steiner u P at dp
  let L : ConvexBody (E n) := ⟨D,dv,dc,⟨0,interior_subset dz⟩⟩
  have bis : volume (diamondPolar P ∩ {x | 0 ≤ ⟪u,x⟫}) =
      volume (diamondPolar P ∩ {x | ⟪u,x⟫ ≤ 0}) := by
    rw [pa, ← Measure.measure_neg volume (C ∩ {x | 0 ≤ ⟪u,x⟫})]
    congr 1
    ext x
    have hx : -x ∈ C ↔ x ∈ C := by
      change x ∈ -C ↔ x ∈ C
      rw [symm]
    change (-x ∈ C ∧ 0 ≤ ⟪u,-x⟫) ↔ (x ∈ C ∧ ⟪u,x⟫ ≤ 0)
    simp only [hx,inner_neg_right,neg_nonneg]
  have dim : 2 ≤ Module.finrank ℝ (E n) := by simpa [E] using hn
  obtain ⟨le,rig⟩ := bisectedPolar dim u hu P pc pv pz bis
  rw [pa] at le rig
  rw [dp, (GSteinerSymmetry.moments u hu P pc pv pz).1] at prod
  have pp : 0 < volume P := (isOpen_interior.measure_pos volume ⟨0,pz⟩).trans_le
    (measure_mono interior_subset)
  have eq := le.eq_or_lt.resolve_right fun lt =>
    (ENNReal.mul_lt_mul_left pp.ne' pc.measure_lt_top.ne lt).ne prod
  obtain ⟨xy,xz⟩ := (rig eq).2.2 a ha
  change volume (ProfileStep.slice K u a) = volume (ProfileStep.slice K u (-a)) at xy
  change volume (ProfileStep.slice K u a) = volume (ProfileStep.slice L u a) at xz
  have px := (Bisected.profiles K h0 u hu).1.positive a ha
  have py : 0 < ProfileStep.area K u (-a) := by
    unfold ProfileStep.area Measure.real
    rw [← xy]
    exact px
  have pz' : 0 < ProfileStep.area L u a := by
    unfold ProfileStep.area Measure.real
    rw [← xz]
    exact px
  obtain ⟨X,hX,ix⟩ := ProfileStep.body_slice K u a px
  obtain ⟨Y,hY,iy⟩ := ProfileStep.body_slice K u (-a) py
  obtain ⟨Z,hZ,iz⟩ := ProfileStep.body_slice L u a pz'
  let : Fact (Module.finrank ℝ (E n) = (Module.finrank ℝ (E n) - 1) + 1) := ⟨by omega⟩
  have hd : 1 ≤ Module.finrank ℝ (ℝ ∙ u)ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := Module.finrank ℝ (E n) - 1)
      (show u ≠ 0 from norm_ne_zero_iff.mp (by rw [hu]; norm_num))]
    omega
  change ∃ w : (ℝ ∙ u)ᗮ, ProfileStep.slice K u a = (fun x => w + x) '' ProfileStep.slice L u a
  rw [← hX, ← hZ]
  apply half_translate hd X Y Z ix iy iz (by rw [hX,hY,xy]) (by rw [hX,hZ,xz])
  intro x hx y hy
  change x ∈ (X : Set _) at hx
  change y ∈ (Y : Set _) at hy
  rw [hX] at hx
  rw [hY] at hy
  have h := GSteinerSymmetry.harmonic u hu P pc pv pz a a ha.1 ha.1 x y
  have ap := ha.1
  rw [pa, show a/(a+a) = 1/2 by field_simp; ring,
    show 2*a*a/(a+a) = a by field_simp; ring] at h
  change _ ∈ (Z : Set (ℝ ∙ u)ᗮ)
  rw [hZ]
  change _ + ((_ + _ : (ℝ ∙ u)ᗮ) : E n) ∈ L
  rw [add_comm, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
  exact h (by rw [add_comm]; exact hx) (by rw [add_comm]; exact hy)

end A056.Geometry
