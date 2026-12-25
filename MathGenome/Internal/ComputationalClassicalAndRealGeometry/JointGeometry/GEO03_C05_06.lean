import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C05_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_GeodesicNormals
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_AsymptoticDistance
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace JointGeometry.GeodesicClassification

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.LeviCivitaData P202.ModelPolarData
open P202.HyperboloidData (Ambient ambientDifferential tangentPlane unitCurve)
open P202.Geometry
open P202.Geometry.HyperboloidModel (lorentz_add_left lorentz_add_right lorentz_smul_left
  lorentz_smul_right lorentz_comm)
open LorentzDistanceSpecs SpaceFormSpecs GeodesicNormalsSpecs GeodesicClassificationSpecs Set

open private cross cross_left cross_right cross_sq perpendicular_iff frame_span future_normalize
  self_hyperboloid sub_right from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_GeodesicNormals
open private range_eq_section from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance

local notation "V" => Ambient 2
local notation "B" => P202.Geometry.HyperboloidModel.lorentz

private abbrev hyperboloidSection (W : Submodule ℝ V) : Set (Hyperboloid 2) :=
  {p | p.val ∈ W}

private def velocity {S : SmoothManifold 2 .euclidean (Hyperboloid 2)} (q : Phase S) : V :=
  ambientDifferential S q.1 q.2

private theorem nonzero_of_pairing {x : V} (hx : B x x ≠ 0) : x ≠ 0 := by
  intro h
  subst x
  exact hx (by simp [HyperboloidModel.lorentz, P202.HyperboloidData.lorentz,
    P202.HyperboloidData.spatialDot])

/-- A timelike unit vector and a spacelike unit vector orthogonal to it
span any Lorentz plane containing them. -/
private theorem plane_eq_span {W : Submodule ℝ V} (hW : IsLorentzPlane W)
    {p e : V} (hp : B p p = -1) (he : B e e = 1) (hpe : B p e = 0)
    (hpW : p ∈ W) (heW : e ∈ W) :
    W = Submodule.span ℝ ({p, e} : Set V) := by
  obtain ⟨k, hk, rfl⟩ := (GeodesicNormals.lorentzPlane_iff W).mp hW
  have hcross : B (cross p e) (cross p e) = 1 := by rw [cross_sq, hp, he, hpe]; norm_num
  have hpk : B p k = 0 := (lorentz_comm _ _).trans hpW
  have hek : B e k = 0 := (lorentz_comm _ _).trans heW
  obtain ⟨a, ha⟩ := (perpendicular_iff (nonzero_of_pairing (hcross.trans_ne one_ne_zero)) k).mp
    ⟨hpk, hek⟩
  have ha₀ : a ≠ 0 := by
    intro h
    exact nonzero_of_pairing (hk.trans_ne one_ne_zero) (by simpa [h] using ha.symm)
  rw [frame_span hp he hpe]
  ext x
  change B k x = 0 ↔ B (cross p e) x = 0
  rw [← ha, lorentz_smul_left, mul_eq_zero]
  simp [ha₀]

section Intrinsic

variable {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)}

/-- At a point of a Lorentz section, the initial velocities of the
unit-speed parametrizations are the unit vectors of the section tangent. -/
private theorem section_velocity (hS : HasProjectionChart S)
    (hg : IsInducedHyperboloidMetric g) (hC : IsLeviCivita g C)
    {W : Submodule ℝ V} (hW : IsLorentzPlane W) (p : Hyperboloid 2) (e : V) :
    (∃ γ : ℝ → Phase S, IsCompleteUnitSpeedGeodesic g C γ ∧
      hyperboloidSection W = range (fun t => (γ t).1) ∧ (γ 0).1 = p ∧ velocity (γ 0) = e) ↔
      p.val ∈ W ∧ e ∈ W ∧ B p.val e = 0 ∧ B e e = 1 := by
  obtain ⟨c, hc, hs, _, hproj⟩ := hS
  have htangent := HyperboloidModel.tangent_identification 2 1 zero_lt_one S c hc hs hproj
  have hcoord := HyperboloidModel.hyperboloid_coordinateAcceleration
    zero_lt_one S c hc hs hproj g hg C hC
  constructor
  · rintro ⟨γ, hγ, hRange, rfl, rfl⟩
    let p := (γ 0).1
    let u := (γ 0).2
    let e := velocity (γ 0)
    have hp : p.val ∈ W := by
      change p ∈ hyperboloidSection W
      rw [hRange]
      exact ⟨0, rfl⟩
    have hpe : B p.val e = 0 := by
      change e ∈ tangentPlane p.val
      rw [← (htangent p).2]
      exact ⟨u, rfl⟩
    have hu : pairing g p u u = 1 := hγ.2.2 0 (mem_univ 0)
    have he : B e e = 1 := (hg p u u).symm.trans hu
    obtain ⟨q, _, _, huniq, hformula⟩ :=
      HyperboloidModel.unit_global_geodesic zero_lt_one S c hc hs hproj g hg C hcoord p u hu
    have hγq : γ = q := huniq γ rfl hγ.2.1
    have hqW : (q 1).1.val ∈ W := by
      change (q 1).1 ∈ hyperboloidSection W
      rw [hRange, hγq]
      exact ⟨1, rfl⟩
    have hpos : (q 1).1.val = Real.cosh 1 • p.val + Real.sinh 1 • e := by
      simpa only [unitCurve, div_one, one_mul, e, velocity, p, u] using (hformula 1).1
    have hsinh : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
    refine ⟨hp, ?_, hpe, he⟩
    rw [hpos] at hqW
    have hsmul : Real.sinh 1 • e ∈ W := by
      simpa using W.sub_mem hqW (W.smul_mem (Real.cosh 1) hp)
    simpa [smul_smul, inv_mul_cancel₀ hsinh] using W.smul_mem (Real.sinh 1)⁻¹ hsmul
  · rintro ⟨hpW, heW, hpe, he⟩
    have heRange : e ∈ range (ambientDifferential S p) := by
      rw [(htangent p).2]
      exact hpe
    obtain ⟨u, hu⟩ := heRange
    have hu₁ : pairing g p u u = 1 := by rw [hg p u u, hu]; exact he
    obtain ⟨γ, hγ0, hγ, _, hformula⟩ :=
      HyperboloidModel.unit_global_geodesic zero_lt_one S c hc hs hproj g hg C hcoord p u hu₁
    refine ⟨γ, ⟨hC, hγ, fun t _ => (hformula t).2.2⟩, ?_, ?_, ?_⟩
    · rw [plane_eq_span hW (self_hyperboloid p) he hpe hpW heW]
      exact (range_eq_section p e hpe he (fun t => (γ t).1) (fun t => by
        simpa only [unitCurve, div_one, one_mul, hu] using (hformula t).1)).symm
    · rw [hγ0]
    · rw [hγ0]
      exact hu

private theorem perpendicular_iff_mem (hS : HasProjectionChart S)
    (hg : IsInducedHyperboloidMetric g) (hC : IsLeviCivita g C)
    {W : Submodule ℝ V} (hW : IsLorentzPlane W)
    {m : V} (hm : B m m = 1) {p : Hyperboloid 2} :
    PerpendicularAt g C (hyperboloidSection W) (sectionOf m) p ↔
      p.val ∈ W ∧ B m p.val = 0 ∧ m ∈ W := by
  have hmPlane := (GeodesicNormals.lorentzPlane_iff (normalPlane m)).mpr ⟨m, hm, rfl⟩
  constructor
  · rintro ⟨γ, η, hγ, hη, hγRange, hηRange, hγp, hηp, horth⟩
    let e := velocity (γ 0)
    let f := velocity (η 0)
    obtain ⟨hpW, heW, hpe, he⟩ :=
      (section_velocity hS hg hC hW p e).mp ⟨γ, hγ, hγRange, hγp, rfl⟩
    obtain ⟨hpm, hfm, hpf, hf⟩ :=
      (section_velocity hS hg hC hmPlane p f).mp ⟨η, hη, hηRange, hηp, rfl⟩
    have hcross : B (cross p.val f) (cross p.val f) = 1 := by
      rw [cross_sq, self_hyperboloid p, hf, hpf]
      norm_num
    have hperp := perpendicular_iff (nonzero_of_pairing (hcross.trans_ne one_ne_zero))
    have hfe : B f e = 0 := (lorentz_comm _ _).trans horth
    obtain ⟨a, ha⟩ := (hperp e).mp ⟨hpe, hfe⟩
    obtain ⟨b, hb⟩ := (hperp m).mp
      ⟨(lorentz_comm _ _).trans hpm, (lorentz_comm _ _).trans hfm⟩
    have ha₀ : a ≠ 0 := by
      intro h
      exact nonzero_of_pairing (he.trans_ne one_ne_zero) (by simpa [h] using ha.symm)
    have heq : (b / a) • e = m := by
      rw [← ha, smul_smul, div_mul_cancel₀ _ ha₀, hb]
    exact ⟨hpW, hpm, heq ▸ W.smul_mem (b / a) heW⟩
  · rintro ⟨hpW, hpm, hmW⟩
    let f := cross m p.val
    have hpf : B p.val f = 0 := cross_right m p.val
    have hmf : B m f = 0 := cross_left m p.val
    have hf : B f f = 1 := by
      rw [show f = cross m p.val from rfl, cross_sq, self_hyperboloid p, hm, hpm]
      norm_num
    obtain ⟨γ, hγ, hγRange, hγp, hγv⟩ := (section_velocity hS hg hC hW p m).mpr
      ⟨hpW, hmW, (lorentz_comm _ _).trans hpm, hm⟩
    obtain ⟨η, hη, hηRange, hηp, hηv⟩ := (section_velocity hS hg hC hmPlane p f).mpr
      ⟨hpm, hmf, hpf, hf⟩
    refine ⟨γ, η, hγ, hη, hγRange, hηRange, hγp, hηp, ?_⟩
    change B (velocity (γ 0)) (velocity (η 0)) = 0
    rw [hγv, hηv, hmf]

private theorem span_pair_le {W : Submodule ℝ V} {m n : V} (hm : m ∈ W) (hn : n ∈ W) :
    Submodule.span ℝ ({m, n} : Set V) ≤ W := by
  rw [Submodule.span_le, insert_subset_iff, singleton_subset_iff]
  exact ⟨hm, hn⟩

/-- Normalize the timelike component of the second normal orthogonal to the first. -/
private theorem perpendicular_foot {m n : V} (hm : B m m = 1) (hn : B n n = 1)
    (hs : 1 < |B m n|) :
    ∃ p : Hyperboloid 2, B m p.val = 0 ∧
      Submodule.span ℝ ({m, n} : Set V) = Submodule.span ℝ ({p.val, m} : Set V) := by
  let s := B m n
  let x := n - s • m
  have hmx : B m x = 0 := by simp [x, s, sub_right, lorentz_smul_right, hm]
  have hxx : B x x = 1 - s ^ 2 := by
    rw [sub_right x n (s • m), lorentz_smul_right, lorentz_comm x m, hmx, mul_zero, sub_zero]
    rw [lorentz_comm x n]
    simp only [x, sub_right, lorentz_smul_right, hn, lorentz_comm n m]
    change 1 - s * s = 1 - s ^ 2
    ring
  have hs₂ : 1 < s ^ 2 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|s| - 1)]
  obtain ⟨p, a, ha⟩ := future_normalize (show B x x < 0 by linarith)
  have ha₀ : a ≠ 0 := by
    intro h
    exact nonzero_of_pairing (by rw [self_hyperboloid p]; norm_num) (by simp [ha, h])
  have hpm : B m p.val = 0 := by rw [ha, lorentz_smul_right, hmx, mul_zero]
  refine ⟨p, hpm, le_antisymm ?_ ?_⟩
  · have hp' : p.val ∈ Submodule.span ℝ ({p.val, m} : Set V) :=
      Submodule.subset_span (mem_insert _ _)
    have hm' : m ∈ Submodule.span ℝ ({p.val, m} : Set V) :=
      Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
    apply span_pair_le hm'
    have hnEq : n = a⁻¹ • p.val + s • m := by
      rw [ha, smul_smul, inv_mul_cancel₀ ha₀, one_smul]
      exact (sub_add_cancel n _).symm
    simpa only [← hnEq] using Submodule.add_mem _ (Submodule.smul_mem _ a⁻¹ hp')
      (Submodule.smul_mem _ s hm')
  · have hm' : m ∈ Submodule.span ℝ ({m, n} : Set V) :=
      Submodule.subset_span (mem_insert _ _)
    have hn' : n ∈ Submodule.span ℝ ({m, n} : Set V) :=
      Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
    apply span_pair_le _ hm'
    rw [ha]
    exact Submodule.smul_mem _ a (Submodule.sub_mem _ hn' (Submodule.smul_mem _ s hm'))

private theorem common_perpendicular (hS : HasProjectionChart S)
    (hg : IsInducedHyperboloidMetric g) (hC : IsLeviCivita g C)
    {m n : V} (hm : B m m = 1) (hn : B n n = 1)
    (hs : 1 < |B m n|) (hd : Disjoint (sectionOf m) (sectionOf n)) :
    ∃! N : Set (Hyperboloid 2), ∃ p q : Hyperboloid 2, p ≠ q ∧
      PerpendicularAt g C N (sectionOf m) p ∧ PerpendicularAt g C N (sectionOf n) q := by
  let W := Submodule.span ℝ ({m, n} : Set V)
  obtain ⟨p, hmp, hWp⟩ := perpendicular_foot hm hn hs
  obtain ⟨q, hnq, hWq⟩ := perpendicular_foot hn hm (by rwa [lorentz_comm n m])
  have hWp : W = Submodule.span ℝ ({p.val, m} : Set V) := hWp
  have hWq : W = Submodule.span ℝ ({q.val, n} : Set V) := by
    rw [show W = Submodule.span ℝ ({n, m} : Set V) by rw [pair_comm]]
    exact hWq
  have hmW : m ∈ W := Submodule.subset_span (mem_insert _ _)
  have hnW : n ∈ W := Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
  have hpW : p.val ∈ W := hWp.symm ▸ Submodule.subset_span (mem_insert _ _)
  have hqW : q.val ∈ W := hWq.symm ▸ Submodule.subset_span (mem_insert _ _)
  have hpm : B p.val m = 0 := (lorentz_comm _ _).trans hmp
  have hW : IsLorentzPlane W := ⟨p.val, m, self_hyperboloid p, hpm, hm, hWp⟩
  refine ⟨hyperboloidSection W, ⟨p, q, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    exact (Set.disjoint_left.mp hd) (a := p) hmp (h ▸ hnq)
  · exact (perpendicular_iff_mem hS hg hC hW hm).mpr ⟨hpW, hmp, hmW⟩
  · exact (perpendicular_iff_mem hS hg hC hW hn).mpr ⟨hqW, hnq, hnW⟩
  · rintro N ⟨p', q', _, hp', hq'⟩
    have hN : IsGeodesicLine g C N := by
      obtain ⟨γ, _, hγ, _, hRange, _⟩ := hp'
      exact ⟨γ, hγ, hRange⟩
    obtain ⟨V', hV', hN⟩ := (LorentzDistance.geodesicLine_iff hS hg hC N).mp hN
    change N = hyperboloidSection V' at hN
    subst N
    have hmV := ((perpendicular_iff_mem hS hg hC hV' hm).mp hp').2.2
    have hnV := ((perpendicular_iff_mem hS hg hC hV' hn).mp hq').2.2
    have hWV : W ≤ V' := span_pair_le hmV hnV
    rw [plane_eq_span hV' (self_hyperboloid p) hm hpm (hWV hpW) hmV, ← hWp]

end Intrinsic

theorem classification : classificationType := by
  intro S g C hS hg hC L M hL hM hne
  constructor
  · obtain ⟨m, hm, hLm⟩ := (GeodesicNormals.geodesicLine_iff hS hg hC L).mp hL
    obtain ⟨n, hn, hMn⟩ := (GeodesicNormals.geodesicLine_iff hS hg hC M).mp hM
    exact ⟨m, n, hm, hn, hLm, hMn⟩
  · intro m n hm hn hLm hMn
    subst L
    subst M
    obtain ⟨hinter, hasym, hultra⟩ := GeodesicNormals.intersectionCounts m n hm hn hne
    refine ⟨hinter, ?_, ?_⟩
    · intro hs
      obtain ⟨hd, hideal⟩ := hasym hs
      refine ⟨hd, hideal, ?_⟩
      obtain ⟨k, hk, _⟩ := hideal
      exact AsymptoticDistance.geodesics hS hg hC _ _ hL hM hne k hk.1.2 hk.1.1 hk.2.1
    · intro hs
      obtain ⟨hd, hideal⟩ := hultra hs
      exact ⟨hd, hideal, common_perpendicular hS hg hC hm hn hs hd⟩

end JointGeometry.GeodesicClassification
