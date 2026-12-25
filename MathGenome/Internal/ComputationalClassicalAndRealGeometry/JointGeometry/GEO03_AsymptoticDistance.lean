import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_AsymptoticDistance
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace JointGeometry.AsymptoticDistance

open AsymptoticDistanceSpecs SpaceFormSpecs LorentzDistanceSpecs Set
open P202.HyperboloidData (Ambient)
open P202.Geometry
open P202.Geometry.HyperboloidModel (lorentz_add_left lorentz_add_right lorentz_smul_left
  lorentz_smul_right lorentz_comm)
open scoped Topology

local notation "B" => P202.Geometry.HyperboloidModel.lorentz

open private future_basis from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance
open private null_basis lorentz_combination from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein

/-- A prescribed future null vector in a Lorentz plane has an opposite
future null vector in the same plane with pairing `-2`. -/
private theorem opposite_null {n : ℕ} {W : Submodule ℝ (Ambient n)} (hW : IsLorentzPlane W)
    {l : Ambient n} (hl : l ∈ W) (hl₀ : 0 < l.2) (hll : B l l = 0) :
    ∃ k ∈ W, 0 < k.2 ∧ B k k = 0 ∧ B l k = -2 := by
  obtain ⟨p, e, he, he₁, hWspan⟩ := future_basis W hW
  let u := p.val - e
  let v := p.val + e
  obtain ⟨hu, hv, huu, hvv, huv, hspan⟩ := null_basis p e he he₁
  change 0 < u.2 at hu
  change 0 < v.2 at hv
  change B u u = 0 at huu
  change B v v = 0 at hvv
  change B u v = -2 at huv
  have hWuv : W = Submodule.span ℝ ({u, v} : Set (Ambient n)) := hWspan.trans hspan.symm
  have hm (x y : Ambient n) (hy : y ∈ W)
      (hx₀ : 0 < x.2) (hy₀ : 0 < y.2) (hyy : B y y = 0) (hxy : B x y = -2)
      (a : ℝ) (ha : a • x = l) :
      ∃ k ∈ W, 0 < k.2 ∧ B k k = 0 ∧ B l k = -2 := by
    have hatime : 0 < a * x.2 := by
      rw [← ha] at hl₀
      exact hl₀
    have ha₀ : 0 < a := pos_of_mul_pos_left hatime hx₀.le
    refine ⟨a⁻¹ • y, W.smul_mem _ hy, ?_, ?_, ?_⟩
    · exact mul_pos (inv_pos.mpr ha₀) hy₀
    · rw [lorentz_smul_left, lorentz_smul_right, hyy, mul_zero, mul_zero]
    · rw [← ha, lorentz_smul_left, lorentz_smul_right, ← mul_assoc,
        mul_inv_cancel₀ ha₀.ne', one_mul, hxy]
  have huW : u ∈ W := hWuv ▸ Submodule.subset_span (by simp)
  have hvW : v ∈ W := hWuv ▸ Submodule.subset_span (by simp)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hWuv ▸ hl)
  have hprod : a * b = 0 := by
    rw [← hab, lorentz_combination, huu, hvv, huv] at hll
    linear_combination hll / (-4)
  rcases mul_eq_zero.mp hprod with ha | hb
  · exact hm v u huW hv hu huu ((lorentz_comm v u).trans huv) b (by simpa [ha] using hab)
  · exact hm u v hvW hu hv hvv huv a (by simpa [hb] using hab)

/-- A parameter (t>0) measures the coefficient of the opposite null ray. -/
private noncomputable def sectionPoint {n : ℕ} (l k : Ambient n) (hl : 0 < l.2) (hk : 0 < k.2)
    (hll : B l l = 0) (hkk : B k k = 0) (hlk : B l k = -2) {t : ℝ} (ht : 0 < t) :
    Hyperboloid n :=
  ⟨(4 * t)⁻¹ • l + t • k, by
    constructor
    · change B ((4 * t)⁻¹ • l + t • k) ((4 * t)⁻¹ • l + t • k) = -(1 : ℝ) ^ 2
      rw [lorentz_combination, hll, hkk, hlk]
      field_simp
      ring
    · change 0 < (4 * t)⁻¹ * l.2 + t * k.2
      positivity⟩

/-- For equal opposite-ray coefficients, the Lorentz product is a polynomial
in that coefficient, even though the points themselves diverge. -/
private theorem sectionPoint_pairing {n : ℕ} (l k m : Ambient n)
    (hl : 0 < l.2) (hk : 0 < k.2) (hm : 0 < m.2) (hll : B l l = 0)
    (hkk : B k k = 0) (hmm : B m m = 0) (hlk : B l k = -2) (hlm : B l m = -2)
    {t : ℝ} (ht : 0 < t) :
    -B (sectionPoint l k hl hk hll hkk hlk ht).val
       (sectionPoint l m hl hm hll hmm hlm ht).val = 1 - t ^ 2 * B k m := by
  have hkl := (lorentz_comm k l).trans hlk
  simp only [sectionPoint, lorentz_add_left, lorentz_add_right, lorentz_smul_left,
    lorentz_smul_right, hll, hlm, hkl]
  field_simp
  ring

theorem sections : sectionsType := by
  intro S g C hS hg hC W V hW hV _ l hlW hlV hl hll
  obtain ⟨k, hkW, hk, hkk, hlk⟩ := opposite_null hW hlW hl hll
  obtain ⟨m, hmV, hm, hmm, hlm⟩ := opposite_null hV hlV hl hll
  have close : ∀ ε : ℝ, 0 < ε → ∃ p : Hyperboloid 2, p.val ∈ W ∧
      ∃ q : Hyperboloid 2, q.val ∈ V ∧ lengthDistance g p q < ε := by
    intro ε hε
    let f : ℝ → ℝ := fun t => 1 - t ^ 2 * B k m
    have hf : Continuous f := by unfold f; fun_prop
    have hf₀ : f 0 = 1 := by simp [f]
    have hcosh : 1 < Real.cosh ε := Real.one_lt_cosh.mpr hε.ne'
    have hnear : {t | f t ∈ Ioo 0 (Real.cosh ε)} ∈ 𝓝 (0 : ℝ) :=
      hf.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by simpa only [hf₀] using zero_lt_one) (by simpa only [hf₀] using hcosh))
    obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
    obtain ⟨t, ht, htb⟩ := exists_between hb
    have hft := hab (show t ∈ Ioo a b from ⟨ha.trans ht, htb⟩)
    let p := sectionPoint l k hl hk hll hkk hlk ht
    let q := sectionPoint l m hl hm hll hmm hlm ht
    refine ⟨p, W.add_mem (W.smul_mem _ hlW) (W.smul_mem _ hkW),
      q, V.add_mem (V.smul_mem _ hlV) (V.smul_mem _ hmV), ?_⟩
    have hpair : -lorentz p.val q.val = f t :=
      sectionPoint_pairing l k m hl hk hm hll hkk hmm hlk hlm ht
    rw [LorentzDistance.distance_eq hS hg hC, hpair, ← Real.arcosh_cosh hε.le]
    exact (Real.arcosh_lt_arcosh hft.1 (lt_trans zero_lt_one hcosh)).mpr hft.2
  refine ⟨close, ?_⟩
  let D := {d : ℝ | ∃ p : Hyperboloid 2, p.val ∈ W ∧
    ∃ q : Hyperboloid 2, q.val ∈ V ∧ d = lengthDistance g p q}
  change sInf D = 0
  let : ConnectedSpace (Hyperboloid 2) := (HyperboloidModel.topology 2 1 zero_lt_one).1
  have hnonneg : ∀ d ∈ D, 0 ≤ d := by
    rintro d ⟨p, _, q, _, rfl⟩
    exact CompleteExponentialMinimizers.lengthDistance_nonneg g p q
  have hbdd : BddBelow D := ⟨0, hnonneg⟩
  obtain ⟨p, hp, q, hq, _⟩ := close 1 zero_lt_one
  refine le_antisymm ?_ (le_csInf ⟨lengthDistance g p q, p, hp, q, hq, rfl⟩ hnonneg)
  by_contra! hpos
  obtain ⟨p', hp', q', hq', hsmall⟩ := close (sInf D) hpos
  exact (not_lt_of_ge (csInf_le hbdd ⟨p', hp', q', hq', rfl⟩)) hsmall

theorem geodesics : geodesicsType := by
  intro S g C hS hg hC L M hL hM hne k hk hkL hkM
  obtain ⟨W, hW, rfl⟩ := (LorentzDistance.geodesicLine_iff hS hg hC L).mp hL
  obtain ⟨V, hV, rfl⟩ := (LorentzDistance.geodesicLine_iff hS hg hC M).mp hM
  have hWne : W ≠ V := fun he => hne (by rw [he])
  have h1 := (Klein.idealEndpoints W hW).subset ⟨hkL, hk⟩
  have h2 := (Klein.idealEndpoints V hV).subset ⟨hkM, hk⟩
  exact sections hS hg hC W V hW hV hWne ((KleinSpecs.spatialCoordinates 2).symm k, 1)
    h1.1 h2.1 zero_lt_one h1.2

end JointGeometry.AsymptoticDistance
