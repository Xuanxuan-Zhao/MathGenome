import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_UpperGeodesics
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_UpperHalfSpace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Complete geodesic lines of the upper half-plane. -/

set_option autoImplicit false

namespace JointGeometry.UpperGeodesics

open P202.HalfSpaceData (HalfSpace)
open P202.HyperboloidData (Ambient spatialDot)
open SpaceFormSpecs (Hyperboloid lorentz)
open P202.Geometry.HyperboloidModel (lorentzBilinear)
open LorentzDistance (IsLorentzPlane)
open Module (finrank)

abbrev vertical := UpperGeodesicsSpecs.vertical
abbrev semicircle := UpperGeodesicsSpecs.semicircle

private theorem ambient_finrank : finrank ℝ (Ambient 2) = 3 := by
  change finrank ℝ ((Fin 2 → ℝ) × ℝ) = 3
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]

private theorem span_finrank {p w : Ambient 2}
    (hp : lorentz p p = -1) (hpw : lorentz p w = 0) (hw : lorentz w w = 1) :
    finrank ℝ (Submodule.span ℝ ({p, w} : Set (Ambient 2))) = 2 := by
  let v : Fin 2 → Ambient 2 := ![p, w]
  have hv : LinearIndependent ℝ v := by
    apply linearIndependent_fin2.mpr
    change w ≠ 0 ∧ ∀ a : ℝ, a • w ≠ p
    constructor
    · intro h
      change lorentzBilinear w w = 1 at hw
      rw [h, map_zero] at hw
      norm_num at hw
    · intro a h
      have he := congrArg (lorentzBilinear p) h
      change lorentzBilinear p p = -1 at hp
      change lorentzBilinear p w = 0 at hpw
      rw [map_smul, hpw, hp, smul_zero] at he
      norm_num at he
  have hr : Set.range v = {p, w} := by
    ext x
    simp [v, eq_comm, or_comm]
  rw [← hr, finrank_span_eq_card hv, Fintype.card_fin]

private theorem ker_finrank {f : Ambient 2 →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    finrank ℝ (LinearMap.ker f) = 2 := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  rw [ambient_finrank] at h
  omega

/-- Every Lorentz two-plane in the three-dimensional ambient space has
a nonzero linear equation. -/
private theorem exists_plane_equation (W : Submodule ℝ (Ambient 2)) (hW : IsLorentzPlane W) :
    ∃ f : Ambient 2 →ₗ[ℝ] ℝ, f ≠ 0 ∧ W = LinearMap.ker f := by
  obtain ⟨p, w, hp, hpw, hw, rfl⟩ := hW
  let W := Submodule.span ℝ ({p, w} : Set (Ambient 2))
  have hdim : finrank ℝ W = 2 := span_finrank hp hpw hw
  have hproper : W < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    rw [h, finrank_top, ambient_finrank] at hdim
    omega
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hproper inferInstance
  refine ⟨f, hf, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · intro x hx
    have hy := Submodule.mem_map_of_mem hx (f := f)
    rwa [hmap, Submodule.mem_bot, ← LinearMap.mem_ker] at hy
  · rw [hdim, ker_finrank hf]

/-- Two distinct points on the upper sheet in a plane determine its
timelike and spacelike directions. -/
private theorem ker_isLorentzPlane {f : Ambient 2 →ₗ[ℝ] ℝ} (hf : f ≠ 0)
    {p q : Hyperboloid 2} (hp : f p.val = 0) (hq : f q.val = 0) (hpq : q ≠ p) :
    IsLorentzPlane (LinearMap.ker f) := by
  obtain ⟨hr, w, ⟨hpw, hw, hqform⟩, _⟩ := LorentzDistance.radial_direction p q hpq
  have hpp : lorentz p.val p.val = -1 := by
    simpa only [lorentz, one_pow] using p.property.1
  have hwker : f w = 0 := by
    rw [hqform, map_add, map_smul, map_smul, hp, smul_zero, zero_add,
      smul_eq_mul, mul_eq_zero] at hq
    exact hq.resolve_left (ne_of_gt (Real.sinh_pos_iff.mpr hr))
  refine ⟨p.val, w, hpp, hpw, hw, Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · rw [Submodule.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hp
    · rw [Set.mem_singleton_iff] at hx
      exact hx ▸ hwker
  · rw [ker_finrank hf, span_finrank hpp hpw hw]

private def planeForm (l m k : ℝ) : Ambient 2 →ₗ[ℝ] ℝ where
  toFun x := l * x.2 + m * x.1 0 + k * x.1 1
  map_add' x y := by
    change l * (x.2 + y.2) + m * (x.1 0 + y.1 0) + k * (x.1 1 + y.1 1) = _
    ring
  map_smul' a x := by
    change l * (a * x.2) + m * (a * x.1 0) + k * (a * x.1 1) =
      a * (l * x.2 + m * x.1 0 + k * x.1 1)
    ring

private theorem planeForm_apply (l m k : ℝ) (x : Ambient 2) :
    planeForm l m k x = l * x.2 + m * x.1 0 + k * x.1 1 := rfl

private theorem exists_planeForm (f : Ambient 2 →ₗ[ℝ] ℝ) :
    ∃ l m k : ℝ, f = planeForm l m k := by
  let time : Ambient 2 := (0, 1)
  let first : Ambient 2 := (![1, 0], 0)
  let last : Ambient 2 := (![0, 1], 0)
  refine ⟨f time, f first, f last, ?_⟩
  apply LinearMap.ext
  intro x
  have hx : x = x.2 • time + x.1 0 • first + x.1 1 • last := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [time, first, last]
    · simp [time, first, last]
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, planeForm_apply]
  ring

/-- The pullback of the plane equation after multiplying by the positive height factor. -/
private theorem planeForm_forward (q : HalfSpace 1) (l m k : ℝ) :
    planeForm l m k (UpperHalfSpace.forward q.val) = 0 ↔
      (l - k) * (q.val.1 0 ^ 2 + q.val.2 ^ 2) + 2 * m * q.val.1 0 + l + k = 0 := by
  have hv : q.val.2 ≠ 0 := ne_of_gt q.property
  have hlast : (1 : Fin (1 + 1)) = Fin.last 1 := rfl
  have hfirst : (0 : Fin (1 + 1)) = (0 : Fin 1).castSucc := rfl
  simp only [planeForm_apply, UpperHalfSpaceSpecs.forward, hfirst, hlast,
    Fin.snoc_castSucc, Fin.snoc_last, spatialDot, Fin.sum_univ_one]
  have ht : (2 : ℝ) * q.val.2 ≠ 0 := mul_ne_zero (by norm_num) hv
  rw [← mul_left_inj' ht, zero_mul]
  field_simp
  ring_nf

private theorem complete_square {l m k : ℝ} (h : l - k ≠ 0) (u v : ℝ) :
    (l - k) * (u ^ 2 + v ^ 2) + 2 * m * u + l + k =
      (l - k) * ((u - (-m / (l - k))) ^ 2 + v ^ 2 -
        ((-m / (l - k)) ^ 2 - (l + k) / (l - k))) := by
  field_simp
  ring

private theorem classify_equation {l m k : ℝ} (hf : planeForm l m k ≠ 0)
    (L : Set (HalfSpace 1)) (hne : L.Nonempty)
    (hL : ∀ q : HalfSpace 1, q ∈ L ↔ planeForm l m k (UpperHalfSpace.forward q.val) = 0) :
    (∃ a : ℝ, L = vertical a) ∨ (∃ a r : ℝ, 0 < r ∧ L = semicircle a r) := by
  obtain ⟨q₀, hq₀⟩ := hne
  have hzero := (planeForm_forward q₀ l m k).mp ((hL q₀).mp hq₀)
  by_cases h : l - k = 0
  · have hm : m ≠ 0 := by
      intro hm
      simp only [h, zero_mul, hm, mul_zero, zero_add] at hzero
      have hl : l = 0 := by linarith
      have hk : k = 0 := by linarith
      apply hf
      apply LinearMap.ext
      intro q
      simp [planeForm_apply, hl, hm, hk]
    left
    refine ⟨-(l + k) / (2 * m), ?_⟩
    ext q
    rw [hL, planeForm_forward, h, zero_mul, zero_add]
    change 2 * m * q.val.1 0 + l + k = 0 ↔ q.val.1 0 = -(l + k) / (2 * m)
    rw [eq_div_iff (mul_ne_zero (by norm_num) hm)]
    constructor <;> intro he <;> linarith [mul_comm (2 * m) (q.val.1 0)]
  · let a := -m / (l - k)
    let d := a ^ 2 - (l + k) / (l - k)
    have htest (q : HalfSpace 1) : q ∈ L ↔ (q.val.1 0 - a) ^ 2 + q.val.2 ^ 2 = d := by
      rw [hL, planeForm_forward, complete_square h, mul_eq_zero, or_iff_right h, sub_eq_zero]
    have hpos : 0 < d := by
      rw [← (htest q₀).mp hq₀]
      have hv : 0 < q₀.val.2 := q₀.property
      positivity
    right
    exact ⟨a, Real.sqrt d, Real.sqrt_pos.2 hpos, by
      ext q
      change q ∈ L ↔ _ = (Real.sqrt d) ^ 2
      rw [Real.sq_sqrt hpos.le, htest]⟩

private def point (u v : ℝ) (hv : 0 < v) : HalfSpace 1 :=
  ⟨(fun _ => u, v), hv⟩

/-- The two explicit forms have two distinct upper-sheet zeros. -/
private theorem shape_equation (e : HalfSpace 1 ≃ Hyperboloid 2)
    (he : ∀ q, (e q).val = UpperHalfSpace.forward q.val) (L : Set (HalfSpace 1))
    (hL : (∃ a : ℝ, L = vertical a) ∨ (∃ a r : ℝ, 0 < r ∧ L = semicircle a r)) :
    ∃ f : Ambient 2 →ₗ[ℝ] ℝ, IsLorentzPlane (LinearMap.ker f) ∧
      ∀ q : HalfSpace 1, q ∈ L ↔ f (e q).val = 0 := by
  have build (f : Ambient 2 →ₗ[ℝ] ℝ) (hf : f ≠ 0)
      (h : ∀ q : HalfSpace 1, q ∈ L ↔ f (e q).val = 0)
      (p q : HalfSpace 1) (hp : p ∈ L) (hq : q ∈ L) (hne : q ≠ p) :
      IsLorentzPlane (LinearMap.ker f) :=
    ker_isLorentzPlane hf ((h p).mp hp) ((h q).mp hq) (fun hEq => hne (e.injective hEq))
  rcases hL with ⟨a, rfl⟩ | ⟨a, r, hr, rfl⟩
  · let f := planeForm (-a) 1 (-a)
    have hf : f ≠ 0 := by
      intro hz
      have hh := LinearMap.congr_fun hz (![1, 0], 0)
      norm_num [f, planeForm_apply] at hh
    have h (q : HalfSpace 1) : q ∈ vertical a ↔ f (e q).val = 0 := by
      rw [he, planeForm_forward]
      change q.val.1 0 = a ↔ _
      constructor <;> intro hh <;> linarith
    refine ⟨f, build f hf h (point a 1 (by norm_num)) (point a 2 (by norm_num))
      rfl rfl ?_, h⟩
    intro hh
    have hh' := congrArg (fun q : HalfSpace 1 => q.val.2) hh
    norm_num [point] at hh'
  · let l := (1 + a ^ 2 - r ^ 2) / 2
    let k := (a ^ 2 - r ^ 2 - 1) / 2
    let f := planeForm l (-a) k
    have hf : f ≠ 0 := by
      intro hz
      have hh := LinearMap.congr_fun hz (![0, -1], 1)
      simp [f, planeForm_apply] at hh
      dsimp [l, k] at hh
      linarith
    have h (q : HalfSpace 1) : q ∈ semicircle a r ↔ f (e q).val = 0 := by
      rw [he, planeForm_forward]
      have hlk : l - k = 1 := by dsimp [l, k]; ring
      rw [hlk, one_mul]
      change (q.val.1 0 - a) ^ 2 + q.val.2 ^ 2 = r ^ 2 ↔ _
      dsimp [l, k]
      constructor <;> intro hh <;> linarith only [hh]
    let p := point a r hr
    let q := point (a + 3 * r / 5) (4 * r / 5) (by positivity)
    have hp : p ∈ semicircle a r := by simp [semicircle, UpperGeodesicsSpecs.semicircle, p, point]
    have hq : q ∈ semicircle a r := by
      change (a + 3 * r / 5 - a) ^ 2 + (4 * r / 5) ^ 2 = r ^ 2
      ring
    have hne : q ≠ p := by
      intro hh
      have hh' : 4 * r / 5 = r := congrArg (fun q : HalfSpace 1 => q.val.2) hh
      linarith
    exact ⟨f, build f hf h p q hp hq hne, h⟩

private theorem mem_image_equiv {α β : Type*} (e : α ≃ β) {s : Set α} {x : α} :
    e x ∈ e '' s ↔ x ∈ s := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact e.injective he ▸ hy
  · intro hx
    exact Set.mem_image_of_mem e hx

set_option maxHeartbeats 1000000 in
theorem geodesicLine_image_iff : UpperGeodesicsSpecs.Expected.geodesicLine_image_iffType := by
  intro S g C hS hg hC e he L
  have hsection := LorentzDistance.geodesicLine_iff hS hg hC (e '' L)
  constructor
  · intro hgeod
    have hne : L.Nonempty := by
      obtain ⟨γ, _, hγ⟩ := hgeod
      have hm : (γ 0).1 ∈ e '' L := hγ.symm ▸ Set.mem_range_self (f := fun t => (γ t).1) 0
      obtain ⟨q, hq, _⟩ := hm
      exact ⟨q, hq⟩
    obtain ⟨W, hW, hL⟩ := hsection.mp hgeod
    obtain ⟨f, hf, rfl⟩ := exists_plane_equation W hW
    obtain ⟨l, m, k, rfl⟩ := exists_planeForm f
    have hmem (q : HalfSpace 1) : q ∈ L ↔ (e q).val ∈ LinearMap.ker (planeForm l m k) := by
      change q ∈ L ↔ e q ∈ {p : Hyperboloid 2 | p.val ∈ LinearMap.ker (planeForm l m k)}
      rw [← hL]
      exact (mem_image_equiv e).symm
    exact classify_equation hf L hne (fun q => by simpa only [LinearMap.mem_ker, he] using hmem q)
  · intro hL
    obtain ⟨f, hf, h⟩ := shape_equation e he L hL
    refine hsection.mpr ⟨LinearMap.ker f, hf, ?_⟩
    ext p
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [mem_image_equiv e]
    exact h q

end JointGeometry.UpperGeodesics
