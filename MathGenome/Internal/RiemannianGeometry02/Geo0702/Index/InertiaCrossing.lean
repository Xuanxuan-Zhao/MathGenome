import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.InertiaCrossing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.FiniteInertia
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt

namespace Geo0702.Index.InertiaCrossing

open Filter Set
open scoped Topology BigOperators
open Specs.Geo0702.Index.FormIndex (index radical)
open Specs.Geo0702.Index.FiniteInertia (orthogonalSum)
open Module (finrank)
open Geo0702.Index.FiniteInertia (attainment congruence orthogonalSum_add)

open private index_eq_sigNeg radical_eq from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.FiniteInertia

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (NeZero.ne _)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {T : Type*}

omit [FiniteDimensional ℝ V] in
private theorem mem_radical {B : LinearMap.BilinForm ℝ V} {x : V} :
    x ∈ radical B ↔ ∀ y, B x y = 0 := by
  change B x = 0 ↔ _
  exact ⟨fun h y => by rw [h]; rfl, fun h => LinearMap.ext h⟩

private theorem index_ge_of_negative (B : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V)
    (h : ∀ x ∈ U, x ≠ 0 → B x x < 0) :
    (finrank ℝ U : ℕ∞) ≤ index B := by
  let W : {W : Submodule ℝ V // FiniteDimensional ℝ W ∧
      ∀ x ∈ W, x ≠ 0 → B x x < 0} := ⟨U, inferInstance, h⟩
  exact le_iSup (fun W => (finrank ℝ W.val : ℕ∞)) W

/-- Pointwise convergence of the bilinear evaluations preserves strict definiteness eventually.
The compact sphere makes the estimate uniform over directions. -/
private theorem eventually_negative {l : Filter T} {A : T → LinearMap.BilinForm ℝ V}
    {B : LinearMap.BilinForm ℝ V}
    (h : ∀ x y, Tendsto (fun t => A t x y) l (𝓝 (B x y)))
    (hB : ∀ x ≠ 0, B x x < 0) :
    ∀ᶠ t in l, ∀ x ≠ 0, A t x x < 0 := by
  classical
  let ι := Fin (finrank ℝ V)
  let b : Module.Basis ι ℝ V := Module.finBasis ℝ V
  let score (c : ι → ι → ℝ) (z : ι → ℝ) := ∑ i, ∑ j, z i * z j * c i j
  have eval (C : LinearMap.BilinForm ℝ V) (x : V) :
      score (fun i j => C (b i) (b j)) (b.equivFun x) = C x x := by
    calc
      _ = C (∑ i, b.equivFun x i • b i) (∑ j, b.equivFun x j • b j) := by
        simp only [score, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
      _ = C x x := by rw [b.sum_equivFun]
  have hc : Continuous (fun p : (ι → ℝ) × (ι → ι → ℝ) => score p.2 p.1) := by
    unfold score
    fun_prop
  have ht : Tendsto (fun t i j => A t (b i) (b j)) l (𝓝 (fun i j => B (b i) (b j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h (b i) (b j)
  let S : Set (ι → ℝ) := Metric.sphere 0 1
  let G : Set ((ι → ℝ) × T) := {p | score (fun i j => A p.2 (b i) (b j)) p.1 < 0}
  have hG : G ∈ (𝓝ˢ S) ×ˢ l := by
    refine (isCompact_sphere (0 : ι → ℝ) 1).mem_nhdsSet_prod_of_forall fun z hz => ?_
    have hz0 : z ≠ 0 := by
      intro he
      simp [he] at hz
    have hsign : score (fun i j => B (b i) (b j)) z < 0 := by
      rw [← b.equivFun.apply_symm_apply z, eval]
      exact hB _ (fun he => hz0 (by rw [← b.equivFun.apply_symm_apply z, he, map_zero]))
    have hp := (hc.continuousAt (x := (z, fun i j => B (b i) (b j)))).tendsto.comp
      (by rw [nhds_prod_eq]; exact tendsto_id.prodMap ht)
    exact hp.eventually (gt_mem_nhds hsign)
  obtain ⟨U, hU, J, hJ, hsub⟩ := Filter.mem_prod_iff.mp hG
  obtain ⟨O, _, hSO, hOU⟩ := mem_nhdsSet_iff_exists.mp hU
  filter_upwards [hJ] with t ht'
  intro x hx
  let z := b.equivFun x
  have hz0 : z ≠ 0 := fun he => hx (b.equivFun.injective (by simpa [z] using he))
  let c := ‖z‖⁻¹
  have hcpos : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hz0)
  have hsph : c • z ∈ S := by
    simpa [S, dist_zero_right, c] using (norm_smul_inv_norm (𝕜 := ℝ) hz0)
  have hval : score (fun i j => A t (b i) (b j)) (c • z) < 0 :=
    @hsub (c • z, t) ⟨hOU (hSO hsph), ht'⟩
  change score (fun i j => A t (b i) (b j)) (c • b.equivFun x) < 0 at hval
  rw [← map_smul, eval, LinearMap.map_smul₂, LinearMap.map_smulₛₗ] at hval
  change c * (c * A t x x) < 0 at hval
  exact neg_of_mul_neg_right (neg_of_mul_neg_right hval hcpos.le) hcpos.le

private theorem eventually_index_ge {l : Filter T} {A : T → LinearMap.BilinForm ℝ V}
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (h : ∀ x y, Tendsto (fun t => A t x y) l (𝓝 (B x y))) :
    ∀ᶠ t in l, index B ≤ index (A t) := by
  obtain ⟨U, hU, hi⟩ := attainment B (LinearMap.BilinForm.isSymm_iff.mp hB)
  have hh := eventually_negative
    (A := fun t => (A t).compl₁₂ U.subtype U.subtype)
    (B := B.compl₁₂ U.subtype U.subtype)
    (fun x y => h x y)
    (fun x hx => hU x x.property (fun he => hx (Subtype.ext he)))
  filter_upwards [hh] with t ht
  rw [hi]
  exact index_ge_of_negative (A t) U fun x hx hn =>
    ht ⟨x, hx⟩ (fun he => hn (congrArg Subtype.val he))

private theorem inertia_sum (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) :
    sigNeg (-B).toQuadraticMap + sigNeg B.toQuadraticMap +
      finrank ℝ (radical B) = finrank ℝ V := by
  rw [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg, ← radical_eq B (LinearMap.BilinForm.isSymm_iff.mp hB)]
  exact QuadraticForm.sigPos_add_sigNeg_add_radical

private theorem eventually_inertia {l : Filter T} {A : T → LinearMap.BilinForm ℝ V}
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hker : radical B = ⊥)
    (hs : ∀ᶠ t in l, (A t).IsSymm)
    (h : ∀ x y, Tendsto (fun t => A t x y) l (𝓝 (B x y))) :
    ∀ᶠ t in l, radical (A t) = ⊥ ∧ index (A t) = index B := by
  have hneg : (-B).IsSymm := ⟨fun x y => congrArg Neg.neg (hB.eq x y)⟩
  filter_upwards [hs, eventually_index_ge hB h,
    eventually_index_ge (A := fun t => -A t) hneg (fun x y => (h x y).neg)] with t ht hn hp
  have sa := inertia_sum (A t) ht
  have sb := inertia_sum B hB
  rw [hker, finrank_bot, add_zero] at sb
  rw [index_eq_sigNeg, index_eq_sigNeg, ENat.natCast_le_natCast] at hn hp
  have hr : finrank ℝ (radical (A t)) = 0 := by omega
  refine ⟨Submodule.finrank_eq_zero.mp hr, ?_⟩
  rw [index_eq_sigNeg, index_eq_sigNeg]
  exact congrArg (fun n : ℕ => (n : ℕ∞)) (by omega)


private theorem index_of_negative (B : LinearMap.BilinForm ℝ V)
    (h : ∀ x ≠ 0, B x x < 0) : index B = (finrank ℝ V : ℕ∞) := by
  apply le_antisymm
  · rw [index_eq_sigNeg]
    exact ENat.natCast_le_natCast.mpr (sigPos_le_finrank (-B.toQuadraticMap))
  · simpa using index_ge_of_negative B ⊤ (fun x _ => h x)

private theorem index_of_nonnegative (B : LinearMap.BilinForm ℝ V) (hB : LinearMap.IsSymm B)
    (h : ∀ x, 0 ≤ B x x) : index B = 0 := by
  obtain ⟨U, hU, hi⟩ := attainment B hB
  have : U = ⊥ := by
    refine le_bot_iff.mp fun x hx => (Submodule.mem_bot ℝ).mpr ?_
    by_contra hn
    exact (not_lt_of_ge (h x)) (hU x hx hn)
  rw [hi, this, finrank_bot, Nat.cast_zero]

omit [FiniteDimensional ℝ V] in
private theorem radical_of_strict (B : LinearMap.BilinForm ℝ V)
    (h : ∀ x ≠ 0, B x x ≠ 0) : radical B = ⊥ := by
  refine le_bot_iff.mp fun x hx => (Submodule.mem_bot ℝ).mpr ?_
  by_contra hn
  exact h x hn (mem_radical.mp hx x)

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

omit [FiniteDimensional ℝ V] in
private theorem radical_orthogonalSum (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W)
    (hB : radical B = ⊥) (hC : radical C = ⊥) : radical (orthogonalSum B C) = ⊥ := by
  refine le_bot_iff.mp fun x hx => (Submodule.mem_bot ℝ).mpr ?_
  have hu : x.1 ∈ radical B := mem_radical.mpr fun y => by
    have hh := mem_radical.mp hx (y, 0)
    change B x.1 y + C x.2 0 = 0 at hh
    simpa using hh
  have hv : x.2 ∈ radical C := mem_radical.mpr fun y => by
    have hh := mem_radical.mp hx (0, y)
    change B x.1 0 + C x.2 y = 0 at hh
    simpa using hh
  exact Prod.ext ((Submodule.mem_bot ℝ).mp (hB ▸ hu)) ((Submodule.mem_bot ℝ).mp (hC ▸ hv))

omit [FiniteDimensional ℝ V] in
private theorem radical_eq_bot_of_pullback (B : LinearMap.BilinForm ℝ V) (e : W ≃ₗ[ℝ] V)
    (h : radical (B.compl₁₂ e.toLinearMap e.toLinearMap) = ⊥) : radical B = ⊥ := by
  refine le_bot_iff.mp fun x hx => (Submodule.mem_bot ℝ).mpr ?_
  have hh : e.symm x ∈ radical (B.compl₁₂ e.toLinearMap e.toLinearMap) :=
    mem_radical.mpr fun y => by
      change B (e (e.symm x)) (e y) = 0
      rw [e.apply_symm_apply]
      exact mem_radical.mp hx (e y)
  rw [h] at hh
  exact e.symm.injective (((Submodule.mem_bot ℝ).mp hh).trans e.symm.map_zero.symm)

omit [FiniteDimensional ℝ V] in
private theorem radical_restrict_complement (B : LinearMap.BilinForm ℝ V)
    (hB : LinearMap.IsSymm B) {U : Submodule ℝ V} (hU : IsCompl U (radical B)) :
    radical (B.restrict U) = ⊥ := by
  refine le_bot_iff.mp fun x hx => (Submodule.mem_bot ℝ).mpr ?_
  have hx' : (x : V) ∈ radical B := mem_radical.mpr fun y => by
    let e := U.prodEquivOfIsCompl (radical B) hU
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective y
    change B x ((u : V) + (v : V)) = 0
    have hz : B (x : V) (v : V) = 0 :=
      (LinearMap.BilinForm.isSymm_iff.mpr hB).eq x v |>.trans (mem_radical.mp v.property x)
    rw [map_add, hz, add_zero]
    exact mem_radical.mp hx u
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp (hU.disjoint.le_bot ⟨x.property, hx'⟩))


omit [FiniteDimensional ℝ V] in
/-- Normalizing the radical coordinates by the square root of the distance
to the crossing leaves a block diagonal limit. -/
private theorem rescaled_tendsto (Q : ℝ → LinearMap.BilinForm ℝ V)
    (D : LinearMap.BilinForm ℝ V) (s : Set ℝ) (t₀ : ℝ)
    (hs : (Q t₀).IsSymm)
    (hd : ∀ x y, HasDerivWithinAt (fun t => Q t x y) (D x y) s t₀)
    (U : Submodule ℝ V) (c : ℝ) (hc : c * c = 1)
    (l : Filter ℝ) (hl : l ≤ 𝓝[s \ {t₀}] t₀) (hside : ∀ᶠ t in l, 0 < c * (t - t₀)) :
    let K := radical (Q t₀)
    let r := fun t => Real.sqrt (c * (t - t₀))
    ∀ x y : U × K,
      Tendsto (fun t => Q t ((x.1 : V) + (r t)⁻¹ • (x.2 : V))
                            ((y.1 : V) + (r t)⁻¹ • (y.2 : V))) l
        (𝓝 (Q t₀ x.1 y.1 + c * D x.2 y.2)) := by
  dsimp only
  intro x y
  let r := fun t => Real.sqrt (c * (t - t₀))
  have hrad (v : radical (Q t₀)) (w : V) : Q t₀ v w = 0 := mem_radical.mp v.property w
  have ht₀ : Tendsto (fun t : ℝ => t) l (𝓝 t₀) := tendsto_id'.mpr (hl.trans nhdsWithin_le_nhds)
  have hr : Tendsto r l (𝓝 0) := by
    have ht := (ht₀.sub_const t₀).const_mul c
    simpa [r, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hsl (a b : V) :
      Tendsto (slope (fun t => Q t a b) t₀) l (𝓝 (D a b)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hd a b)).mono_left hl
  have hu : Tendsto (fun t => Q t x.1 y.1) l (𝓝 (Q t₀ x.1 y.1)) :=
    (hd x.1 y.1).continuousWithinAt.mono_left
      (hl.trans (nhdsWithin_mono _ sdiff_subset))
  have hz₁ : Q t₀ x.1 y.2 = 0 := (hs.eq _ _).trans (hrad y.2 x.1)
  have hz₂ : Q t₀ x.2 y.1 = 0 := hrad x.2 y.1
  have hz₃ : Q t₀ x.2 y.2 = 0 := hrad x.2 y.2
  have hcross (a b : V) (hz : Q t₀ a b = 0) :
      Tendsto (fun t => (r t)⁻¹ * Q t a b) l (𝓝 0) := by
    have h := (hr.const_mul c).mul (hsl a b)
    have hh : Tendsto (fun t => (c * r t) * slope (fun v => Q v a b) t₀ t) l (𝓝 0) := by
      simpa using h
    apply hh.congr'
    filter_upwards [hside] with t ht
    have hp : 0 < r t := Real.sqrt_pos.mpr ht
    have hsq : r t * r t = c * (t - t₀) := Real.mul_self_sqrt ht.le
    have hdiff : t - t₀ = c * (r t * r t) := by rw [hsq, ← mul_assoc, hc, one_mul]
    rw [slope_def_field, hz, sub_zero, hdiff]
    have hc₀ : c ≠ 0 := by intro he; simp [he] at hc
    field_simp [ne_of_gt hp, hc₀]
  have hk : Tendsto (fun t => (r t)⁻¹ * ((r t)⁻¹ * Q t x.2 y.2)) l
      (𝓝 (c * D x.2 y.2)) := by
    apply ((hsl x.2 y.2).const_mul c).congr'
    filter_upwards [hside] with t ht
    have hp : 0 < r t := Real.sqrt_pos.mpr ht
    have hsq : r t * r t = c * (t - t₀) := Real.mul_self_sqrt ht.le
    have hdiff : t - t₀ = c * (r t * r t) := by rw [hsq, ← mul_assoc, hc, one_mul]
    rw [slope_def_field, hz₃, sub_zero, hdiff]
    have hc₀ : c ≠ 0 := by intro he; simp [he] at hc
    field_simp [ne_of_gt hp, hc₀]
  have htotal := (hu.add (hcross x.2 y.1 hz₂)).add ((hcross x.1 y.2 hz₁).add hk)
  simpa [r, LinearMap.map_add₂, map_add, LinearMap.map_smul₂, map_smul, smul_eq_mul, mul_add]
    using htotal


private theorem crossing_side (Q : ℝ → LinearMap.BilinForm ℝ V)
    (D : LinearMap.BilinForm ℝ V) (s : Set ℝ) (t₀ : ℝ) (ht₀ : t₀ ∈ s)
    (hs : ∀ t ∈ s, LinearMap.BilinForm.IsSymm (Q t))
    (hD : LinearMap.BilinForm.IsSymm D)
    (hd : ∀ x y, HasDerivWithinAt (fun t => Q t x y) (D x y) s t₀)
    (hneg : ∀ x ∈ radical (Q t₀), x ≠ 0 → D x x < 0)
    (c : ℝ) (hc : c = -1 ∨ c = 1) :
    ∀ᶠ t in 𝓝[s ∩ {t | 0 < c * (t - t₀)}] t₀,
      radical (Q t) = ⊥ ∧
      index (Q t) = index (Q t₀) + if c = 1 then (finrank ℝ (radical (Q t₀)) : ℕ∞) else 0 := by
  let B := Q t₀
  let K := radical B
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl K
  let e := U.prodEquivOfIsCompl K hU.symm
  let E := B.restrict U
  let F := D.restrict K
  let G := orthogonalSum E (c • F)
  have hE : E.IsSymm := (hs t₀ ht₀).restrict U
  have hF : F.IsSymm := hD.restrict K
  have hF' : (c • F).IsSymm := hF.smul c
  have hG : G.IsSymm := ⟨fun x y => congrArg₂ (· + ·) (hE.eq x.1 y.1) (hF'.eq x.2 y.2)⟩
  have hk (v : K) (w : V) : B v w = 0 := mem_radical.mp v.property w
  have hFn (x : K) (hx : x ≠ 0) : F x x < 0 :=
    hneg x x.property (fun he => hx (Subtype.ext he))
  have hiF : index (c • F) = if c = 1 then (finrank ℝ K : ℕ∞) else 0 := by
    rcases hc with hc | hc
    · subst c
      simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      exact index_of_nonnegative _ (LinearMap.BilinForm.isSymm_iff.mp hF') (fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · simpa using (neg_nonneg.mpr (hFn x hx).le))
    · subst c
      simpa using index_of_negative F hFn
  have hkF : radical (c • F) = ⊥ := by
    refine radical_of_strict _ fun x hx => ?_
    change c * F x x ≠ 0
    exact mul_ne_zero (by rcases hc with h | h <;> rw [h] <;> norm_num) (ne_of_lt (hFn x hx))
  have hkE : radical E = ⊥ :=
    radical_restrict_complement B (LinearMap.BilinForm.isSymm_iff.mp (hs t₀ ht₀)) hU.symm
  have hE0 : index E = index B := by
    have hZ : (0 : LinearMap.BilinForm ℝ K).IsSymm := ⟨fun _ _ => rfl⟩
    have hsum : (orthogonalSum E 0 : LinearMap.BilinForm ℝ (U × K)).IsSymm :=
      ⟨fun x y => congrArg₂ (· + ·) (hE.eq x.1 y.1) (hZ.eq x.2 y.2)⟩
    have hcon := (congruence (orthogonalSum E 0) B e
      (LinearMap.BilinForm.isSymm_iff.mp hsum)
      (LinearMap.BilinForm.isSymm_iff.mp (hs t₀ ht₀)) (fun x y => by
        change B ((x.1 : V) + (x.2 : V)) ((y.1 : V) + (y.2 : V)) = B x.1 y.1 + 0
        have hh : B (x.1 : V) (y.2 : V) = 0 := (hs t₀ ht₀).eq _ _ |>.trans (hk y.2 x.1)
        simp only [map_add, LinearMap.add_apply, hk, hh, add_zero])).1
    have hz : index (0 : LinearMap.BilinForm ℝ K) = 0 :=
      index_of_nonnegative _ (LinearMap.BilinForm.isSymm_iff.mp hZ) (by simp)
    rw [(orthogonalSum_add E 0 (LinearMap.BilinForm.isSymm_iff.mp hE)
      (LinearMap.BilinForm.isSymm_iff.mp hZ)).1, hz, add_zero] at hcon
    exact hcon
  let S := s ∩ {t | 0 < c * (t - t₀)}
  let l := 𝓝[S] t₀
  have hside : ∀ᶠ t in l, t ∈ S := eventually_mem_nhdsWithin
  have hl : l ≤ 𝓝[s \ {t₀}] t₀ := by
    apply nhdsWithin_mono
    intro t ht
    refine ⟨ht.1, ?_⟩
    rintro (rfl : t = t₀)
    simpa [S] using ht.2
  let r := fun t => Real.sqrt (c * (t - t₀))
  let f (t : ℝ) : U × K →ₗ[ℝ] V :=
    e.toLinearMap.comp ((LinearMap.id : U →ₗ[ℝ] U).prodMap ((r t)⁻¹ • LinearMap.id))
  let A (t : ℝ) := (Q t).compl₁₂ (f t) (f t)
  have hA : ∀ᶠ t in l, LinearMap.BilinForm.IsSymm (A t) := by
    filter_upwards [hside] with t ht
    exact ⟨fun x y => (hs t ht.1).eq (f t x) (f t y)⟩
  have heval (t : ℝ) (x : U × K) : f t x = (x.1 : V) + (r t)⁻¹ • (x.2 : V) := rfl
  have hlim (x y : U × K) : Tendsto (fun t => A t x y) l (𝓝 (G x y)) := by
    have hcc : c * c = 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
    change Tendsto (fun t => Q t (f t x) (f t y)) l (𝓝 (B x.1 y.1 + c * D x.2 y.2))
    simpa only [heval] using rescaled_tendsto Q D s t₀ (hs t₀ ht₀) hd U c hcc l hl
      (hside.mono fun _ ht => ht.2) x y
  filter_upwards [hside, eventually_inertia hG (radical_orthogonalSum E _ hkE hkF) hA hlim]
    with t ht hnear
  have hr : 0 < r t := Real.sqrt_pos.mpr ht.2
  let et := ((LinearEquiv.refl ℝ U).prodCongr
    (LinearEquiv.smulOfNeZero ℝ K (r t)⁻¹ (inv_ne_zero (ne_of_gt hr)))).trans e
  have heq : et.toLinearMap = f t := by ext p <;> rfl
  have hj := (congruence (A t) (Q t) et
    (LinearMap.BilinForm.isSymm_iff.mp ⟨fun x y => (hs t ht.1).eq (f t x) (f t y)⟩)
    (LinearMap.BilinForm.isSymm_iff.mp (hs t ht.1)) (fun x y => by
      change Q t (et.toLinearMap x) (et.toLinearMap y) = Q t (f t x) (f t y)
      rw [heq])).1
  refine ⟨radical_eq_bot_of_pullback (Q t) et (by rw [heq]; exact hnear.1), ?_⟩
  rw [← hj, hnear.2, show G = orthogonalSum E (c • F) from rfl,
    (orthogonalSum_add E (c • F) (LinearMap.BilinForm.isSymm_iff.mp hE)
      (LinearMap.BilinForm.isSymm_iff.mp hF')).1, hE0, hiF]

/-- Nonsingularity and the index jump at a crossing with negative-definite
derivative on the radical. -/
theorem crossing : Specs.Geo0702.Index.InertiaCrossing.CrossingType := by
  intro V _ _ _ Q D s t₀ ht₀ hs _ hd hn
  have hsym (t : ℝ) (ht : t ∈ s) : LinearMap.BilinForm.IsSymm (Q t) :=
    ⟨fun x y => (hs t ht).eq x y⟩
  let D' : LinearMap.BilinForm ℝ V := (2 : ℝ)⁻¹ • (D + D.flip)
  have hD' : LinearMap.BilinForm.IsSymm D' := ⟨fun x y => by
    change (2 : ℝ)⁻¹ * (D x y + D y x) = (2 : ℝ)⁻¹ * (D y x + D x y)
    rw [add_comm (D x y)]⟩
  have hd' (x y : V) : HasDerivWithinAt (fun t => Q t x y) (D' x y) s t₀ := by
    have h := HasDerivWithinAt.const_mul (2 : ℝ)⁻¹ ((hd x y).add (hd y x))
    exact h.congr_of_mem (fun t ht => by
      change Q t x y = (2 : ℝ)⁻¹ * (Q t x y + Q t y x)
      rw [(hsym t ht).eq y x]
      ring) ht₀
  have hn' (x : V) (hx : x ∈ radical (Q t₀)) (hne : x ≠ 0) : D' x x < 0 := by
    change (2 : ℝ)⁻¹ * (D x x + D x x) < 0
    linarith [hn x hx hne]
  have hL := eventually_nhdsWithin_iff.mp
    (crossing_side Q D' s t₀ ht₀ hsym hD' hd' hn' (-1) (Or.inl rfl))
  have hR := eventually_nhdsWithin_iff.mp
    (crossing_side Q D' s t₀ ht₀ hsym hD' hd' hn' 1 (Or.inr rfl))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hL, hR] with t hL hR ht
  have hleft (h : t < t₀) : radical (Q t) = ⊥ ∧ index (Q t) = index (Q t₀) := by
    have hh := hL ⟨ht, by change 0 < (-1 : ℝ) * (t - t₀); linarith⟩
    simpa [show (-1 : ℝ) ≠ 1 by norm_num] using hh
  have hright (h : t₀ < t) : radical (Q t) = ⊥ ∧
      index (Q t) = index (Q t₀) + (finrank ℝ (radical (Q t₀)) : ℕ∞) := by
    have hh := hR ⟨ht, by change 0 < (1 : ℝ) * (t - t₀); linarith⟩
    simpa using hh
  exact ⟨fun h => (lt_or_gt_of_ne h).elim (fun h => (hleft h).1) (fun h => (hright h).1),
    fun h => (hleft h).2, fun h => (hright h).2⟩

end Geo0702.Index.InertiaCrossing
