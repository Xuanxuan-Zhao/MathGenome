import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiHalfplane
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

namespace YeChenII

open Set Filter D12Complex HiDiscreteAffineSpec
open scoped Topology

open private disk_cayley pair_forward pair_inverse pair_left pair_right biholo_conjugate
  conjugateMap conjugate_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer
open private fixedPointFree_normalForm_in_chart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiHalfplane
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm)

private abbrev P := Equiv.Perm ℂ
local notation "H" => upperHalfPlane

private def slope (g : P) : ℝ := (g 1 - g 0).re

private theorem slope_of {g : P} {a : ℝ} {b : ℂ}
    (h : ∀ z, g z = (a : ℂ) * z + b) : slope g = a := by
  simp [slope, h]

private theorem affine_formula {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ) :
    ∀ z, g z = (slope g : ℂ) * z + g 0 := by
  obtain ⟨a, b, _, he⟩ := h.affine g hg
  rw [slope_of he, he 0]
  simpa using he

private theorem slope_ne_zero {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ) : slope g ≠ 0 := by
  obtain ⟨a, b, ha, he⟩ := h.affine g hg
  rwa [slope_of he]

@[simp] private theorem slope_one : slope 1 = 1 := by simp [slope]

private theorem slope_mul {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g k : P} (hg : g ∈ Γ) (hk : k ∈ Γ) :
    slope (g * k) = slope g * slope k := by
  apply slope_of (b := (slope g : ℂ) * k 0 + g 0)
  intro z
  change g (k z) = _
  rw [affine_formula h hg, affine_formula h hk, Complex.ofReal_mul]
  ring

private theorem slope_inv {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ) :
    slope g⁻¹ = (slope g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← slope_mul h (Γ.inv_mem hg) hg, inv_mul_cancel, slope_one]

private theorem slope_pow {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ) (n : ℕ) :
    slope (g ^ n) = slope g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, slope_mul h (Γ.pow_mem hg _) hg, ih, pow_succ]

private theorem affine_biholo {U : Set ℂ} {Γ : AffinePermGroup}
    (hU : IsOpen U) (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ) :
    BiholomorphicPair U U g (↑(g⁻¹) : ℂ → ℂ) := by
  have holo (k : P) (hk : k ∈ Γ) : D12Complex.HolomorphicOn U k := by
    refine ⟨hU, fun z _ => ?_⟩
    have he : (k : ℂ → ℂ) = fun w => (slope k : ℂ) * w + k 0 :=
      funext (affine_formula h hk)
    rw [he]
    fun_prop
  exact ⟨holo g hg, holo _ (Γ.inv_mem hg), h.preserves g hg,
    h.preserves _ (Γ.inv_mem hg), fun z _ => g.symm_apply_apply z,
    fun z _ => g.apply_symm_apply z⟩

private theorem exists_halfPlane_chart {U : Set ℂ}
    (hd : DiskSpec.IsDomain U) (hs : IsSimplyConnected U) (hp : U ≠ univ) :
    ∃ C Ci, BiholomorphicPair U H C Ci := by
  obtain ⟨z, hz⟩ := hd.1
  obtain ⟨F, Fi, hF, -⟩ := normalized_riemann_pair U hd hs hp z hz
  exact ⟨_, _, pair_comp hF (pair_symm disk_cayley)⟩

private theorem halfTurn_formula {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ)
    (hs : slope g = -1) : ∀ z, g z = 2 * (g 0 / 2) - z := by
  intro z
  rw [affine_formula h hg, hs]
  push_cast
  ring

private theorem halfTurn_sq {s : P} {p : ℂ} (h : ∀ z, s z = 2 * p - z) :
    s * s = 1 := by
  ext z
  change s (s z) = z
  rw [h, h]
  ring

private theorem interior_halfTurn {U : Set ℂ} {Γ : AffinePermGroup} {C Ci : ℂ → ℂ}
    (hU : IsOpen U) (hC : BiholomorphicPair U H C Ci)
    (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ)
    (hs : slope g = -1) : IsInteriorHalfTurn U g := by
  have hf := halfTurn_formula h hg hs
  obtain ⟨p, hp, hfix⟩ := involution_has_fixedPoint U C Ci hC g
    ⟨_, affine_biholo hU h hg⟩ (by
      intro z _
      exact DFunLike.congr_fun (halfTurn_sq hf) z)
  exact ⟨p, hp, fun z => by rw [hf z]; have he := hf p; rw [hfix] at he; linear_combination -he⟩

private theorem translation_free {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ) (hs : slope g = 1)
    (hne : g ≠ 1) : ¬ ∃ z ∈ U, g z = z := by
  intro ⟨z, _, hz⟩
  rw [affine_formula h hg, hs, Complex.ofReal_one, one_mul] at hz
  have hb : g 0 = 0 := by linear_combination hz
  apply hne
  ext w
  simp [affine_formula h hg w, hs, hb]

private theorem translations_commute {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g k : P} (hg : g ∈ Γ) (hk : k ∈ Γ)
    (hg₁ : slope g = 1) (hk₁ : slope k = 1) : g * k = k * g := by
  ext z
  change g (k z) = k (g z)
  rw [affine_formula h hg (k z), affine_formula h hk (g z),
    affine_formula h hg z, affine_formula h hk z, hg₁, hk₁]
  push_cast
  ring


private theorem contraction_of {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g : P} (hg : g ∈ Γ)
    (ha : |slope g| ≠ 1) : ∃ k ∈ Γ, |slope k| < 1 := by
  rcases lt_or_gt_of_ne ha with hl | hl
  · exact ⟨g, hg, hl⟩
  · refine ⟨g⁻¹, Γ.inv_mem hg, ?_⟩
    rw [slope_inv h hg, abs_inv]
    exact inv_lt_one_of_one_lt₀ hl

private theorem translation_conjugate {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {g t : P} (hg : g ∈ Γ) (ht : t ∈ Γ)
    (hs : slope t = 1) :
    ∀ z, (g * t * g⁻¹) z = z + (slope g : ℂ) * t 0 := by
  intro z
  change g (t (g⁻¹ z)) = _
  have hinv : g (g⁻¹ z) = z := g.apply_symm_apply z
  rw [affine_formula h hg] at hinv
  rw [affine_formula h hg, affine_formula h ht, hs, Complex.ofReal_one, one_mul]
  linear_combination hinv

private theorem no_translations_of_contraction {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) {k : P} (hk : k ∈ Γ)
    (hc : |slope k| < 1) {t : P} (ht : t ∈ Γ) (hs : slope t = 1) : t = 1 := by
  obtain ⟨ε, hε, hgap⟩ := h.isolated
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hc).mul_const ‖t 0‖
  have hev : ∀ᶠ n : ℕ in atTop, |slope k| ^ n * ‖t 0‖ < ε :=
    hl.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨n, hn⟩ := hev.exists
  have hf := translation_conjugate h (Γ.pow_mem hk n) ht hs
  have he := hgap (k ^ n * t * (k ^ n)⁻¹)
    (Γ.mul_mem (Γ.mul_mem (Γ.pow_mem hk n) ht) (Γ.inv_mem (Γ.pow_mem hk n)))
    1 ((slope (k ^ n) : ℂ) * t 0) (fun z => by simpa using hf z) (by
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, slope_pow h hk, abs_pow] using hn)
  simpa [mul_assoc] using congrArg (fun x : P => (k ^ n)⁻¹ * x * k ^ n) he

private theorem centered_powers {g : P} {p a : ℂ}
    (hf : ∀ z, g z = a * (z - p) + p) (n : ℕ) (z : ℂ) :
    (g ^ n) z = a ^ n * (z - p) + p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change g ((g ^ n) z) = _
    rw [hf, ih, pow_succ']
    ring

private theorem center_outside {U : Set ℂ} {Γ : AffinePermGroup}
    (hU : IsOpen U) (hproper : U ≠ univ) (h : IsDiscreteRealAffineGroupOn U Γ)
    {k : P} (hk : k ∈ Γ) (hc : |slope k| < 1) {p : ℂ}
    (hf : ∀ z, k z = (slope k : ℂ) * (z - p) + p) : p ∉ U := by
  intro hp
  apply hproper
  apply eq_univ_of_forall
  intro z
  -- If the center were in U, a contracting iterate would bring every point into U.
  have ht : Tendsto (fun n : ℕ => (k ^ n) z) atTop (𝓝 p) := by
    simp only [centered_powers hf]
    have hh := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := (slope k : ℂ)) (by simpa [Real.norm_eq_abs] using hc)
    simpa using (hh.mul_const (z - p)).add_const p
  obtain ⟨n, hn⟩ := (ht.eventually (hU.mem_nhds hp)).exists
  simpa using h.preserves (k ^ n)⁻¹ (Γ.inv_mem (Γ.pow_mem hk n)) hn

private theorem discrete_real_range {G : Type*} [Group G] (L : G →* Multiplicative ℝ)
    (h : ∀ᶠ x : ℝ in 𝓝 0, x ∈ (Set.range fun g => (L g).toAdd) → x = 0) :
    IsDiscrete (Set.range fun g => (L g).toAdd) := by
  let R : AddSubgroup ℝ := L.toAdditiveLeft.range
  change IsDiscrete (R : Set ℝ)
  rw [SetLike.isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton_zero,
    isOpen_induced_iff]
  obtain ⟨V, hV, ho, hzero⟩ := mem_nhds_iff.mp h
  refine ⟨V, ho, ?_⟩
  ext x
  change x.val ∈ V ↔ x = 0
  exact ⟨fun hx => Subtype.ext (hV hx x.property), fun hx => hx ▸ hzero⟩

theorem discrete_real_affine_common_center : discrete_real_affine_common_center_type := by
  rintro U Γ hd hs hproper h ⟨g, hg, a, b, ha, he⟩
  obtain ⟨k, hk, hc⟩ := contraction_of h hg (by rwa [slope_of he])
  let p : ℂ := k 0 / (1 - (slope k : ℂ))
  have hk₁ : slope k ≠ 1 := fun heq => by simp [heq] at hc
  have hkC : (1 : ℂ) - (slope k : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hk₁)
  have hf (z : ℂ) : k z = (slope k : ℂ) * (z - p) + p := by
    rw [affine_formula h hk z]
    dsimp [p]
    field_simp
    ring
  have hfix (z : ℂ) (hz : k z = z) : z = p := by
    rw [hf] at hz
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1 - (slope k : ℂ)) * (z - p) = 0 by
      linear_combination -hz)).resolve_left hkC
  have hp := center_outside hd.2.1 hproper h hk hc hf
  have htr {t : P} (ht : t ∈ Γ) (ht₁ : slope t = 1) : t = 1 :=
    no_translations_of_contraction h hk hc ht ht₁
  have hcenter (t : P) (ht : t ∈ Γ) : ∀ z, t z = (slope t : ℂ) * (z - p) + p := by
    have hslope : ∀ {v w : P}, v ∈ Γ → w ∈ Γ → slope v = slope w → v = w := by
      intro v w hv hw heq
      have ht' := htr (Γ.mul_mem hv (Γ.inv_mem hw)) (by
        rw [slope_mul h hv (Γ.inv_mem hw), slope_inv h hw, heq,
          mul_inv_cancel₀ (slope_ne_zero h hw)])
      exact (mul_inv_eq_one.mp ht')
    have hcomm := hslope (Γ.mul_mem hk ht) (Γ.mul_mem ht hk) (by
      rw [slope_mul h hk ht, slope_mul h ht hk, mul_comm])
    have htp : t p = p := hfix _ (by
      have heq := congrArg (fun v : P => v p) hcomm
      change k (t p) = t (k p) at heq
      simpa [hf p] using heq)
    intro z
    rw [affine_formula h ht] at htp ⊢
    linear_combination htp
  obtain ⟨C, Ci, hC⟩ := exists_halfPlane_chart hd hs hproper
  have hneg {t : P} (ht : t ∈ Γ) : slope t ≠ -1 := by
    intro hn
    obtain ⟨q, hq, heq⟩ := interior_halfTurn hd.2.1 hC h ht hn
    have hqfix : t q = q := by rw [heq]; ring
    have hqeq := hcenter t ht q
    rw [hqfix, hn] at hqeq
    push_cast at hqeq
    exact hp (show p ∈ U from (show q = p by linear_combination hqeq / 2) ▸ hq)
  let L : Γ →* Multiplicative ℝ :=
    { toFun := fun t => Multiplicative.ofAdd (Real.log |slope t.val|)
      map_one' := by change Multiplicative.ofAdd (Real.log |slope 1|) = 1; simp
      map_mul' := by
        intro t v
        change Multiplicative.ofAdd (Real.log |slope (t.val * v.val)|) =
          Multiplicative.ofAdd (Real.log |slope t.val| + Real.log |slope v.val|)
        rw [slope_mul h t.property v.property, abs_mul,
          Real.log_mul (abs_ne_zero.mpr (slope_ne_zero h t.property))
            (abs_ne_zero.mpr (slope_ne_zero h v.property))] }
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_one L).mpr
    intro t hLt
    have heq : Real.log |slope t.val| = 0 := congrArg Multiplicative.toAdd hLt
    have habs := Real.exp_log (abs_pos.mpr (slope_ne_zero h t.property))
    rw [heq, Real.exp_zero] at habs
    rcases abs_eq_abs.mp (habs.symm.trans (show (1 : ℝ) = |(1 : ℝ)| by simp)) with h₁ | h₁
    · exact Subtype.ext (htr t.property h₁)
    · exact (hneg t.property h₁).elim
  refine ⟨p, hp, L, hL, discrete_real_range L ?_, ?_⟩
  · obtain ⟨ε, hε, hgap⟩ := h.isolated
    have hcont : Continuous (fun x : ℝ => |Real.exp (2 * x) - 1| +
        ‖p - (Real.exp (2 * x) : ℂ) * p‖) := by fun_prop
    have hev : ∀ᶠ x : ℝ in 𝓝 0, |Real.exp (2 * x) - 1| +
        ‖p - (Real.exp (2 * x) : ℂ) * p‖ < ε :=
      (hcont.continuousAt (x := (0 : ℝ))).eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [hev] with x hx
    rintro ⟨t, rfl⟩
    -- Squaring removes the sign of the slope before applying the identity gap.
    have hxx : Real.exp (2 * (L t).toAdd) = slope (t.val ^ 2) := by
      change Real.exp (2 * Real.log |slope t.val|) = _
      rw [two_mul, Real.exp_add, Real.exp_log (abs_pos.mpr (slope_ne_zero h t.property)),
        slope_pow h t.property]
      simpa only [pow_two] using sq_abs (slope t.val)
    rw [hxx] at hx
    have ht2 := Γ.pow_mem t.property 2
    have hident := hgap (t.val ^ 2) ht2 _ _ (fun z => by
      rw [hcenter _ ht2]; ring) hx
    have heq : t ^ (2 : ℕ) = 1 := Subtype.ext hident
    have hmul := congrArg (fun v : Γ => (L v).toAdd) heq
    change (L (t ^ (2 : ℕ))).toAdd = (L 1).toAdd at hmul
    rw [map_pow, map_one] at hmul
    change (2 : ℕ) • (L t).toAdd = 0 at hmul
    simpa using hmul
  · exact fun t => ⟨slope t.val, slope_ne_zero h t.property, rfl, hcenter _ t.property⟩


private theorem cyclic_of_real_embedding {G : Type*} [Group G] (L : G →* Multiplicative ℝ)
    (hi : Function.Injective L) (hd : IsDiscrete (Set.range fun g => (L g).toAdd))
    {g : G} (hg : g ≠ 1) :
    ∃ t : G, t ≠ 1 ∧ (∀ k : G, ∃ n : ℤ, k = t ^ n) ∧
      Function.Injective (fun n : ℤ => t ^ n) := by
  let R : AddSubgroup ℝ := L.toAdditiveLeft.range
  have hR : IsAddCyclic R := AddSubgroup.isAddCyclic_iff_discreteTopology.mpr
    (SetLike.isDiscrete_iff_discreteTopology.mp hd)
  obtain ⟨⟨u, hu⟩⟩ := hR
  obtain ⟨v, hv⟩ := u.property
  let t : G := v.toMul
  have ht : (L t).toAdd = u.val := hv
  have hall (k : G) : ∃ n : ℤ, k = t ^ n := by
    obtain ⟨n, hn⟩ := hu ⟨(L k).toAdd, ⟨Additive.ofMul k, rfl⟩⟩
    refine ⟨n, hi (Multiplicative.toAdd.injective ?_)⟩
    rw [map_zpow]
    change (L k).toAdd = n • (L t).toAdd
    rw [ht]
    exact (congrArg Subtype.val hn).symm
  have ht₁ : t ≠ 1 := by
    intro he
    obtain ⟨n, hn⟩ := hall g
    exact hg (by simpa [he] using hn)
  have ht₀ : (L t).toAdd ≠ 0 := fun he => ht₁ (hi (Multiplicative.toAdd.injective (by simpa using he)))
  refine ⟨t, ht₁, hall, fun m n he => ?_⟩
  have he' := congrArg (fun v => (L v).toAdd) he
  simp only [map_zpow] at he'
  change m • (L t).toAdd = n • (L t).toAdd at he'
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_inj' ht₀] at he'
  exact_mod_cast he'

private theorem cyclic_subgroup_of_real_embedding {K : AffinePermGroup}
    (L : K →* Multiplicative ℝ) (hi : Function.Injective L)
    (hd : IsDiscrete (Set.range fun g => (L g).toAdd))
    {g : P} (hg : g ∈ K) (hg₁ : g ≠ 1) :
    ∃ t : P, t ∈ K ∧ t ≠ 1 ∧ K = Subgroup.zpowers t ∧
      Function.Injective (fun n : ℤ => t ^ n) := by
  obtain ⟨t, ht, hall, hinj⟩ := cyclic_of_real_embedding L hi hd
    (g := ⟨g, hg⟩) (fun he => hg₁ (congrArg Subtype.val he))
  refine ⟨t.val, t.property, fun he => ht (Subtype.ext he), ?_, ?_⟩
  · apply le_antisymm
    · intro k hk
      obtain ⟨n, hn⟩ := hall ⟨k, hk⟩
      exact ⟨n, (congrArg Subtype.val hn).symm⟩
    · exact Subgroup.zpowers_le.mpr t.property
  · exact fun m n he => hinj (Subtype.ext he)

private def chartFlow (dilation : Bool) (x : ℝ) (z : ℂ) : ℂ :=
  if dilation then (Real.exp x : ℂ) * z else z + (x : ℂ)

private theorem chartFlow_zero (d : Bool) (z : ℂ) : chartFlow d 0 z = z := by
  cases d <;> simp [chartFlow]

private theorem chartFlow_add (d : Bool) (x y : ℝ) (z : ℂ) :
    chartFlow d (x + y) z = chartFlow d x (chartFlow d y z) := by
  cases d <;> simp [chartFlow, Real.exp_add] <;> ring

private theorem chartFlow_injective (d : Bool) {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fun x => chartFlow d x z) := by
  intro x y he
  cases d
  · exact by simpa [chartFlow] using he
  · exact Real.exp_injective (Complex.ofReal_injective ((mul_left_inj' hz).mp
      (by simpa [chartFlow] using he)))

private theorem chartFlow_continuous (d : Bool) (z : ℂ) :
    Continuous (fun x => chartFlow d x z) := by
  cases d <;> simp only [chartFlow, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

private theorem chart_flow_cyclic {U : Set ℂ} {Γ K : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) (hK : K ≤ Γ)
    {C Ci : ℂ → ℂ} (hC : BiholomorphicPair U H C Ci) (d : Bool)
    (hformula : ∀ g ∈ K, ∃ x : ℝ, ∀ z ∈ U, C (g z) = chartFlow d x (C z))
    {g : P} (hg : g ∈ K) (hg₁ : g ≠ 1) :
    ∃ t ∈ K, t ≠ 1 ∧ K = Subgroup.zpowers t ∧
      Function.Injective (fun n : ℤ => t ^ n) := by
  let u : ℂ := Complex.I
  let v : ℂ := 2 * Complex.I
  have hu : u ∈ H := by simp [u, upperHalfPlane]
  have hv : v ∈ H := by simp [v, upperHalfPlane]
  have huv : v ≠ u := by
    intro he
    have := congrArg Complex.im he
    norm_num [u, v, Complex.mul_im] at this
  have hdiff : Ci v - Ci u ≠ 0 := sub_ne_zero.mpr (fun he => huv (by
    have he' := congrArg C he
    rwa [pair_right hC hv, pair_right hC hu] at he'))
  have hex (k : K) := hformula k.val k.property
  let x (k : K) : ℝ := (hex k).choose
  have hx (k : K) (z : ℂ) (hz : z ∈ U) : C (k.val z) = chartFlow d (x k) (C z) :=
    (hex k).choose_spec z hz
  have hinj_u := chartFlow_injective d Complex.I_ne_zero
  let L : K →* Multiplicative ℝ :=
    { toFun := fun k => Multiplicative.ofAdd (x k)
      map_one' := by
        change Multiplicative.ofAdd (x 1) = Multiplicative.ofAdd 0
        congr 1
        apply hinj_u
        have h₁ := hx 1 (Ci u) (pair_inverse hC hu)
        simpa [pair_right hC hu, chartFlow_zero, u] using h₁.symm
      map_mul' := by
        intro k l
        change Multiplicative.ofAdd (x (k * l)) = Multiplicative.ofAdd (x k + x l)
        congr 1
        apply hinj_u
        have h₁ := hx (k * l) (Ci u) (pair_inverse hC hu)
        have h₂ := hx k (l.val (Ci u)) (h.preserves l.val (hK l.property) (pair_inverse hC hu))
        rw [hx l _ (pair_inverse hC hu)] at h₂
        change C (k.val (l.val (Ci u))) = _ at h₁
        rw [h₂, pair_right hC hu, ← chartFlow_add] at h₁
        exact h₁.symm }
  -- Two interior chart evaluations recover both affine coefficients continuously.
  let F (w : ℂ) (y : ℝ) := Ci (chartFlow d y w)
  let a (y : ℝ) := ((F v y - F u y) / (Ci v - Ci u)).re
  let b (y : ℝ) := F u y - (a y : ℂ) * Ci u
  have hF {w : ℂ} (hw : w ∈ H) : ContinuousAt (F w) 0 := by
    have hW : DifferentiableAt ℂ Ci (chartFlow d 0 w) := by
      rw [chartFlow_zero]
      exact hC.2.1.2 w hw
    exact hW.continuousAt.comp (x := (0 : ℝ)) (f := fun y => chartFlow d y w)
      (chartFlow_continuous d w).continuousAt
  have ha : ContinuousAt a 0 := Complex.continuous_re.continuousAt.comp
    (((hF hv).sub (hF hu)).div_const _)
  have hb : ContinuousAt b 0 :=
    (hF hu).sub ((Complex.continuous_ofReal.continuousAt.comp ha).mul_const _)
  have ha0 : a 0 = 1 := by simp [a, F, chartFlow_zero, hdiff]
  have hb0 : b 0 = 0 := by simp [b, F, chartFlow_zero, ha0]
  have hf (k : K) {w : ℂ} (hw : w ∈ H) : F w (x k) = k.val (Ci w) := by
    have h₁ := hx k (Ci w) (pair_inverse hC hw)
    rw [pair_right hC hw] at h₁
    change Ci (chartFlow d (x k) w) = _
    rw [← h₁, pair_left hC (h.preserves _ (hK k.property) (pair_inverse hC hw))]
  have hae (k : K) : a (x k) = slope k.val := by
    have he : F v (x k) - F u (x k) = (slope k.val : ℂ) * (Ci v - Ci u) := by
      rw [hf k hv, hf k hu, affine_formula h (hK k.property) (Ci v),
        affine_formula h (hK k.property) (Ci u)]
      ring
    simp [a, he, hdiff]
  have hbe (k : K) : b (x k) = k.val 0 := by
    simp [b, hae, hf k hu, affine_formula h (hK k.property) (Ci u)]
  obtain ⟨ε, hε, hgap⟩ := h.isolated
  have hev : ∀ᶠ y : ℝ in 𝓝 0, |a y - 1| + ‖b y‖ < ε :=
    (((ha.sub_const 1).abs).add hb.norm).eventually (gt_mem_nhds (by simpa [ha0, hb0]))
  have hsmall {k : K} (hk : |a (x k) - 1| + ‖b (x k)‖ < ε) : k = 1 := by
    rw [hae, hbe] at hk
    exact Subtype.ext (hgap _ (hK k.property) _ _ (affine_formula h (hK k.property)) hk)
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_one L).mpr
    intro k hk
    have he : x k = 0 := congrArg Multiplicative.toAdd hk
    exact hsmall (by simpa [he, ha0, hb0])
  apply cyclic_subgroup_of_real_embedding L hL _ hg hg₁
  apply discrete_real_range L
  filter_upwards [hev] with y hy
  rintro ⟨k, rfl⟩
  have hk := hsmall (k := k) hy
  simp [hk]


private theorem commuting_cyclic {U : Set ℂ} {Γ K : AffinePermGroup}
    (hU : IsOpen U) (h : IsDiscreteRealAffineGroupOn U Γ) (hK : K ≤ Γ)
    {C Ci : ℂ → ℂ} (hC : BiholomorphicPair U H C Ci) {g : P}
    (hg : g ∈ K) (hg₁ : g ≠ 1) (hfree : ¬ ∃ z ∈ U, g z = z)
    (hcomm : ∀ k ∈ K, k * g = g * k) :
    ∃ t ∈ K, t ≠ 1 ∧ K = Subgroup.zpowers t ∧ Function.Injective (fun n : ℤ => t ^ n) := by
  obtain ⟨A, Ai, hA, hnorm⟩ :=
    fixedPointFree_normalForm_in_chart hC ⟨_, affine_biholo hU h (hK hg)⟩ hfree
  let chi (k : P) := conjugateMap A Ai k
  have hchi (k : P) (hk : k ∈ K) : IsBiholomorphism H H (chi k) :=
    biholo_conjugate hA ⟨_, affine_biholo hU h (hK hk)⟩
  have intertwines (f : ℂ → ℂ) (hf : EqOn (fun z => A (g z)) (fun z => f (A z)) U)
      (k : P) (hk : k ∈ K) : EqOn (fun w => chi k (f w)) (fun w => f (chi k w)) H := by
    intro w hw
    have hz := pair_inverse hA hw
    have h₁ := hf hz
    change A (g (Ai w)) = f (A (Ai w)) at h₁
    rw [pair_right hA hw] at h₁
    have h₂ := hf (h.preserves k (hK hk) hz)
    have he := congrArg (fun l : P => l (Ai w)) (hcomm k hk)
    change k (g (Ai w)) = g (k (Ai w)) at he
    change A (k (Ai (f w))) = f (A (k (Ai w)))
    rw [← h₁, pair_left hA (h.preserves g (hK hg) hz), he]
    exact h₂
  rcases hnorm with hD | hT
  · obtain ⟨a, ha, ha₁, he⟩ := hD
    apply chart_flow_cyclic h hK hA true _ hg hg₁
    intro k hk
    obtain ⟨s, hs, hscale⟩ := (halfPlane_dilation_centralizer a ha ha₁ _ (hchi k hk)).mp
      (intertwines (fun w => (a : ℂ) * w) he k hk)
    refine ⟨Real.log s, fun z hz => ?_⟩
    have hw := hscale (pair_forward hA hz)
    change chi k (A z) = _ at hw
    rw [show chi k (A z) = A (k z) from conjugate_restrict hA hz] at hw
    simpa [chartFlow, Real.exp_log hs] using hw
  · obtain ⟨a, ha, he⟩ := hT
    apply chart_flow_cyclic h hK hA false _ hg hg₁
    intro k hk
    obtain ⟨s, hshift⟩ := (halfPlane_translation_centralizer a ha _ (hchi k hk)).mp
      (intertwines (fun w => w + (a : ℂ)) he k hk)
    refine ⟨s, fun z hz => ?_⟩
    have hw := hshift (pair_forward hA hz)
    change chi k (A z) = _ at hw
    rw [show chi k (A z) = A (k z) from conjugate_restrict hA hz] at hw
    simpa [chartFlow] using hw

private def translationSubgroup {U : Set ℂ} {Γ : AffinePermGroup}
    (h : IsDiscreteRealAffineGroupOn U Γ) : AffinePermGroup where
  carrier := {g | g ∈ Γ ∧ slope g = 1}
  one_mem' := ⟨Γ.one_mem, slope_one⟩
  mul_mem' := fun ⟨hg, hs⟩ ⟨hk, ht⟩ =>
    ⟨Γ.mul_mem hg hk, by rw [slope_mul h hg hk, hs, ht, one_mul]⟩
  inv_mem' := fun ⟨hg, hs⟩ => ⟨Γ.inv_mem hg, by rw [slope_inv h hg, hs, inv_one]⟩

theorem discrete_real_affine_classification : discrete_real_affine_classification_type := by
  intro U Γ hd hs hproper h
  obtain ⟨C, Ci, hC⟩ := exists_halfPlane_chart hd hs hproper
  let K := translationSubgroup h
  have hK : K ≤ Γ := fun _ hk => hk.1
  by_cases hex : ∃ g ∈ Γ, |slope g| ≠ 1
  · obtain ⟨g, hg, hga⟩ := hex
    have hg₁ : g ≠ 1 := by intro he; simp [he] at hga
    obtain ⟨p, hp, L, hi, hL, hformula⟩ := discrete_real_affine_common_center U Γ hd hs hproper h
      ⟨g, hg, slope g, g 0, hga, affine_formula h hg⟩
    obtain ⟨t, ht, ht₁, hgen, hinj⟩ := cyclic_subgroup_of_real_embedding L hi hL hg hg₁
    have hfree : ¬ ∃ z ∈ U, t z = z := by
      rintro ⟨z, hz, hfix⟩
      obtain ⟨a, -, -, ha⟩ := hformula ⟨t, ht⟩
      have ha₁ : a ≠ 1 := by
        intro heq
        apply ht₁
        ext w
        simp [ha w, heq]
      have hane : (a : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha₁)
      have hq := ha z
      change t z = _ at hq
      rw [hfix] at hq
      have he : z - p = 0 := (mul_eq_zero.mp (show ((a : ℂ) - 1) * (z - p) = 0 by
        linear_combination -hq)).resolve_left hane
      exact hp (sub_eq_zero.mp he ▸ hz)
    exact Or.inr (Or.inr (Or.inl ⟨t, hgen, hinj, fixedPointFree_normalForm_in_chart hC
      ⟨_, affine_biholo hd.2.1 h ht⟩ hfree⟩))
  have hsign (k : P) (hk : k ∈ Γ) : slope k = 1 ∨ slope k = -1 := by
    have ha : |slope k| = 1 := by_contra fun he => hex ⟨k, hk, he⟩
    exact abs_eq_abs.mp (ha.trans (show (1 : ℝ) = |(1 : ℝ)| by simp))
  have hcoset (s : P) (hsΓ : s ∈ Γ) (hsn : slope s = -1) (k : P) (hk : k ∈ Γ) :
      k ∈ K ∨ k * s ∈ K := by
    rcases hsign k hk with he | he
    · exact Or.inl ⟨hk, he⟩
    · exact Or.inr ⟨Γ.mul_mem hk hsΓ, by rw [slope_mul h hk hsΓ, he, hsn]; norm_num⟩
  by_cases hn : ∃ s ∈ Γ, slope s = -1
  · obtain ⟨s, hsΓ, hsn⟩ := hn
    have hsint := interior_halfTurn hd.2.1 hC h hsΓ hsn
    have hsq := halfTurn_sq (halfTurn_formula h hsΓ hsn)
    by_cases ht : ∃ g ∈ K, g ≠ 1
    · obtain ⟨g, hg, hg₁⟩ := ht
      obtain ⟨t, ht, ht₁, hgen, hinj⟩ := commuting_cyclic hd.2.1 h hK hC hg hg₁
        (translation_free h hg.1 hg.2 hg₁)
        (fun k hk => translations_commute h hk.1 hg.1 hk.2 hg.2)
      have htΓ := hK ht
      have hts : slope t = 1 := ht.2
      have hsinv : s⁻¹ = s := eq_inv_of_mul_eq_one_left hsq |>.symm
      have hreverse : s * t * s = t⁻¹ := by
        ext z
        have hconj := translation_conjugate h hsΓ htΓ hts z
        rw [hsinv, hsn] at hconj
        have hti : t (t⁻¹ z) = z := t.apply_symm_apply z
        rw [affine_formula h htΓ (t⁻¹ z), hts] at hti
        change (s * t * s) z = z + ((-1 : ℝ) : ℂ) * t 0 at hconj
        rw [hconj]
        push_cast at hti ⊢
        linear_combination -hti
      have htn (n : ℤ) : t ^ n ∈ K := K.zpow_mem ht n
      have hf := translation_free h htΓ hts ht₁
      have hform := involution_reverser_normalForm U C Ci hC t (↑(t⁻¹) : ℂ → ℂ) s
        (affine_biholo hd.2.1 h htΓ) ⟨_, affine_biholo hd.2.1 h hsΓ⟩ hf
        (fun z _ => congrArg (fun k : P => k z) hsq)
        (fun z _ => congrArg (fun k : P => k z) hreverse)
      refine Or.inr (Or.inr (Or.inr ⟨t, htΓ, s, hsΓ, hsint, hreverse, hinj, ?_, ?_, hform⟩))
      · intro k hk
        rcases hcoset s hsΓ hsn k hk with hk₀ | hk₀
        · rw [hgen] at hk₀
          obtain ⟨n, hn⟩ := hk₀
          exact Or.inl ⟨n, hn.symm⟩
        · rw [hgen] at hk₀
          obtain ⟨n, hn⟩ := hk₀
          exact Or.inr ⟨n, by simpa [mul_assoc, hsq] using congrArg (· * s) hn.symm⟩
      · intro m n he
        have hk := (htn m).2
        change slope (t ^ m) = 1 at hk
        rw [he, slope_mul h (hK (htn n)) hsΓ, (htn n).2, hsn] at hk
        norm_num at hk
    · have htr (g : P) (hg : g ∈ K) : g = 1 := by
        by_contra he
        exact ht ⟨g, hg, he⟩
      refine Or.inr (Or.inl ⟨s, hsint, le_antisymm ?_ (Subgroup.zpowers_le.mpr hsΓ)⟩)
      intro k hk
      rcases hcoset s hsΓ hsn k hk with hk₀ | hk₀
      · rw [htr k hk₀]
        exact (Subgroup.zpowers s).one_mem
      · have he := congrArg (· * s) (htr _ hk₀)
        have hks : k = s := by simpa [mul_assoc, hsq] using he
        exact hks ▸ Subgroup.mem_zpowers s
  · have hΓK : Γ ≤ K := by
      intro k hk
      refine ⟨hk, (hsign k hk).resolve_right (fun he => hn ⟨k, hk, he⟩)⟩
    have he : Γ = K := le_antisymm hΓK hK
    by_cases ht : ∃ g ∈ K, g ≠ 1
    · obtain ⟨g, hg, hg₁⟩ := ht
      obtain ⟨t, ht, ht₁, hgen, hinj⟩ := commuting_cyclic hd.2.1 h hK hC hg hg₁
        (translation_free h hg.1 hg.2 hg₁)
        (fun k hk => translations_commute h hk.1 hg.1 hk.2 hg.2)
      exact Or.inr (Or.inr (Or.inl ⟨t, he.trans hgen, hinj, fixedPointFree_normalForm_in_chart
        hC ⟨_, affine_biholo hd.2.1 h ht.1⟩ (translation_free h ht.1 ht.2 ht₁)⟩))
    · refine Or.inl (le_antisymm ?_ bot_le)
      intro k hk
      exact Subgroup.mem_bot.mpr (by by_contra hc; exact ht ⟨k, hΓK hk, hc⟩)

end YeChenII
