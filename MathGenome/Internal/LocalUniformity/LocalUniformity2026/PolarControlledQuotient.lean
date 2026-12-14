import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PolarControlledQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeDescent
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.PolarControlledQuotient

open PolarControlledQuotientSpec InvPolySpec InvMultidegreeDataSpec InvSizeSpec
open GridsSpec GradedSpec

noncomputable section

universe u v c

set_option maxHeartbeats 4000000

theorem project_trajectory_drop {N : NilpotentLieGroup.{u,v}} {P : NilpotentLieGroup.{0,0}}
    {r t : ℕ} {L : Filtration N (totalDegreeSet r (t + 1))}
    {L' : Filtration P (totalDegreeSet r t)} (π : N.Algebra →ₗ[ℝ] P.Algebra)
    (hMap : ∀ α, L.layer α ≤ (L'.layer α).comap π)
    (p : Trajectory L) :
    ∃ p' : Trajectory L', ∀ x, p'.logPolynomial x = π (p.logPolynomial x) := by
  classical
  let e : MultiIndex r t ↪ MultiIndex r (t + 1) :=
    ⟨fun a => ⟨a.val, a.property.trans (Nat.le_succ t)⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : MultiIndex r (t + 1) => a.val) h)⟩
  have he : (Finset.univ : Finset (MultiIndex r t)).map e =
      Finset.univ.filter (fun a : MultiIndex r (t + 1) => totalDegree a.val ≤ t) := by
    ext a
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨b, _, rfl⟩
      exact ⟨Finset.mem_univ _, b.property⟩
    · rintro ⟨_, ha⟩
      exact ⟨⟨a.val, ha⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  refine ⟨⟨fun a => π (p.coefficient (e a)), fun a => hMap a.val (p.mem_layer (e a))⟩, ?_⟩
  intro x
  unfold Trajectory.logPolynomial
  rw [map_sum]
  simp only [map_smul]
  change (∑ a : MultiIndex r t, monomial (e a).val x • π (p.coefficient (e a))) =
    ∑ a : MultiIndex r (t + 1), monomial a.val x • π (p.coefficient a)
  trans ∑ a ∈ (Finset.univ : Finset (MultiIndex r t)).map e, monomial a.val x • π (p.coefficient a)
  · exact (Finset.sum_map _ _ (fun a : MultiIndex r (t + 1) =>
      monomial a.val x • π (p.coefficient a))).symm
  rw [he]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ ha
  have hm : a.val ∉ (totalDegreeSet r t).indices := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, totalDegreeSet, Set.mem_ofPred_eq] using ha
  have hz : π (p.coefficient a) ∈ L'.layer a.val := hMap _ (p.mem_layer a)
  rw [L'.trivial a.val hm, Submodule.mem_bot] at hz
  rw [hz, smul_zero]

theorem descend_observable {G K E : Type*} [Group G] [Group K]
    (π : G →* K) (hπ : Function.Surjective π) (Γ : Subgroup G) (f : (G ⧸ Γ) → E)
    (hf : ∀ z : G, π z = 1 → ∀ x : G, f (QuotientGroup.mk (z * x)) = f (QuotientGroup.mk x)) :
    ∃ F : (K ⧸ Γ.map π) → E, ∀ x : G, F (QuotientGroup.mk (π x)) = f (QuotientGroup.mk x) := by
  classical
  let q (x : G) : K ⧸ Γ.map π := QuotientGroup.mk (π x)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    obtain ⟨x, rfl⟩ := hπ g
    exact ⟨x, rfl⟩
  have hfiber (x y : G) (h : q x = q y) : f (QuotientGroup.mk x) = f (QuotientGroup.mk y) := by
    obtain ⟨γ, hΓ, hγ⟩ := (QuotientGroup.eq.mp h : (π x)⁻¹ * π y ∈ Γ.map π)
    let z := y * (x * γ)⁻¹
    have hz : π z = 1 := by
      simp [z, hγ]
    have hy : z * (x * γ) = y := by
      change y * (x * γ)⁻¹ * (x * γ) = y
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have hxΓ : (QuotientGroup.mk (x * γ) : G ⧸ Γ) = QuotientGroup.mk x :=
      QuotientGroup.eq.mpr (by simpa using Γ.inv_mem hΓ)
    rw [← hy, hf z hz, hxΓ]
  refine ⟨fun y => f (QuotientGroup.mk ((hq y).choose)), fun x => ?_⟩
  exact hfiber _ _ (hq (q x)).choose_spec

theorem norm_prod_sub_le {I : Type*} (s : Finset I) (a b : I → ℂ) {M δ : ℝ}
    (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M)
    (h : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ (s.card : ℝ) * M ^ s.card * δ := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsub : s ⊆ insert i s := Finset.subset_insert _ _
    have ha' := fun j hj => ha j (hsub hj)
    have hb' := fun j hj => hb j (hsub hj)
    have h' := fun j hj => h j (hsub hj)
    have hnorm : ‖∏ j ∈ s, a j‖ ≤ M ^ s.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun j _ => norm_nonneg (a j)) ha').trans_eq (by simp)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      show a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
        (a i - b i) * (∏ j ∈ s, a j) + b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Finset.card_insert_of_notMem hi, Nat.cast_succ, pow_succ]
    calc
      _ ≤ δ * M ^ s.card + M * ((s.card : ℝ) * M ^ s.card * δ) := by
        exact add_le_add (mul_le_mul (h i (Finset.mem_insert_self ..)) hnorm (norm_nonneg _)
          hδ) (mul_le_mul (hb i (Finset.mem_insert_self ..)) (ih ha' hb' h')
            (norm_nonneg _) hM0)
      _ ≤ (δ * M ^ s.card) * M + M * ((s.card : ℝ) * M ^ s.card * δ) :=
        add_le_add_left (le_mul_of_one_le_right (mul_nonneg hδ (pow_nonneg hM0 _)) hM) _
      _ = _ := by ring

open private radial_quotient_distance from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeDescent

/-- Given a surjective homomorphism which identifies the ambient product
observable on its fibers, lifting radial directions bounds the descended
observable in the intrinsic metric of the quotient. -/
theorem descendProduct_radial {G : Type*} [Group G] {P : NilpotentLieGroup.{0,0}}
    {k d n : ℕ} {Y : FilteredNilmanifold P k} (B : AdaptedIntegralBasis Y d)
    (π : G →* P.G) (hπ : Function.Surjective π)
    (N : Fin n → NilpotentLieGroup.{0,0}) (k' d' : Fin n → ℕ)
    (Y' : ∀ i, FilteredNilmanifold (N i) (k' i))
    (B' : ∀ i, AdaptedIntegralBasis (Y' i) (d' i))
    (f : ∀ i, (Y' i).Quotient → ℂ)
    (e : ∀ i, G →* (N i).G) (F : Y.Quotient → ℂ)
    (heval : ∀ x, F (QuotientGroup.mk (π x)) =
      ∏ i, f i (QuotientGroup.mk (e i x)))
    {M L J H : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hH : 0 < H)
    (hsup : ∀ i x, ‖f i x‖ ≤ M)
    (hlip : ∀ i x y, ‖f i x - f i y‖ ≤ L * (B' i).quotientDistance x y)
    (hstep : ∀ i (g : (N i).G), ‖ChartSpec.logCoords (B' i).basis g‖ ≤ 1 →
      (B' i).stepCost 1 g ≤ J * ‖ChartSpec.logCoords (B' i).basis g‖)
    (v : ∀ i : Fin n, Fin d → (N i).Algebra)
    (hv : ∀ i j, ‖(B' i).basis.equivFun (v i j)‖ ≤ H)
    (hlift : ∀ (j : Fin d) (δ : ℝ), ∃ u : G,
      π u = P.exp (δ • B.basis j) ∧ ∀ i, e i u = (N i).exp (δ • v i j)) :
    (∀ x, ‖F x‖ ≤ M ^ n) ∧
    ∀ x y, ‖F x - F y‖ ≤
      ((d : ℝ) * ((n : ℝ) * M ^ n * (L * (J * H)))) * B.quotientDistance x y := by
  constructor
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨u, rfl⟩ := hπ g
    rw [heval, norm_prod]
    exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (f i _)) (fun i _ => hsup i _)).trans_eq
      (by simp)
  · apply InvMulti.observableLipschitzFromRadial B F H⁻¹ _ (inv_pos.mpr hH)
      (by positivity)
    intro j δ hδ x
    obtain ⟨g, rfl⟩ := hπ x
    obtain ⟨u, hu, heu⟩ := hlift j δ
    rw [← hu, ← map_mul, heval, heval]
    let f₁ (i : Fin n) := f i (QuotientGroup.mk (e i (u * g)))
    let f₂ (i : Fin n) := f i (QuotientGroup.mk (e i g))
    have hmove (i : Fin n) : ‖f₁ i - f₂ i‖ ≤ (L * (J * H)) * |δ| := by
      apply (hlip i _ _).trans
      rw [map_mul, heu]
      have hdist := radial_quotient_distance (B' i) hH (hstep i) hJ
        (v i j) (hv i j) δ hδ (e i g)
      exact (mul_le_mul_of_nonneg_left hdist hL).trans_eq (by ring)
    have hb := norm_prod_sub_le Finset.univ f₁ f₂ hM (show 0 ≤ (L * (J * H)) * |δ| by positivity)
      (fun i _ => hsup i _) (fun i _ => hsup i _) (fun i _ => hmove i)
    simpa only [Finset.card_univ, Fintype.card_fin, mul_assoc] using hb


open private ceil_q q_le_q q_mul_q two_mul_q two_le_q sumBound_le_budget
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem height_mono {x H J : ℝ} (h : RationalEntryHeightAtMost x H)
    (hle : H ≤ J) : RationalEntryHeightAtMost x J := by
  obtain ⟨q,hq,hh⟩ := h
  exact ⟨q,hq,hh.trans hle⟩

/-- Bounds for composing a rational coordinate matrix with a single column. -/
private theorem composeCoordinates (C h : ℕ) :
    ∃ D : ℕ, h ≤ D ∧ ∀ A : ℝ, 2 ≤ A →
    ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      {d m : ℕ} (b : Module.Basis (Fin d) ℝ V) (a : Module.Basis (Fin m) ℝ W)
      (L : V →ₗ[ℝ] W) (z : V),
      ControlledCount A C d →
      (∀ i j, RationalEntryHeightAtMost (a.repr (L (b i)) j) (Q A h)) →
      (∀ i, RationalEntryHeightAtMost (b.repr z i) (Q A h)) →
      ∀ j, RationalEntryHeightAtMost (a.repr (L z) j) (Q A D) := by
  obtain ⟨D,hD⟩ := Grids.budget.2.2 1 C (h+1)
  refine ⟨max h D,le_max_left ..,?_⟩
  intro A hA V W _ _ _ _ d m b a L z hd hL hz j
  let M := ⌈Q A h⌉₊
  have hM := (ceil_q hA h).1
  have hMQ : Q A h ≤ (M : ℝ) := Nat.le_ceil _
  choose q hq hb using fun i => height_mono (hL i j) hMQ
  choose v hv hvb using fun i => height_mono (hz i) hMQ
  refine ⟨∑ i, v i * q i, ?_, ?_⟩
  · have he := congrArg (fun z : Fin m →₀ ℝ => z j)
      (show (a.repr.toLinearMap.comp L) (∑ i, b.repr z i • b i) =
        a.repr (L z) by rw [b.sum_repr]; rfl)
    simp only [LinearMap.comp_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] at he
    change (∑ i, b.repr z i * a.repr (L (b i)) j) = _ at he
    push_cast
    simpa only [hq, hv] using he
  · have hh (i : Fin d) : RationalOpsSpec.height (v i * q i) ≤ M * M :=
      (RationalOps.arithmetic _ _).1.trans
        (Nat.mul_le_mul (by exact_mod_cast hvb i) (by exact_mod_cast hb i))
    have hs := (RationalOps.sumProduct (fun i => v i * q i) _
      (Nat.mul_pos hM hM) hh).1
    rw [Fintype.card_fin] at hs
    have hg := hD A d M hA hM hd (ceil_q hA h).2
    exact (Nat.cast_le.mpr (hs.trans (by
      simpa only [max_self] using sumBound_le_budget d d M M le_rfl hM))).trans
      (hg.trans (q_le_q hA (le_max_right ..)))

private theorem controlledImage {V P : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] {m : ℕ} (b : Module.Basis (Fin m) ℝ P)
    (A : ℝ) (D : ℕ) (S : Submodule ℝ V) (L : V →ₗ[ℝ] P)
    (hm : ControlledCount A D m) {j : ℕ} (a : Module.Basis (Fin j) ℝ S)
    (h : ∀ i l, RationalEntryHeightAtMost (b.repr (L (a i : V)) l) (Q A D)) :
    ControlledSubspace A D ((S.map L).map b.equivFun.toLinearMap) := by
  classical
  let e (i : Fin j) := b.equivFun (L (a i : V))
  have hspan : Submodule.span ℝ (Set.range e) = (S.map L).map b.equivFun.toLinearMap := by
    have he : Set.range e = (b.equivFun.toLinearMap.comp L) ''
        Set.range (fun i => (a i : V)) := by
      rw [← Set.range_comp]
      rfl
    rw [he, ← Submodule.map_span, Submodule.map_comp]
    congr 2
    calc
      _ = (Submodule.span ℝ (Set.range a)).map S.subtype := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = S := by rw [a.span_eq,Submodule.map_subtype_top]
  obtain ⟨f,hf,hfspan,hfind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range e)
  choose i hi using hf
  choose q hq hqb using fun k l => h (i k) l
  let v := Module.finrank ℝ (Submodule.span ℝ (Set.range e))
  let M : Matrix (Fin m) (Fin v) ℚ := fun l k => q k l
  have hv : v ≤ m := by
    simpa [v] using Submodule.finrank_le (Submodule.span ℝ (Set.range e))
  have he : (fun k l => (M l k : ℝ)) = f := by
    funext k l
    exact (hq k l).trans (congrFun (hi k) l)
  refine ⟨v,M,hm,(Nat.cast_le.mpr hv).trans hm,fun l k => hqb k l,?_,?_⟩
  · rwa [he]
  · rw [he,hfspan,hspan]

private theorem transportLayers {V : Type} [LieRing V] [LieAlgebra ℝ V]
    {P : NilpotentLieGroup.{0,0}} {r t : ℕ}
    (W : ℕ → Submodule ℝ V) (L : V →ₗ⁅ℝ⁆ P.Algebra)
    (hL : Function.Surjective L)
    (h₀ : W 0 = ⊤) (hdec : Antitone W)
    (hbr : ∀ i j z q, z ∈ W i → q ∈ W j → ⁅z,q⁆ ∈ W (i+j))
    (hkill : ∀ i, t < i → W i ≤ L.toLinearMap.ker) :
    ∃ F : Filtration P (totalDegreeSet r t),
      ∀ α, F.layer α = (W (totalDegree α)).map L.toLinearMap := by
  refine ⟨{
    layer := fun α => (W (totalDegree α)).map L.toLinearMap
    layer_zero := by
      rw [show totalDegree (0 : Fin r → ℕ) = 0 by simp [totalDegree], h₀,
        Submodule.map_top, LinearMap.range_eq_top.mpr hL]
    decreasing := fun α β hab =>
      Submodule.map_mono (hdec (Finset.sum_le_sum fun i _ => hab i))
    trivial := by
      intro α ha
      apply le_bot_iff.mp
      rintro _ ⟨z,hz,rfl⟩
      have hdeg : ¬totalDegree α ≤ t := ha
      exact hkill _ (Nat.lt_of_not_ge hdeg) hz
    bracket_mem := by
      rintro α β _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      refine ⟨⁅x,y⁆,?_,L.map_lie x y⟩
      change ⁅x,y⁆ ∈ W (∑ i, (α i + β i))
      rw [Finset.sum_add_distrib]
      exact hbr _ _ x y hx hy },fun _ => rfl⟩

/-- Truncation removes exactly the coefficients mapped to zero. -/
private theorem transportPolynomial {V : Type} [AddCommGroup V] [Module ℝ V]
    {P : NilpotentLieGroup.{0,0}} {r K t : ℕ} (W : ℕ → Submodule ℝ V)
    (L : V →ₗ[ℝ] P.Algebra) (F : Filtration P (totalDegreeSet r t))
    (hF : ∀ α, F.layer α = (W (totalDegree α)).map L)
    (p : MultiIndex r K → V) (hp : ∀ α, p α ∈ W (totalDegree α.val)) :
    ∃ p' : Trajectory F, ∀ x, p'.logPolynomial x =
      L (∑ α : MultiIndex r K, monomial α.val x • p α) := by
  classical
  let v (α : MultiIndex r t) := if h : totalDegree α.val ≤ K then L (p ⟨α.val,h⟩) else 0
  have hv (α : MultiIndex r t) : v α ∈ F.layer α.val := by
    unfold v
    split
    · rename_i h
      rw [hF]
      exact Submodule.mem_map_of_mem (hp ⟨α.val,h⟩)
    · exact Submodule.zero_mem _
  refine ⟨⟨v,hv⟩,?_⟩
  intro x
  unfold Trajectory.logPolynomial
  rw [map_sum]
  simp only [map_smul]
  have hz (α : MultiIndex r K) (h : ¬ totalDegree α.val ≤ t) : L (p α) = 0 := by
    have hz' := Submodule.mem_map_of_mem (f := L) (hp α)
    rw [← hF, F.trivial _ h, Submodule.mem_bot] at hz'
    exact hz'
  have eq₁ : (∑ α : MultiIndex r t, monomial α.val x • v α) =
      ∑ α ∈ Finset.univ.filter (fun α : MultiIndex r t => totalDegree α.val ≤ K),
        monomial α.val x • v α := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro α _ ha
    simp [v, show ¬totalDegree α.val ≤ K by simpa using ha]
  have eq₂ : (∑ α : MultiIndex r K, monomial α.val x • L (p α)) =
      ∑ α ∈ Finset.univ.filter (fun α : MultiIndex r K => totalDegree α.val ≤ t),
        monomial α.val x • L (p α) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro α _ ha
    rw [hz α (by simpa using ha), smul_zero]
  change (∑ α : MultiIndex r t, monomial α.val x • v α) =
    ∑ α : MultiIndex r K, monomial α.val x • L (p α)
  rw [eq₁,eq₂]
  refine Finset.sum_bij (fun α ha => ⟨α.val, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
  · exact fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,α.property⟩
  · exact fun a _ b _ h => Subtype.ext (congrArg (fun z : MultiIndex r K => z.val) h)
  · intro b hb
    exact ⟨⟨b.val,(Finset.mem_filter.mp hb).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property⟩,rfl⟩
  · intro α ha
    simp [v,(Finset.mem_filter.mp ha).2]


open private descend_to_image_lattice from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeDescent

private theorem Q_pow_le {A : ℝ} (hA : 2 ≤ A) (j n : ℕ) :
    Q A j ^ n ≤ Q A (j+n) := by
  induction n with
  | zero => simpa using (two_le_q hA j).trans' (by norm_num : (1 : ℝ) ≤ 2)
  | succ n ih =>
      rw [pow_succ]
      have hQ : 0 ≤ Q A j := (Real.exp_pos _).le
      refine (mul_le_mul_of_nonneg_right ih hQ).trans ?_
      simpa only [max_eq_left (show j ≤ j+n by omega),Nat.add_succ] using q_mul_q hA (j+n) j

private theorem count_le_power {A : ℝ} (hA : 2 ≤ A) (n : ℕ) :
    (n : ℝ) ≤ power A n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    change ((n+1 : ℕ) : ℝ) ≤ A ^ (n+1)
    rw [Nat.cast_succ,pow_succ]
    have hh : 1 ≤ A ^ n := one_le_pow₀ (by linarith)
    have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ n by positivity)
    linarith [show (n : ℝ) ≤ A ^ n from ih]

private theorem power_le_Q (A : ℝ) (n : ℕ) : power A n ≤ Q A n := by
  have := Real.add_one_le_exp (power A n)
  unfold Q
  linarith

/-- Construction in exponential coordinates. Filter the metric model using the ambient
layers and transport the weighted polynomial filtration separately. -/
theorem jointQuotient : jointQuotientStatement.{c} := by
  classical
  intro s k K t r n C
  let Cg := max C n
  obtain ⟨cg,hg⟩ := InvGrid.latticeOfLieAlgebra.{0,0,0} s k Cg
  obtain ⟨cq,hq⟩ := GridsQuotient.quotientGrids.{0,0} s k
  let c₀ := max C cg
  obtain ⟨c₁,hc₀₁,comp₁⟩ := composeCoordinates C c₀
  obtain ⟨c₂,h₂⟩ := Grids.budget.2.2 cq C (c₁+1)
  let c₃ := max c₁ c₂
  obtain ⟨c₄,hc₃₄,comp₂⟩ := composeCoordinates C c₃
  obtain ⟨c₅,hc₄₅,comp₃⟩ := composeCoordinates C c₄
  obtain ⟨c₆,hc₅₆,comp₄⟩ := composeCoordinates C c₅
  obtain ⟨stepDepth,stepBound⟩ := ChainMetric.singleStep.{0,0} s k
  obtain ⟨cs,hsBound⟩ := Grids.budget.2.2 stepDepth C (C+1)
  let c₇ := max c₆ (max cs n)
  let D := c₇+6
  refine ⟨D,?_⟩
  intro A hA E _ _ _ _ d b S G d' X B e W I p hs hS₀ hS₁ hSdec hStriv hSbr
    hd hb hS hG hW₀ hWdec hWbr hW hI _ hkill hp
  have hCc₀ : C ≤ c₀ := le_max_left ..
  have hgc₀ : cg ≤ c₀ := le_max_right ..
  have hc₁₃ : c₁ ≤ c₃ := le_max_left ..
  have hc₂₃ : c₂ ≤ c₃ := le_max_right ..
  have hc₀₄ : c₀ ≤ c₄ := hc₀₁.trans (hc₁₃.trans hc₃₄)
  have hc₆₇ : c₆ ≤ c₇ := le_max_left ..
  have hc₇D : c₇ ≤ D := by dsimp [D]; omega
  have hc₆D := hc₆₇.trans hc₇D
  have hc₃D := hc₃₄.trans (hc₄₅.trans (hc₅₆.trans hc₆D))
  have pMono {i j : ℕ} (h : i ≤ j) : power A i ≤ power A j :=
    pow_le_pow_right₀ (by linarith) h
  have hdG : power A C ≤ power A Cg := pMono (le_max_left ..)
  have hqG : Q A C ≤ Q A Cg := q_le_q hA (le_max_left ..)
  have hn : ControlledCount A Cg n := (count_le_power hA n).trans
    (pMono (le_max_right ..))
  have hSn i (hi : i ≤ k) : ∃ (m : ℕ) (v : Fin m → E), LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) = (S i).toSubmodule ∧
      ∀ j l, RationalEntryHeightAtMost (b.repr (v j) l) (Q A Cg) := by
    obtain ⟨m,v,hv⟩ := hS i hi
    exact ⟨m,fun j => (v j : E),v.linearIndependent.map'
      (S i).toSubmodule.subtype (Submodule.ker_subtype _),by
        calc
          _ = (Submodule.span ℝ (Set.range v)).map (S i).toSubmodule.subtype := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
          _ = _ := by rw [v.span_eq,Submodule.map_subtype_top],
      fun j l => height_mono (hv j l) hqG⟩
  obtain ⟨N,φ,a,q,Y,BY,hmul,hex,hqpos,hqbound,hgrid,hYS,hBY,hfrom,hto,hgridMap⟩ :=
    hg A hA b S G d' X B e hs hS₀ hS₁ hSdec hStriv (by intro i j z t hz ht; exact hSbr i j z t hz ht)
      (hd.trans hdG) hn (fun i j l => height_mono (hb i j l) hqG) hSn (fun j => by
        obtain ⟨hj,hdj,hbj,hej⟩ := hG j
        exact ⟨hj,hdj.trans hdG,fun i l a => height_mono (hbj i l a) hqG,
          fun i l => height_mono (hej i l) hqG⟩)
  let f (j : Fin n) : N.G →* (G j).G :=
    { toFun := fun g => (G j).exp (e j (φ.symm g))
      map_one' := by
        have hzero : φ 0 = 1 := (hex 0).symm.trans
          (by rw [map_zero]; exact (ExpDerivative.exponential N).1.1)
        rw [← hzero,φ.symm_apply_apply,map_zero]
        exact (ExpDerivative.exponential (G j)).1.1
      map_mul' := by
        intro x y
        obtain ⟨x,rfl⟩ := φ.surjective x
        obtain ⟨y,rfl⟩ := φ.surjective y
        rw [← hmul]
        simp only [φ.symm_apply_apply]
        have hs' : LieModule.lowerCentralSeries ℝ (G j).Algebra (G j).Algebra s = ⊥ := by
          simpa [NilpotentLieGroup.lowerCentral] using (hG j).1
        rw [BchPolynomial.naturality s s hs hs' (e j),
          BchPolynomial.exponential (G j) s (hG j).1] }
  have hfexp j z : f j (N.exp (a z)) = (G j).exp (e j z) := by
    simp [f,hex]
  have hfΓ j g (hg' : g ∈ Y.lattice) : f j g ∈ (X j).lattice := by
    change g ∈ (Y.lattice : Set N.G) at hg'
    rw [hgrid] at hg'
    obtain ⟨z,hz,rfl⟩ := hg'
    simpa [f] using hgridMap j z hz
  let bN := b.map a.toLinearEquiv
  have hbN z j : bN.repr (a z) j = b.repr z j := by
    change b.repr (a.symm (a z)) j = b.repr z j
    rw [a.symm_apply_apply]
  let IN := I.comap a.symm.toLieHom
  let aI : I ≃ₗ[ℝ] IN :=
    { toFun := fun z => ⟨a z.val,by
        change a.symm (a z.val) ∈ I
        simpa only [a.symm_apply_apply] using z.property⟩
      invFun := fun z => ⟨a.symm z.val,z.property⟩
      left_inv := fun z => Subtype.ext (a.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (a.apply_symm_apply z.val)
      map_add' := fun z q => Subtype.ext (a.map_add z.val q.val)
      map_smul' := fun r z => Subtype.ext (a.map_smul r z.val) }
  obtain ⟨iDim,bI,hbI⟩ := hI
  let bIN := bI.map aI
  let M₁ := ⌈Q A c₁⌉₊
  have hM₁ := (ceil_q hA c₁).1
  have hM₁ge : Q A c₁ ≤ (M₁ : ℝ) := Nat.le_ceil _
  have hBY' : ChartSpec.RationalBasis BY.basis M₁ := fun i j l =>
    height_mono (hBY i j l) ((q_le_q hA (hgc₀.trans hc₀₁)).trans hM₁ge)
  have hIB i j : RationalEntryHeightAtMost (BY.basis.repr (bIN i : N.Algebra) j) M₁ := by
    change RationalEntryHeightAtMost (BY.basis.repr (a (bI i : E)) j) _
    apply height_mono _ hM₁ge
    exact comp₁ A hA bN BY.basis LinearMap.id (a (bI i : E)) hd
      (fun i j => height_mono (hto i j) (q_le_q hA hgc₀))
      (fun j => by rw [hbN]; exact height_mono (hbI i j) (q_le_q hA hCc₀)) j
  have hsN : N.lowerCentral (s+1) = ⊥ := by
    change LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra ((s+1)-1) = ⊥
    rw [Nat.add_sub_cancel, ← LieIdeal.lowerCentralSeries_map_eq s
      (f := a.toLieHom) a.surjective, hs]
    exact LieIdeal.map_eq_bot_iff.mpr bot_le
  obtain ⟨U,hU,hUexp,_hlat,_hlayers,P,Z,iso,L₀,J₀,m,bP,hmd,_hc,_hci,_hsP,
      hL₀,hJ₀,hExp,_hLog,_hJlayer,hZ,_hZlayers,hLcoord,hJcoord,_hflag,_hBasis,
      _hGrids,B₀,hChange,hB₀,_hTail,_hBox,_hBoxNorm⟩ :=
    hq N d M₁ Y BY IN iDim bIN hsN hM₁ hBY' hIB
  let π : N.G →* P.G := iso.symm.toMonoidHom.comp (QuotientGroup.mk' U)
  let L : E →ₗ⁅ℝ⁆ P.Algebra := L₀.comp a.toLieHom
  let J : P.Algebra →ₗ[ℝ] E := a.symm.toLinearEquiv.toLinearMap.comp J₀
  have hπ : Function.Surjective π := iso.symm.surjective.comp (QuotientGroup.mk'_surjective U)
  have hImage : Z.lattice = Y.lattice.map π := by
    have eq := congrArg (Subgroup.map iso.symm.toMonoidHom) hZ
    have hi : iso.symm.toMonoidHom.comp iso.toMonoidHom = MonoidHom.id P.G := by
      ext x
      exact iso.symm_apply_apply x
    simpa only [Subgroup.map_map,hi,Subgroup.map_id,π] using eq
  have hπexp z : π (N.exp (a z)) = P.exp (L z) := by
    apply iso.injective
    simpa [π,L] using (hExp (a z)).symm
  have hker : L.toLinearMap.ker = I.toSubmodule := by
    ext z
    change (L₀ (a z) = 0) ↔ z ∈ I
    change a z ∈ L₀.toLinearMap.ker ↔ _
    rw [hL₀]
    change a.symm (a z) ∈ I ↔ _
    rw [a.symm_apply_apply]
  have hJ : Function.RightInverse J L := by
    intro z
    change L₀ (a (a.symm (J₀ z))) = z
    rw [a.apply_symm_apply,hJ₀ z]
  let HQ := GridsInducedCoordinatesSpec.budget d M₁ cq
  have hHQ : (HQ : ℝ) ≤ Q A c₃ :=
    (h₂ A d M₁ hA hM₁ hd (ceil_q hA c₁).2).trans (q_le_q hA hc₂₃)
  have hmC : ControlledCount A C m := (Nat.cast_le.mpr hmd).trans hd
  have hcoordJ i l : RationalEntryHeightAtMost (b.repr (J (B₀.basis i)) l) (Q A c₅) := by
    have hz j := comp₂ A hA bP BY.basis J₀ (B₀.basis i) hmC
      (fun i j => height_mono (hJcoord i j) hHQ)
      (fun j => height_mono (hChange.1 i j) hHQ) j
    exact comp₃ A hA BY.basis b a.symm.toLinearEquiv.toLinearMap (J₀ (B₀.basis i)) hd
      (fun i j => height_mono (hfrom i j) (q_le_q hA (hgc₀.trans hc₀₄))) hz l
  have hcoordL i l : RationalEntryHeightAtMost (B₀.basis.repr (L (b i)) l) (Q A c₅) := by
    have hz j := comp₂ A hA BY.basis bP L₀.toLinearMap (a (b i)) hd
      (fun i j => height_mono (hLcoord i j) hHQ)
      (fun j => height_mono (hto i j) (q_le_q hA (hgc₀.trans (hc₀₁.trans hc₁₃)))) j
    exact comp₃ A hA bP B₀.basis LinearMap.id (L₀ (a (b i))) hmC
      (fun i j => height_mono (hChange.2 i j) (hHQ.trans (q_le_q hA hc₃₄))) hz l
  obtain ⟨F,hF⟩ := transportLayers (r := r) (t := t) W L hJ.surjective
    hW₀ hWdec hWbr (by rw [hker]; exact hkill)
  obtain ⟨p',hp'⟩ := transportPolynomial W L.toLinearMap F hF p hp
  have hctrl : ControlledFiltration B₀ A D F := by
    have hmD : ControlledCount A D m := hmC.trans
      (pMono (hCc₀.trans (hc₀₁.trans (hc₁₃.trans hc₃D))))
    refine ⟨hmD,fun i j l => height_mono (hB₀ i j l) (hHQ.trans (q_le_q hA hc₃D)),?_⟩
    intro α hα
    obtain ⟨aDim,bW,hbW⟩ := hW (totalDegree α) hα
    rw [hF]
    refine controlledImage B₀.basis A D _ L.toLinearMap hmD bW (fun i j => ?_)
    exact height_mono (comp₄ A hA b B₀.basis L.toLinearMap (bW i : E) hd hcoordL
      (fun l => height_mono (hbW i l) (q_le_q hA (hCc₀.trans (hc₀₄.trans hc₄₅)))) j)
      (q_le_q hA hc₆D)
  have hgrid' : (Y.lattice : Set N.G) =
      (fun z => N.exp (a (b.equivFun.symm z))) '' Grid d q := by
    simpa only [hex] using hgrid
  refine ⟨N,P,a,q,Y,Z,m,B₀,f,π,L,J,F,p',hmd,hctrl,hqpos,
    hqbound.trans (q_le_q hA (hgc₀.trans (hc₀₁.trans (hc₁₃.trans hc₃D)))),
    hgrid',hYS,hπ,hImage,hker,hJ,
    (fun i j => height_mono (hcoordJ i j) (q_le_q hA (hc₅₆.trans hc₆D))),
    hπexp,hfexp,hfΓ,(fun α _ => hF α),hp',?_⟩
  intro Index O hSup hLip hInvariant
  have hleft u g (hg' : π g = 1) x :
      O u (fun j => QuotientGroup.mk (f j (g * x))) =
        O u (fun j => QuotientGroup.mk (f j x)) := by
    obtain ⟨z,rfl⟩ : ∃ z, N.exp (a z) = g :=
      ⟨a.symm (N.log g),by rw [a.apply_symm_apply]; exact (Bch.diffeomorphism N).2.1 g⟩
    have hz : z ∈ I := by
      rw [hπexp] at hg'
      have hz' : L z = 0 := (Bch.diffeomorphism P).1.injective
        (hg'.trans (ExpDerivative.exponential P).1.1.symm)
      change z ∈ I.toSubmodule
      rw [← hker]
      exact hz'
    simpa only [map_mul,hfexp] using hInvariant u ⟨z,hz⟩ x
  have hright u g (hg' : g ∈ Y.lattice) x :
      O u (fun j => QuotientGroup.mk (f j (x * g))) =
        O u (fun j => QuotientGroup.mk (f j x)) := by
    simp only [map_mul,QuotientGroup.mk_mul_of_mem _ (hfΓ _ _ hg')]
  choose H hH using fun u => descend_to_image_lattice π hπ Y.lattice Z.lattice hImage.symm
    (fun g => O u (fun j => QuotientGroup.mk (f j g))) (hleft u) (hright u)
  refine ⟨H,?_,hH⟩
  intro u
  let M := Q A c₇
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 2).trans (two_le_q hA c₇)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hCM : Q A C ≤ M := q_le_q hA (hCc₀.trans (hc₀₄.trans (hc₄₅.trans (hc₅₆.trans hc₆₇))))
  let M₀ := ⌈Q A C⌉₊
  have hstep j g (hg : ‖ChartSpec.logCoords (B j).basis g‖ ≤ 1) :
      (B j).stepCost 1 g ≤ M * ‖ChartSpec.logCoords (B j).basis g‖ := by
    have hBasis i l a := height_mono ((hG j).2.2.1 i l a) (Nat.le_ceil (Q A C))
    refine (stepBound (G j) (d' j) M₀ (X j) (B j) (hG j).1 (ceil_q hA C).1 hBasis g hg).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((hsBound A (d' j) M₀ hA (ceil_q hA C).1 (hG j).2.1 (ceil_q hA C).2).trans
        (q_le_q hA ((le_max_left cs n).trans (le_max_right c₆ _)))) (norm_nonneg _)
  let v j i := e j (J (B₀.basis i))
  have hv j i : ‖(B j).basis.equivFun (v j i)‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hMpos.le).mpr
    intro l
    have hh := comp₄ A hA b (B j).basis (e j).toLinearMap (J (B₀.basis i)) hd
      (fun i l => height_mono ((hG j).2.2.2 i l)
        (q_le_q hA (hCc₀.trans (hc₀₄.trans hc₄₅)))) (hcoordJ i) l
    obtain ⟨q,hq,hheight⟩ := hh
    change ‖(B j).basis.repr ((e j).toLinearMap (J (B₀.basis i))) l‖ ≤ M
    rw [← hq]
    exact ((rational_norm_le_height q).trans hheight).trans (q_le_q hA hc₆₇)
  have hlift i (δ : ℝ) : ∃ g, π g = P.exp (δ • B₀.basis i) ∧
      ∀ j, f j g = (G j).exp (δ • v j i) := by
    refine ⟨N.exp (a (δ • J (B₀.basis i))), ?_,fun j => ?_⟩
    · rw [hπexp,map_smul,hJ]
    · rw [hfexp,map_smul]
  let R := M * ((n : ℝ) * (M * M))
  refine ⟨M, (m : ℝ) * R, hMpos.le, by dsimp [R]; positivity, ?_, ?_, ?_⟩
  · have hmM : (m : ℝ) ≤ M := hmC.trans ((power_le_Q A C).trans hCM)
    have hnM : (n : ℝ) ≤ M := ((count_le_power hA n).trans (power_le_Q A n)).trans
      (q_le_q hA ((le_max_right cs n).trans (le_max_right c₆ _)))
    have hR : (m : ℝ) * R ≤ M ^ 5 := by
      calc
        _ ≤ M * (M * (M * (M * M))) := by dsimp [R]; gcongr
        _ = _ := by ring
    have hMpow : M ≤ M ^ 5 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hM (by decide : 1 ≤ 5))
    have hpow := Q_pow_le hA c₇ 5
    calc
      _ ≤ Q A (c₇+5) + Q A (c₇+5) :=
        add_le_add (hMpow.trans hpow) (hR.trans hpow)
      _ = 2 * Q A (c₇+5) := by ring
      _ ≤ Q A D := two_mul_q hA (c₇+5)
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := hπ g
    rw [hH]
    exact (hSup u _).trans hCM
  · apply InvMulti.observableLipschitzFromRadial B₀ (H u) M⁻¹ R (inv_pos.mpr hMpos)
      (by dsimp [R]; positivity)
    intro i δ hδ x
    obtain ⟨g, rfl⟩ := hπ x
    obtain ⟨y, hy, hey⟩ := hlift i δ
    rw [← hy, ← map_mul, hH, hH]
    have hdist j :
        (B j).quotientDistance (QuotientGroup.mk (f j (y * g)))
          (QuotientGroup.mk (f j g)) ≤ M * M * |δ| := by
      rw [map_mul, hey]
      exact radial_quotient_distance (B j) hMpos (hstep j) hMpos.le
        (v j i) (hv j i) δ hδ (f j g)
    calc
      _ ≤ Q A C * ∑ j, (B j).quotientDistance
          (QuotientGroup.mk (f j (y * g))) (QuotientGroup.mk (f j g)) := hLip u _ _
      _ ≤ M * ∑ _j : Fin n, M * M * |δ| :=
        mul_le_mul hCM (Finset.sum_le_sum fun j _ => hdist j)
          (Finset.sum_nonneg fun _ _ => quotientDistance_nonneg ..) hMpos.le
      _ = R * |δ| := by simp [R, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Products of controlled factor observables give jointly controlled observables. -/
theorem productQuotient : productQuotientStatement.{c} := by
  classical
  intro s k K t r n C
  let C' := C+n+2
  obtain ⟨D, hD⟩ := jointQuotient.{c} s k K t r n C'
  refine ⟨D, ?_⟩
  intro A hA E _ _ _ _ d b S G d' X B e W I p hs hS₀ hS₁ hSdec hStriv hSbr
    hd hb hS hG hW₀ hWdec hWbr hW hI hcentral hkill hp
  have hCC' : C ≤ C' := by dsimp [C']; omega
  have hQ := q_le_q hA hCC'
  have hcount {m : ℕ} (hm : ControlledCount A C m) : ControlledCount A C' m :=
    hm.trans (pow_le_pow_right₀ (by linarith) hCC')
  have hBasis {T : Submodule ℝ E} (hT : HasRationalBasis b T (Q A C)) :
      HasRationalBasis b T (Q A C') := by
    obtain ⟨m, a, ha⟩ := hT
    exact ⟨m, a, fun i j => height_mono (ha i j) hQ⟩
  obtain ⟨N,P,a,q,Y,Z,m,B₀,f,π,L,J,F,p',hmd,hctrl,hqpos,hqbound,hgrid,hYS,hπ,
      hImage,hker,hJ,hcoordJ,hπexp,hfexp,hfΓ,hF,hp',hjoint⟩ :=
    hD A hA b S G d' X B e W I p hs hS₀ hS₁ hSdec hStriv hSbr (hcount hd)
      (fun i j l => height_mono (hb i j l) hQ) (fun i hi => hBasis (hS i hi))
      (fun j => by
        obtain ⟨hj, hdj, hBj, hej⟩ := hG j
        exact ⟨hj, hcount hdj, fun i l a => height_mono (hBj i l a) hQ,
          fun i l => height_mono (hej i l) hQ⟩)
      hW₀ hWdec hWbr (fun i hi => hBasis (hW i hi)) (hBasis hI) hcentral hkill hp
  refine ⟨N,P,a,q,Y,Z,m,B₀,f,π,L,J,F,p',hmd,hctrl,hqpos,hqbound,hgrid,hYS,hπ,
    hImage,hker,hJ,hcoordJ,hπexp,hfexp,hfΓ,hF,hp',?_⟩
  intro Index O hO hInvariant
  let O' (u : Index) (x : ∀ j, (X j).Quotient) := ∏ j, O u j (x j)
  have hM : 1 ≤ Q A C := (by norm_num : (1 : ℝ) ≤ 2).trans (two_le_q hA C)
  have hM₀ : 0 ≤ Q A C := zero_le_one.trans hM
  have hsup u j x : ‖O u j x‖ ≤ Q A C := by
    obtain ⟨S,L,hS,hL,hSum,hSup,_⟩ := hO u j
    exact (hSup x).trans (by linarith)
  apply hjoint O' ?_ ?_ (fun u z g => hInvariant u z (fun j => f j g))
  · intro u x
    change ‖∏ j, O u j (x j)‖ ≤ Q A C'
    rw [norm_prod]
    calc
      _ ≤ Q A C ^ n := (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => hsup u j (x j))).trans_eq (by simp)
      _ ≤ Q A (C+n) := Q_pow_le hA C n
      _ ≤ Q A C' := q_le_q hA (by dsimp [C']; omega)
  · intro u x y
    let σ := ∑ j, (B j).quotientDistance (x j) (y j)
    have hσ : 0 ≤ σ := Finset.sum_nonneg fun _ _ => quotientDistance_nonneg ..
    have hdiff j : ‖O u j (x j) - O u j (y j)‖ ≤ Q A C * σ := by
      obtain ⟨S,L,hS,hL,hSum,_,hLip⟩ := hO u j
      refine (hLip _ _).trans (mul_le_mul (by linarith) ?_
        (quotientDistance_nonneg ..) hM₀)
      exact Finset.single_le_sum (f := fun i => (B i).quotientDistance (x i) (y i))
        (fun i _ => quotientDistance_nonneg ..) (Finset.mem_univ j)
    have hprod := norm_prod_sub_le Finset.univ (fun j => O u j (x j))
      (fun j => O u j (y j)) hM (mul_nonneg hM₀ hσ) (fun j _ => hsup u j (x j))
      (fun j _ => hsup u j (y j)) (fun j _ => hdiff j)
    have hn : (n : ℝ) ≤ Q A n := (count_le_power hA n).trans (power_le_Q A n)
    have hfactor : (n : ℝ) * Q A C ^ (n+1) ≤ Q A C' := by
      refine (mul_le_mul hn (Q_pow_le hA C (n+1)) (by positivity)
        (Real.exp_pos _).le).trans ?_
      have hmul := q_mul_q hA n (C+(n+1))
      rw [max_eq_right (show n ≤ C+(n+1) by omega)] at hmul
      simpa only [C', ← Nat.add_assoc] using hmul
    calc
      _ ≤ ((n : ℝ) * Q A C ^ (n+1)) * σ := by
        simpa only [O', Finset.card_univ, Fintype.card_fin, pow_succ, mul_assoc] using hprod
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hσ

end

end LocalUniformity.PolarControlledQuotient
