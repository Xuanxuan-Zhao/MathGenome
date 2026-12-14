import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Vertical
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalBias
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalPullback
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Vertical

open MeasureTheory StateSpec FiberSpec InvSizeSpec VerticalModelsSpec
open FilteredLieGroup (AdaptedPolynomial)
open scoped BigOperators

universe u v
noncomputable section

private theorem power_mono {τ : ℝ} (hτ : 2 ≤ τ) {a b : ℕ} (h : a ≤ b) :
    τ ^ a ≤ τ ^ b := pow_le_pow_right₀ (by linarith) h

private theorem Q_mono {τ : ℝ} (hτ : 2 ≤ τ) {a b : ℕ} (h : a ≤ b) :
    Q τ a ≤ Q τ b := Real.exp_le_exp.mpr (power_mono hτ h)

private theorem power_le_Q {τ : ℝ} (a : ℕ) : τ ^ a ≤ Q τ a :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

private theorem one_le_Q {τ : ℝ} (hτ : 0 ≤ τ) (a : ℕ) : 1 ≤ Q τ a :=
  Real.one_le_exp (pow_nonneg hτ _)

private theorem nat_le_power {τ : ℝ} (hτ : 2 ≤ τ) (j : ℕ) : (j : ℝ) ≤ τ ^ j :=
  (by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le : (j : ℝ) ≤ (2 : ℝ) ^ j).trans
    (pow_le_pow_left₀ (by norm_num) hτ _)

private theorem Q_pow_bound {τ : ℝ} (hτ : 2 ≤ τ) (a b j : ℕ) (hj : (j : ℝ) ≤ τ ^ b) :
    Q τ a ^ j ≤ Q τ (a + b) := by
  change Real.exp (τ ^ a) ^ j ≤ Real.exp (τ ^ (a + b))
  rw [← Real.exp_nat_mul, pow_add]
  apply Real.exp_le_exp.mpr
  rw [mul_comm (j : ℝ)]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

private theorem powers_add {τ : ℝ} (hτ : 2 ≤ τ) (a b : ℕ) :
    τ ^ a + τ ^ b ≤ τ ^ (max a b + 1) := by
  calc
    _ ≤ τ ^ max a b + τ ^ max a b :=
      add_le_add (power_mono hτ (le_max_left ..)) (power_mono hτ (le_max_right ..))
    _ = τ ^ max a b * 2 := by ring
    _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hτ (by positivity)

private theorem Q_mul_bound {τ : ℝ} (hτ : 2 ≤ τ) (a b : ℕ) :
    Q τ a * Q τ b ≤ Q τ (max a b + 1) := by
  change Real.exp (τ ^ a) * Real.exp (τ ^ b) ≤ Real.exp (τ ^ (max a b + 1))
  exact (Real.exp_add _ _).ge.trans (Real.exp_le_exp.mpr (powers_add hτ a b))

private theorem entry_mono {x h h' : ℝ} (hh : h ≤ h') :
    RationalEntryHeightAtMost x h → RationalEntryHeightAtMost x h' :=
  fun ⟨z, hz, h⟩ => ⟨z, hz, h.trans hh⟩

private theorem subgroupHeight_mono {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d} {K : Subgroup G.G}
    {h h' : ℝ} (hh : h ≤ h') : B.subgroupHeightAtMost K h → B.subgroupHeightAtMost K h' := by
  rintro ⟨hK, W, r, b, hb, he⟩
  exact ⟨hK, W, r, b, hb, fun i j => entry_mono hh (he i j)⟩

private theorem subgroupHeight_floor {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d} {K : Subgroup G.G}
    {h : ℝ} (hh : 0 ≤ h) (hK : B.subgroupHeightAtMost K h) :
    B.subgroupHeightAtMost K ⌊h⌋₊ := by
  obtain ⟨hK, W, r, b, hb, he⟩ := hK
  refine ⟨hK, W, r, b, hb, fun i j => ?_⟩
  obtain ⟨z, hz, h⟩ := he i j
  exact ⟨z, hz, by exact_mod_cast (Nat.le_floor_iff hh).mpr h⟩

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word

/-- Use the grids of the specified lattice to form the ambient model needed by the
intrinsic coordinate construction. Its subgroup data come from the original state. -/
private theorem models_from_cover (k a₀ : ℕ) :
    ∃ a₁ : ℕ, ∀ τ : ℝ, 2 ≤ τ →
    ∀ {G : NilpotentLieGroup.{u,v}} {d M Q₀ : ℕ} {X : FilteredNilmanifold G k}
      {T : TranslatedGrids} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
      {a : ↑T.labels → IntegerSequence} (A : Family T B F a Q₀) (L : Cover A),
    1 ≤ M → Q₀ ≤ M → ControlledCount τ a₀ d → (M : ℝ) ≤ Q τ a₀ →
    ChartSpec.RationalBasis B.basis M →
    (∃ outer inner : ℕ, (outer : ℝ) ≤ Q τ a₀ ∧ (inner : ℝ) ≤ Q τ a₀ ∧
      GridsSpec.HasLogarithmicGrids B.basis L.star outer inner) →
    ∃ (N : ℕ) (D : IntrinsicModel A.model L.star N),
      1 ≤ N ∧ (N : ℝ) ≤ Q τ a₁ ∧ Nonempty (CentralTower D.basis A.K N) := by
  obtain ⟨Cg, hreduce⟩ := Grids.adaptedBasisFromGrids.{u,v} k k
  obtain ⟨Cm, hmodels⟩ := VerticalModels.models.{u,v} k
  obtain ⟨ag, hg⟩ := Grids.budget.2.2 Cg a₀ a₀
  obtain ⟨am, hm⟩ := Grids.budget.2.2 Cm a₀ ag
  refine ⟨am, ?_⟩
  intro τ hτ G d M Q₀ X T B F a A L hM hQ₀ hd hMτ hB
  rintro ⟨outer, inner, ho, hi, hgrid⟩
  let M₀ := max M (max outer inner)
  have hM₀ : M ≤ M₀ := le_max_left ..
  have hM₀pos : 1 ≤ M₀ := hM.trans hM₀
  have hM₀τ : (M₀ : ℝ) ≤ Q τ a₀ := by
    simpa only [M₀, Nat.cast_max, max_le_iff] using ⟨hMτ, ho, hi⟩
  obtain ⟨F₀, _⟩ := Bch.logarithmFiltration G k X.toFilteredLieGroup
  obtain ⟨Xstar, Bs, hstar, _, _, hchange, hBs⟩ := hreduce G d M₀ X.toFilteredLieGroup
    L.star B.basis (lowerCentral_trivial F₀) hM₀pos
    (fun i j l => entry_mono (by exact_mod_cast hM₀) (hB i j l))
    (GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag B)
    inner outer ((le_max_right ..).trans (le_max_right ..))
    ((le_max_left ..).trans (le_max_right ..)) hgrid
  let M₁ := GridsSpec.budget d M₀ Cg
  have h01 : M₀ ≤ M₁ := GridsInducedCoordinates.inputHeight_le_budget hM₀pos
  have hM₁ : 1 ≤ M₁ := hM₀pos.trans h01
  have hQ₁ : (Q₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hQ₀.trans (hM₀.trans h01)
  let A₁ : SubgroupModel X B M₁ := {
    H := A.model.H
    Y := A.model.Y
    incl := A.model.incl
    embedding := A.model.embedding
    lattice_eq := A.model.lattice_eq
    layer_le := A.model.layer_le
    height := subgroupHeight_mono hQ₁ A.model.height
    layer_height := fun i => subgroupHeight_mono hQ₁ (A.model.layer_height i) }
  obtain ⟨D₁, ⟨C⟩⟩ := hmodels G d M₁ X Xstar B Bs A₁ A.K A.normal A.rationalK
    (subgroupHeight_mono hQ₁ A.heightK) hM₁
    (fun i j l => entry_mono (by exact_mod_cast hM₀.trans h01) (hB i j l)) hBs hchange
  let N := GridsSpec.budget d M₁ Cm
  let D : IntrinsicModel A.model L.star N := {
    Y := D₁.Y
    dim := D₁.dim
    basis := D₁.basis
    dim_le := D₁.dim_le
    lattice_eq := D₁.lattice_eq.trans (congrArg (Subgroup.comap A.model.incl) hstar)
    filtration_eq := D₁.filtration_eq
    nilpotence := D₁.nilpotence
    rationalBasis := D₁.rationalBasis
    inclLie := D₁.inclLie
    incl_exp := D₁.incl_exp
    incl_height := D₁.incl_height }
  exact ⟨N, D, hM₁.trans (GridsInducedCoordinates.inputHeight_le_budget hM₁),
    hm τ d M₁ hτ hM₁ hd (hg τ d M₀ hτ hM₀pos hd hM₀τ), ⟨C⟩⟩

private theorem smooth_mono {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {g : ℝ → G.G} {I : ShortInterval} {Q₁ Q₂ : ℝ} (h : Q₁ ≤ Q₂) :
    B.smoothOn g I Q₁ → B.smoothOn g I Q₂ := by
  rintro ⟨ha, hI, c, hc, he⟩
  exact ⟨ha, hI, c, fun i => (hc i).trans h, he⟩

private theorem denominator_mono {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {g : ℝ → G.G} {Q₁ Q₂ : ℝ} (h : Q₁ ≤ Q₂) :
    B.denominatorAtMost g Q₁ → B.denominatorAtMost g Q₂ := by
  rintro ⟨ha, q, hq, hqQ, c, hc, he⟩
  exact ⟨ha, q, hq, hqQ.trans h, c, hc, he⟩

private theorem observable_of_bounds {k d : ℕ}
    (X : FiniteModelsSpec.Model.{u,v} k d) {F : X.space.Quotient → ℂ} {L : ℝ}
    (hL : 0 ≤ L) (h : InvVerticalSpec.ObservableBounds X.basis 1 L F) :
    FiniteModelsSpec.Observable X (1 + L) F := by
  let : Nonempty X.space.Quotient := ⟨QuotientGroup.mk 1⟩
  have hSup : (⨆ x, ‖F x‖) ≤ 1 := ciSup_le h.1
  have hInf : sInf {C : ℝ | 0 ≤ C ∧
      ∀ x y, ‖F x - F y‖ ≤ C * X.basis.quotientDistance x y} ≤ L :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨hL, h.2⟩
  exact ⟨h.1, ⟨L, hL, h.2⟩, add_le_add hSup hInf⟩

private def projectPolynomial {H : NilpotentLieGroup.{u,v}} {k d N : ℕ}
    {Y : FilteredNilmanifold H k} {D : AdaptedIntegralBasis Y d}
    {U V : Subgroup H.G} (W : QuotientModel D U V N) (p : Y.AdaptedPolynomial) :
    W.Z.AdaptedPolynomial :=
  ⟨fun i => W.projLie (p.coefficient i), fun i => W.proj_layer i _ (p.mem_layer i)⟩

private theorem projectPolynomial_eval {H : NilpotentLieGroup.{u,v}} {k d N : ℕ}
    {Y : FilteredNilmanifold H k} {D : AdaptedIntegralBasis Y d}
    {U V : Subgroup H.G} (W : QuotientModel D U V N) (p : Y.AdaptedPolynomial) (t : ℝ) :
    AdaptedPolynomial.eval (projectPolynomial W p) t = W.proj (AdaptedPolynomial.eval p t) := by
  simp only [FilteredLieGroup.AdaptedPolynomial.eval, W.proj_exp, map_sum, map_smul,
    projectPolynomial]

open VerticalProductSpec
open private sum_int_progression from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalBias

private theorem progressionMean_product {G H : NilpotentLieGroup.{u,v}} {k l m : ℕ}
    {X : FilteredNilmanifold G k} {Y : FilteredNilmanifold H l}
    (hk : k ≤ m) (hl : l ≤ m) (F : X.Quotient → ℂ) (J : Y.Quotient → ℂ)
    (f : ℝ → G.G) (g : ℝ → H.G) (r : ℤ) (q n : ℕ) :
    ResultVSpec.progressionMean (productObservable hk hl F J)
      (fun t => (f t, g t)) r q n =
    InvVerticalSpec.weightedMean
      (fun i : Fin n => QuotientGroup.mk (f (VerticalBiasSpec.progressionIndex r q i)))
      (fun i : Fin n => conjugate (J (QuotientGroup.mk
        (g (VerticalBiasSpec.progressionIndex r q i))))) F := by
  rw [ResultV.progressionMean_eq_sum, sum_int_progression]
  unfold InvVerticalSpec.weightedMean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [VerticalBiasSpec.progressionIndex, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_one]
  rw [add_comm (r : ℝ)]
  exact mul_comm _ _

/-- Controlled output from one label, in the original progression variable. -/
private def LabelFactors {H G : NilpotentLieGroup.{u,v}} {k l d e : ℕ}
    {Y : FilteredNilmanifold H k} {X : FilteredNilmanifold G l}
    (D : AdaptedIntegralBasis Y d) (B : AdaptedIntegralBasis X e)
    (h : ℝ → H.G) (g : ℝ → G.G) (U : Subgroup (H.G × G.G)) (I : ShortInterval) (R : ℝ) : Prop :=
  ∃ (ε₁ u₁ ρ₁ : ℝ → H.G) (ε₂ u₂ ρ₂ : ℝ → G.G),
    D.smoothOn ε₁ I R ∧ B.smoothOn ε₂ I R ∧
    D.denominatorAtMost ρ₁ R ∧ B.denominatorAtMost ρ₂ R ∧
    Y.IsAdapted u₁ ∧ X.IsAdapted u₂ ∧ (∀ t, (u₁ t, u₂ t) ∈ U) ∧
    ∀ t, (h t, g t) = (ε₁ t, ε₂ t) * (u₁ t, u₂ t) * (ρ₁ t, ρ₂ t)

private def LayerBounds {H G : NilpotentLieGroup.{u,v}} {k l d e : ℕ}
    {Y : FilteredNilmanifold H k} {X : FilteredNilmanifold G l}
    (D : AdaptedIntegralBasis Y d) (B : AdaptedIntegralBasis X e)
    (S : Subgroup (H.G × G.G)) (N : ℝ) : Prop :=
  ∀ i : ℕ, let Sᵢ := S ⊓ (Y.layer i).prod (X.layer i)
    IsRationalSubgroup (Y.lattice.prod X.lattice) Sᵢ ∧
      VerticalSpec.ProductSubgroupHeight D.basis B.basis Sᵢ N

private theorem length_for_resultV {τ H : ℝ} (hτ : 2 ≤ τ) (hH : 0 < H)
    (a C d e n : ℕ) (hd : (d : ℝ) ≤ τ ^ a) (he : (e : ℝ) ≤ τ ^ a)
    (hsize : H / Q τ a ≤ (n : ℝ))
    (hlen : τ ^ (max a ((a + 7) * C) + 1) ≤ Real.log H) :
    let D := 2 + ((d + e : ℕ) : ℝ) + Real.log (2 * (2 * Q τ a) / (1 / (20 * Q τ a)))
    D ^ C ≤ τ ^ ((a + 7) * C) ∧ D ^ C ≤ Real.log (n : ℝ) := by
  let S := Q τ a
  have hS : 0 < S := Real.exp_pos _
  have hpow : 1 ≤ τ ^ a := one_le_pow₀ (by linarith)
  have hd₀ : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have he₀ : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log (2 * (2 * S) / (1 / (20 * S))) = Real.log 80 + 2 * τ ^ a := by
    rw [show 2 * (2 * S) / (1 / (20 * S)) = 80 * (S * S) by field_simp; ring]
    rw [Real.log_mul (by norm_num : (80 : ℝ) ≠ 0) (mul_ne_zero hS.ne' hS.ne'),
      Real.log_mul hS.ne' hS.ne']
    change _ + (Real.log (Real.exp (τ ^ a)) + Real.log (Real.exp (τ ^ a))) = _
    rw [Real.log_exp]
    ring
  have hlog₀ : 0 ≤ Real.log (80 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog₁ : Real.log (80 : ℝ) ≤ 80 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hbase : 2 + ((d + e : ℕ) : ℝ) + Real.log (2 * (2 * S) / (1 / (20 * S))) ≤
      τ ^ (a + 7) := by
    rw [hlog, Nat.cast_add, pow_add]
    have h128 : (128 : ℝ) ≤ τ ^ 7 := by
      exact (by norm_num : (128 : ℝ) = 2 ^ 7).le.trans (pow_le_pow_left₀ (by norm_num) hτ _)
    calc
      _ ≤ τ ^ a * 128 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h128 (by positivity)
  have hbase₀ : 0 ≤ 2 + ((d + e : ℕ) : ℝ) + Real.log (2 * (2 * S) / (1 / (20 * S))) := by
    rw [hlog, Nat.cast_add]
    positivity
  have hnlog := Real.log_le_log (div_pos hH hS) hsize
  rw [Real.log_div hH.ne' hS.ne'] at hnlog
  change Real.log H - Real.log (Real.exp (τ ^ a)) ≤ _ at hnlog
  rw [Real.log_exp] at hnlog
  have hD : _ ≤ τ ^ ((a + 7) * C) := calc
    _ ≤ (τ ^ (a + 7)) ^ C := pow_le_pow_left₀ hbase₀ hbase _
    _ = τ ^ ((a + 7) * C) := (pow_mul ..).symm
  exact ⟨hD, hD.trans (by linarith [powers_add hτ a ((a + 7) * C)])⟩

set_option maxHeartbeats 600000 in
/-- Apply the line factorization on a retained progression and pull it back in the
original variable. The height budget for induced layers is independent of the label. -/
private theorem factor_of_bias (k l a : ℕ) :
    ∃ c b A C : ℕ, ∀ τ : ℝ, 2 ≤ τ →
    ∀ {H G : NilpotentLieGroup.{u,v}} {d e N M : ℕ}
      {Y : FilteredNilmanifold H k} {X : FilteredNilmanifold G l}
      (D : AdaptedIntegralBasis Y d) (B : AdaptedIntegralBasis X e)
      {K U V : Subgroup H.G} (W : QuotientModel D U V N),
    1 ≤ N → (N : ℝ) ≤ Q τ a → (M : ℝ) ≤ Q τ a →
    ControlledCount τ a d → ControlledCount τ a e → U ≤ K →
    ChartSpec.RationalBasis D.basis N → ChartSpec.RationalBasis B.basis M →
    ∀ (F : W.Z.Quotient → ℂ) (J : X.Quotient → ℂ) (z : W.centralSpace) (m : ℤ),
    InvVerticalSpec.ObservableBounds W.basis 1 (Q τ a) F →
    InvVerticalSpec.ObservableBounds B 1 (Q τ a) J →
    HasCentralFrequency W.Z (z : W.R.Algebra) m F → m ≠ 0 → |(m : ℝ)| ≤ Q τ a →
    (∀ j, RationalEntryHeightAtMost (W.basis.basis.repr (z : W.R.Algebra) j) (Q τ a)) →
    ∀ (h : Y.AdaptedPolynomial) (g : X.AdaptedPolynomial) (L : ℝ)
      (r : ℤ) (q n : ℕ),
    0 < L → τ ^ b ≤ Real.log L → 0 < q → (q : ℝ) ≤ Q τ a → 0 < n →
    L / Q τ a ≤ (n : ℝ) → |(r : ℝ)| ≤ Q τ a * L →
    precision τ a ≤ ‖InvVerticalSpec.weightedMean
      (fun i : Fin n => QuotientGroup.mk (W.proj (AdaptedPolynomial.eval h (VerticalBiasSpec.progressionIndex r q i))))
      (fun i : Fin n => conjugate (J (QuotientGroup.mk
        (AdaptedPolynomial.eval g (VerticalBiasSpec.progressionIndex r q i))))) F‖ →
    ∃ S : Subgroup (H.G × G.G), ¬ K.prod (⊥ : Subgroup G.G) ≤ S ∧
      LayerBounds D B S (GridsSpec.budget (d + e) ⌊Q τ A⌋₊ C) ∧
      LabelFactors D B (AdaptedPolynomial.eval h) (AdaptedPolynomial.eval g) S ⟨0, L⟩ (Q τ c) := by
  classical
  let t := max k l
  have hk : k ≤ t := le_max_left ..
  have hl : l ≤ t := le_max_right ..
  obtain ⟨CV, hV⟩ := VerticalProduct.factorization.{u,v,u,v} t
  obtain ⟨CG, hG⟩ := VerticalPullback.geometry.{u,v} k l
  let bV := (a + 7) * CV
  let A := max (a + (a + a)) (max bV ((t + 1) * 2 ^ t))
  let c := A + (4 + 2 * t)
  refine ⟨c, max a bV + 1, A, CG, ?_⟩
  intro τ hτ H G d e N M Y X D B K U V W hN hNa hMa hd he hUK hD hB F J z m
    hF hJ hf hm hmR hz h g L r q n hL hLong hq hqa hn hLen hOff hMean
  let R := Q τ a
  let P := Q τ A
  let QV := Q τ bV
  let δ : ℝ := 1 / (20 * R)
  let I : ShortInterval := ⟨0, L⟩
  have hR : 1 ≤ R := one_le_Q (by linarith) _
  have hQV₀ : 0 ≤ QV := (Real.exp_pos _).le
  have hP : 1 ≤ P := one_le_Q (by linarith) _
  have haA : a ≤ A := (Nat.le_add_right _ _).trans (le_max_left ..)
  have hRP : R ≤ P := Q_mono hτ haA
  have hVle : QV ≤ P := Q_mono hτ ((le_max_left ..).trans (le_max_right ..))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδsmall : δ < 1 / 10 := by
    dsimp [δ]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hδmean : δ ≤ precision τ a :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < R) (by linarith)
  let A₁ : FiniteModelsSpec.Model.{u,v} k W.dim := ⟨W.R, W.Z, W.basis⟩
  let A₂ : FiniteModelsSpec.Model.{u,v} l e := ⟨G, X, B⟩
  have hobs {j f : ℕ} (B₀ : FiniteModelsSpec.Model.{u,v} j f) {φ : B₀.space.Quotient → ℂ}
      (hφ : InvVerticalSpec.ObservableBounds B₀.basis 1 R φ) :
      FiniteModelsSpec.Observable B₀ (2 * R) φ := by
    obtain ⟨hφ₁, hφ₂, hφ₃⟩ := observable_of_bounds B₀ (by positivity) hφ
    exact ⟨hφ₁, hφ₂, hφ₃.trans (by linarith)⟩
  have hbr₁ : A₁.basis.structureConstantsHeightAtMost (2 * R) :=
    fun i j l => entry_mono (hNa.trans (by linarith)) (W.rationalBasis i j l)
  have hbr₂ : A₂.basis.structureConstantsHeightAtMost (2 * R) :=
    fun i j l => entry_mono (hMa.trans (by linarith)) (hB i j l)
  let v : W.R.Algebra := z
  have hv : v ≠ 0 := hf.1.1
  let E := Submodule.span ℝ {v}
  let aE : Module.Basis (Fin 1) ℝ E := (Module.Basis.singleton (Fin 1) ℝ).map
    (LinearEquiv.toSpanNonzeroSingleton ℝ W.R.Algebra v hv)
  let zE : E := ⟨v, Submodule.mem_span_singleton_self v⟩
  have haE : (aE 0 : W.R.Algebra) = v := by
    simp only [aE, Module.Basis.map_apply, Module.Basis.singleton_apply]
    change (1 : ℝ) • v = v
    exact one_smul _ _
  have hLine : ResultVSpec.LineData A₁.basis E aE zE m F (2 * R) :=
    ⟨hf, hm, hmR.trans (by linarith), fun j => by
      rw [haE]
      exact entry_mono (by linarith : R ≤ 2 * R) (hz j)⟩
  have hdim : (W.dim : ℝ) ≤ τ ^ a :=
    (by exact_mod_cast W.dim_le : (W.dim : ℝ) ≤ d).trans hd
  obtain ⟨hExp, hlen⟩ := length_for_resultV hτ hL a CV W.dim e n hdim he hLen hLong
  let Qactual := Q (2 + ((W.dim + e : ℕ) : ℝ) + Real.log (2 * (2 * R) / δ)) CV
  have hQactual : Qactual ≤ QV := Real.exp_le_exp.mpr hExp
  let f := projectPolynomial W h
  have hmean : δ ≤ ‖ResultVSpec.progressionMean (productObservable hk hl F J)
      (fun s => (AdaptedPolynomial.eval f s, AdaptedPolynomial.eval g s)) r q n‖ := by
    rw [progressionMean_product]
    exact hδmean.trans (by simpa only [f, projectPolynomial_eval] using hMean)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hqn : 0 < (q : ℝ) * n := mul_pos (by linarith) hn₀
  have hLq : L / ((q : ℝ) * n) ≤ R := by
    apply (div_le_iff₀ hqn).mpr
    have h₁ := (div_le_iff₀ (by positivity : 0 < R)).mp hLen
    have h₂ : (n : ℝ) ≤ (q : ℝ) * n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq₁ hn₀.le
    rw [mul_comm R]
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by linarith))
  have hLq₂ : I.length / ((q : ℝ) * n) ≤ R ^ 2 := by
    exact hLq.trans (by rw [pow_two]; nlinarith)
  have hOffset : |(I.v - (r : ℝ)) / ((q : ℝ) * n)| ≤ R ^ 2 := by
    simp only [I, zero_sub, abs_div, abs_neg, abs_of_pos hqn]
    calc
      _ ≤ (R * L) / ((q : ℝ) * n) := div_le_div_of_nonneg_right hOff hqn.le
      _ = R * (L / ((q : ℝ) * n)) := by ring
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hLq (by positivity)
  obtain ⟨B₀, σ, S₀, ε, w, ρ, _, hσ, hS₀, _, hε, _, hρ, hfac, hw, hmiss⟩ :=
    hV A₁ A₂ hk hl E aE zE m F J f g (2 * R) δ r q n I (R ^ 2)
      (by linarith) hδ hδsmall hq hn hbr₁ hbr₂ (hobs A₁ hF) (hobs A₂ hJ) hLine hlen hmean
      hL (one_le_pow₀ hR) hLq₂ hOffset
  have hε' := smooth_mono (show SubstituteSpec.smoothBound t Qactual (R ^ 2) ≤
      SubstituteSpec.smoothBound t QV (R ^ 2) by unfold SubstituteSpec.smoothBound; gcongr) hε
  have hρ' := denominator_mono (mul_le_mul_of_nonneg_right hQactual (by positivity : 0 ≤ (q : ℝ) ^ t)) hρ
  obtain ⟨x, hx, hx₁, hxS⟩ := VerticalPullback.omitted_central_element W E zE hv z.property S₀ hmiss
  let S := S₀.comap (W.proj.prodMap (MonoidHom.id G.G))
  obtain ⟨hS, ε₁, u₁, ρ₁, ε₂, u₂, ρ₂, hε₁, hε₂, hρ₁, hρ₂, hu₁, hu₂, hu, hprod⟩ :=
    VerticalPullback.factorization B W hk hl B₀ σ hσ hN hUK S₀ x hx hx₁ hxS h g ε w ρ I
      (SubstituteSpec.smoothBound t QV (R ^ 2)) (QV * (q : ℝ) ^ t) hε' hρ' hw
      (fun s => (by simpa only [f, projectPolynomial_eval] using hfac s))
  have hFloor {j : ℕ} (hj : (j : ℝ) ≤ P) : j ≤ ⌊P⌋₊ := Nat.le_floor_iff (by positivity) |>.mpr hj
  have hNh := hFloor (hNa.trans hRP)
  have hMh := hFloor (hMa.trans hRP)
  have hS₀P := subgroupHeight_floor (by positivity : 0 ≤ P) (subgroupHeight_mono (hQactual.trans hVle) hS₀)
  have hLayers : LayerBounds D B S (GridsSpec.budget (d + e) ⌊P⌋₊ CG) :=
    hG D B W hk hl B₀ σ hσ _ (hN.trans hNh) hNh
      (fun i j l => entry_mono (by exact_mod_cast hNh) (hD i j l))
      (fun i j l => entry_mono (by exact_mod_cast hMh) (hB i j l)) S₀ hS₀P
  have hdP : (d : ℝ) ≤ P := (hd.trans (power_le_Q _)).trans hRP
  have hconst : (((t + 1) * 2 ^ t : ℕ) : ℝ) ≤ P :=
    ((nat_le_power hτ _).trans (power_le_Q _)).trans
      (Q_mono hτ ((le_max_right ..).trans (le_max_right ..)))
  have hpow {j : ℕ} (hj : j ≤ 4 + 2 * t) : P ^ j ≤ Q τ c :=
    (pow_le_pow_right₀ hP hj).trans (Q_pow_bound hτ A _ _ (nat_le_power hτ _))
  have hεB : SubstituteSpec.smoothBound t QV (R ^ 2) ≤ P ^ (2 + 2 * t) := by
    unfold SubstituteSpec.smoothBound
    rw [pow_add, pow_two P, pow_mul P 2 t]
    have hcoeff : ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t ≤ P := by exact_mod_cast hconst
    gcongr
  have hεA : (d : ℝ) * N * SubstituteSpec.smoothBound t QV (R ^ 2) ≤ Q τ c := by
    refine le_trans ?_ (hpow (j := 4 + 2 * t) le_rfl)
    calc
      _ ≤ P * P * P ^ (2 + 2 * t) := by
        apply mul_le_mul (mul_le_mul hdP (hNa.trans hRP) (by positivity) (by linarith)) hεB
        · unfold SubstituteSpec.smoothBound
          positivity
        · positivity
      _ = P ^ (4 + 2 * t) := by
        rw [show 4 + 2 * t = 2 + (2 + 2 * t) by omega, pow_add P 2 (2 + 2 * t), pow_two]
  have hND : ((N ^ (d * d) : ℕ) : ℝ) ≤ P := by
    rw [Nat.cast_pow]
    have hd₂ : ((d * d : ℕ) : ℝ) ≤ τ ^ (a + a) := by
      rw [Nat.cast_mul, pow_add]
      exact mul_le_mul hd hd (by positivity) (by positivity)
    exact ((pow_le_pow_left₀ (by positivity) hNa _).trans (Q_pow_bound hτ a (a + a) _ hd₂)).trans
      (Q_mono hτ (le_max_left ..))
  have hρB : QV * (q : ℝ) ^ t ≤ P ^ (1 + t) := by
    rw [pow_add, pow_one]
    gcongr
    exact hqa.trans hRP
  have hρA : ((N ^ (d * d) : ℕ) : ℝ) * (QV * (q : ℝ) ^ t) ≤ Q τ c := by
    calc
      _ ≤ P * P ^ (1 + t) := mul_le_mul hND hρB (mul_nonneg hQV₀ (by positivity)) (by linarith)
      _ = P ^ (2 + t) := by simp only [pow_add, pow_one, pow_two, mul_assoc]
      _ ≤ _ := hpow (by omega)
  exact ⟨S, hS, hLayers, ε₁, u₁, ρ₁, ε₂, u₂, ρ₂, smooth_mono hεA hε₁,
    smooth_mono (hεB.trans (hpow (by omega))) hε₂, denominator_mono hρA hρ₁,
    denominator_mono (hρB.trans (hpow (by omega))) hρ₂, hu₁, hu₂, hu, hprod⟩

open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalBias

set_option maxHeartbeats 900000 in
/-- The line-omitting factorization on a common subgroup for the retained labels. -/
theorem factorization : VerticalSpec.factorizationStatement.{u,v} := by
  classical
  intro k l a₀
  obtain ⟨am, hModels⟩ := models_from_cover.{u,v} k a₀
  let a₁ := max a₀ am
  obtain ⟨cb, bb, hBias⟩ := VerticalBias.bias.{u,v} k l a₁
  let a := max a₁ cb
  obtain ⟨cf, bf, af, Cf, hFactor⟩ := factor_of_bias.{u,v} k l a
  obtain ⟨ag, hBudget⟩ := Grids.budget.2.2 Cf (a + 1) af
  obtain ⟨ac, hCount⟩ := VerticalPullback.subgroupCount_exponential (a + 1) ag
  let c := max (max cf ag) (max a₁ (max cb ac + 1))
  let b := max bb bf
  refine ⟨c, b, ?_⟩
  intro τ hτ G G' d f M Q₀ X X' T B B' F Φ g' a' hM hQ₀ hd hf hMτ hB hB'
    hF hFL hΦ hΦL hNV hP hLong band ν hSub hν hBand A L hPeriod hGrid μ hμ hres
  let I : ShortInterval := ⟨0, T.V / T.P⟩
  have hI : 0 < I.length := div_pos T.positiveV T.positiveP
  have h₀₁ : a₀ ≤ a₁ := le_max_left ..
  have h₁a : a₁ ≤ a := le_max_left ..
  have hba : cb ≤ a := le_max_right ..
  have hQ₀₁ := Q_mono hτ h₀₁
  have hQ₁a := Q_mono hτ h₁a
  have hQba := Q_mono hτ hba
  have hdp : (d : ℝ) ≤ τ ^ a := hd.trans (power_mono hτ (h₀₁.trans h₁a))
  have hfp : (f : ℝ) ≤ τ ^ a := hf.trans (power_mono hτ (h₀₁.trans h₁a))
  obtain ⟨N, D, hN, hNm, ⟨C⟩⟩ := hModels τ hτ A L hM hQ₀ hd hMτ hB hGrid
  have hN₁ : (N : ℝ) ≤ Q τ a₁ := hNm.trans (Q_mono hτ (le_max_right ..))
  have hT : precision τ a₁ ≤ ‖VerticalBiasSpec.residualPairing A L μ ν Φ g'‖ :=
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (Real.exp_pos _) hQ₀₁).trans hres
  obtain ⟨s, hsCard, hsBias⟩ := hBias τ hτ B B' F Φ g' a' hM hQ₀
    (hd.trans (power_mono hτ h₀₁)) (hf.trans (power_mono hτ h₀₁)) (hMτ.trans hQ₀₁) hN₁
    hB hB' hF hFL hΦ hΦL hNV ((Q_mono hτ (le_max_left ..)).trans hP)
    ((power_mono hτ (le_max_left ..)).trans hLong) band ν hSub hν
    ((div_le_div_of_nonneg_left T.positiveP.le (Real.exp_pos _) hQ₀₁).trans hBand)
    A L (hPeriod.trans hQ₀₁) D C μ hμ hT
  have hΦobs : InvVerticalSpec.ObservableBounds B' 1 (Q τ a) Φ :=
    ⟨hΦ, fun x y => (hΦL x y).trans
      (mul_le_mul_of_nonneg_right (hMτ.trans (hQ₀₁.trans hQ₁a)) (quotientDistance_nonneg B' x y))⟩
  let M₀ := ⌊Q τ af⌋₊
  let H₀ := GridsSpec.budget (D.dim + f) M₀ Cf
  have hM₀ : 1 ≤ M₀ := (Nat.one_le_floor_iff (Q τ af)).mpr (one_le_Q (by linarith) af)
  have hH₀ : 1 ≤ H₀ := hM₀.trans (GridsInducedCoordinates.inputHeight_le_budget hM₀)
  have hDdim : (D.dim : ℝ) ≤ τ ^ a := (by exact_mod_cast D.dim_le : (D.dim : ℝ) ≤ d).trans hdp
  have hdim : ((D.dim + f : ℕ) : ℝ) ≤ τ ^ (a + 1) := by
    rw [Nat.cast_add]
    exact (add_le_add hDdim hfp).trans (by simpa only [max_self] using powers_add hτ a a)
  have hGeom : (H₀ : ℝ) ≤ Q τ ag :=
    hBudget τ _ M₀ hτ hM₀ hdim (Nat.floor_le (Real.exp_pos _).le)
  have hData (p : ↑s) : ∃ U : Subgroup (A.model.H.G × G'.G),
      ¬ A.K.prod (⊥ : Subgroup G'.G) ≤ U ∧ LayerBounds D.basis B' U H₀ ∧
      LabelFactors D.basis B' (AdaptedPolynomial.eval (A.h p.val))
        (fun m => AdaptedPolynomial.eval g' (gridSubstitution T p.val m)) U I (Q τ cf) := by
    obtain ⟨i, r, q, n, hq, hqQ, hn, hLen, hOff, _, _, _, z, m, J, hm, hmQ, hfreq,
      hz, hJ, hmean⟩ := hsBias p.val p.property
    let W := C.quotient i
    have hU : C.group i ≤ A.K := calc
      _ ≤ C.group 0 := C.decreasing (Nat.zero_le (i : ℕ))
      _ = _ := C.initial
    have hh : D.Y.IsAdapted (AdaptedPolynomial.eval (A.h p.val)) := by
      change D.Y.toFilteredLieGroup.IsAdapted _
      rw [D.filtration_eq]
      exact ⟨A.h p.val, rfl⟩
    obtain ⟨h, hh⟩ := hh
    have hg : X'.IsAdapted (fun m => AdaptedPolynomial.eval g' (gridSubstitution T p.val m)) := by
      simpa only [gridSubstitution, add_comm] using
        Word.affine G' l X'.toFilteredLieGroup (p.val.val : ℝ) (T.r p.val : ℝ) (AdaptedPolynomial.eval g') ⟨g', rfl⟩
    obtain ⟨g, hg⟩ := hg
    have hJobs : InvVerticalSpec.ObservableBounds W.basis 1 (Q τ a) J :=
      ⟨hJ.1, fun x y => (hJ.2 x y).trans
        (mul_le_mul_of_nonneg_right hQba (quotientDistance_nonneg W.basis x y))⟩
    have hbmean : precision τ a ≤ ‖InvVerticalSpec.weightedMean
        (fun j : Fin n => QuotientGroup.mk (W.proj (AdaptedPolynomial.eval h (VerticalBiasSpec.progressionIndex r q j))))
        (fun j : Fin n => conjugate (Φ (QuotientGroup.mk (AdaptedPolynomial.eval g (VerticalBiasSpec.progressionIndex r q j))))) J‖ := by
      rw [hh, hg]
      exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (Real.exp_pos _) hQba).trans hmean
    obtain ⟨U, hUK, hLayer, hFac⟩ := hFactor τ hτ D.basis B' W hN (hN₁.trans hQ₁a)
      (hMτ.trans (hQ₀₁.trans hQ₁a)) hDdim hfp hU D.rationalBasis hB'
      J Φ z m hJobs hΦobs hfreq hm (hmQ.trans hQba) (fun j => entry_mono hQba (hz j))
      h g I.length r q n hI ((power_mono hτ (le_max_right ..)).trans hLong) hq (hqQ.trans hQba) hn
      ((div_le_div_of_nonneg_left hI.le (Real.exp_pos _) hQba).trans hLen)
      (hOff.trans (mul_le_mul_of_nonneg_right hQba hI.le)) hbmean
    exact ⟨U, hUK, hLayer, by simpa only [hh, hg] using hFac⟩
  choose U hU using hData
  have hHeight (p : ↑s) : VerticalPullbackSpec.ProductSubgroupHeight D.basis.basis B'.basis (U p) H₀ := by
    change VerticalSpec.ProductSubgroupHeight D.basis.basis B'.basis (U p) H₀
    have h := (hU p).2.1 0
    simpa only [D.Y.layer_zero, X'.layer_zero, Subgroup.top_prod_top, inf_top_eq] using h.2
  have hs₀ : 0 < (s.card : ℝ) := lt_of_lt_of_le (div_pos T.positiveP (Real.exp_pos _)) hsCard
  let : Nonempty (↑s : Type) := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by exact_mod_cast hs₀)
    exact ⟨⟨p, hp⟩⟩
  obtain ⟨S₀, t, _, htCard, ht⟩ := VerticalPullback.retain_subgroup D.basis.basis B'.basis
    hH₀ (Finset.univ : Finset ↑s) Finset.univ_nonempty U hHeight
  let nc := (((2 * H₀ + 1) * H₀) ^ ((D.dim + f) * (D.dim + f)) : ℕ)
  have hnc : (0 : ℝ) < nc := by
    exact_mod_cast (show 0 < nc by dsimp only [nc]; positivity)
  have hnQ : (nc : ℝ) ≤ Q τ ac := hCount τ _ H₀ hτ hH₀ hdim hGeom
  have htCard' : (s.card : ℝ) / nc ≤ (t.card : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_coe, nc, Nat.cast_pow] using htCard
  have htP : T.P / Q τ c ≤ (t.card : ℝ) := by
    have hQ : Q τ cb * Q τ ac ≤ Q τ c :=
      (Q_mul_bound hτ cb ac).trans (Q_mono hτ ((le_max_right ..).trans (le_max_right ..)))
    calc
      _ ≤ T.P / (Q τ cb * Q τ ac) :=
        div_le_div_of_nonneg_left T.positiveP.le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hQ
      _ = (T.P / Q τ cb) / Q τ ac := (div_div ..).symm
      _ ≤ (s.card : ℝ) / nc :=
        (div_le_div_of_nonneg_left (div_nonneg T.positiveP.le (Real.exp_pos _).le) hnc hnQ).trans
          (div_le_div_of_nonneg_right hsCard hnc.le)
      _ ≤ _ := htCard'
  have ht₀ : 0 < (t.card : ℝ) := lt_of_lt_of_le (div_pos T.positiveP (Real.exp_pos _)) htP
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by exact_mod_cast ht₀)
  have hU₀ := hU p₀
  rw [ht p₀ hp₀] at hU₀
  let s' := t.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨s', D.Y, D.dim, D.basis, S₀, by simpa only [s', Finset.card_map] using htP,
    D.dim_le, D.lattice_eq, D.filtration_eq, D.inclLie.toLinearMap, ?_, D.incl_exp, ?_, ?_, hU₀.1, ?_, ?_⟩
  · intro x y hxy
    apply (Bch.diffeomorphism A.model.H).1.injective
    apply A.model.embedding.injective
    have hxy' : D.inclLie x = D.inclLie y := hxy
    exact (D.incl_exp x).symm.trans ((congrArg G.exp hxy').trans (D.incl_exp y))
  · intro i j
    exact entry_mono (hN₁.trans (Q_mono hτ ((le_max_left ..).trans (le_max_right ..)))) (D.incl_height i j)
  · intro i j r
    exact entry_mono (hN₁.trans (Q_mono hτ ((le_max_left ..).trans (le_max_right ..)))) (D.rationalBasis i j r)
  · intro i
    obtain ⟨hRat, W, j, w, hw, h₁, h₂⟩ := hU₀.2.1 i
    have hbound : (H₀ : ℝ) ≤ Q τ c := hGeom.trans (Q_mono hτ ((le_max_right ..).trans (le_max_left ..)))
    exact ⟨hRat, W, j, w, hw, fun i s => entry_mono hbound (h₁ i s),
      fun i s => entry_mono hbound (h₂ i s)⟩
  · intro p hp
    change p ∈ t.map (⟨Subtype.val, Subtype.val_injective⟩ : ↑s ↪ ↑T.labels) at hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_map.mp hp
    change i.val = p at hpi
    subst p
    have hF := (hU i).2.2
    rw [ht i hi] at hF
    obtain ⟨ε₁, u₁, ρ₁, ε₂, u₂, ρ₂, hε₁, hε₂, hρ₁, hρ₂, hu₁, hu₂, hu, hfac⟩ := hF
    have hh := Q_mono hτ ((le_max_left cf ag).trans (le_max_left ..) : cf ≤ c)
    exact ⟨ε₁, u₁, ρ₁, ε₂, u₂, ρ₂, smooth_mono hh hε₁, smooth_mono hh hε₂,
      denominator_mono hh hρ₁, denominator_mono hh hρ₂, hu₁, hu₂, hu, hfac⟩

end
end LocalUniformity.Vertical
