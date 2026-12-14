import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvLattice
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Basis.Prod
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize

namespace LocalUniformity.InvLattice

open InvLatticeSpec
open scoped ENNReal InnerProductSpace RealInnerProductSpace Matrix

noncomputable section

private theorem integerGrid_eq_span (d : ℕ) :
    integerGrid d = Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) := by
  ext x
  rw [Module.Basis.mem_span_iff_repr_mem]
  change (∃ z : Fin d → ℤ, integerCast z = x) ↔ _
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq]
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, rfl⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext hz⟩

private instance integerGrid_discrete (d : ℕ) : DiscreteTopology (integerGrid d) := by
  rw [integerGrid_eq_span]
  exact ZSpan.discreteTopology_pi_basisFun

private instance integerGrid_prod_discrete (r d : ℕ) :
    DiscreteTopology ((integerGrid r).prod (integerGrid d)) := by
  let f : ((integerGrid r).prod (integerGrid d)) → integerGrid r × integerGrid d :=
    fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
  have hc : Continuous f :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : integerGrid r × integerGrid d => z.1.val) h)
      (congrArg (fun z : integerGrid r × integerGrid d => z.2.val) h)
  exact DiscreteTopology.of_continuous_injective hc hi

private theorem latticeCoordinates_injective {r d : ℕ} {N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) :
    Function.Injective (latticeCoordinates N B) := by
  intro x y h
  have hfst : (N : ℝ) • x.fst = (N : ℝ) • y.fst :=
    WithLp.ofLp_injective _ (congrArg Prod.fst h)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hf : x.fst = y.fst := by
    have := congrArg (fun z : CoordinateSpace r => (N : ℝ)⁻¹ • z) hfst
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using this
  have hsnd : B ((N : ℝ) • x.fst) - x.snd = B ((N : ℝ) • y.fst) - y.snd :=
    WithLp.ofLp_injective _ (congrArg Prod.snd h)
  rw [hf] at hsnd
  exact WithLp.ofLp_injective _ (Prod.ext hf (sub_right_inj.mp hsnd))

private theorem jointLattice_discrete {r d : ℕ} {N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) :
    DiscreteTopology (jointLattice N B) :=
  ZLattice.comap_discreteTopology ℝ _
    (latticeCoordinates N B).continuous_of_finiteDimensional (latticeCoordinates_injective hN B)

theorem fullSliceLattice : fullSliceLatticeStatement := by
  intro r d N B S hN hS
  let E := slice S
  let := jointLattice_discrete hN B
  let hdis : DiscreteTopology (sliceLattice N B E) :=
    ZLattice.comap_discreteTopology ℝ _ continuous_subtype_val E.subtype_injective
  refine ⟨hdis, ⟨?_⟩⟩
  apply Submodule.map_injective_of_injective E.subtype_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  apply le_antisymm
  · rintro z hz
    rw [← Submodule.map_span] at hz
    obtain ⟨v, _, rfl⟩ := hz
    exact v.property
  · apply Submodule.span_le.mpr
    intro z hz
    have hzE : z ∈ E := Submodule.subset_span hz
    apply Submodule.subset_span
    exact ⟨⟨z, hzE⟩, hS z hz, rfl⟩

theorem graph : graphStatement := by
  intro r d E hsurj
  let W := verticalSpace E
  let P := (WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp E.subtype
  obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let V := ((WithLp.sndₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp E.subtype).comp s
  let T := V.toContinuousLinearMap - W.starProjection.comp V.toContinuousLinearMap
  have hT (u : CoordinateSpace r) : T u = V u - W.starProjection (V u) := rfl
  have hsF (u : CoordinateSpace r) : (s u).val.fst = u := by
    change P (s u) = u
    exact DFunLike.congr_fun hs u
  have hgraph (u : CoordinateSpace r) : WithLp.toLp 2 (u, T u) ∈ E := by
    have hproj : WithLp.toLp 2 (0, W.starProjection (V u)) ∈ E :=
      W.starProjection_apply_mem _
    have heq : (s u).val - WithLp.toLp 2 (0, W.starProjection (V u)) =
        WithLp.toLp 2 (u, T u) := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · change (s u).val.fst - 0 = u
        rw [sub_zero, hsF]
      · exact (hT u).symm
    rw [← heq]
    exact E.sub_mem (s u).property hproj
  refine ⟨T, ?_, ?_⟩
  · rintro y ⟨u, rfl⟩
    change T u ∈ Wᗮ
    rw [hT]
    exact W.sub_starProjection_mem_orthogonal _
  · intro u x
    have heq : WithLp.toLp 2 (u, x) - WithLp.toLp 2 (u, T u) =
        WithLp.toLp 2 ((0 : CoordinateSpace r), x - T u) := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · exact sub_self u
      · rfl
    change _ ↔ WithLp.toLp 2 ((0 : CoordinateSpace r), x - T u) ∈ E
    rw [← heq]
    exact ⟨fun hx => E.sub_mem hx (hgraph u),
      fun hx => (sub_add_cancel (WithLp.toLp 2 (u, x)) _ ) ▸ E.add_mem hx (hgraph u)⟩

private theorem boxProjectionCard {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (S : Finset (JointSpace r d)) {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ z ∈ S, z ∈ jointLattice N B ∧ ‖z‖ ≤ R)
    (hinj : Set.InjOn WithLp.fst (S : Set (JointSpace r d)))
    (hnonsurj : ¬ Function.Surjective
      ((WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp (slice S).subtype)) :
    (S.card : ℝ) ≤ (2 * N * R + 1) ^ (r - 1) := by
  classical
  let P := (WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp (slice S).subtype
  have hp : P.range < ⊤ := lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hnonsurj)
  obtain ⟨f, hf, hvanish⟩ := P.range.exists_dual_map_eq_bot_of_lt_top hp inferInstance
  let e := EuclideanSpace.basisFun (Fin r) ℝ
  have hnonzero : ∃ i, f (e i) ≠ 0 := by
    by_contra! h
    apply hf
    apply e.toBasis.ext
    simpa using h
  obtain ⟨i, hi⟩ := hnonzero
  have hhit (z : S) : f z.val.fst = 0 := by
    apply (Submodule.mem_bot ℝ).mp
    rw [← hvanish]
    exact ⟨_, ⟨⟨z.val, Submodule.subset_span z.property⟩, rfl⟩, rfl⟩
  have hcoord (z : S) : ∃ h : Fin r → ℤ,
      ∀ j, (h j : ℝ) = (N : ℝ) * z.val.fst j := by
    obtain ⟨h, hh⟩ := (hS z z.property).1.1
    exact ⟨h, fun j => congrFun hh j⟩
  choose h hh using hcoord
  let M : ℤ := ⌊(N : ℝ) * R⌋
  let I := Finset.Icc (-M) M
  have hM : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
  have hbound (z : S) (j : Fin r) : h z j ∈ I := by
    have hnorm : |z.val.fst j| ≤ R :=
      (PiLp.norm_apply_le _ _).trans ((WithLp.norm_fst_le _ _).trans (hS z z.property).2)
    have hb : |(h z j : ℝ)| ≤ (N : ℝ) * R := by
      rw [hh, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg N)
    rw [← Int.cast_abs] at hb
    apply Finset.mem_Icc.mpr
    exact abs_le.mp (Int.le_floor.mpr hb)
  let g : S → ({j : Fin r // j ≠ i} → I) :=
    fun z j => ⟨h z j, hbound z j⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply hinj x.property y.property
    have hother (j : Fin r) (hj : j ≠ i) : x.val.fst j = y.val.fst j := by
      have hz := congrArg (fun v : {j : Fin r // j ≠ i} → I => (v ⟨j, hj⟩).val) hxy
      have hc := congrArg (Int.cast : ℤ → ℝ) hz
      change (h x j : ℝ) = (h y j : ℝ) at hc
      rw [hh, hh] at hc
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne') hc
    have hsingle : x.val.fst - y.val.fst = (x.val.fst i - y.val.fst i) • e i := by
      apply WithLp.ofLp_injective
      funext j
      change x.val.fst j - y.val.fst j = (x.val.fst i - y.val.fst i) * e i j
      rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj, hother j hj]
    have hzero := congrArg f hsingle
    rw [map_sub, map_smul, hhit, hhit, sub_self, smul_eq_mul] at hzero
    have hei : x.val.fst i - y.val.fst i = 0 := (mul_eq_zero.mp hzero.symm).resolve_right hi
    apply WithLp.ofLp_injective
    funext j
    by_cases hj : j = i
    · subst j
      exact sub_eq_zero.mp hei
    · exact hother j hj
  have hcard := Fintype.card_le_of_injective g hg
  have hindices : Fintype.card {j : Fin r // j ≠ i} = r - 1 := by
    rw [Fintype.card_subtype_compl (· = i), Fintype.card_fin, Fintype.card_subtype_eq]
  rw [Fintype.card_coe, Fintype.card_fun, hindices, Fintype.card_coe] at hcard
  have hI : (I.card : ℝ) ≤ 2 * N * R + 1 := by
    have hIc : (I.card : ℤ) = M + 1 - (-M) :=
      Int.card_Icc_of_le (-M) M (by omega)
    have hc := congrArg (Int.cast : ℤ → ℝ) hIc
    push_cast at hc
    have hfloor : (M : ℝ) ≤ (N : ℝ) * R := Int.floor_le _
    linarith
  exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ (I.card : ℝ) ^ (r - 1)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hI _)

private theorem Q_pow_le (A : ℝ) (hA : 2 ≤ A) (C n : ℕ) :
    InvSizeSpec.Q A C ^ n ≤ InvSizeSpec.Q A (C + n) := by
  have hn : (n : ℝ) ≤ A ^ n := by
    have h := (Nat.lt_two_pow_self (n := n)).le
    exact (by exact_mod_cast h : (n : ℝ) ≤ (2 : ℝ) ^ n).trans
      (pow_le_pow_left₀ (by norm_num) hA _)
  rw [InvSizeSpec.Q, InvSizeSpec.Q, ← Real.exp_nat_mul, Real.exp_le_exp, InvSizeSpec.power,
    InvSizeSpec.power, pow_add, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem firstProjection : firstProjectionStatement := by
  intro r C
  refine ⟨C + (3 * (r - 1) + 1) + 1, ?_⟩
  intro A N d hA hN B S R hR hRmax hdense hS hinj
  classical
  by_contra hs
  have hr : r ≠ 0 := by
    intro hr
    subst r
    apply hs
    intro x
    exact ⟨0, Subsingleton.elim _ _⟩
  let Q := InvSizeSpec.Q A C
  have hQ : 2 ≤ Q := by
    have hA' : 1 ≤ A := by linarith
    have hp : 1 ≤ InvSizeSpec.power A C := one_le_pow₀ hA'
    exact (by linarith [Real.add_one_le_exp (InvSizeSpec.power A C)] :
        (2 : ℝ) ≤ Real.exp (InvSizeSpec.power A C))
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN.1
  have hbase : 2 * N * R + 1 ≤ (N : ℝ) * Q ^ 3 := by
    have hQ2 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left hQ2 (show 0 ≤ (N : ℝ) * Q by positivity)
    have h' := mul_le_mul_of_nonneg_left hRmax (show 0 ≤ 2 * (N : ℝ) by positivity)
    have h'' : (2 : ℝ) ≤ 2 * N * Q := by nlinarith
    nlinarith only [h, h', h'']
  have hcount := (boxProjectionCard hN.1 B S hR hS hinj hs).trans
    (pow_le_pow_left₀ (by positivity) hbase (r - 1))
  have hdiv := (div_le_iff₀ (show 0 < Q by positivity)).mp hdense
  have hcombine := hdiv.trans (mul_le_mul_of_nonneg_right hcount (show 0 ≤ Q by positivity))
  rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ] at hcombine
  have hcancel : (N : ℝ) ≤ Q ^ (3 * (r - 1) + 1) := by
    apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) ^ (r - 1) by positivity)
    convert hcombine using 1
    rw [← pow_succ]
    congr 1
    omega
  have hlarge := InvSize.scaleExceedsBound A (C + (3 * (r - 1) + 1))
    (C + (3 * (r - 1) + 1) + 1) N hA (by omega) hN
  exact (not_le_of_gt hlarge) (hcancel.trans (Q_pow_le A hA C _))

open MeasureTheory

private theorem fundamentalDomain_subset_of_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {K : Set E} (hK : MeasurableSet K) (hcover : ∀ x : E, ∃ l : L, x + l.val ∈ K) :
    ∃ F ⊆ K, MeasurableSet F ∧ ∀ x : E, ∃! l : L, x + l.val ∈ F := by
  classical
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  let D := ZSpan.fundamentalDomain b
  have hD : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet b
  have hu (x : E) : ∃! l : L, x + l.val ∈ D := by
    have hu' := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    change ∃! l : Submodule.span ℤ (Set.range b), l.val + x ∈ D at hu'
    rw [(Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ] at hu'
    simpa only [add_comm] using hu'
  obtain ⟨g, hg⟩ := exists_surjective_nat L
  let Fₙ (n : ℕ) : Set E :=
    {x | x - (g n).val ∈ D ∧ x ∈ K ∧
      ∀ m < n, x - (g n).val + (g m).val ∉ K}
  let F := ⋃ n, Fₙ n
  have hF : MeasurableSet F := by
    apply MeasurableSet.iUnion
    intro n
    have heq : Fₙ n = ((fun x : E => x - (g n).val) ⁻¹' D) ∩
        (K ∩ ⋂ m, ⋂ (_ : m < n), ((fun x : E => x - (g n).val + (g m).val) ⁻¹' K)ᶜ) := by
      ext x
      simp [Fₙ]
    rw [heq]
    exact (hD.preimage (measurable_id.sub_const _)).inter (hK.inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        (hK.preimage ((measurable_id.sub_const _).add_const _)).compl))
  refine ⟨F, ?_, hF, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact hn.2.1
  · intro x
    obtain ⟨l₀, hl₀, hlu⟩ := hu x
    let y := x + l₀.val
    have hex : ∃ n, y + (g n).val ∈ K := by
      obtain ⟨l, hl⟩ := hcover y
      obtain ⟨n, rfl⟩ := hg l
      exact ⟨n, hl⟩
    let n := Nat.find hex
    have hn : y + (g n).val ∈ K := Nat.find_spec hex
    have hnmin (m : ℕ) (hm : m < n) : y + (g m).val ∉ K := Nat.find_min hex hm
    refine ⟨l₀ + g n, ?_, ?_⟩
    · apply Set.mem_iUnion.mpr
      refine ⟨n, ?_⟩
      rw [Submodule.coe_add, ← add_assoc]
      change y + (g n).val ∈ Fₙ n
      change (y + (g n).val) - (g n).val ∈ D ∧ y + (g n).val ∈ K ∧
        ∀ m < n, (y + (g n).val) - (g n).val + (g m).val ∉ K
      rw [add_sub_cancel_right]
      exact ⟨hl₀, hn, hnmin⟩
    · intro l hl
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hl
      have hbase : (l - g m : L) = l₀ := by
        apply hlu
        change x + (l.val - (g m).val) ∈ D
        rw [← add_sub_assoc]
        exact hm.1
      have hx : x + l.val - (g m).val = y := by
        rw [add_sub_assoc]
        exact congrArg (fun l : L => x + l.val) hbase
      have hk : y + (g m).val ∈ K := by
        rw [← hx, sub_add_cancel]
        exact hm.2.1
      have hmn : m = n := by
        apply le_antisymm _ (Nat.find_min' hex hk)
        by_contra! hnm
        exact hm.2.2 n hnm (by rw [hx]; exact hn)
      subst m
      exact sub_eq_iff_eq_add.mp hbase

private theorem ballSlab_measurable {r d : ℕ} (E : Submodule ℝ (JointSpace r d))
    (b : CoordinateSpace d) (R η : ℝ) : MeasurableSet (ballSlab E b R η) := by
  have hc : Continuous (fun x : E => (x.val : JointSpace r d).snd) :=
    (WithLp.sndL 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).continuous.comp
      continuous_subtype_val
  have hf : Continuous (fun x : E => |⟪b, x.val.snd⟫_ℝ|) :=
    (continuous_const.inner hc).abs
  exact (isClosed_le continuous_norm continuous_const).measurableSet.inter
    (isClosed_le hf continuous_const).measurableSet

set_option maxHeartbeats 600000 in
private theorem smallFundamentalDomain {r d : ℕ} (N : ℕ)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (S : Finset (JointSpace r d))
    (hN : 0 < N) (hS : ∀ z ∈ S, z ∈ jointLattice N B)
    (b : CoordinateSpace d) {R η : ℝ} (_hR : 0 ≤ R) (_hη : 0 ≤ η)
    (hbound : ∀ z ∈ S, ‖z‖ ≤ R ∧ |⟪b, z.snd⟫_ℝ| ≤ η) :
    let E := slice S
    let p := Module.finrank ℝ E
    ∃ F ⊆ ballSlab E b (p * R) (p * η), MeasurableSet F ∧
      ∀ x : E, ∃! l : sliceLattice N B E, x + l.val ∈ F := by
  classical
  let E := slice S
  let L := sliceLattice N B E
  let p := Module.finrank ℝ E
  obtain ⟨hdis, hfull⟩ := fullSliceLattice N B S hN hS
  let : DiscreteTopology L := hdis
  let : IsZLattice ℝ L := hfull
  let v : S → E := fun z => ⟨z.val, Submodule.subset_span z.property⟩
  have hv : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective E.subtype_injective
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext z
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  obtain ⟨κ, j, hj, hspan, hli⟩ := exists_linearIndependent' ℝ v
  let : Finite κ := Finite.of_injective j hj
  let := Fintype.ofFinite κ
  let e : Module.Basis κ ℝ E := Module.Basis.mk hli (hspan.trans hv).ge
  have he (i : κ) : e i = v (j i) := Module.Basis.mk_apply _ _ _
  have hcard : (Fintype.card κ : ℝ) = p := by
    exact_mod_cast (Module.finrank_eq_card_basis e).symm
  have hle : Submodule.span ℤ (Set.range e) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [he]
    exact hS _ (j i).property
  let K := ballSlab E b (p * R) (p * η)
  have hDC : ZSpan.fundamentalDomain e ⊆ K := by
    intro x hx
    have hcoeff (i : κ) : ‖e.repr x i‖ ≤ 1 := by
      have hi := (ZSpan.mem_fundamentalDomain e |>.mp hx) i
      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
      exact hi.2.le
    let φ : E →ₗ[ℝ] ℝ :=
      ((innerSL ℝ b).toLinearMap.comp (WithLp.sndₗ 2 ℝ _ _)).comp E.subtype
    change ‖x‖ ≤ p * R ∧ ‖φ x‖ ≤ p * η
    rw [← e.sum_repr x, map_sum]
    have hnorm (i : κ) : ‖e.repr x i • e i‖ ≤ R := by
      rw [norm_smul, he]
      exact (mul_le_mul (hcoeff i) (hbound _ (j i).property).1
        (norm_nonneg _) zero_le_one).trans (one_mul _).le
    have hinner (i : κ) : ‖φ (e.repr x i • e i)‖ ≤ η := by
      rw [map_smul, norm_smul, he]
      exact (mul_le_mul (hcoeff i) (hbound _ (j i).property).2
        (abs_nonneg _) zero_le_one).trans (one_mul _).le
    constructor
    · refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : κ, R := Finset.sum_le_sum fun i _ => hnorm i
        _ = p * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    · refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : κ, η := Finset.sum_le_sum fun i _ => hinner i
        _ = p * η := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  apply fundamentalDomain_subset_of_cover L
    (ballSlab_measurable _ _ _ _)
  intro x
  let a := ZSpan.floor e x
  refine ⟨⟨-a.val, L.neg_mem (hle a.property)⟩, hDC ?_⟩
  change x + -a.val ∈ ZSpan.fundamentalDomain e
  rw [← sub_eq_add_neg]
  exact ZSpan.fract_mem_fundamentalDomain e x

private theorem volume_le_orthonormalBox
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) {K : Set H} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hbox : ∀ x ∈ K, ∀ i, |e.repr x i| ≤ w i) :
    (volume : Measure H).real K ≤ ∏ i, (2 * w i) := by
  let f : H → (ι → ℝ) := WithLp.ofLp ∘ e.repr
  have hf : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_ofLp (ι := ι)).comp e.measurePreserving_repr
  let J : Set (ι → ℝ) := Set.Icc (-w) w
  have hm : MeasurableSet J := measurableSet_Icc
  have hfin : volume J ≠ ∞ := by
    rw [show J = Set.Icc (-w) w from rfl, Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top (by simp)
  have hpre : K ⊆ f ⁻¹' J := by
    intro x hx
    exact ⟨fun i => (abs_le.mp (hbox x hx i)).1, fun i => (abs_le.mp (hbox x hx i)).2⟩
  have hmeasure := hf.measure_preimage hm.nullMeasurableSet
  apply (measureReal_mono hpre (hmeasure.trans_ne hfin)).trans_eq
  rw [measureReal_def, hmeasure]
  change (volume (Set.Icc (fun i => -w i) w)).toReal = _
  rw [Real.volume_Icc_pi_toReal (fun i => (neg_nonpos.mpr (hw i)).trans (hw i))]
  congr 1
  funext i
  change w i - (-w i) = _
  ring

private theorem slabVolume_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] (v : H) {R η : ℝ} (hR : 0 < R) (hη : 0 ≤ η) :
    (volume : Measure H).real {x | ‖x‖ ≤ R ∧ |⟪v, x⟫_ℝ| ≤ η} ≤
      (2 * R) ^ Module.finrank ℝ H * (if ‖v‖ = 0 then 1 else min 1 (η / (R * ‖v‖))) := by
  classical
  let K : Set H := {x | ‖x‖ ≤ R ∧ |⟪v, x⟫_ℝ| ≤ η}
  by_cases hv : ‖v‖ = 0
  · rw [ite_eq_left hv, mul_one]
    let e := stdOrthonormalBasis ℝ H
    have hh (x : H) (hx : x ∈ K) (i : Fin (Module.finrank ℝ H)) :
        |e.repr x i| ≤ R :=
      (PiLp.norm_apply_le _ _).trans ((e.repr.norm_map x).trans_le hx.1)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      volume_le_orthonormalBox e (K := K) (fun _ => R) (fun _ => hR.le) hh
  · rw [ite_eq_right hv]
    have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    let u : H := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hv]
    have huo : Orthonormal ℝ ((↑) : ({u} : Set H) → H) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : i.val = u := i.property
      have hj : j.val = u := j.property
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp [hj, hij, hu]
    obtain ⟨I, e, hsub, he⟩ := huo.exists_orthonormalBasis_extension
    let i₀ : I := ⟨u, hsub (Set.mem_singleton u)⟩
    have hei : e i₀ = u := congrFun he i₀
    let c := min 1 (η / (R * ‖v‖))
    have hc : 0 ≤ c := le_min zero_le_one (by positivity)
    let w (i : I) := R * if i = i₀ then c else 1
    have hw (i : I) : 0 ≤ w i := mul_nonneg hR.le (by split <;> positivity)
    have hbox (x : H) (hx : x ∈ K) (i : I) : |e.repr x i| ≤ w i := by
      by_cases hi : i = i₀
      · subst i
        have hnorm : |e.repr x i₀| ≤ R :=
          (PiLp.norm_apply_le _ _).trans ((e.repr.norm_map x).trans_le hx.1)
        have hslab : |e.repr x i₀| ≤ η / ‖v‖ := by
          rw [e.repr_apply_apply, hei, real_inner_smul_left, abs_mul,
            abs_of_pos (inv_pos.mpr hvp), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hvp.le)
        change |e.repr x i₀| ≤ R * (if i₀ = i₀ then c else 1)
        rw [ite_eq_left rfl, show c = min 1 (η / (R * ‖v‖)) from rfl,
          mul_min_of_nonneg _ _ hR.le, mul_one]
        refine le_min hnorm (hslab.trans_eq ?_)
        field_simp
      · simpa only [w, ite_eq_right hi, mul_one, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (e.repr x) i).trans ((e.repr.norm_map x).trans_le hx.1)
    refine (volume_le_orthonormalBox e w hw hbox).trans_eq ?_
    simp only [w, ← mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Module.finrank_eq_card_basis e.toBasis, Finset.prod_ite_eq', Finset.mem_univ, ite_true, mul_pow]
    rfl

private theorem ballSlabVolume_le {r d : ℕ} (E : Submodule ℝ (JointSpace r d))
    (b : CoordinateSpace d) {R η : ℝ} (hR : 0 < R) (hη : 0 ≤ η) :
    let a := ‖E.orthogonalProjectionOnto (verticalInclusion r d b)‖
    (@volume E (by infer_instance)).real (ballSlab E b R η) ≤
      (2 * R) ^ Module.finrank ℝ E * (if a = 0 then 1 else min 1 (η / (R * a))) := by
  let v := E.orthogonalProjectionOnto (verticalInclusion r d b)
  have heq : ballSlab E b R η = {x : E | ‖x‖ ≤ R ∧ |⟪v, x⟫_ℝ| ≤ η} := by
    ext x
    have hi : ⟪v, x⟫_ℝ = ⟪b, x.val.snd⟫_ℝ := by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, WithLp.prod_inner_apply]
      change ⟪(0 : CoordinateSpace r), x.val.fst⟫_ℝ + ⟪b, x.val.snd⟫_ℝ = _
      rw [inner_zero_left, zero_add]
    simp only [ballSlab, Set.mem_ofPred_eq, hi]
  dsimp only
  rw [heq]
  exact slabVolume_le v hR hη

set_option maxHeartbeats 600000 in
theorem packing : packingStatement := by
  intro r d N B S hN hS b R η hR hη hbound E p a
  classical
  let L := sliceLattice N B E
  let μ := @volume E (by infer_instance)
  obtain ⟨hdis, hfull⟩ := fullSliceLattice N B S hN hS
  let : DiscreteTopology L := hdis
  let : IsZLattice ℝ L := hfull
  obtain ⟨F, hFK, hF, hu⟩ := smallFundamentalDomain N B S hN hS b hR.le hη hbound
  have hfund : IsAddFundamentalDomain L F μ :=
    IsAddFundamentalDomain.mk' hF.nullMeasurableSet (by
      intro x
      change ∃! l : L, l.val + x ∈ F
      simpa only [add_comm] using hu x)
  refine ⟨F, hfund, hF, hFK, ?_, ?_⟩
  · let K := ballSlab E b ((p + 1) * R) ((p + 1) * η)
    let v (z : S) : L := ⟨⟨z.val, Submodule.subset_span z.property⟩, hS z z.property⟩
    let U (z : S) : Set E := (fun x : E => x - (v z).val) ⁻¹' F
    have hUK (z : S) : U z ⊆ K := by
      intro x hx
      have hy := hFK hx
      have eq : x = (x - (v z).val) + (v z).val := (sub_add_cancel _ _).symm
      have hp := hbound z z.property
      refine ⟨?_, ?_⟩
      · calc
          ‖x‖ ≤ ‖x - (v z).val‖ + ‖z.val‖ := by
            nth_rw 1 [eq]
            exact norm_add_le _ _
          _ ≤ (p + 1) * R := by linarith [hy.1, hp.1]
      · have hle : |⟪b, x.val.snd⟫_ℝ| ≤
            |⟪b, (x - (v z).val).val.snd⟫_ℝ| + |⟪b, z.val.snd⟫_ℝ| := by
          nth_rw 1 [eq]
          rw [Submodule.coe_add, WithLp.add_snd, inner_add_right]
          exact abs_add_le _ _
        exact hle.trans (by linarith [hy.2, hp.2])
    have hfinite : μ K ≠ ∞ := by
      apply ne_of_lt
      refine (measure_mono (t := Metric.closedBall 0 ((p + 1) * R)) ?_).trans_lt
        (measure_closedBall_lt_top)
      intro x hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset S)) U := by
      intro x _ y _ hxy
      apply Set.disjoint_left.mpr
      intro z hx hy
      apply hxy
      have he := (hu z).unique (show z + (-v x).val ∈ F from
        by simpa only [U, Set.mem_preimage, Submodule.coe_neg, sub_eq_add_neg] using hx)
        (show z + (-v y).val ∈ F from
          by simpa only [U, Set.mem_preimage, Submodule.coe_neg, sub_eq_add_neg] using hy)
      exact Subtype.ext (congrArg (fun l : L => l.val.val) (neg_injective he))
    have hmu (z : S) : μ.real (U z) = μ.real F := by
      simp [U, sub_eq_add_neg, measureReal_def]
    have hsum : μ.real (⋃ z ∈ (Finset.univ : Finset S), U z) = (S.card : ℝ) * μ.real F := by
      rw [measureReal_biUnion_finset hdisj
        (fun z _ => hF.preimage (measurable_id.sub_const (v z).val))
        (fun z _ => ne_of_lt ((measure_mono (hUK z)).trans_lt hfinite.lt_top))]
      simp [hmu, Finset.sum_const, nsmul_eq_mul]
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hfund, ← hsum]
    exact measureReal_mono (by simpa only [Finset.mem_univ, Set.iUnion_true] using
      (Set.iUnion_subset hUK)) hfinite
  · have hp : 0 < (p : ℝ) + 1 := by positivity
    have hb := ballSlabVolume_le E b (mul_pos hp hR) (mul_nonneg hp.le hη)
    dsimp only at hb
    rw [mul_assoc (2 : ℝ)]
    rw [show η / (R * a) = (p + 1) * η / (((p + 1) * R) * a) by
      rw [mul_assoc, mul_div_mul_left _ _ hp.ne']]
    exact hb

private def unscaledProjection {r d : ℕ} (N : ℕ)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d)) :
    E →ₗ[ℝ] (Fin r → ℝ) :=
  ((LinearMap.fst ℝ _ _).comp (latticeCoordinates N B)).comp E.subtype

private def projectedGrid {r d : ℕ} (N : ℕ)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d)) :
    Submodule ℤ (Fin r → ℝ) :=
  (sliceLattice N B E).map ((unscaledProjection N B E).restrictScalars ℤ)

private theorem projectedGrid_le {r d N : ℕ} (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (E : Submodule ℝ (JointSpace r d)) : projectedGrid N B E ≤ integerGrid r := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx.1

private theorem projectedLattice_eq_comap {r d N : ℕ}
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d)) :
    projectedLattice N B E = (projectedGrid N B E).comap integerCast := by
  unfold projectedLattice projectedGrid unscaledProjection
  rw [← Submodule.map_comp]
  rfl

private instance projectedGrid_discrete {r d : ℕ} (N : ℕ)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d)) :
    DiscreteTopology (projectedGrid N B E) :=
  DiscreteTopology.of_subset (integerGrid_discrete r) (projectedGrid_le B E)

private theorem projectedGrid_full {r d N : ℕ}
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    [DiscreteTopology (sliceLattice N B E)] [IsZLattice ℝ (sliceLattice N B E)]
    (hN : 0 < N)
    (hs : Function.Surjective
      ((WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp E.subtype)) :
    IsZLattice ℝ (projectedGrid N B E) := by
  constructor
  unfold projectedGrid
  rw [Submodule.map_coe]
  change Submodule.span ℝ ((unscaledProjection N B E) '' (sliceLattice N B E : Set E)) = ⊤
  rw [← Submodule.map_span, IsZLattice.span_top, Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  intro a
  obtain ⟨x, hx⟩ := hs ((N : ℝ)⁻¹ • WithLp.toLp 2 a)
  refine ⟨x, ?_⟩
  change x.val.fst = _ at hx
  change WithLp.ofLp ((N : ℝ) • x.val.fst) = a
  rw [hx, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]

private instance integerGrid_full (r : ℕ) : IsZLattice ℝ (integerGrid r) :=
  ⟨by rw [integerGrid_eq_span, ZSpan.span_top]⟩

private theorem integerGrid_covolume (r : ℕ) : ZLattice.covolume (integerGrid r) = 1 := by
  rw [integerGrid_eq_span]
  let e := Pi.basisFun ℝ (Fin r)
  rw [ZLattice.covolume_eq_det _ (e.restrictScalars ℤ)]
  have h : Matrix.of (Subtype.val ∘ ⇑(e.restrictScalars ℤ)) =
      (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    change (↑(e.restrictScalars ℤ i) : Fin r → ℝ) j = _
    rw [Module.Basis.restrictScalars_apply]
    rw [show e = Pi.basisFun ℝ (Fin r) from rfl, Pi.basisFun_apply]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [h, Matrix.det_one, abs_one]

private theorem projectedGrid_covolume {r d N : ℕ}
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    [IsZLattice ℝ (projectedGrid N B E)] :
    ZLattice.covolume (projectedGrid N B E) =
      ((projectedLattice N B E).toAddSubgroup.index : ℝ) := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex (projectedGrid N B E)
    (integerGrid r) (projectedGrid_le B E)
  rw [integerGrid_covolume, div_one] at h
  rw [projectedLattice_eq_comap]
  change _ = (((projectedGrid N B E).toAddSubgroup.comap integerCast.toAddMonoidHom).index : ℝ)
  rwa [AddSubgroup.index_comap] 

private instance verticalLattice_discrete {d : ℕ} (W : Submodule ℝ (CoordinateSpace d)) :
    DiscreteTopology (verticalLattice W) :=
  ZLattice.comap_discreteTopology ℝ _ 
    (LinearMap.continuous_of_finiteDimensional _)
    ((EuclideanSpace.equiv (Fin d) ℝ).injective.comp W.subtype_injective)

private def sliceVertical {r d : ℕ} (E : Submodule ℝ (JointSpace r d)) :
    verticalSpace E →ₗ[ℝ] E :=
  ((verticalInclusion r d).comp (verticalSpace E).subtype).codRestrict E
    (fun w => w.property)

private def latticeVertical {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (E : Submodule ℝ (JointSpace r d)) :
    verticalLattice (verticalSpace E) →ₗ[ℤ] sliceLattice N B E :=
  (((sliceVertical E).restrictScalars ℤ).comp (verticalLattice (verticalSpace E)).subtype).codRestrict _
    (fun w => by
      change (WithLp.ofLp ((N : ℝ) • (0 : CoordinateSpace r)),
        WithLp.ofLp (B ((N : ℝ) • (0 : CoordinateSpace r)) - w.val.val)) ∈
        (integerGrid r).prod (integerGrid d)
      simp only [smul_zero, map_zero, zero_sub, WithLp.ofLp_zero, WithLp.ofLp_neg]
      exact ⟨Submodule.zero_mem _, (integerGrid d).neg_mem w.property⟩)

private def latticeProjection {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (E : Submodule ℝ (JointSpace r d)) : sliceLattice N B E →ₗ[ℤ] projectedGrid N B E :=
  (((unscaledProjection N B E).restrictScalars ℤ).comp (sliceLattice N B E).subtype).codRestrict _
    (fun z => ⟨z.val, z.property, rfl⟩)

private theorem latticeProjection_surjective {r d : ℕ} (N : ℕ)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d)) :
    Function.Surjective (latticeProjection N B E) := by
  rintro ⟨_, y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, rfl⟩

private theorem firstEqZero {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    (x : E) : unscaledProjection N B E x = 0 ↔ x.val.fst = 0 := by
  change WithLp.ofLp ((N : ℝ) • x.val.fst) = WithLp.ofLp (0 : CoordinateSpace r) ↔ _
  rw [(WithLp.ofLp_injective 2).eq_iff, smul_eq_zero]
  simp [Nat.cast_ne_zero.mpr hN.ne']

private theorem verticalEquivKer_aux {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    (x : E) (hx : unscaledProjection N B E x = 0) :
    ∃ w : verticalSpace E, sliceVertical E w = x := by
  have hfst := (firstEqZero hN B E x).mp hx
  have heq : WithLp.toLp 2 (0, x.val.snd) = x.val :=
    WithLp.ofLp_injective _ (Prod.ext hfst.symm rfl)
  have hm : x.val.snd ∈ verticalSpace E := by
    change WithLp.toLp 2 (0, x.val.snd) ∈ E
    rw [heq]
    exact x.property
  exact ⟨⟨x.val.snd, hm⟩, Subtype.ext heq⟩

private noncomputable def realVerticalEquivKer {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d)) :
    verticalSpace E ≃ₗ[ℝ] LinearMap.ker (unscaledProjection N B E) :=
  LinearEquiv.ofBijective ((sliceVertical E).codRestrict _
    (fun w => (firstEqZero hN B E _).mpr rfl)) ⟨by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker (unscaledProjection N B E) => z.val.val.snd) h,
    by
      rintro ⟨x, hx⟩
      obtain ⟨w, hw⟩ := verticalEquivKer_aux hN B E x hx
      exact ⟨w, Subtype.ext hw⟩⟩

private noncomputable def integerVerticalEquivKer {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d)) :
    verticalLattice (verticalSpace E) ≃ₗ[ℤ] LinearMap.ker (latticeProjection N B E) :=
  LinearEquiv.ofBijective ((latticeVertical N B E).codRestrict _
    (fun _ => Subtype.ext (by change WithLp.ofLp ((N : ℝ) • (0 : CoordinateSpace r)) = 0; simp)))
    ⟨by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker (latticeProjection N B E) => z.val.val.val.snd) h,
    by
      rintro ⟨x, hx⟩
      have hzero : unscaledProjection N B E x.val = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      obtain ⟨w, hw⟩ := verticalEquivKer_aux hN B E x.val hzero
      have hz : sliceVertical E w ∈ sliceLattice N B E := hw ▸?_
      · have hm := hz.2
        change WithLp.ofLp (B ((N : ℝ) • (0 : CoordinateSpace r)) - w.val) ∈ integerGrid d at hm
        have hw' : w ∈ verticalLattice (verticalSpace E) := by
          change w.val.ofLp ∈ integerGrid d
          simpa using (integerGrid d).neg_mem hm
        exact ⟨⟨w, hw'⟩, Subtype.ext (Subtype.ext hw)⟩
      · exact x.property⟩

private def splitEquiv {R X Y Z : Type*} [Ring R]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
    (j : Z →ₗ[R] Y) (p : Y →ₗ[R] X) (s : X →ₗ[R] Y)
    (hj : Function.Injective j) (hz : ∀ z, p (j z) = 0) (hs : ∀ x, p (s x) = x)
    (hker : ∀ y, p y = 0 → ∃ z, j z = y) : (X × Z) ≃ₗ[R] Y := by
  let f := s.comp (LinearMap.fst R X Z) + j.comp (LinearMap.snd R X Z)
  have hf (z : X × Z) : f z = s z.1 + j z.2 := rfl
  have hpf (z : X × Z) : p (f z) = z.1 := by rw [hf, map_add, hs, hz, add_zero]
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    have hxy : x.1 = y.1 := by rw [← hpf, he, hpf]
    apply Prod.ext hxy
    apply hj
    rw [hf, hf, hxy] at he
    exact add_left_cancel he
  · intro y
    have hzero : p (y - s (p y)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨z, hz⟩ := hker _ hzero
    exact ⟨(p y, z), by rw [hf, hz, add_sub_cancel]⟩

private theorem splitEquiv_apply {R X Y Z : Type*} [Ring R]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
    (j : Z →ₗ[R] Y) (p : Y →ₗ[R] X) (s : X →ₗ[R] Y)
    (hj : Function.Injective j) (hz : ∀ z, p (j z) = 0) (hs : ∀ x, p (s x) = x)
    (hker : ∀ y, p y = 0 → ∃ z, j z = y) (z : X × Z) :
    splitEquiv j p s hj hz hs hker z = s z.1 + j z.2 := rfl

private theorem latticeSplit {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    [IsZLattice ℝ (projectedGrid N B E)] :
    ∃ (s : projectedGrid N B E →ₗ[ℤ] sliceLattice N B E)
      (f : (projectedGrid N B E × verticalLattice (verticalSpace E)) ≃ₗ[ℤ] sliceLattice N B E),
      (∀ x, latticeProjection N B E (s x) = x) ∧
      ∀ x, f x = s x.1 + latticeVertical N B E x.2 := by
  let P := latticeProjection N B E
  let J := latticeVertical N B E
  obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (latticeProjection_surjective N B E))
  have hsec (x) : P (s x) = x := DFunLike.congr_fun hs x
  have hinj : Function.Injective J := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : sliceLattice N B E => z.val.val.snd) h
  have hzero (z) : P (J z) = 0 := by
    apply Subtype.ext
    change WithLp.ofLp ((N : ℝ) • (0 : CoordinateSpace r)) = 0
    simp
  have hker (y) (hy : P y = 0) : ∃ z, J z = y := by
    obtain ⟨z, hz⟩ := (integerVerticalEquivKer hN B E).surjective ⟨y, hy⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  exact ⟨s, splitEquiv J P s hinj hzero hsec hker, hsec, fun _ => rfl⟩

private theorem verticalLattice_full {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    [DiscreteTopology (sliceLattice N B E)] [IsZLattice ℝ (sliceLattice N B E)]
    (hs : Function.Surjective
      ((WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp E.subtype)) :
    IsZLattice ℝ (verticalLattice (verticalSpace E)) := by
  let P := projectedGrid N B E
  let L := sliceLattice N B E
  let W := verticalSpace E
  let V := verticalLattice W
  let : IsZLattice ℝ P := projectedGrid_full B E hN hs
  have hsurj : Function.Surjective (unscaledProjection N B E) := by
    intro a
    obtain ⟨x, hx⟩ := hs ((N : ℝ)⁻¹ • WithLp.toLp 2 a)
    refine ⟨x, ?_⟩
    change x.val.fst = _ at hx
    change WithLp.ofLp ((N : ℝ) • x.val.fst) = a
    rw [hx, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
  have hr := (unscaledProjection N B E).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← (realVerticalEquivKer hN B E).finrank_eq] at hr
  obtain ⟨s, f, _, _⟩ := latticeSplit hN B E
  have hℤ := f.finrank_eq
  rw [Module.finrank_prod, ZLattice.rank ℝ P, ZLattice.rank ℝ L] at hℤ
  change _ + Module.finrank ℝ W = _ at hr
  change _ + Module.finrank ℤ V = _ at hℤ
  have hv : Module.finrank ℤ V = Module.finrank ℝ W := by omega
  have hd : DiscreteTopology (Submodule.span ℤ (V : Set W)) := by
    rw [Submodule.span_eq]
    infer_instance
  exact ⟨Submodule.eq_top_of_finrank_eq (by
    have hh := Real.finrank_eq_int_finrank_of_discrete hd
    change Module.finrank ℝ (Submodule.span ℝ (V : Set W)) =
      Module.finrank ℤ (Submodule.span ℤ (V : Set W)) at hh
    rwa [Submodule.span_eq, hv] at hh)⟩

private theorem basisVolume_sq {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ H) :
    ((volume : Measure H).real (ZSpan.fundamentalDomain b)) ^ 2 = (Matrix.gram ℝ b).det := by
  classical
  let e : OrthonormalBasis ι ℝ H := (stdOrthonormalBasis ℝ H).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b]))
  have hvol : (volume : Measure H).real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    simp only [measureReal_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped,
      ENNReal.toReal_one]
  rw [ZSpan.measureReal_fundamentalDomain b volume e.toBasis, hvol, mul_one,
    Matrix.gram_eq_conjTranspose_mul e, Matrix.det_mul, Matrix.det_conjTranspose,
    star_trivial, sq_abs, pow_two, Module.Basis.det_apply]
  rfl

private theorem covolume_sq_gram {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ H) [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis ι ℤ L) :
    ZLattice.covolume L (volume : Measure H) ^ 2 =
      (Matrix.gram ℝ (fun i => (b i : H))).det := by
  classical
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZLattice.isAddFundamentalDomain b volume),
    basisVolume_sq]
  rw [show (b.ofZLatticeBasis ℝ L : ι → H) = fun i => (b i : H) from
    funext (b.ofZLatticeBasis_apply ℝ L)]

set_option maxHeartbeats 600000 in
private theorem verticalCovolume_ge_one {d : ℕ} (W : Submodule ℝ (CoordinateSpace d))
    [IsZLattice ℝ (verticalLattice W)] :
    1 ≤ ZLattice.covolume (verticalLattice W) (@volume W (by infer_instance)) := by
  classical
  let L := verticalLattice W
  let b := Module.Free.chooseBasis ℤ L
  have hh (i) : ∃ h : Fin d → ℤ, ∀ j, (h j : ℝ) = (b i).val.val j := by
    obtain ⟨h, hh⟩ := (b i).property
    exact ⟨h, fun j => congrFun hh j⟩
  choose h hh' using hh
  let M : Matrix _ _ ℤ := Matrix.of fun i j => ∑ k : Fin d, h i k * h j k
  have hM : Matrix.gram ℝ (fun i => (b i : W)) = M.map ((↑) : ℤ → ℝ) := by
    ext i j
    simp [Matrix.gram_apply, M, hh', PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hc := ZLattice.covolume_pos L (@volume W (by infer_instance))
  have he := covolume_sq_gram L b
  rw [hM, ← Int.cast_det] at he
  have hpos : 0 < M.det := by
    exact_mod_cast (he ▸ (sq_pos_of_pos hc))
  have hone : (1 : ℝ) ≤ (M.det : ℝ) := by exact_mod_cast hpos
  nlinarith only [he, hone, hc]

private theorem graphJacobian_bounds {r d : ℕ}
    (T : CoordinateSpace r →L[ℝ] CoordinateSpace d) :
    let J := Real.sqrt (LinearMap.det (LinearMap.id + (T.adjoint.comp T).toLinearMap))
    1 ≤ J ∧ ‖T‖ ≤ J := by
  classical
  let S : CoordinateSpace r →ₗ[ℝ] CoordinateSpace r :=
    LinearMap.id + (T.adjoint.comp T).toLinearMap
  have hpair (x y : CoordinateSpace r) : ⟪x, S y⟫_ℝ = ⟪x, y⟫_ℝ + ⟪T x, T y⟫_ℝ := by
    change ⟪x, y + T.adjoint (T y)⟫_ℝ = _
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  have hSym : S.IsSymmetric := by
    intro x y
    change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
    calc
      _ = ⟪y, S x⟫_ℝ := real_inner_comm _ _
      _ = ⟪y, x⟫_ℝ + ⟪T y, T x⟫_ℝ := hpair y x
      _ = ⟪x, y⟫_ℝ + ⟪T x, T y⟫_ℝ := by rw [real_inner_comm y x, real_inner_comm (T y) (T x)]
      _ = _ := (hpair x y).symm
  let n := Module.finrank ℝ (CoordinateSpace r)
  let e := hSym.eigenvectorBasis (rfl : Module.finrank ℝ (CoordinateSpace r) = n)
  let eigenvalue := hSym.eigenvalues (rfl : Module.finrank ℝ (CoordinateSpace r) = n)
  have hl (i : Fin n) : 1 ≤ eigenvalue i := by
    have hh := hpair (e i) (e i)
    rw [show S (e i) = eigenvalue i • e i from hSym.apply_eigenvectorBasis rfl i,
      real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one,
      real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh, sq_nonneg ‖T (e i)‖]
  have hdet : S.det = ∏ i, eigenvalue i := hSym.det_eq_prod_eigenvalues rfl
  have hdet1 : 1 ≤ S.det := hdet ▸ Finset.one_le_prod₀ (fun i _ => hl i)
  have hdetl (i : Fin n) : eigenvalue i ≤ S.det := by
    rw [hdet]
    calc
      eigenvalue i = ∏ j : Fin n, if j = i then eigenvalue j else (1 : ℝ) := by simp
      _ ≤ ∏ j : Fin n, eigenvalue j := Finset.prod_le_prod₀
        (fun j _ => by split <;> linarith [hl j]) (fun j _ => by split <;> linarith [hl j])
  have hquad (x : CoordinateSpace r) : ⟪x, S x⟫_ℝ ≤ S.det * ‖x‖ ^ 2 := by
    rw [← e.sum_inner_mul_inner x (S x), ← real_inner_self_eq_norm_sq,
      ← e.sum_inner_mul_inner x x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hre : ⟪x, e i⟫_ℝ = e.repr x i := by rw [e.repr_apply_apply, real_inner_comm]
    simp only [hre, ← e.repr_apply_apply]
    rw [show e.repr (S x) i = eigenvalue i * e.repr x i from
      hSym.eigenvectorBasis_apply_self_apply rfl x i]
    have hh := mul_le_mul_of_nonneg_right (hdetl i) (sq_nonneg (e.repr x i))
    nlinarith only [hh]
  change 1 ≤ Real.sqrt S.det ∧ ‖T‖ ≤ Real.sqrt S.det
  constructor
  · exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hdet1)
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have h := hquad x
    rw [hpair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith only [h, sq_nonneg ‖x‖]

private def graphSection {r d : ℕ} (E : Submodule ℝ (JointSpace r d))
    (T : CoordinateSpace r →L[ℝ] CoordinateSpace d)
    (hgraph : ∀ u x, WithLp.toLp 2 (u, x) ∈ E ↔ x - T u ∈ verticalSpace E) :
    CoordinateSpace r →ₗ[ℝ] E :=
  (((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap).comp
    ((LinearMap.id : CoordinateSpace r →ₗ[ℝ] _).prod T.toLinearMap)).codRestrict E
      (fun u => (hgraph u (T u)).mpr (by rw [sub_self]; exact Submodule.zero_mem _))

private theorem graphSplit {r d : ℕ} (E : Submodule ℝ (JointSpace r d))
    (T : CoordinateSpace r →L[ℝ] CoordinateSpace d)
    (hgraph : ∀ u x, WithLp.toLp 2 (u, x) ∈ E ↔ x - T u ∈ verticalSpace E) :
    ∃ f : (CoordinateSpace r × verticalSpace E) ≃ₗ[ℝ] E,
      ∀ z, (f z).val = WithLp.toLp 2 (z.1, T z.1 + z.2.val) := by
  let p := (WithLp.fstₗ 2 ℝ (CoordinateSpace r) (CoordinateSpace d)).comp E.subtype
  let s := graphSection E T hgraph
  let j := sliceVertical E
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : E => z.val.snd) h)
  have hz (z) : p (j z) = 0 := rfl
  have hs (x) : p (s x) = x := rfl
  have hker (y) (hy : p y = 0) : ∃ z, j z = y :=
    verticalEquivKer_aux (N := 1) Nat.one_pos 0 E y (by
      exact (firstEqZero (N := 1) Nat.one_pos 0 E y).mpr hy)
  refine ⟨splitEquiv j p s hj hz hs hker, fun x => ?_⟩
  rw [splitEquiv_apply]
  apply WithLp.ofLp_injective
  exact Prod.ext (add_zero _) rfl

private theorem orthonormalBasis_fundamentalVolume {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] [Fintype ι] (e : OrthonormalBasis ι ℝ H) :
    (volume : Measure H).real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
  rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
  simp only [measureReal_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped,
    ENNReal.toReal_one]

private theorem graphBasis_fundamentalVolume {r d : ℕ} (E : Submodule ℝ (JointSpace r d))
    (T : CoordinateSpace r →L[ℝ] CoordinateSpace d)
    (hT : LinearMap.range T.toLinearMap ≤ (verticalSpace E)ᗮ)
    (g : (CoordinateSpace r × verticalSpace E) ≃ₗ[ℝ] E)
    (hg : ∀ z, (g z).val = WithLp.toLp 2 (z.1, T z.1 + z.2.val))
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℝ (CoordinateSpace r))
    (v : OrthonormalBasis κ ℝ (verticalSpace E)) :
    let b := (e.toBasis.prod v.toBasis).map g
    (@volume E (by infer_instance)).real (ZSpan.fundamentalDomain b) =
      Real.sqrt (LinearMap.det (LinearMap.id + (T.adjoint.comp T).toLinearMap)) := by
  classical
  let W := verticalSpace E
  let b := (e.toBasis.prod v.toBasis).map g
  let S : CoordinateSpace r →ₗ[ℝ] CoordinateSpace r :=
    LinearMap.id + (T.adjoint.comp T).toLinearMap
  have hb1 (i : ι) : (b (.inl i)).val = WithLp.toLp 2 (e i, T (e i)) := by
    simp [b, hg, Module.Basis.prod_apply]
  have hb2 (j : κ) : (b (.inr j)).val = WithLp.toLp 2 ((0 : CoordinateSpace r), (v j).val) := by
    simp [b, hg, Module.Basis.prod_apply]
  have hortho (i : ι) (j : κ) : ⟪T (e i), (v j : W).val⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hT ⟨e i, rfl⟩ _ (v j).property
  have hGram : Matrix.gram ℝ b =
      Matrix.fromBlocks (LinearMap.toMatrix e.toBasis e.toBasis S) 0 0 (1 : Matrix κ κ ℝ) := by
    ext (i | i) (j | j)
    · rw [Matrix.gram_apply, E.coe_inner, hb1, hb1, WithLp.prod_inner_apply,
        Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
      change ⟪e i, e j⟫_ℝ + ⟪T (e i), T (e j)⟫_ℝ = e.repr (e j + T.adjoint (T (e j))) i
      rw [e.repr_apply_apply, inner_add_right, T.adjoint_inner_right]
    · rw [Matrix.gram_apply, E.coe_inner, hb1, hb2, WithLp.prod_inner_apply,
        Matrix.fromBlocks_apply₁₂]
      change ⟪e i, (0 : CoordinateSpace r)⟫_ℝ + ⟪T (e i), (v j : W).val⟫_ℝ = 0
      rw [inner_zero_right, zero_add, hortho]
    · rw [Matrix.gram_apply, E.coe_inner, hb2, hb1, WithLp.prod_inner_apply,
        Matrix.fromBlocks_apply₂₁]
      change ⟪(0 : CoordinateSpace r), e j⟫_ℝ + ⟪(v i : W).val, T (e j)⟫_ℝ = 0
      rw [inner_zero_left, zero_add, real_inner_comm, hortho]
    · rw [Matrix.gram_apply, E.coe_inner, hb2, hb2, WithLp.prod_inner_apply,
        Matrix.fromBlocks_apply₂₂]
      change ⟪(0 : CoordinateSpace r), 0⟫_ℝ + ⟪(v i : W).val, (v j : W).val⟫_ℝ = _
      rw [inner_zero_left, zero_add, ← W.coe_inner]
      simpa [Matrix.gram_apply] using congrFun (congrFun
        (Matrix.gram_eq_one_iff_orthonormal.mpr v.orthonormal) i) j
  have hs := basisVolume_sq (H := E) b
  rw [hGram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, LinearMap.det_toMatrix] at hs
  change _ = Real.sqrt S.det
  rw [← hs, Real.sqrt_sq (measureReal_nonneg)]

set_option maxHeartbeats 900000 in
theorem determinant : determinantStatement := by
  intro r d N B E T hN hsurj hdis hT hgraph W q V J
  classical
  let L := sliceLattice N B E
  let P := projectedGrid N B E
  let K := verticalLattice W
  let μ := @volume E (by infer_instance)
  let ν := @volume W (by infer_instance)
  obtain ⟨hdis, hfull⟩ := hdis
  let : DiscreteTopology L := hdis
  let : IsZLattice ℝ L := hfull
  let : IsZLattice ℝ P := projectedGrid_full B E hN hsurj
  let : IsZLattice ℝ K := verticalLattice_full hN B E hsurj
  have hq : ZLattice.covolume P = (q : ℝ) := projectedGrid_covolume B E
  have hqpos : 0 < q := by
    have h := ZLattice.covolume_pos P volume
    rw [hq] at h
    exact_mod_cast h
  obtain ⟨hJ, hTJ⟩ := graphJacobian_bounds T
  refine ⟨hqpos, verticalCovolume_ge_one W, hJ, hTJ, ?_⟩
  obtain ⟨s, f, hsec, hf⟩ := latticeSplit hN B E
  obtain ⟨g, hg⟩ := graphSplit E T hgraph
  let eP : Module.Basis (Fin r) ℤ P := IsZLattice.basis P
  let eK : Module.Basis (Fin (Module.finrank ℝ W)) ℤ K :=
    (Module.Free.chooseBasis ℤ K).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ K, Fintype.card_fin]))
  let b := (eP.prod eK).map f
  let e := EuclideanSpace.basisFun (Fin r) ℝ
  let v := stdOrthonormalBasis ℝ W
  let b₀ := (e.toBasis.prod v.toBasis).map g
  let u : E → CoordinateSpace r × W := g.symm
  have hfst (z : E) : (u z).1 = z.val.fst := by
    have h := congrArg (fun y : E => y.val.fst) (g.apply_symm_apply z)
    rw [hg] at h
    exact h
  have hvrt (k : K) : u (latticeVertical N B E k).val = (0, k.val) := by
    apply g.injective
    change g (g.symm _) = _
    rw [g.apply_symm_apply]
    apply Subtype.ext
    rw [hg]
    change WithLp.toLp 2 (0, k.val.val) =
      WithLp.toLp 2 ((0 : CoordinateSpace r), T 0 + k.val.val)
    rw [map_zero, zero_add]
  have hbInl (j : Fin r) : b (.inl j) = s (eP j) := by
    simp [b, hf, Module.Basis.prod_apply]
  have hbInr (j) : b (.inr j) = latticeVertical N B E (eK j) := by
    simp [b, hf, Module.Basis.prod_apply]
  let M := (Pi.basisFun ℝ (Fin r)).toMatrix (fun i => (eP i : Fin r → ℝ))
  let D := v.toBasis.toMatrix (fun i => (eK i : W))
  let U := b₀.toMatrix (fun i => (b i : E))
  have hM : |M.det| = (q : ℝ) := by
    rw [← hq, ZLattice.covolume_eq_det P eP, ← Matrix.det_transpose]
    congr 2
  have hD : |D.det| = V := by
    rw [show V = ZLattice.covolume K ν from rfl,
      ZLattice.covolume_eq_det_mul_measureReal K ν eK v.toBasis]
    rw [show ν.real (ZSpan.fundamentalDomain v.toBasis) = 1 from orthonormalBasis_fundamentalVolume v]
    rw [mul_one, Module.Basis.det_apply]
    rfl
  have hrepr (z : E) (i) :
      b₀.repr z i = (e.toBasis.prod v.toBasis).repr (u z) i := rfl
  have hU : U = Matrix.fromBlocks ((N : ℝ)⁻¹ • M) 0
      (U.submatrix Sum.inr Sum.inl) D := by
    ext (i | i) (j | j)
    · rw [Matrix.fromBlocks_apply₁₁]
      change b₀.repr (b (.inl j) : E) (.inl i) = (N : ℝ)⁻¹ * M i j
      rw [hbInl, hrepr, Module.Basis.prod_repr_inl, hfst]
      change (s (eP j)).val.val.fst i = (N : ℝ)⁻¹ * M i j
      have hcoord := congrArg (fun z : P => z.val i) (hsec (eP j))
      change (N : ℝ) * (s (eP j)).val.val.fst i = (eP j).val i at hcoord
      change _ = (N : ℝ)⁻¹ * (eP j).val i
      rw [← hcoord, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
    · rw [Matrix.fromBlocks_apply₁₂]
      change b₀.repr (b (.inr j) : E) (.inl i) = 0
      rw [hbInr, hrepr, hvrt, Module.Basis.prod_repr_inl]
      simp
    · rfl
    · rw [Matrix.fromBlocks_apply₂₂]
      change b₀.repr (b (.inr j) : E) (.inr i) = _
      rw [hbInr, hrepr, hvrt, Module.Basis.prod_repr_inr]
      rfl
  have hvol : μ.real (ZSpan.fundamentalDomain b₀) = J :=
    graphBasis_fundamentalVolume E T hT g hg e v
  change ZLattice.covolume L μ = _
  rw [ZLattice.covolume_eq_det_mul_measureReal L μ b b₀, hvol, Module.Basis.det_apply]
  change |U.det| * J = _
  rw [hU, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ)⁻¹) ^ r), hM, hD, inv_pow]

private theorem det_abs_le_factorial {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (m.factorial : ℝ) := by
  classical
  rw [Matrix.det_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin m), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro s _
      rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
      have hsign : |(((Equiv.Perm.sign s : ℤˣ) : ℤ) : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs s
      rw [hsign, one_mul]
      apply Finset.prod_le_one₀
      · exact fun _ _ => abs_nonneg _
      · exact fun i _ => hM _ _
    _ = _ := by simp [Fintype.card_perm]

private theorem rationalHeight_div_le (n d : ℤ) (hd : d ≠ 0) :
    InvSizeSpec.rationalHeight ((n : ℚ) / d) ≤ max n.natAbs d.natAbs := by
  obtain ⟨c, hn, hc⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den n hd
  let q : ℚ := (n : ℚ) / d
  have hcn : 1 ≤ c.natAbs := by
    by_contra! h
    have h' : c = 0 := Int.natAbs_eq_zero.mp (by omega)
    apply hd
    rw [hc, h', zero_mul]
  have hnum : q.num.natAbs ≤ n.natAbs := by
    rw [hn, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ hcn
  have hden : q.den ≤ d.natAbs := by
    rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ hcn
  exact max_le (hnum.trans (le_max_left _ _)) (hden.trans (le_max_right _ _))

set_option maxHeartbeats 1400000 in
private theorem verticalRationalBasis {d : ℕ} (W : Submodule ℝ (CoordinateSpace d))
    [IsZLattice ℝ (verticalLattice W)] :
    ∃ (m : ℕ) (C : Matrix (Fin d) (Fin m) ℚ), m ≤ d ∧
      (∀ i j, (InvSizeSpec.rationalHeight (C i j) : ℝ) ≤
        (d.factorial : ℝ) * ZLattice.covolume (verticalLattice W) (@volume W (by infer_instance))) ∧
      LinearIndependent ℝ (fun j i => (C i j : ℝ)) ∧
      Submodule.span ℝ (Set.range (fun j i => (C i j : ℝ))) =
        W.map (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap := by
  classical
  let m := Module.finrank ℝ W
  let K := verticalLattice W
  let b : Module.Basis (Fin m) ℤ K :=
    (Module.Free.chooseBasis ℤ K).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ K, Fintype.card_fin]))
  let e := stdOrthonormalBasis ℝ W
  let bR := b.ofZLatticeBasis ℝ
  have hbR (j : Fin m) : bR j = (b j : W) := b.ofZLatticeBasis_apply ℝ K j
  let v := (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap.comp W.subtype
  have hv : Function.Injective v := (EuclideanSpace.equiv (Fin d) ℝ).injective.comp
    W.subtype_injective
  have hint (j : Fin m) : ∃ h : Fin d → ℤ, ∀ i, (h i : ℝ) = v (bR j) i := by
    obtain ⟨h, hh⟩ := (b j).property
    exact ⟨h, fun i => by rw [hbR]; exact congrFun hh i⟩
  choose h hh using hint
  let H : Matrix (Fin d) (Fin m) ℤ := Matrix.of fun i j => h j i
  let M : Matrix (Fin d) (Fin m) ℝ := H.map (Int.cast : ℤ → ℝ)
  have hcol (j : Fin m) : M.col j = v (bR j) := funext (hh j)
  have hli : LinearIndependent ℝ M.col := by
    rw [show M.col = v ∘ bR from funext hcol]
    exact bR.linearIndependent.map' v (LinearMap.ker_eq_bot.mpr hv)
  have hspan : Submodule.span ℝ (Set.range M.col) = W.map (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap := by
    rw [show M.col = v ∘ bR from funext hcol]
    rw [Set.range_comp, ← Submodule.map_span, bR.span_eq, Submodule.map_top]
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      exact ⟨w.val, w.property, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have hm : m ≤ d := by
    have ht := W.finrank_le
    rwa [finrank_euclideanSpace, Fintype.card_fin] at ht
  have hminor (k : Fin m → Fin d) :
      |(M.submatrix k id).det| ≤ (d.factorial : ℝ) * ZLattice.covolume K (@volume W (by infer_instance)) := by
    let D := e.toBasis.toMatrix (fun j => (b j : W))
    let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (e j).val (k i)
    have hD : |D.det| = ZLattice.covolume K (@volume W (by infer_instance)) := by
      rw [ZLattice.covolume_eq_det_mul_measureReal K _ b e.toBasis,
        orthonormalBasis_fundamentalVolume, mul_one, Module.Basis.det_apply]
      rfl
    have hfac : M.submatrix k id = U * D := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.of_apply, D, U,
        Module.Basis.toMatrix_apply]
      have hsum := congrArg (fun x : W => v x (k i)) (e.toBasis.sum_repr (b j : W))
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
      change _ = ∑ l, v (e l) (k i) * (e.toBasis.repr (b j : W) l)
      change M.col j (k i) = _
      rw [hcol, hbR, ← hsum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hU (i j) : |U i j| ≤ 1 := by
      have h := PiLp.norm_apply_le ((e j).val : CoordinateSpace d) (k i)
      change |(e j).val (k i)| ≤ 1
      exact h.trans (e.norm_eq_one j).le
    rw [hfac, Matrix.det_mul, abs_mul, hD]
    exact mul_le_mul_of_nonneg_right
      ((det_abs_le_factorial U hU).trans (by exact_mod_cast Nat.factorial_le hm))
      (ZLattice.covolume_pos K _).le
  have hrank : M.rank = m := by
    have h : LinearIndependent ℝ Mᵀ.row := hli
    rw [← Matrix.rank_transpose, h.rank_matrix, Fintype.card_fin]
  obtain ⟨ι, a, ha, haspan, halind⟩ := exists_linearIndependent' ℝ M.row
  let : Finite ι := Finite.of_injective a ha
  let := Fintype.ofFinite ι
  have hcard : Fintype.card ι = m := by
    have heq := linearIndependent_iff_card_eq_finrank_span.mp halind
    rw [Set.finrank, haspan, ← Matrix.rank_eq_finrank_span_row, hrank] at heq
    exact heq
  let σ : Fin m ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let k : Fin m → Fin d := a ∘ σ
  let A := H.submatrix k id
  let AR := M.submatrix k id
  have hAR : IsUnit AR := Matrix.linearIndependent_row_iff_isUnit.mp
    (halind.comp σ σ.injective)
  have hdetR : IsUnit AR.det := (Matrix.isUnit_iff_isUnit_det _).mp hAR
  have hdet : A.det ≠ 0 := by
    have he : (A.det : ℝ) = AR.det := by rw [Int.cast_det]; rfl
    exact fun hzero => hdetR.ne_zero (by rw [← he, hzero, Int.cast_zero])
  let C : Matrix (Fin d) (Fin m) ℚ := Matrix.of fun i j =>
    ((A.updateRow j (H.row i)).det : ℤ) / (A.det : ℚ)
  have hC : C.map (Rat.cast : ℚ → ℝ) = M * AR⁻¹ := by
    ext i j
    have hcramer := congrFun (Matrix.det_smul_inv_vecMul_eq_cramer_transpose AR (M.row i) hdetR) j
    rw [Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose] at hcramer
    have hnum : ((A.updateRow j (H.row i)).det : ℝ) = (AR.updateRow j (M.row i)).det := by
      rw [Int.cast_det, Matrix.map_updateRow]
      rfl
    have hden : (A.det : ℝ) = AR.det := by rw [Int.cast_det]; rfl
    change (((((A.updateRow j (H.row i)).det : ℤ) : ℚ) / (A.det : ℚ) : ℚ) : ℝ) =
      (M * AR⁻¹) i j
    simp only [Rat.cast_div, Rat.cast_intCast]
    rw [hnum, hden, div_eq_iff hdetR.ne_zero]
    change AR.det * (M * AR⁻¹) i j = _ at hcramer
    exact hcramer.symm.trans (mul_comm _ _)
  have hCspan : Submodule.span ℝ (Set.range (C.map (Rat.cast : ℚ → ℝ)).col) =
      Submodule.span ℝ (Set.range M.col) := by
    have hs : Function.Surjective (AR⁻¹).mulVecLin :=
      LinearMap.surjective_of_injective
        (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hAR))
    rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin, hC, Matrix.mulVecLin_mul,
      LinearMap.range_comp, LinearMap.range_eq_top.mpr hs, Submodule.map_top]
  have hCli : LinearIndependent ℝ (C.map (Rat.cast : ℚ → ℝ)).col := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, hCspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  refine ⟨m, C, hm, ?_, hCli, hCspan.trans hspan⟩
  intro i j
  have hrep : A.updateRow j (H.row i) = H.submatrix (Function.update k j i) id := by
    ext s t
    by_cases hs : s = j <;> simp [A, Matrix.updateRow_apply, Matrix.row, hs]
  have hnum : (((A.updateRow j (H.row i)).det.natAbs : ℕ) : ℝ) ≤
      (d.factorial : ℝ) * ZLattice.covolume K (@volume W (by infer_instance)) := by
    rw [Nat.cast_natAbs, Int.cast_abs, hrep, Int.cast_det]
    exact hminor _
  have hden : (A.det.natAbs : ℝ) ≤
      (d.factorial : ℝ) * ZLattice.covolume K (@volume W (by infer_instance)) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact hminor _
  exact (Nat.cast_le.mpr (rationalHeight_div_le _ _ hdet)).trans
    (by rw [Nat.cast_max]; exact max_le hnum hden)

private theorem jointFinrank (r d : ℕ) : Module.finrank ℝ (JointSpace r d) = r + d := by
  rw [(WithLp.linearEquiv 2 ℝ (CoordinateSpace r × CoordinateSpace d)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

private theorem expBudget (r C : ℕ) {A R : ℝ} {d p : ℕ}
    (hA : 2 ≤ A) (hd : (d : ℝ) ≤ A ^ C) (hp : p ≤ r + d)
    (hR : 0 < R) (hRQ : R ≤ InvSizeSpec.Q A C) :
    let k := 2 * (C + r + 3) + 2
    let H := InvSizeSpec.Q A k
    InvSizeSpec.Q A C ≤ H ∧ (d.factorial : ℝ) ≤ H ∧ 2 * ((p : ℝ) + 1) ≤ H ∧
      ∀ t ≤ p, (2 * ((p : ℝ) + 1) * R) ^ t ≤ H := by
  intro k H
  let b := C + r + 3
  have hA1 : 1 ≤ A := by linarith
  have hC1 : 1 ≤ A ^ C := one_le_pow₀ hA1
  have hcb : C ≤ b := by dsimp [b]; omega
  have hbk : b + 2 ≤ k := by dsimp [b, k]; omega
  have hpk : (p : ℝ) + 1 ≤ A ^ b := by
    have hp' : (p : ℝ) ≤ (r : ℝ) + d := by exact_mod_cast hp
    have hr : (r : ℝ) + 2 ≤ A ^ (r + 2) := by
      have hr₀ : (r + 2 : ℕ) ≤ 2 ^ (r + 2) := Nat.lt_two_pow_self.le
      have hr₁ : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 2) := by exact_mod_cast hr₀
      exact hr₁.trans (pow_le_pow_left₀ (by norm_num) hA _)
    calc
      _ ≤ ((r : ℝ) + 2) * A ^ C := by
        have hm := mul_le_mul_of_nonneg_left hC1 (show 0 ≤ (r : ℝ) + 1 by positivity)
        nlinarith only [hp', hd, hm, hC1]
      _ ≤ A ^ (r + 2) * A ^ C := mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ A ^ b := by rw [← pow_add]; exact pow_le_pow_right₀ hA1 (by dsimp [b]; omega)
  have hdk : (d : ℝ) ≤ A ^ b := hd.trans (pow_le_pow_right₀ hA1 hcb)
  have hb1 : 1 ≤ A ^ b := one_le_pow₀ hA1
  have hQ : InvSizeSpec.Q A C ≤ Real.exp (A ^ b) :=
    Real.exp_le_exp.mpr (pow_le_pow_right₀ hA1 hcb)
  have he : A ^ b ≤ Real.exp (A ^ b) := by linarith [Real.add_one_le_exp (A ^ b)]
  have h2 : (2 : ℝ) ≤ Real.exp (A ^ b) := by linarith [Real.add_one_le_exp (A ^ b)]
  have h3 : (3 : ℝ) * A ^ b ≤ A ^ (b + 2) := by
    rw [show A ^ (b + 2) = A ^ b * A ^ 2 from pow_add A b 2, mul_comm (3 : ℝ)]
    have hA2 : (3 : ℝ) ≤ A ^ 2 := (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hA 2)
    exact mul_le_mul_of_nonneg_left hA2 (by positivity)
  have hbase : 2 * ((p : ℝ) + 1) * R ≤ Real.exp (A ^ (b + 2)) := by
    calc
      _ ≤ Real.exp (A ^ b) * Real.exp (A ^ b) * Real.exp (A ^ b) :=
        mul_le_mul (mul_le_mul h2 (hpk.trans he) (by positivity) (by positivity))
          (hRQ.trans hQ) hR.le (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have hH : Real.exp (A ^ (b + 2)) ≤ H :=
    Real.exp_le_exp.mpr (pow_le_pow_right₀ hA1 hbk)
  have hexp (t : ℕ) (ht : (t : ℝ) ≤ A ^ b) : Real.exp (A ^ (b + 2)) ^ t ≤ H := by
    change _ ≤ Real.exp (A ^ (2 * b + 2))
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    calc
      _ ≤ A ^ b * A ^ (b + 2) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  refine ⟨hQ.trans ((Real.exp_le_exp.mpr (pow_le_pow_right₀ hA1 (by omega : b ≤ b + 2))).trans hH),
    ?_, ?_, ?_⟩
  · calc
      (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
      _ ≤ Real.exp (A ^ (b + 2)) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hdk.trans (he.trans
          (Real.exp_le_exp.mpr (pow_le_pow_right₀ hA1 (by omega))))) _
      _ ≤ H := hexp d hdk
  · calc
      2 * ((p : ℝ) + 1) ≤ Real.exp (A ^ b) * Real.exp (A ^ b) :=
        mul_le_mul h2 (hpk.trans he) (by positivity) (by positivity)
      _ ≤ Real.exp (A ^ (b + 2)) := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
      _ ≤ H := hH
  · intro t ht
    exact (pow_le_pow_left₀ (by positivity) hbase _).trans (hexp t (by
      have : (t : ℝ) ≤ p := Nat.cast_le.mpr ht
      linarith))

set_option maxHeartbeats 1200000 in
theorem quantitative : quantitativeStatement := by
  intro r C
  let k := 2 * (C + r + 3) + 2
  obtain ⟨Cₙ, hproj⟩ := firstProjection r C
  refine ⟨k + 4, Cₙ, ?_⟩
  intro A N d hA hN hd B S b R hR hRQ hdense hS hinj E W q
  classical
  let Q := InvSizeSpec.Q A C
  let H := InvSizeSpec.Q A k
  let p := Module.finrank ℝ E
  let a := ‖E.orthogonalProjectionOnto (verticalInclusion r d b)‖
  let μ := @volume E (by infer_instance)
  let ν := @volume W (by infer_instance)
  let V := ZLattice.covolume (verticalLattice W) ν
  let η := Q / (N : ℝ)
  let R' := 2 * ((p : ℝ) + 1) * R
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN.1
  have hQ : 0 < Q := Real.exp_pos _
  have hH : 1 ≤ H := Real.one_le_exp (by unfold InvSizeSpec.power; positivity)
  have hsl := hproj A N d hA hN B S R hR.le hRQ hdense (fun z hz => ⟨(hS z hz).1, (hS z hz).2.1⟩) hinj
  have hfull := fullSliceLattice N B S hN.1 (fun z hz => (hS z hz).1)
  obtain ⟨T, hT, hgraph⟩ := graph E hsl
  let J := Real.sqrt (LinearMap.det (LinearMap.id + (T.adjoint.comp T).toLinearMap))
  obtain ⟨hq, hV, hJ, hTJ, hdet⟩ := determinant N B E T hN.1 hsl hfull hT hgraph
  change 1 ≤ V at hV
  change 1 ≤ J at hJ
  change ‖T‖ ≤ J at hTJ
  change ZLattice.covolume (sliceLattice N B E) μ = ((N : ℝ) ^ r)⁻¹ * q * V * J at hdet
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : p ≤ r + d := by
    have hh := E.finrank_le
    rwa [jointFinrank] at hh
  obtain ⟨hQH, hfac, hsize, hpow⟩ := expBudget r C hA hd hp hR hRQ
  have hH4 : H ^ 4 ≤ InvSizeSpec.Q A (k + 4) := Q_pow_le A hA k 4
  obtain ⟨_, _, _, _, hpack, hbox⟩ := packing N B S hN.1 (fun z hz => (hS z hz).1)
    b R η hR (by exact div_nonneg hQ.le hn.le) (fun z hz => (hS z hz).2)
  let K := ballSlab E b ((p + 1) * R) ((p + 1) * η)
  change (S.card : ℝ) * ZLattice.covolume (sliceLattice N B E) μ ≤ μ.real K at hpack
  change μ.real K ≤ R' ^ p * (if a = 0 then 1 else min 1 (η / (R * a))) at hbox
  have hpos : 0 < (q : ℝ) * V * J := by positivity
  have hmul : (q : ℝ) * V * J / Q ≤ μ.real K := by
    calc
      _ = ((N : ℝ) ^ r / Q) * ZLattice.covolume (sliceLattice N B E) μ := by
        rw [hdet]
        field_simp
      _ ≤ (S.card : ℝ) * ZLattice.covolume (sliceLattice N B E) μ := by
        exact mul_le_mul_of_nonneg_right hdense (by rw [hdet]; positivity)
      _ ≤ _ := hpack
  have hR' : 0 < R' := by dsimp [R']; positivity
  have hprod : (q : ℝ) * V * J ≤ H ^ 2 := by
    have hbound : μ.real K ≤ R' ^ p := hbox.trans (by
      conv_rhs => rw [← mul_one (R' ^ p)]
      exact mul_le_mul_of_nonneg_left (by split <;> simp) (by positivity))
    have hqv := (div_le_iff₀ hQ).mp (hmul.trans (hbound.trans (hpow p le_rfl)))
    exact hqv.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hQH (by linarith))
  have hprod_ge : 1 ≤ (q : ℝ) * V * J := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hq1 hV) hJ
  have hqH : (q : ℝ) ≤ H ^ 2 :=
    (le_mul_of_one_le_right (by positivity) hV).trans
      ((le_mul_of_one_le_right (by positivity) hJ).trans hprod)
  have hVH : V ≤ H ^ 2 :=
    (le_mul_of_one_le_left (by linarith) hq1).trans
      ((le_mul_of_one_le_right (by positivity) hJ).trans hprod)
  have hJH : J ≤ H ^ 2 :=
    (le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hq1 hV)).trans hprod
  have haH : a ≤ H ^ 4 / (N : ℝ) := by
    by_cases haz : a = 0
    · rw [haz]
      exact div_nonneg (by positivity) hn.le
    have ha : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm haz)
    have hp' : p ≠ 0 := by
      intro hp0
      have : Subsingleton E := Module.finrank_zero_iff.mp hp0
      exact haz (norm_eq_zero.mpr (Subsingleton.elim _ _))
    have hsub : p - 1 + 1 = p := by omega
    have hineq : 1 / Q ≤ R' ^ p * (η / (R * a)) := by
      refine (div_le_div_of_nonneg_right hprod_ge hQ.le).trans (hmul.trans (hbox.trans ?_))
      rw [ite_eq_right haz]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hineq' := (le_div_iff₀ (mul_pos hR ha)).mp
      (show 1 / Q ≤ (R' ^ p * η) / (R * a) by rwa [mul_div_assoc])
    have hcancel : a ≤ Q * (2 * ((p : ℝ) + 1)) * R' ^ (p - 1) * η := by
      have haux := mul_le_mul_of_nonneg_right hineq' (show 0 ≤ Q / R by positivity)
      rw [← hsub, pow_succ] at haux
      change (1 / Q * (R * a)) * (Q / R) ≤
        (R' ^ (p - 1) * R' * η) * (Q / R) at haux
      convert haux using 1 <;> (try dsimp only [R']) <;> field_simp
    refine hcancel.trans ?_
    change _ ≤ H ^ 4 / (N : ℝ)
    have hηH : η ≤ H / (N : ℝ) := div_le_div_of_nonneg_right hQH hn.le
    calc
      _ ≤ H * H * H * (H / (N : ℝ)) := by
        gcongr
        exact hpow (p - 1) (by omega)
      _ = _ := by ring
  have hH24 : H ^ 2 ≤ H ^ 4 := pow_le_pow_right₀ hH (by omega)
  have hH34 : H ^ 3 ≤ H ^ 4 := pow_le_pow_right₀ hH (by omega)
  obtain ⟨hdis, hfull⟩ := hfull
  let : DiscreteTopology (sliceLattice N B E) := hdis
  let : IsZLattice ℝ (sliceLattice N B E) := hfull
  let : IsZLattice ℝ (verticalLattice W) := verticalLattice_full hN.1 B E hsl
  obtain ⟨m, Cmat, hm, hheight, hli, hspan⟩ := verticalRationalBasis W
  have hd' : InvSizeSpec.ControlledCount A (k + 4) d :=
    hd.trans (pow_le_pow_right₀ (by linarith) (by dsimp [k]; omega))
  refine ⟨hq, hqH.trans (hH24.trans hH4), hVH.trans (hH24.trans hH4),
    haH.trans (div_le_div_of_nonneg_right hH4 hn.le),
    ⟨m, Cmat, hd', (Nat.cast_le.mpr hm).trans hd', ?_, hli, hspan⟩,
    T, hTJ.trans (hJH.trans (hH24.trans hH4)), hT, hgraph⟩
  intro i j
  have hfinal : (d.factorial : ℝ) * V ≤ H ^ 3 := by
    rw [pow_succ, mul_comm (H ^ 2)]
    exact mul_le_mul hfac hVH (by linarith) (by linarith)
  exact (hheight i j).trans (hfinal.trans (hH34.trans hH4))

/-- The integer-grid representation in the paper's triangular lattice coordinates. -/
def latticePoint {r d : ℕ} (N : ℕ) (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
    (h : Fin r → ℤ) (m : Fin d → ℤ) : JointSpace r d :=
  WithLp.toLp 2 ((N : ℝ)⁻¹ • WithLp.toLp 2 (integerCast h),
    B (WithLp.toLp 2 (integerCast h)) - WithLp.toLp 2 (integerCast m))

theorem latticeCoordinates_point {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (h : Fin r → ℤ) (m : Fin d → ℤ) :
    latticeCoordinates N B (latticePoint N B h m) = (integerCast h, integerCast m) := by
  unfold latticePoint
  change (WithLp.ofLp ((N : ℝ) • ((N : ℝ)⁻¹ • WithLp.toLp 2 (integerCast h))),
    WithLp.ofLp (B ((N : ℝ) • ((N : ℝ)⁻¹ • WithLp.toLp 2 (integerCast h))) -
      (B (WithLp.toLp 2 (integerCast h)) - WithLp.toLp 2 (integerCast m)))) = _
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul, sub_sub_cancel]

theorem mem_jointLattice_iff {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (z : JointSpace r d) :
    z ∈ jointLattice N B ↔ ∃ h m, z = latticePoint N B h m := by
  change latticeCoordinates N B z ∈ (integerGrid r).prod (integerGrid d) ↔ _
  constructor
  · rintro ⟨⟨h, hh⟩, ⟨m, hm⟩⟩
    refine ⟨h, m, latticeCoordinates_injective hN B ?_⟩
    rw [latticeCoordinates_point hN]
    exact Prod.ext hh.symm hm.symm
  · rintro ⟨h, m, rfl⟩
    rw [latticeCoordinates_point hN]
    exact ⟨⟨h, rfl⟩, ⟨m, rfl⟩⟩

theorem mem_projectedLattice_iff {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    (h : Fin r → ℤ) :
    h ∈ projectedLattice N B E ↔ ∃ m, latticePoint N B h m ∈ E := by
  rw [projectedLattice_eq_comap]
  change integerCast h ∈ projectedGrid N B E ↔ _
  constructor
  · rintro ⟨z, hz, hcoord⟩
    obtain ⟨h', m, heq⟩ := (mem_jointLattice_iff hN B z.val).mp hz
    have hfirst := congrArg Prod.fst (latticeCoordinates_point hN B h' m)
    change (latticeCoordinates N B z.val).1 = integerCast h at hcoord
    rw [heq, hfirst] at hcoord
    have hh : h' = h := funext fun j => Int.cast_injective (congrFun hcoord j)
    subst h'
    exact ⟨m, heq ▸ z.property⟩
  · rintro ⟨m, hm⟩
    refine ⟨⟨latticePoint N B h m, hm⟩, (mem_jointLattice_iff hN B _).mpr ⟨h, m, rfl⟩, ?_⟩
    exact congrArg Prod.fst (latticeCoordinates_point hN B h m)

theorem exists_latticePoint_index_nsmul {r d N : ℕ} (hN : 0 < N)
    (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d) (E : Submodule ℝ (JointSpace r d))
    (h : Fin r → ℤ) :
    ∃ m, latticePoint N B ((projectedLattice N B E).toAddSubgroup.index • h) m ∈ E :=
  (mem_projectedLattice_iff hN B E _).mp
    ((projectedLattice N B E).toAddSubgroup.nsmul_index_mem h)

end

end LocalUniformity.InvLattice
