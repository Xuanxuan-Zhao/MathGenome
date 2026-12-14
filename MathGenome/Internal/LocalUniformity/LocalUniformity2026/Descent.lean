import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Descent
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Walk
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonDenominator
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpBall
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Flow
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lift
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology BigOperators Asymptotics

namespace LocalUniformity.Descent

open SpRecordsSpec SpScaleSpec SpTorsionSpec SpExpandSpec LiftSpec SpRelationSpec
open FilteredNilmanifold (dilate)

universe i u v w z

noncomputable section

variable {M : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold M k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}

omit [Fintype V] in
private theorem mem_between {I : Incidence V E} {A B : Finset V} {e : E} :
    e ∈ recordsBetween I A B ↔ I.src e ∈ A ∧ I.dst e ∈ B := by
  classical
  simp [recordsBetween]

private def restrictIncidence (G : ComparisonGraph X d V E C) (B : Finset V) (Q : Finset E)
    (hs : SymmetricRecords G B Q) : Incidence ↥B ↥Q where
  src e := ⟨G.incidence.src e, (mem_between.mp (hs.1 e.property)).1⟩
  dst e := ⟨G.incidence.dst e, (mem_between.mp (hs.1 e.property)).2⟩
  p e := G.incidence.p e
  q e := G.incidence.q e
  reverse e := ⟨G.incidence.reverse e, hs.2 e e.property⟩
  reverse_involutive e := Subtype.ext (G.incidence.reverse_involutive e)
  reverse_src e := Subtype.ext (G.incidence.reverse_src e)
  reverse_dst e := Subtype.ext (G.incidence.reverse_dst e)
  reverse_p e := G.incidence.reverse_p e
  reverse_q e := G.incidence.reverse_q e

private def restrictGraph (G : ComparisonGraph X d V E C) (B : Finset V) (Q : Finset E)
    (hs : SymmetricRecords G B Q) : ComparisonGraph X d ↥B ↥Q C where
  windows := {
    left := fun a => G.windows.left a
    length := G.windows.length
    length_pos := G.windows.length_pos
    separated := fun a b h => G.windows.separated a b (fun h' => h (Subtype.ext h'))
    trajectory := fun a => G.windows.trajectory a
    adapted := fun a => G.windows.adapted a }
  Y := G.Y
  Y_pos := G.Y_pos
  T := G.T
  T_pos := G.T_pos
  positions a := G.positions a
  incidence := restrictIncidence G B Q hs
  distinct_labels e := G.distinct_labels e
  position_comparison e := G.position_comparison e
  J₀ := G.J₀
  multiplicity_le a p q := by
    classical
    apply le_trans _ (G.multiplicity_le a p q)
    unfold SpRecordsSpec.multiplicity
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact ⟨congrArg Subtype.val he.1, he.2⟩
    · exact Subtype.val_injective.injOn
  basis := G.basis
  lattice := G.lattice
  isLattice := G.isLattice
  contains_original := G.contains_original
  diameter := G.diameter
  diameter_ge := G.diameter_ge
  error := fun e => G.error e
  rightFactor := fun e => G.rightFactor e
  comparison e := G.comparison e

private theorem restrictMixing (G : ComparisonGraph X d V E C) (B : Finset V) (Q : Finset E)
    (hs : SymmetricRecords G B Q) (μ : ℝ) (hmix : mixingEstimate G μ) :
    mixingEstimate (restrictGraph G B Q hs) μ := by
  classical
  intro A D
  let emb : ↥B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hc : edgeCount (restrictGraph G B Q hs).incidence A D ≤
      edgeCount G.incidence (A.map emb) (D.map emb) := by
    unfold edgeCount
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro e he
      obtain ⟨ha, hd⟩ := mem_between.mp he
      exact mem_between.mpr ⟨Finset.mem_map.mpr ⟨_, ha, rfl⟩, Finset.mem_map.mpr ⟨_, hd, rfl⟩⟩
    · exact Subtype.val_injective.injOn
  have hm := hmix (A.map emb) (D.map emb)
  rw [Finset.card_map, Finset.card_map] at hm
  exact (Nat.cast_le.mpr hc).trans hm

private theorem restrictDegree (G : ComparisonGraph X d V E C) (B : Finset V) (Q : Finset E)
    (hs : SymmetricRecords G B Q) (a : ↥B) :
    (SpClosedSpec.outDegree (restrictGraph G B Q hs).incidence a : ℝ) =
      SpReachSpec.volume G.incidence Q {a.val} := by
  classical
  let emb : ↥Q ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have h : (recordsBetween (restrictGraph G B Q hs).incidence {a} Finset.univ).map emb =
      Q.filter (fun e => G.incidence.src e ∈ ({a.val} : Finset V)) := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f.property, congrArg Subtype.val (Finset.mem_singleton.mp (mem_between.mp hf).1)⟩
    · rintro ⟨he, ha⟩
      exact ⟨⟨e, he⟩, mem_between.mpr ⟨Finset.mem_singleton.mpr (Subtype.ext ha), Finset.mem_univ _⟩, rfl⟩
  rw [SpClosedSpec.outDegree, edgeCount, SpReachSpec.volume, ← h, Finset.card_map]

private theorem liftErrorCoefficients (G : ComparisonGraph X d V E C) (J : Lift G)
    (e : E) (b : ℝ) (hb : G.diameter ^ ((k + 1) * k) ≤ b)
    (hd : HasDiameter X.toFilteredLieGroup G.basis
      ((⟨(J.factor : ℝ) * G.windows.left (G.incidence.src e), liftLength J⟩ : ShortInterval).divide
        (G.incidence.q e : ℝ)) G.diameter (liftError J e)) :
    X.IsAdapted (liftError J e) ∧
    ∃ c : Fin (k + 1) → Fin d → ℝ,
      (∀ m j, |c m j| ≤ b) ∧ ∀ t j, G.basis.repr (M.log (liftError J e t)) j =
        ∑ m : Fin (k + 1),
          ((G.incidence.q e : ℝ) * t / liftLength J - position G.windows (G.incidence.src e)) ^
            (m : ℕ) * c m j := by
  have ha := hd.2.2.2.1
  refine ⟨ha, fun m j => (Diam.smoothness _ _ _ hd j).choose m,
    ?_, ?_⟩
  · intro m j
    exact ((Diam.smoothness _ _ _ hd j).choose_spec.2 m
      (Nat.lt_succ_iff.mp m.isLt)).trans hb
  · intro t j
    have hq : (G.incidence.q e : ℝ) ≠ 0 := by
      exact_mod_cast (G.comparison e).2.1.1.ne_zero
    have hH : liftLength J ≠ 0 := mul_ne_zero (by exact_mod_cast J.factor_pos.ne') G.windows.length_pos.ne'
    let I : ShortInterval :=
      (⟨(J.factor : ℝ) * G.windows.left (G.incidence.src e), liftLength J⟩ : ShortInterval).divide
        (G.incidence.q e : ℝ)
    let x := (G.incidence.q e : ℝ) * t / liftLength J - position G.windows (G.incidence.src e)
    have he : I.v + I.length * x = t := by
      dsimp [I, ShortInterval.divide, x, position, liftLength] at *
      have hf : (J.factor : ℝ) ≠ 0 := by exact_mod_cast J.factor_pos.ne'
      field_simp [G.windows.length_pos.ne', hf, hq]
      <;> ring
    have heq := (Diam.smoothness _ _ _ hd j).choose_spec.1 x
    rw [he] at heq
    change _ = ∑ m : Fin (k + 1), x ^ (m : ℕ) * (Diam.smoothness _ _ _ hd j).choose m
    calc
      _ = NewtonGridSpec.evalCoefficients k (Diam.smoothness _ _ _ hd j).choose x := heq
      _ = _ := (Fin.sum_univ_eq_sum_range
        (fun m : ℕ => x ^ m * (Diam.smoothness _ _ _ hd j).choose m) (k + 1)).symm

private theorem model_mono {G : ComparisonGraph X d V E C} {a b : ℝ}
    (h : GridDSpec.ControlledModel X G.lattice G.basis a) (hab : a ≤ b) :
    GridDSpec.ControlledModel X G.lattice G.basis b := by
  have height {x : ℝ} (hx : RationalEntryHeightAtMost x a) : RationalEntryHeightAtMost x b :=
    ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2.trans hab⟩
  have grids (J : Subgroup M.G) (hJ : GridDSpec.BoundedLogGrids G.basis J a) :
      GridDSpec.BoundedLogGrids G.basis J b := by
    obtain ⟨o, i, ho, hi, hg⟩ := hJ
    exact ⟨o, i, ho.trans hab, hi.trans hab, hg⟩
  have quotient (I : LieIdeal ℝ M.Algebra) {e : ℕ}
      (B : Module.Basis (Fin e) ℝ (M.Algebra ⧸ I)) (J : Subgroup M.G)
      (hJ : GridDSpec.QuotientLogGrids I B J a) : GridDSpec.QuotientLogGrids I B J b := by
    obtain ⟨o, i, ho, hi, ho', hi', hg, hg'⟩ := hJ
    exact ⟨o, i, ho, hi, ho'.trans hab, hi'.trans hab, hg, hg'⟩
  obtain ⟨h₂, hlat, hsub, had, hstr, ⟨B, hf, hr, hs⟩, hΓ, hΛ, hquot⟩ := h
  refine ⟨h₂.trans hab, hlat, hsub, had, fun i j l => height (hstr i j l),
    ⟨B, fun i j => height (hf i j), fun i j => height (hr i j), fun i j l => height (hs i j l)⟩,
    grids _ hΓ, grids _ hΛ, ?_⟩
  intro j
  obtain ⟨e, B, J, hJ, h₁, h₂, h₃, h₄, h₅⟩ := hquot j
  exact ⟨e, B, J, hJ, fun i l => height (h₁ i l), fun i l => height (h₂ i l),
    fun i l r => height (h₃ i l r), quotient _ _ _ h₄, quotient _ _ _ h₅⟩

private theorem walkLength_exists {s T : ℝ} (hs : 0 ≤ Real.log s) (hT : 1 < T) :
    ∃ j : ℕ, SpClosedSpec.WalkLength 5 s T j := by
  let a := 5 * Real.log s / Real.log T / 2
  have ha : 0 ≤ a := by
    dsimp [a]
    have := Real.log_pos hT
    positivity
  refine ⟨2 * ⌊a⌋₊, ⟨⌊a⌋₊, by omega⟩, ?_⟩
  have h₁ := Nat.floor_le ha
  have h₂ := Nat.lt_floor_add_one a
  push_cast
  rw [show 5 * Real.log s / Real.log T = 2 * a by dsimp [a]; ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem card_restrict (B : Finset V) : Fintype.card ↥B ≤ Fintype.card V := by
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- A split lift indexed by subtypes of the original vertices and records. -/
private structure SplitLift (G : ComparisonGraph X d V E C) (Ch Cs : ℕ) (δ : ℝ) where
  vertices : Finset V
  vertices_nonempty : vertices.Nonempty
  records : Finset E
  symmetric : SymmetricRecords G vertices records
  lift : Lift (restrictGraph G vertices records symmetric)
  labels : Finset ℕ
  correction : V → ℝ → M.G
  labels_mem : labels ⊆ bandPrimes G.T
  factor_eq : lift.factor = ∏ p ∈ labels, p
  length_lower : graphScale G ^ Ch ≤ liftLength lift
  length_upper : liftLength lift ≤ 2 * G.T * graphScale G ^ Ch
  original : ∀ a : ↥vertices, X.OnGrid 1 G.lattice (correction a) ∧
    ∀ t, dilate (lift.factor : ℝ) (lift.trajectory a) t =
      G.windows.trajectory a t * correction a t
  degree : ∀ a, δ * (primeCount G.T : ℝ) ^ 2 ≤
    (SpClosedSpec.outDegree (restrictGraph G vertices records symmetric).incidence a : ℝ)
  split : HasSplit lift Cs

private theorem splitLift_of_composite
    {G : ComparisonGraph X d V E C} {U : Finset V} {Ch Cs : ℕ} {η b : ℝ}
    (hcomp : Composite G U (Ch : ℝ) η)
    (hb : G.diameter ^ ((k + 1) * k) ≤ b)
    (hsplit : ∀ (B : Finset V) (Q : Finset E) (h : SymmetricRecords G B Q)
      (J : Lift (restrictGraph G B Q h)),
      (∀ a, density G U / 8 * (primeCount G.T : ℝ) ^ 2 ≤
        (SpClosedSpec.outDegree (restrictGraph G B Q h).incidence a : ℝ)) →
      (∀ e, X.IsAdapted (liftError J e) ∧
        ∃ c : Fin (k + 1) → Fin d → ℝ,
          (∀ m j, |c m j| ≤ b) ∧ ∀ t j, G.basis.repr (M.log (liftError J e t)) j =
            ∑ m : Fin (k + 1),
              (((restrictGraph G B Q h).incidence.q e : ℝ) * t / liftLength J -
                position G.windows (G.incidence.src e)) ^ (m : ℕ) * c m j) →
      graphScale G ^ Ch ≤ liftLength J →
      HasSplit J Cs) :
    Nonempty (SplitLift G Ch Cs (density G U / 8)) := by
  classical
  obtain ⟨labels, p, A, B, R, Q, Δ, g, ρ, _, hl, hp, hp0, _, hlow, hupp, _, _, _, _, _,
    hB, hBA, hQR, hsym, hdeg, hvertex, hedge⟩ := hcomp
  let G' := restrictGraph G B Q hsym
  let J : Lift G' :=
    { factor := p
      factor_pos := hp0
      trajectory := fun a => g a
      adapted := fun a => (hvertex a (hBA a.property)).2.1
      rightFactor := fun e => ρ e
      sampled := fun e => (hedge e (hQR e.property)).1
      comparison := fun e => (hedge e (hQR e.property)).2.1 }
  have hlow' : graphScale G ^ Ch ≤ liftLength J := by
    change graphScale G ^ Ch ≤ (p : ℝ) * G.windows.length
    simpa only [Real.rpow_natCast] using hlow
  have hdeg' (a : ↥B) : density G U / 8 * (primeCount G.T : ℝ) ^ 2 ≤
      (SpClosedSpec.outDegree G'.incidence a : ℝ) := by
    rw [restrictDegree G B Q hsym]
    exact hdeg a a.property
  refine ⟨⟨B, hB, Q, hsym, J, labels, Δ, hl, hp, hlow', ?_, ?_, hdeg',
    hsplit B Q hsym J hdeg' ?_ hlow'⟩⟩
  · change (p : ℝ) * G.windows.length ≤ _
    simpa only [Real.rpow_natCast] using hupp
  · intro a
    exact ⟨(hvertex a (hBA a.property)).1, (hvertex a (hBA a.property)).2.2.2⟩
  · intro e
    exact liftErrorCoefficients G' J e b hb (hedge e (hQR e.property)).2.2.1

private theorem on_good_indices {ι : Type i} (l : Filter ι) {p q : ι → Prop}
    (hp : ∀ᶠ j in l, p j)
    (hq : ∀ᶠ j : Subtype p in l.comap Subtype.val, q j.val) :
    ∀ᶠ j in l, q j := by
  rw [eventually_comap] at hq
  filter_upwards [hp, hq] with j hj h
  exact h ⟨j, hj⟩ rfl

private theorem spectral_subpower {ι : Type i} {l : Filter ι} {n b : ι → ℝ}
    (hn : Tendsto n l atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, |b j| ≤ Real.log (n j) ^ ε) :
    ∀ᶠ j in l, 2 ≤ Real.log (n j) ∧ 4 * (b j) ^ 2 ≤ Real.log (n j) := by
  have hl := Real.tendsto_log_atTop.comp hn
  filter_upwards [hl.eventually_ge_atTop 16, h (1/4) (by norm_num)] with j hj hb
  change 16 ≤ Real.log (n j) at hj
  have hs : 0 < Real.log (n j) := by linarith
  have h₂ : 2 ≤ Real.log (n j) ^ (1 / 4 : ℝ) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hj (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)] at hh
    norm_num at hh
    exact hh
  have h₄ : (Real.log (n j) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = Real.log (n j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  refine ⟨by linarith, ?_⟩
  rw [← sq_abs, ← h₄]
  nlinarith only [mul_le_mul hb hb (abs_nonneg _) (by positivity),
    mul_le_mul h₂ h₂ (by norm_num) (by positivity),
    mul_le_mul_of_nonneg_right
      (mul_le_mul h₂ h₂ (by norm_num) (by positivity))
      (sq_nonneg (Real.log (n j) ^ (1 / 4 : ℝ)))]

private noncomputable def retainedRecords (I : Incidence V E) (m : ℕ) : Finset E := by
  classical
  exact Finset.univ.filter (Retained I m)

private theorem ball_of_component (G : ComparisonGraph X d V E C) (m : ℕ) (root : V)
    (K μ δ b : ℝ) (hP : 0 < (primeCount G.T : ℝ)) (hS : 2 ≤ Real.log (graphScale G))
    (hb : 4 * b ^ 2 ≤ Real.log (graphScale G)) (hK : 0 < K) (hμ : 0 < μ) (hδ : 0 < δ)
    (hcard : (Fintype.card V : ℝ) ≤ K * graphScale G)
    (hJ : (G.J₀ : ℝ) ≤ b) (hδb : δ⁻¹ ≤ b) (hμb : μ ≤ b)
    (hrev : ∀ e, Retained G.incidence m e → Retained G.incidence m (G.incidence.reverse e))
    (hdeg : ∀ a : Component G.incidence m root,
      δ * (primeCount G.T : ℝ) ^ 2 / 2 ≤ (retainedDegree G.incidence m a.val : ℝ))
    (hmix : mixingEstimate G μ) :
    let R := retainedRecords G.incidence m
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (1 + (|Real.log K| + 1) / Real.log 2) * Real.log (graphScale G) ∧
      let B := SpBallSpec.ball G.incidence R root r
      graphScale G / (8 * b ^ 2) ≤ (B.card : ℝ) ∧
      (Real.log (graphScale G))⁻¹ * (B.card : ℝ) * (primeCount G.T : ℝ) ^ 2 ≤
        (SpBallSpec.distinctInternalCount G.incidence R B : ℝ) ∧
      ∀ a ∈ B, Relation.ReflTransGen (RetainedStep G.incidence m) root a := by
  classical
  intro R
  let A := Finset.univ.filter (Relation.ReflTransGen (RetainedStep G.incidence m) root)
  have hA : (A.card : ℝ) ≤ K * graphScale G :=
    (Nat.cast_le.mpr (Finset.card_le_univ A)).trans hcard
  have hroot : root ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hsym e (he : e ∈ R) : G.incidence.reverse e ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev e (Finset.mem_filter.mp he).2⟩
  have hclosed e (he : e ∈ R) (ha : G.incidence.src e ∈ A) : G.incidence.dst e ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ha).2.tail ⟨e, (Finset.mem_filter.mp he).2, rfl, rfl⟩⟩
  have hdegree a (ha : a ∈ A) :
      δ * (primeCount G.T : ℝ) ^ 2 / 2 ≤ ((R.filter (fun e => G.incidence.src e = a)).card : ℝ) := by
    have heq : R.filter (fun e => G.incidence.src e = a) =
        Finset.univ.filter (fun e => G.incidence.src e = a ∧ Retained G.incidence m e) := by
      ext e
      simp [R, retainedRecords, and_comm]
    rw [heq]
    exact hdeg ⟨a, (Finset.mem_filter.mp ha).2⟩
  have hmix' (A B : Finset V) := hmix A B
  simp only [show (-40 : ℝ) = ((-40 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at hmix'
  obtain ⟨r, hr, hrlog, hBA, _, _, hsize, hdistinct⟩ :=
    SpBall.exists_ball G R A root K μ δ b hP hS hb hK hμ hδ hA hJ hδb hμb
      hroot hsym hclosed hdegree hmix'
  refine ⟨r, hr, SpBall.radius_le_log_mul hK (div_pos G.Y_pos G.windows.length_pos)
    (by linarith) hrlog, hsize, hdistinct, ?_⟩
  intro a ha
  exact (Finset.mem_filter.mp (hBA ha)).2

private theorem flow_to_retained {G : ComparisonGraph X d V E C} {Ch Cs cg cq cv cl : ℕ}
    {δ b : ℝ} (J : SplitLift G Ch Cs δ) (A : Finset ↥J.vertices)
    (root : ↥J.vertices) (T₁ ρ : ↥J.vertices → ℝ → M.G) (m : ℕ)
    (hsize : graphScale G / b ≤ (A.card : ℝ))
    (hflow : FlowSpec.OnTransportedBall (restrictGraph G J.vertices J.records J.symmetric)
      J.lift A root T₁ ρ m cq cg cv cl) :
    DescentSpec.RetainedFlow G Ch cg cq cv cl b := by
  classical
  obtain ⟨K, v₀, h₀, L₀, R, P, κ, hK, hv, hvb, _, hm, hmb, hf⟩ := hflow
  let emb : ↥J.vertices ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  -- Extend the lifted trajectories to the input index type. The flow
  -- identities below are used only on the image of the retained ball.
  let g (a : V) : ℝ → M.G := if h : a ∈ J.vertices then J.lift.trajectory ⟨a,h⟩ else 1
  refine ⟨A.map emb, J.labels, J.lift.factor, J.correction, g, K, v₀, m,
    by rwa [Finset.card_map], J.labels_mem, J.factor_eq, J.lift.factor_pos,
    J.length_lower, J.length_upper, hK, hv, hvb, hm, hmb, ?_⟩
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
  have hg : g (emb a') = J.lift.trajectory a' := dite_eq_left a'.property
  rw [hg]
  refine ⟨(J.original a').1, J.lift.adapted a', (J.original a').2, ?_⟩
  obtain ⟨_, hpos, hleft, hρ, heq⟩ := hf a' ha'
  have hwindow : liftWindow J.lift a' =
      ⟨(J.lift.factor : ℝ) * G.windows.left a', (J.lift.factor : ℝ) * G.windows.length⟩ := by
    unfold liftWindow liftLength
    congr 1
    change (J.lift.factor : ℝ) * G.windows.length *
      (G.windows.left a' / G.windows.length) = _
    field_simp [G.windows.length_pos.ne']
  rw [hwindow] at hleft heq
  exact ⟨_, _, _, hpos, hleft, hρ, fun t ht => (heq t ht).2⟩

set_option maxHeartbeats 1200000 in
private theorem descend_split_family.{i',a',b',c',e'}
    {ι : Type i'} (l : Filter ι) {D k d Ch Cs Cgrid Cgroup Cvector Cleft : ℕ}
    {Δ bg BT K : ℝ} {C : PositionBounds}
    {M : ι → NilpotentLieGroup.{a',b'}} {X : ∀ j, FilteredNilmanifold (M j) k}
    {V : ι → Type c'} {E : ι → Type e'} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
    (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) C)
    (δ μ b bsize : ι → ℝ) (J : ∀ j, SplitLift (G j) Ch Cs (δ j))
    (hK : 0 < K)
    (hdenom : ∀ (D : ℕ) (C : PositionBounds) (Δ bg BT : ℝ) (Bsplit : ℕ),
      0 < Δ → Δ ≤ WidthSpec.delta → IsGraphExponent D Δ bg →
      ∀ (ι : Type i') (l : Filter ι)
        (M : ι → NilpotentLieGroup.{a',b'}) (k' d : ι → ℕ)
        (X : ∀ j, FilteredNilmanifold (M j) (k' j))
        (V : ι → Type c') (E : ι → Type e')
        [∀ j, Fintype (V j)] [∀ j, Fintype (E j)] [∀ j, Nonempty (V j)]
        (G : ∀ j, ComparisonGraph (X j) (d j) (V j) (E j) C)
        (A : ∀ j, Lift (G j)) (ρ : ∀ j, V j → ℝ → (M j).G) (m : ∀ j, V j → ℕ)
        (δ : ι → ℝ),
        let n j := N (G j).Y (G j).windows.length
        let s j := Real.log (n j)
        (∀ j, k' j ≤ k) → Tendsto n l atTop →
        (∀ᶠ j in l, s j ^ bg ≤ (G j).T ∧ (G j).T ≤ s j ^ BT ∧ 0 < δ j ∧
          SplitSamples (G j) (A j) (ρ j) (m j) ∧
          (∀ a, (m j a : ℝ) ≤ n j ^ Bsplit) ∧
          ∀ a, δ j * (primeCount (G j).T : ℝ) ^ 2 ≤
            (edgeCount (G j).incidence {a} Finset.univ : ℝ)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in l,
          ((G j).J₀ : ℝ) ≤ s j ^ ε ∧ (δ j)⁻¹ ≤ s j ^ ε) →
        Tendsto (fun j => GramSpec.kappa Δ (n j) (G j).T *
          s j ^ (2 * (A1 D : ℝ))) l (𝓝 0) →
        ∀ᶠ j in l, ∃ root : V j,
          (∀ a, m j a ≤ m j root) ∧ (m j root : ℝ) ≤ s j ^ Cgrid ∧
          (∀ e, Retained (G j).incidence (m j root) e →
            Retained (G j).incidence (m j root) ((G j).incidence.reverse e)) ∧
          ∀ a : Component (G j).incidence (m j root) root,
            m j a.val = m j root ∧
            δ j * (primeCount (G j).T : ℝ) ^ 2 / 2 ≤
              (retainedDegree (G j).incidence (m j root) a.val : ℝ))
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta) (hbg : IsGraphExponent D Δ bg)
    (hflow : ∀ (Cball : ℝ) (F : PositionBounds), 0 < Cball →
      ∀ {ι : Type i'} (l : Filter ι) (L : ι → NilpotentLieGroup.{a',b'})
        (X : ∀ j, FilteredNilmanifold (L j) k) (V : ι → Type c') (E : ι → Type e')
        [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
        (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) F) (J : ∀ j, Lift (G j))
        (retained : ∀ j, Finset (E j)) (root : ∀ j, V j) (r mstar : ι → ℕ)
        (T₁ ρ : ∀ j, V j → ℝ → (L j).G) (edgeConstant : ∀ j, E j → (G j).lattice),
        let n j := TransportSpec.scale (G j)
        let s j := Real.log (n j)
        let B j := SpBallSpec.ball (G j).incidence (retained j) (root j) (r j)
        Tendsto n l atTop → GramRequirement l D Δ s (fun j => (G j).T) →
        (∀ᶠ j in l,
          1 ≤ r j ∧ (r j : ℝ) ≤ Cball * s j ∧
          (∀ e ∈ retained j, (G j).incidence.reverse e ∈ retained j) ∧
          (s j)⁻¹ * ((B j).card : ℝ) * (primeCount (G j).T : ℝ)^2 ≤
            (SpBallSpec.distinctInternalCount (G j).incidence (retained j) (B j) : ℝ) ∧
          GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (s j ^ (1 : ℕ)) ∧
          (G j).diameter ≤ s j ^ (1 : ℕ) ∧
          (∀ a, HasRescaledHeightAtMost (X j).toFilteredLieGroup (G j).basis
            (liftLength (J j)) (n j ^ Cs) (T₁ j a)) ∧
          (∀ e t, T₁ j ((G j).incidence.src e) (((G j).incidence.q e : ℕ) * t) =
            liftError (J j) e t * T₁ j ((G j).incidence.dst e) (((G j).incidence.p e : ℕ) * t) *
              (edgeConstant j e : (L j).G)) ∧
          0 < mstar j ∧ (mstar j : ℝ) ≤ s j ^ Cgrid ∧
          (∀ a ∈ B j, (X j).OnGrid (mstar j : ℝ) (G j).lattice (ρ j a) ∧
            ∀ t, (J j).trajectory a t = T₁ j a t * ρ j a t)) →
        ∀ᶠ j in l, FlowSpec.OnTransportedBall (G j) (J j) (B j) (root j) (T₁ j) (ρ j) (mstar j)
          Cgrid Cgroup Cvector Cleft)
    (hn : Tendsto (fun j => graphScale (G j)) l atTop)
    (hGram : GramRequirement l D Δ (fun j => Real.log (graphScale (G j))) (fun j => (G j).T))
    (hGram' : Tendsto (fun j => GramSpec.kappa Δ (graphScale (G j)) (G j).T *
      Real.log (graphScale (G j)) ^ (2 * (A1 D : ℝ))) l (𝓝 0))
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l,
      ((G j).J₀ : ℝ) ≤ (Real.log (graphScale (G j))) ^ ε ∧
      (δ j)⁻¹ ≤ (Real.log (graphScale (G j))) ^ ε)
    (hdata : ∀ᶠ j in l,
      let s := Real.log (graphScale (G j))
      s ^ bg ≤ (G j).T ∧ (G j).T ≤ s ^ BT ∧ 2 ≤ (G j).T ∧
      0 < (primeCount (G j).T : ℝ) ∧ 0 < δ j ∧ 0 < μ j ∧ mixingEstimate (G j) (μ j) ∧
      (Fintype.card (V j) : ℝ) ≤ K * graphScale (G j) ∧
      2 ≤ s ∧ 4 * (b j) ^ 2 ≤ s ∧ ((G j).J₀ : ℝ) ≤ b j ∧ (δ j)⁻¹ ≤ b j ∧ μ j ≤ b j ∧
      8 * (b j) ^ 2 ≤ bsize j ∧
      GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis s ∧ (G j).diameter ≤ s) :
    ∀ᶠ j in l, DescentSpec.RetainedFlow (G j) Ch Cgroup Cgrid Cvector Cleft (bsize j) := by
  classical
  let V' (j : ι) := ↥(J j).vertices
  let E' (j : ι) := ↥(J j).records
  let (j : ι) : Fintype (V' j) := inferInstanceAs (Fintype ↥(J j).vertices)
  let (j : ι) : Fintype (E' j) := inferInstanceAs (Fintype ↥(J j).records)
  let (j : ι) : Nonempty (V' j) := by
    obtain ⟨v, hv⟩ := (J j).vertices_nonempty
    exact ⟨⟨v, hv⟩⟩
  let G' j := restrictGraph (G j) (J j).vertices (J j).records (J j).symmetric
  let A j := (J j).lift
  have split j := (J j).split
  choose T₁ ρ m edgeFactor hvertex hedge using split
  -- The denominator theorem sees the split right factors on the full pruned graph.
  have hden := hdenom D C Δ bg BT Cs hΔ hΔ' hbg ι l M (fun _ => k) (fun _ => d)
    X V' E' G' A ρ m δ (fun _ => le_rfl) hn (by
      filter_upwards [hdata] with j h
      exact ⟨h.1, h.2.1, h.2.2.2.2.1,
        ⟨fun a => (hvertex j a).2.1, edgeFactor j, fun e t => (hedge j e t).2⟩,
        fun a => (hvertex j a).2.2.1, (J j).degree⟩) hsub hGram'
  let Cball : ℝ := 1 + (|Real.log K| + 1) / Real.log 2
  have hCball : 0 < Cball := by dsimp [Cball]; positivity
  let R (j : ι) (root : V' j) : Finset (E' j) := retainedRecords (G' j).incidence (m j root)
  let B (j : ι) (root : V' j) (r : ℕ) := SpBallSpec.ball (G' j).incidence (R j root) root r
  let Ready (j : ι) (root : V' j) (r : ℕ) : Prop :=
    let n := graphScale (G j)
    let s := Real.log n
    1 ≤ r ∧ (r : ℝ) ≤ Cball * s ∧
    (∀ e ∈ R j root, (G' j).incidence.reverse e ∈ R j root) ∧
    s⁻¹ * ((B j root r).card : ℝ) * (primeCount (G j).T : ℝ)^2 ≤
      (SpBallSpec.distinctInternalCount (G' j).incidence (R j root) (B j root r) : ℝ) ∧
    0 < m j root ∧ (m j root : ℝ) ≤ s ^ Cgrid ∧
    (∀ a ∈ B j root r, (X j).OnGrid (m j root : ℝ) (G j).lattice (ρ j a)) ∧
    n / bsize j ≤ ((B j root r).card : ℝ)
  have hready : ∀ᶠ j in l, ∃ p : V' j × ℕ, Ready j p.1 p.2 := by
    filter_upwards [hdata, hden] with j hd hden
    obtain ⟨_, _, _, hP, hδ, hμ, hmix, hcard, hS, hbudget, hJ, hδb, hμb, hsize, _, _⟩ := hd
    obtain ⟨root, _, hmB, hrev, hdeg⟩ := hden
    have hcard' : (Fintype.card (V' j) : ℝ) ≤ K * graphScale (G j) :=
      (Nat.cast_le.mpr (card_restrict (J j).vertices)).trans hcard
    obtain ⟨r, hr, hrB, hballSize, hdistinct, hballComp⟩ :=
      ball_of_component (G' j) (m j root) root K (μ j) (δ j) (b j)
        hP hS hbudget hK hμ hδ hcard' hJ hδb hμb hrev (fun a => (hdeg a).2)
        (restrictMixing (G j) (J j).vertices (J j).records (J j).symmetric (μ j) hmix)
    refine ⟨(root, r), hr, hrB, ?_, hdistinct, (hvertex j root).2.1.1, hmB, ?_,
      (div_le_div_of_nonneg_left (div_pos (G j).Y_pos (G j).windows.length_pos).le
        (by have := hμ.trans_le hμb; positivity) hsize).trans hballSize⟩
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev e (Finset.mem_filter.mp he).2⟩
    · intro a ha
      rw [← (hdeg ⟨a, hballComp a ha⟩).1]
      exact (hvertex j a).2.1.2.1
  let p (j : ι) : V' j × ℕ := if h : ∃ p : V' j × ℕ, Ready j p.1 p.2 then h.choose
    else (Classical.choice inferInstance, 0)
  have hp : ∀ᶠ j in l, Ready j (p j).1 (p j).2 :=
    hready.mono fun j h => by simpa only [p, dite_eq_left h] using h.choose_spec
  -- Flow's transport construction uses this ball and the original split identities.
  have hf := hflow Cball C hCball l M X V' E' G' A (fun j => R j (p j).1)
    (fun j => (p j).1) (fun j => (p j).2) (fun j => m j (p j).1) T₁ ρ edgeFactor hn hGram (by
      filter_upwards [hp, hdata] with j hp hd
      obtain ⟨hr, hrS, hsym, hdist, hm, hmB, hsamp, _⟩ := hp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hmodel, hdiam⟩ := hd
      have hmodel' : GridDSpec.ControlledModel (X j) (G' j).lattice (G' j).basis
          (Real.log (TransportSpec.scale (G' j))) := hmodel
      have hdiam' : (G' j).diameter ≤ Real.log (TransportSpec.scale (G' j)) := hdiam
      exact ⟨hr, hrS, hsym, hdist, by simpa only [pow_one] using hmodel',
        by simpa only [pow_one] using hdiam', fun a => (hvertex j a).1,
        fun e t => (hedge j e t).1, hm, hmB,
        fun a ha => ⟨hsamp a ha, (hvertex j a).2.2.2⟩⟩)
  filter_upwards [hf, hp] with j hflow hp
  exact flow_to_retained (J j) _ _ (T₁ j) (ρ j) _ hp.2.2.2.2.2.2.2 hflow

open private compareScales tStarPow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
open private band_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonDenominator

private theorem envelope_walk (A : ℝ) :
    SpClosedSpec.Subpower (fun n => spectralEnvelope A (n ^ (2 : ℕ))) := by
  intro ε hε
  have hpow : Tendsto (fun n : ℝ => n ^ (2 : ℕ)) atTop atTop := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_atTop (show (0 : ℝ) < ((2 : ℕ) : ℝ) by norm_num)
  have he := tStarPow hpow A (ε / 2) (by positivity)
  filter_upwards [he, (Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ),
    eventually_gt_atTop (0 : ℝ)] with n hn hs hn₀
  have hs₀ : 0 < Real.log n := by linarith
  have hlog : Real.log (L (n ^ (2 : ℕ))) ≤ 2 * Real.log (Real.log n) := by
    unfold L
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hs₀.ne']
    linarith [Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hs]
  rw [spectralEnvelope, Real.rpow_def_of_pos hs₀]
  exact Real.exp_le_exp.mpr (hn.trans (by nlinarith))

private theorem envelope_le_square {x n A : ℝ} (hA : 0 ≤ A) (hx : 0 < x)
    (hn : 0 < n) (hxL : 1 ≤ L x) (ht : 1 ≤ tStar x) (h : L x ≤ 2 * Real.log n) :
    spectralEnvelope A x ≤ spectralEnvelope A (n ^ (2 : ℕ)) := by
  have hx' : x ≤ n ^ (2 : ℕ) := by
    apply (Real.log_le_log_iff hx (by positivity)).mp
    simpa only [L, Real.log_pow, Nat.cast_ofNat] using h
  have hlog : 0 < Real.log (Real.log x) := by
    have hh : 0 < Real.log (Real.log (Real.log x)) := by
      change 0 < tStar x
      linarith
    exact zero_lt_one.trans ((Real.log_pos_iff (Real.log_nonneg hxL)).mp hh)
  have hxlog : 0 < Real.log x := by change 0 < L x; linarith
  have hnlog := Real.log_le_log hx hx'
  have hlog' := Real.log_le_log hxlog hnlog
  exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (by linarith) (Real.log_le_log hlog hlog') hA)

set_option maxHeartbeats 1500000 in
private theorem descent_fixed_shape.{i',a',b',c',e'}
    (D k d : ℕ) (Δ : ℝ) (hstructure : StructuralParametersAdmissible D k Δ)
    (hd : d ≤ D) (hΔ' : Δ ≤ WidthSpec.delta) :
    ∃ (bg : ℝ) (ChMin Cgroup Cgrid Cvector Cleft : ℕ),
    IsGraphExponent D Δ bg ∧ 0 < ChMin ∧
    ∀ (Ch : ℕ), ChMin ≤ Ch →
    ∀ {ι : Type i'} (l : Filter ι) (x : ι → ℝ) (bStar BT : ℝ),
      Tendsto x l atTop → bg + 2 ≤ bStar → bStar < BT →
    ∀ {M : ι → NilpotentLieGroup.{a',b'}} {X : ∀ j, FilteredNilmanifold (M j) k}
      {V : ι → Type c'} {E : ι → Type e'} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
      {C : PositionBounds} (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) C)
      (H : ι → ℝ),
      IsLogarithmicScale l x (fun j => (G j).Y) →
      HasFixedLogPowerSize l x (fun j => (G j).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in l, L (x j) ^ bStar / 2 ≤ (G j).T ∧
        (G j).T ≤ L (x j) ^ BT ∧ cₕ * L (x j) ^ (10 * BT + 2) ≤ (G j).windows.length) →
    ∀ (Q₀ K : ℝ) (d₀ : ι → ℝ), 0 < Q₀ →
      (∀ᶠ j in l,
        let R := spectralEnvelope Q₀ (x j)
        GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (H j) ∧
        H j ≤ R ∧ (G j).diameter ≤ R ∧ ((G j).J₀ : ℝ) ≤ R ∧
        graphScale (G j) / R ≤ (Fintype.card (V j) : ℝ) ∧
        (Fintype.card (V j) : ℝ) ≤ K * graphScale (G j) ∧
        R⁻¹ ≤ d₀ j ∧ d₀ j ≤ density (G j) Finset.univ) →
    ∀ (μ : ι → ℝ) (Q Qmix : ℝ), 0 < Q →
      (∀ᶠ j in l, |μ j| ≤ spectralEnvelope Qmix (x j)) →
      (∀ᶠ j in l, 0 < μ j ∧ mixingEstimate (G j) (μ j)) →
      GramRequirement l D Δ (fun j => Real.log (graphScale (G j))) (fun j => (G j).T) →
      (∀ᶠ j in l, ∃ U : Finset (V j),
        (spectralEnvelope Q (x j))⁻¹ ≤ density (G j) U / 8 ∧
        Composite (G j) U (Ch : ℝ) (Real.log (graphScale (G j)))⁻¹) →
      ∀ᶠ j in l, DescentSpec.RetainedFlow (G j) Ch Cgroup Cgrid Cvector Cleft
        (spectralEnvelope (max Q (max Qmix Q₀) + 1 + 2) (x j)) := by
  classical
  have hD := hstructure.1
  have hΔ := hstructure.2.2
  obtain ⟨bg, c, C₀, hbg, _, hc, _, hterminal⟩ := Budget.terminalBudget.{i'} D k Δ hstructure hΔ'
  obtain ⟨Ch₀, Cs, hwalk⟩ := Walk.split.{a',b',c',e'} k d 5 (by norm_num)
  obtain ⟨Cgrid, hdenom⟩ := CommonDenominator.commonDenominator.{a',b',c',e',i'} k
  obtain ⟨Cgroup, Cvector, Cleft, hflow⟩ :=
    Flow.flow.{i',a',b',c',e'} D d k Cs 1 Cgrid Δ hD hd hΔ hΔ'
  refine ⟨bg, max 1 Ch₀, Cgroup, Cgrid, Cvector, Cleft, hbg,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro Ch hCh ι l x bStar BT hx hbStar hBT M X V E _ _ C G H hY hh hwindow Q₀ K d₀ hQ₀ hin
    μ Q Qmix hQ hμenv hmix hGram hcomp
  let n j := graphScale (G j)
  let s j := Real.log (n j)
  let T j := (G j).T
  let K' := max 1 K
  have hK' : 0 < K' := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨hn, hseq, hspec, _⟩ := Budget.logarithmicBudget.{i'} l x
    (fun j => (G j).Y) (fun j => (G j).windows.length) hx hY hh
  have hn' : Tendsto n l atTop := hn
  have hs := Real.tendsto_log_atTop.comp hn'
  obtain ⟨cₕ, hcₕ, hwin⟩ := hwindow
  obtain ⟨hterm, _⟩ := hterminal l x (fun j => (G j).Y) (fun j => (G j).windows.length)
    T bStar BT cₕ hx hY hh hbStar hBT hcₕ hwin
  let A := max Q (max Qmix Q₀) + 1
  let b j := spectralEnvelope A (x j)
  let bsize j := spectralEnvelope (A + 2) (x j)
  have hQA : Q ≤ A := by unfold A; linarith [le_max_left Q (max Qmix Q₀)]
  have hQmixA : Qmix ≤ A := by
    unfold A
    linarith [(le_max_left Qmix Q₀).trans (le_max_right Q (max Qmix Q₀))]
  have hQ₀A : Q₀ + 1 ≤ A := by
    unfold A
    linarith [(le_max_right Qmix Q₀).trans (le_max_right Q (max Qmix Q₀))]
  have hA : 0 < A := hQ.trans_le hQA
  have hQ₀le : Q₀ ≤ A := by linarith
  have hspecb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, |b j| ≤ s j ^ ε :=
    hspec b ⟨A, hA, Eventually.of_forall fun j => abs_of_pos (Real.exp_pos _)|>.le⟩
  have hbball := spectral_subpower hn' hspecb
  have hts : Tendsto (fun j => tStar (x j)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx))
  let p := (k + 1) * k
  have hlargeTstar := hts.eventually_ge_atTop (max 3 (p : ℝ))
  have hcompare := compareScales hx hseq
  have hbg₀ : (1100 : ℝ) < bg := (le_max_left _ _).trans_lt hbg
  have hBT₀ : 0 < BT := by linarith
  have hupper : ∀ᶠ j in l, T j ≤ s j ^ (BT + 1) := by
    filter_upwards [hcompare, hwin, hs.eventually_ge_atTop ((2 : ℝ) ^ BT)] with j hj hw hp
    have hs₂ : 2 ≤ s j := hj.1
    have hs₀ : 0 < s j := by linarith
    calc
      T j ≤ L (x j) ^ BT := hw.2.1
      _ ≤ (2 * s j) ^ BT := Real.rpow_le_rpow (by linarith [hj.2.1]) hj.2.2.1 hBT₀.le
      _ = (2 : ℝ) ^ BT * s j ^ BT := Real.mul_rpow (by norm_num) hs₀.le
      _ ≤ s j * s j ^ BT := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = s j ^ (BT + 1) := by rw [Real.rpow_add hs₀, Real.rpow_one, mul_comm]
  have hband : ∀ᶠ j in l, s j ^ bg ≤ T j ∧ T j ≤ s j ^ (BT + 1) ∧
      2 ≤ T j ∧ 0 < (primeCount (T j) : ℝ) ∧
      c * (T j / Real.log (T j)) ≤ (primeCount (T j) : ℝ) ∧
      (primeCount (T j) : ℝ) ≤ C₀ * (T j / Real.log (T j)) ∧
      s j ^ (4 : ℕ) ≤ T j := by
    filter_upwards [hterm, hupper, hs.eventually_ge_atTop 2] with j hh hu hs₂
    change 2 ≤ s j at hs₂
    have h₄ : s j ^ (4 : ℕ) ≤ T j := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ s j)
        (by push_cast; linarith : ((4 : ℕ) : ℝ) ≤ bg)).trans hh.1
    obtain ⟨hlo, hhi, hp⟩ := hh.2.2 true false
    change c * (T j / Real.log (T j)) ≤ ((GramSpec.primeBand (T j) true false).card : ℝ) at hlo
    change ((GramSpec.primeBand (T j) true false).card : ℝ) ≤ C₀ * (T j / Real.log (T j)) at hhi
    change s j ^ (1000 : ℝ) ≤ ((GramSpec.primeBand (T j) true false).card : ℝ) at hp
    rw [← band_eq] at hlo hhi hp
    refine ⟨hh.1, hu, ?_, (Real.rpow_pos_of_pos (by linarith) _).trans_le hp, hlo, hhi, h₄⟩
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hs₂ 4
    norm_num at this
    linarith
  -- The walk theorem is over the real scale atTop. Since log x ≤ 2 log n,
  -- this envelope for n majorizes the budget from the original scale x.
  let W n := spectralEnvelope A (n ^ (2 : ℕ))
  have hwalk' := hn'.eventually (hwalk (BT + 1) c C₀ K' C W hc hK' (envelope_walk A))
  have hlocal : ∀ᶠ j in l, ∃ δ : ℝ, 0 < δ ∧ δ⁻¹ ≤ b j ∧ Nonempty (SplitLift (G j) Ch Cs δ) := by
    filter_upwards [hcomp, hin, hband, hwalk', hlargeTstar, hcompare, hx.eventually_gt_atTop 0,
      hn'.eventually_gt_atTop 1] with j hcomp hin hband hw ht hcmp hxj hn₁
    obtain ⟨U, hδlower, hcomposite⟩ := hcomp
    obtain ⟨hmodel, hH, hdiam, hJ, _, hcard, _, _⟩ := hin
    obtain ⟨_, hThi, hT₂, _, hcpr, hCpr, hT₄⟩ := hband
    let δ := density (G j) U / 8
    have hδ : 0 < δ := (inv_pos.mpr (Real.exp_pos _)).trans_le hδlower
    have hT : 1 < T j := by linarith
    have ht₁ : 1 ≤ tStar (x j) := by linarith [le_max_left (3 : ℝ) (p : ℝ)]
    have htP : (p : ℝ) ≤ tStar (x j) := (le_max_right _ _).trans ht
    have hQb : spectralEnvelope Q (x j) ≤ b j :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht₁ hQA)
    have hRb : spectralEnvelope Q₀ (x j) ≤ b j :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht₁ hQ₀le)
    have hδb : δ⁻¹ ≤ b j :=
      (show δ⁻¹ ≤ spectralEnvelope Q (x j) from by
        have h : δ⁻¹ ≤ ((spectralEnvelope Q (x j))⁻¹)⁻¹ :=
          (inv_le_inv₀ hδ (inv_pos.mpr (Real.exp_pos _))).mpr hδlower
        rwa [inv_inv] at h).trans hQb
    have hbW : b j ≤ W (n j) :=
      envelope_le_square hA.le hxj (by linarith) hcmp.2.1 ht₁ hcmp.2.2.1
    have hdiamP : (G j).diameter ^ p ≤ W (n j) := by
      refine le_trans ?_ hbW
      calc
        _ ≤ spectralEnvelope Q₀ (x j) ^ p :=
          pow_le_pow_left₀ (by linarith [(G j).diameter_ge]) hdiam _
        _ = Real.exp ((tStar (x j) ^ Q₀) * p) := by
          rw [spectralEnvelope, ← Real.exp_nat_mul, mul_comm]
        _ ≤ b j := by
          apply Real.exp_le_exp.mpr
          calc
            _ ≤ tStar (x j) ^ Q₀ * tStar (x j) :=
              mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using htP) (by positivity)
            _ = tStar (x j) ^ (Q₀ + 1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht₁ hQ₀A
    obtain ⟨jwalk, hjwalk⟩ := walkLength_exists (Real.log_nonneg hn₁.le) hT
    refine ⟨δ, hδ, hδb, splitLift_of_composite hcomposite hdiamP ?_⟩
    intro B Q' hsym J hdegree herr hlength
    have hcard' : (Fintype.card ↥B : ℝ) ≤ K' * n j :=
      (Nat.cast_le.mpr (card_restrict B)).trans
        (hcard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
    have hrange : SpClosedSpec.CountRange (BT + 1) c C₀ W (n j) (T j) δ
        (primeCount (T j) : ℝ) (G j).J₀ jwalk :=
      ⟨hn₁, hT, hT₄, hThi, hδ, hδb.trans hbW, hJ.trans (hRb.trans hbW), hcpr, hCpr⟩
    exact hw (X j) (restrictGraph (G j) B Q' hsym) J δ (H j) jwalk rfl hcard' hrange hjwalk
      hdegree hmodel (hH.trans (hRb.trans hbW)) herr
      ((pow_le_pow_right₀ hn₁.le ((le_max_right 1 Ch₀).trans hCh)).trans hlength)
  have hGram' := (Budget.polynomialHeight l D Δ 0 n T (fun _ => 0) (fun _ => 1)
    hn' (by norm_num) (by
      filter_upwards [hband] with j h
      exact ⟨h.2.2.1, le_rfl, Nat.zero_lt_one, by simp, by simp⟩) hGram).2
  -- Use the lift witnesses on the eventual set where they are defined.
  let Good (j : ι) := ∃ δ : ℝ, 0 < δ ∧ δ⁻¹ ≤ b j ∧ Nonempty (SplitLift (G j) Ch Cs δ)
  let ι' := Subtype Good
  let l' : Filter ι' := l.comap Subtype.val
  have hι' : Tendsto (Subtype.val : ι' → ι) l' l := tendsto_comap
  let δ (j : ι') := j.property.choose
  let J (j : ι') := Classical.choice j.property.choose_spec.2.2
  have hδ (j : ι') : 0 < δ j ∧ (δ j)⁻¹ ≤ b j.val := ⟨j.property.choose_spec.1, j.property.choose_spec.2.1⟩
  have hJbound : ∀ᶠ j in l, ((G j).J₀ : ℝ) ≤ b j := by
    filter_upwards [hin, hlargeTstar] with j hj ht
    exact hj.2.2.2.1.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
      (by linarith [le_max_left (3 : ℝ) (p : ℝ)]) hQ₀le))
  have hμbound' : ∀ᶠ j in l, μ j ≤ b j := by
    filter_upwards [hμenv, hlargeTstar] with j hj ht
    exact (le_abs_self _).trans (hj.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
      (by linarith [le_max_left (3 : ℝ) (p : ℝ)]) hQmixA)))
  have hmodel : ∀ᶠ j in l, GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (s j) ∧
      (G j).diameter ≤ s j := by
    have h := hspec (fun j => spectralEnvelope Q₀ (x j))
      ⟨Q₀, hQ₀, Eventually.of_forall fun _ => (abs_of_pos (Real.exp_pos _)).le⟩ 1 zero_lt_one
    filter_upwards [hin, h] with j hj h
    rw [abs_of_pos (show 0 < spectralEnvelope Q₀ (x j) from Real.exp_pos _), Real.rpow_one] at h
    exact ⟨model_mono hj.1 (hj.2.1.trans h), hj.2.2.1.trans h⟩
  have hsize : ∀ᶠ j in l, 8 * b j ^ 2 ≤ bsize j := by
    filter_upwards [hlargeTstar] with j ht
    exact SpBall.enlarge_ball_envelope ((le_max_left _ _).trans ht) hA.le
      ((abs_of_pos (Real.exp_pos _)).le)
  apply on_good_indices l hlocal
  exact descend_split_family l' (fun j : ι' => G j.val) δ (fun j => μ j.val)
    (fun j => b j.val) (fun j => bsize j.val) J hK' hdenom hΔ hΔ' hbg hflow
    (hn'.comp hι') (hGram.comp_tendsto hι') (hGram'.comp hι') (fun ε hε => by
      filter_upwards [hι'.eventually hJbound, hι'.eventually (hspecb ε hε)] with j hj hb
      change |b j.val| ≤ s j.val ^ ε at hb
      have hb' := (le_abs_self _).trans hb
      exact ⟨hj.trans hb', (hδ j).2.trans hb'⟩) (by
      filter_upwards [hι'.eventually hband, hι'.eventually hmix, hι'.eventually hin,
        hι'.eventually hbball, hι'.eventually hJbound, hι'.eventually hμbound',
        hι'.eventually hsize, hι'.eventually hmodel] with j ht hm hi hb hJ hμ hsize hmod
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, (hδ j).1, hm.1, hm.2,
        hi.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos (G j.val).Y_pos (G j.val).windows.length_pos).le),
        hb.1, hb.2, hJ, (hδ j).2, hμ, hsize, hmod⟩)

private theorem retainedFlow_mono {G : ComparisonGraph X d V E C}
    {Ch cg cq cv cl cg' cq' cv' cl' : ℕ} {B : ℝ}
    (hs : 1 ≤ Real.log (graphScale G)) (hn : 1 ≤ graphScale G)
    (hg : cg ≤ cg') (hq : cq ≤ cq') (hv : cv ≤ cv') (hl : cl ≤ cl')
    (h : DescentSpec.RetainedFlow G Ch cg cq cv cl B) :
    DescentSpec.RetainedFlow G Ch cg' cq' cv' cl' B := by
  obtain ⟨A, labels, p, Δ, g, K, v, q, hsize, hlabels, hp, hp0, hlow, hupp, hK, hline,
    hvector, hq0, hgrid, hflow⟩ := h
  obtain ⟨hrat, hab, W, r, Y, hW, hY⟩ := hK
  have hheight := pow_le_pow_right₀ hs hg
  refine ⟨A, labels, p, Δ, g, K, v, q, hsize, hlabels, hp, hp0, hlow, hupp,
    ⟨hrat, hab, W, r, Y, hW, ?_⟩, hline,
    fun j => (hvector j).trans (pow_le_pow_right₀ hn hv),
    hq0, hgrid.trans (pow_le_pow_right₀ hs hq), ?_⟩
  · intro i j
    obtain ⟨z, heq, hz⟩ := hY i j
    exact ⟨z, heq, hz.trans hheight⟩
  · intro a ha
    obtain ⟨hΔ, had, heq, c, Lstar, ρstar, hc, hleft, hρ, hflow⟩ := hflow a ha
    refine ⟨hΔ, had, heq, c, Lstar, ρstar, hc, ?_, hρ, hflow⟩
    intro t ht
    obtain ⟨L', hd, hb⟩ := hleft t ht
    exact ⟨L', hd, fun i => ⟨(hb i).1.trans (pow_le_pow_right₀ hs hl),
      (hb i).2.trans (pow_le_pow_right₀ hs hl)⟩⟩

private def modelAtShape {kMax D : ℕ} {s t : Fin kMax × Fin (D + 1)}
    {M : NilpotentLieGroup.{u,v}} (h : s = t)
    (X : FilteredNilmanifold M (s.1.val + 1)) : FilteredNilmanifold M (t.1.val + 1) :=
  h.rec (motive := fun sh _ => FilteredNilmanifold M (sh.1.val + 1)) X

private def graphAtShape {kMax D : ℕ} {s t : Fin kMax × Fin (D + 1)}
    {M : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold M (s.1.val + 1)}
    (h : s = t) (G : ComparisonGraph X s.2.val V E C) :
    ComparisonGraph (modelAtShape h X) t.2.val V E C := by
  cases h
  exact G

private theorem graphAtShape_apply {kMax D : ℕ} {s t : Fin kMax × Fin (D + 1)}
    {M : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold M (s.1.val + 1)}
    {α : Sort*} (h : s = t) (G : ComparisonGraph X s.2.val V E C)
    (F : ∀ sh (Y : FilteredNilmanifold M (sh.1.val + 1)),
      ComparisonGraph Y sh.2.val V E C → α) :
    F t (modelAtShape h X) (graphAtShape h G) = F s X G := by
  cases h
  rfl

/-- Descent for the scale-dependent original comparison graphs, conditional on
the uniform lifting theorem for those same graphs. -/
theorem descent_conditional.{i',a',b',c',e'}
    (lifting : LiftSpec.liftingUniformStatement.{i',a',b',c',e'}) :
    DescentSpec.descentStatement.{i',a',b',c',e'} := by
  classical
  intro D kMax Δ hstructure hΔ
  obtain ⟨bgLift, hbgLift, hLift⟩ := lifting D kMax Δ hstructure hΔ
  let Shape := Fin kMax × Fin (D + 1)
  let s₀ : Shape := (⟨0, hstructure.2.1⟩, ⟨0, Nat.zero_lt_succ D⟩)
  have hfinite : (Finset.univ : Finset Shape).Nonempty := ⟨s₀, Finset.mem_univ _⟩
  have hfixed (s : Shape) :=
    descent_fixed_shape.{i',a',b',c',e'} D (s.1.val + 1) s.2.val Δ
      ⟨hstructure.1, Nat.zero_lt_succ _, hstructure.2.2⟩
      (Nat.le_of_lt_succ s.2.isLt) hΔ
  choose bg ch cg cq cv cl _hbg hch hfixed using hfixed
  let bgAll := (Finset.univ : Finset Shape).sup' hfinite bg
  let Ch := Finset.univ.sup ch
  let Cgroup := Finset.univ.sup cg
  let Cgrid := Finset.univ.sup cq
  let Cvector := Finset.univ.sup cv
  let Cleft := Finset.univ.sup cl
  have hbgAll (s : Shape) : bg s ≤ bgAll :=
    Finset.le_sup' bg (Finset.mem_univ s)
  have hCh (s : Shape) : ch s ≤ Ch := Finset.le_sup (f := ch) (Finset.mem_univ s)
  have hCh₀ : 0 < Ch := (hch s₀).trans_le (hCh s₀)
  refine ⟨max bgLift bgAll, Ch, Cgroup, Cgrid, Cvector, Cleft,
    hbgLift.trans_le (le_max_left _ _), hCh₀, ?_⟩
  intro ι l x bStar BT hx hbStar hBT shape M X V E _ _ C G H hY hh hwindow Q₀ K d₀ hQ₀ hin
  obtain ⟨μ, _, _, hμbound, _, _, hmix, _, Q, _, hQ, hGram, _, hcomp⟩ :=
    hLift l x bStar BT hx (by linarith [le_max_left bgLift bgAll]) hBT shape G H hY hh
      hwindow Q₀ K d₀ hQ₀ hin
  obtain ⟨Qmix, _, hμenv⟩ := hμbound
  let Qsize := max Q (max Qmix Q₀) + 1 + 2
  refine ⟨Q, Qsize, hQ, by dsimp [Qsize]; linarith [le_max_left Q (max Qmix Q₀)], ?_⟩
  intro hno
  have hcomp' : ∀ᶠ j in l, ∃ U : Finset (V j),
      (spectralEnvelope Q (x j))⁻¹ ≤ density (G j) U / 8 ∧
      Composite (G j) U (Ch : ℝ) (Real.log (graphScale (G j)))⁻¹ := by
    filter_upwards [hcomp (Ch : ℝ) (by exact_mod_cast hCh₀), hno] with j hj hn
    obtain ⟨U, _, hd, hc⟩ := hj hn
    exact ⟨U, hd, hc⟩
  obtain ⟨hn, _, _, _⟩ := Budget.logarithmicBudget.{i'} l x
    (fun j => (G j).Y) (fun j => (G j).windows.length) hx hY hh
  have hS : Tendsto (fun j => Real.log (graphScale (G j))) l atTop :=
    Real.tendsto_log_atTop.comp hn
  let P j := DescentSpec.RetainedFlow (G j) Ch Cgroup Cgrid Cvector Cleft
    (spectralEnvelope Qsize (x j))
  have hfiber (s : Shape) : ∀ᶠ j in l, shape j = s → P j := by
    let I := {j // shape j = s}
    let l' : Filter I := l.comap Subtype.val
    have hi : Tendsto (Subtype.val : I → ι) l' l := tendsto_comap
    let X' (j : I) : FilteredNilmanifold (M j.val) (s.1.val + 1) := modelAtShape j.property (X j.val)
    let G' (j : I) : ComparisonGraph (X' j) s.2.val (V j.val) (E j.val) C :=
      graphAtShape j.property (G j.val)
    have hY' (j : I) : (G' j).Y = (G j.val).Y :=
      graphAtShape_apply j.property (G j.val) (fun _ _ g => g.Y)
    have hh' (j : I) : (G' j).windows.length = (G j.val).windows.length :=
      graphAtShape_apply j.property (G j.val) (fun _ _ g => g.windows.length)
    have hT' (j : I) : (G' j).T = (G j.val).T :=
      graphAtShape_apply j.property (G j.val) (fun _ _ g => g.T)
    have hf := hfixed s Ch (hCh s) l' (fun j => x j.val) bStar BT (hx.comp hi)
      (by linarith [(hbgAll s).trans (le_max_right bgLift bgAll)]) hBT
      G' (fun j => H j.val)
      (by
        obtain ⟨A, hA, hY⟩ := hY
        exact ⟨A, hA, by simpa only [hY'] using hi.eventually hY⟩)
      (by
        obtain ⟨A, hA, hh⟩ := hh
        exact ⟨A, hA, by simpa only [hh'] using hi.eventually hh⟩)
      (by
        obtain ⟨cₕ, hcₕ, hw⟩ := hwindow
        exact ⟨cₕ, hcₕ, by simpa only [hT', hh'] using hi.eventually hw⟩)
      Q₀ K (fun j => d₀ j.val) hQ₀
      (by
        filter_upwards [hi.eventually hin] with j hj
        let R := spectralEnvelope Q₀ (x j.val)
        have he := graphAtShape_apply j.property (G j.val) (fun _ X g =>
          GridDSpec.ControlledModel X g.lattice g.basis (H j.val) ∧
          H j.val ≤ R ∧ g.diameter ≤ R ∧ (g.J₀ : ℝ) ≤ R ∧
          graphScale g / R ≤ (Fintype.card (V j.val) : ℝ) ∧
          (Fintype.card (V j.val) : ℝ) ≤ K * graphScale g ∧
          R⁻¹ ≤ d₀ j.val ∧ d₀ j.val ≤ density g Finset.univ)
        exact he.mpr hj)
      (fun j => μ j.val) Q Qmix hQ (hi.eventually hμenv)
      (by
        filter_upwards [hi.eventually hmix] with j hj
        have he := graphAtShape_apply j.property (G j.val)
          (fun _ _ g => mixingEstimate g (μ j.val))
        exact ⟨hj.1, he.mpr hj.2⟩)
      (by simpa only [GramRequirement, Function.comp_def, hT', S, graphScale, hY', hh'] using hGram.comp_tendsto hi)
      (by
        filter_upwards [hi.eventually hcomp'] with j hj
        have he := graphAtShape_apply j.property (G j.val) (fun _ _ g =>
          ∃ U : Finset (V j.val),
            (spectralEnvelope Q (x j.val))⁻¹ ≤ density g U / 8 ∧
            Composite g U (Ch : ℝ) (Real.log (graphScale g))⁻¹)
        exact he.mpr hj)
    have hf' : ∀ᶠ j : I in l', P j.val := by
      filter_upwards [hf, hi.eventually (hS.eventually_ge_atTop 1),
        hi.eventually (hn.eventually_ge_atTop 1)] with j hj hs hn
      have ht := graphAtShape_apply j.property (G j.val) (fun _ _ g =>
        DescentSpec.RetainedFlow g Ch (cg s) (cq s) (cv s) (cl s)
          (spectralEnvelope Qsize (x j.val)))
      exact retainedFlow_mono hs hn
        (Finset.le_sup (f := cg) (Finset.mem_univ s))
        (Finset.le_sup (f := cq) (Finset.mem_univ s))
        (Finset.le_sup (f := cv) (Finset.mem_univ s))
        (Finset.le_sup (f := cl) (Finset.mem_univ s)) (ht.mp hj)
    change (∀ᶠ j : I in l.comap Subtype.val, P j.val) at hf'
    rw [eventually_comap] at hf'
    exact hf'.mono fun j hj hshape => hj ⟨j, hshape⟩ rfl
  filter_upwards [Filter.eventually_all.mpr hfiber] with j hj
  exact hj (shape j) rfl

theorem descent.{i',a',b',c',e'} : DescentSpec.descentStatement.{i',a',b',c',e'} :=
  descent_conditional Lift.lifting

end
end LocalUniformity.Descent
