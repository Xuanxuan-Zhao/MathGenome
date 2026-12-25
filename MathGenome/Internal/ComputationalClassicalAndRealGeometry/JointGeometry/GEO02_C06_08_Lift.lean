import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08_Lift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Projection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Stack
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.MvPolynomial

namespace JointGeometry.CAD.Lift

open JointGeometry.Specs.CADLift
open JointGeometry.Specs.VariableBlocks
open Polynomial
open scoped BigOperators

open private rank_eq_of_minor_vanishing sylvesterMatrix_rank_eq_finrank_range
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_06

variable {n : ℕ} {fs : Finset (RationalPolynomial (n + 1))} {base : Cell n}

private theorem productDegrees (h : SignInvariantOn (Specs.CAD.project fs) base.carrier)
    (sub : Finset (RationalPolynomial (n + 1)))
    (hs : sub ⊆ derivativeClosure fs) (hne : sub.Nonempty) :
    let p := ∏ f ∈ sub, f
    (∀ x : base.carrier, specializeLastValue x.val p = 0) ∨
    ∃ d : ℕ, ∀ x : base.carrier,
      (specializeLastValue x.val p).natDegree = d ∧
      (specializeLastValue x.val p).coeff d ≠ 0 := by
  classical
  let p := ∏ f ∈ sub, f
  let F := fun x : base.carrier => specializeLastValue x.val p
  change (∀ x, F x = 0) ∨ ∃ d, ∀ x, (F x).natDegree = d ∧ (F x).coeff d ≠ 0
  have hzero (i : ℕ) (x y : base.carrier) : (F x).coeff i = 0 ↔ (F y).coeff i = 0 := by
    by_cases hi : i ≤ (lastVariableValue ℚ n p).natDegree
    · have hmem := Projection.coefficient_mem_project fs sub hs hne i hi
      have heq := h _ hmem x.val x.property y.val y.property
      change SignType.sign (MvPolynomial.aeval x.val (lastCoefficientValue p i)) =
        SignType.sign (MvPolynomial.aeval y.val (lastCoefficientValue p i)) at heq
      rw [← Projection.specialize_coeff, ← Projection.specialize_coeff] at heq
      exact sign_eq_zero_iff.symm.trans
        ((congrArg (· = 0) heq).to_iff.trans sign_eq_zero_iff)
    · have hz (z : base.carrier) : (F z).coeff i = 0 :=
        coeff_eq_zero_of_natDegree_lt ((Projection.specialize_degree_le z.val p).trans_lt
          (Nat.lt_of_not_ge hi))
      rw [hz x, hz y]
  by_cases hz : ∀ x, F x = 0
  · exact Or.inl hz
  · push Not at hz
    obtain ⟨x, hx⟩ := hz
    refine Or.inr ⟨(F x).natDegree, fun y => ?_⟩
    have hcx := leadingCoeff_ne_zero.mpr hx
    have hcy := fun hy => hcx ((hzero (F x).natDegree x y).mpr hy)
    refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ hcy, hcy⟩
    by_contra! hlt
    have hxy := coeff_eq_zero_of_natDegree_lt hlt
    have hyz : F y ≠ 0 := fun he => hcy (by simp [he])
    exact (leadingCoeff_ne_zero.mpr hyz) ((hzero (F y).natDegree x y).mp hxy)

theorem memberDegrees : memberDegreesStatement := by
  intro n fs base h p hp
  classical
  have hsub : ({p} : Finset _) ⊆ derivativeClosure fs := Finset.singleton_subset_iff.mpr hp
  simpa using productDegrees (base := base) h {p} hsub (Finset.singleton_nonempty p)

private theorem ordered_minor_abs {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (r c : Fin k ↪ Fin m)
    (hr : (Finset.univ.map r).card = k) (hc : (Finset.univ.map c).card = k) :
    |(A.submatrix r c).det| =
      |Specs.CAD.matrixMinor A (Finset.univ.map r) (Finset.univ.map c) hr hc| := by
  let ir (e : Fin k ↪ Fin m) : Fin k ≃ (↑(Finset.univ.map e) : Type) :=
    Equiv.ofBijective (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => e.injective (congrArg Subtype.val h), fun ⟨j, hj⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        exact ⟨i, rfl⟩⟩
  let er := (ir r).trans ((Finset.univ.map r).orderIsoOfFin hr).toEquiv.symm
  let ec := (ir c).trans ((Finset.univ.map c).orderIsoOfFin hc).toEquiv.symm
  have he : A.submatrix r c =
      (A.submatrix ((Finset.univ.map r).orderEmbOfFin hr)
        ((Finset.univ.map c).orderEmbOfFin hc)).submatrix er ec := by
    ext i j
    simp [Matrix.submatrix_apply, er, ec, Finset.orderEmbOfFin]
    rfl
  rw [he, Matrix.abs_det_submatrix_equiv_equiv]
  rfl

private theorem productRootCount (h : SignInvariantOn (Specs.CAD.project fs) base.carrier)
    (sub : Finset (RationalPolynomial (n + 1)))
    (hs : sub ⊆ derivativeClosure fs) (hne : sub.Nonempty)
    (d : ℕ) (hd : 1 ≤ d)
    (hdegree : ∀ x : base.carrier, (specializeLastValue x.val (∏ f ∈ sub, f)).natDegree = d)
    (x y : base.carrier) :
    ((specializeLastValue x.val (∏ f ∈ sub, f)).rootSet ℂ).ncard =
      ((specializeLastValue y.val (∏ f ∈ sub, f)).rootSet ℂ).ncard := by
  classical
  let p := ∏ f ∈ sub, f
  let F := fun z : base.carrier => specializeLastValue z.val p
  let A := fun z : base.carrier => (F z).sylvester (F z).derivative d (d - 1)
  have hbound : d ≤ (lastVariableValue ℚ n p).natDegree :=
    (hdegree x) ▸ Projection.specialize_degree_le x.val p
  have hrank : (A x).rank = (A y).rank := by
    apply rank_eq_of_minor_vanishing
    intro k r c
    by_cases hk : k = 0
    · subst k
      simp
    let rows := Finset.univ.map r
    let cols := Finset.univ.map c
    have hr : rows.card = k := by simp [rows]
    have hc : cols.card = k := by simp [cols]
    let matrix := Specs.CAD.sylvesterAtDegree (lastVariableValue ℚ n p) d
    have hm := Projection.minor_mem_project fs sub hs hne d hd hbound k
      (Nat.one_le_iff_ne_zero.mpr hk) rows cols hr hc
    have hsign := h _ hm x.val x.property y.val y.property
    change SignType.sign (MvPolynomial.aeval x.val (Specs.CAD.matrixMinor matrix rows cols hr hc)) =
      SignType.sign (MvPolynomial.aeval y.val (Specs.CAD.matrixMinor matrix rows cols hr hc)) at hsign
    have hmap (z : base.carrier) :
        MvPolynomial.aeval z.val (Specs.CAD.matrixMinor matrix rows cols hr hc) =
          Specs.CAD.matrixMinor (A z) rows cols hr hc := by
      change (MvPolynomial.aeval z.val).toRingHom _ = _
      rw [Projection.map_matrixMinor, Projection.specialize_at_actual_degree z.val p (hdegree z).le]
    rw [hmap x, hmap y] at hsign
    have hz := sign_eq_zero_iff.symm.trans
      ((congrArg (· = 0) hsign).to_iff.trans sign_eq_zero_iff)
    have hvanish (z : base.carrier) :
        ((A z).submatrix r c).det = 0 ↔ Specs.CAD.matrixMinor (A z) rows cols hr hc = 0 :=
      abs_eq_zero.symm.trans ((congrArg (· = 0) (ordered_minor_abs (A z) r c hr hc)).to_iff.trans
        abs_eq_zero)
    exact (hvanish x).trans (hz.trans (hvanish y).symm)
  have hreindex (z : base.carrier) :
      (A z).rank = (Specs.JointGeometry.GEO02_C06_06.sylvesterMatrix (F z) d).rank := by
    change (Polynomial.sylvester _ _ _ _).rank = _
    rw [Polynomial.sylvester_comm, Matrix.rank_reindex]
    rfl
  change ((F x).rootSet ℂ).ncard = ((F y).rootSet ℂ).ncard
  rw [GEO02_C06_06.rootCount_eq_sylvesterRank (F x) d hd (hdegree x),
    GEO02_C06_06.rootCount_eq_sylvesterRank (F y) d hd (hdegree y),
    ← sylvesterMatrix_rank_eq_finrank_range, ← sylvesterMatrix_rank_eq_finrank_range,
    ← hreindex x, ← hreindex y, hrank]

private theorem mem_activeMembers {p : RationalPolynomial (n + 1)} :
    p ∈ activeMembers fs base ↔
      p ∈ derivativeClosure fs ∧ ∃ x : base.carrier, specializeLastValue x.val p ≠ 0 := by
  classical
  exact Finset.mem_filter

private theorem activeMembers_subset :
    activeMembers fs base ⊆ derivativeClosure fs :=
  fun _ hp => (mem_activeMembers.mp hp).1

private theorem activeMember_ne_zero (h : SignInvariantOn (Specs.CAD.project fs) base.carrier)
    {p : RationalPolynomial (n + 1)} (hp : p ∈ activeMembers fs base) (x : base.carrier) :
    specializeLastValue x.val p ≠ 0 := by
  obtain ⟨y, hy⟩ := (mem_activeMembers.mp hp).2
  rcases memberDegrees fs base h p (activeMembers_subset hp) with hz | ⟨d, hd⟩
  · exact False.elim (hy (hz y))
  · exact fun he => (hd x).2 (by simp [he])

theorem activeProduct : activeProductStatement := by
  intro n fs base h
  classical
  let sub := activeMembers fs base
  let p := ∏ f ∈ sub, f
  let F := fun x : base.carrier => specializeLastValue x.val p
  change ∃ d m, ∀ x, F x ≠ 0 ∧ (F x).natDegree = d ∧ ((F x).rootSet ℂ).ncard = m
  have hne (x : base.carrier) : F x ≠ 0 := by
    change specializeLastValue x.val p ≠ 0
    rw [Projection.specialize_product]
    exact Finset.prod_ne_zero_iff.mpr (fun f hf => activeMember_ne_zero h hf x)
  rcases sub.eq_empty_or_nonempty with hempty | hsub
  · refine ⟨0, 0, fun x => ?_⟩
    simp [F, p, hempty, specializeLastValue]
  · rcases productDegrees h sub activeMembers_subset hsub with hz | ⟨d, hd⟩
    · exact ⟨0, 0, fun x => False.elim (hne x (hz x))⟩
    · by_cases hpos : 1 ≤ d
      · obtain ⟨f, hf⟩ := hsub
        have hsub : sub.Nonempty := ⟨f, hf⟩
        obtain ⟨y, _⟩ := (mem_activeMembers.mp hf).2
        exact ⟨d, ((F y).rootSet ℂ).ncard, fun x =>
          ⟨hne x, (hd x).1, productRootCount h sub activeMembers_subset hsub d hpos
            (fun z => (hd z).1) x y⟩⟩
      · have hd0 : d = 0 := by omega
        refine ⟨d, 0, fun x => ⟨hne x, (hd x).1, ?_⟩⟩
        have hdx : (F x).natDegree = 0 := (hd x).1.trans hd0
        rw [eq_C_of_natDegree_eq_zero hdx, rootSet_C, Set.ncard_empty]


private theorem continuous_eval {k : ℕ} (p : RationalPolynomial k) :
    Continuous (fun x : Fin k → ℝ => MvPolynomial.aeval x p) := by
  simp only [MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

private theorem stack_continuity {m : ℕ} (r : Fin m → base.carrier → ℝ)
    (hr : ∀ i, Continuous (r i)) (i : Fin m) :
    @Continuous _ _ (TopologicalSpace.induced Subtype.val
      (_root_.Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n))
      (Preorder.topology ℝ) (r i) := by
  have hreal : Preorder.topology ℝ = inferInstanceAs (TopologicalSpace ℝ) :=
    (OrderTopology.topology_eq_generate_intervals (α := ℝ)).symm
  have hcoord : _root_.Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n =
      inferInstanceAs (TopologicalSpace (Fin n → ℝ)) := by
    change @Pi.topologicalSpace (Fin n) (fun _ => ℝ) (fun _ => Preorder.topology ℝ) = _
    rw [hreal]
  rw [hcoord, hreal]
  exact hr i

theorem liftStack : liftStatement := by
  intro n fs base hbase h
  classical
  let sub := activeMembers fs base
  let F := fun x : base.carrier => specializeLastValue x.val (∏ p ∈ sub, p)
  let family := fun (p : sub) (x : base.carrier) => specializeLastValue x.val p.val
  have ha : RootSectionSpecs.activeIndices family = Finset.univ := by
    ext p
    simp only [RootSectionSpecs.activeIndices, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (mem_activeMembers.mp p.property).2
  have hprod (x : base.carrier) : RootSectionSpecs.activeProduct family x = F x := by
    unfold RootSectionSpecs.activeProduct
    rw [ha]
    change (∏ p : sub, specializeLastValue x.val p.val) = _
    rw [Finset.prod_coe_sort]
    exact (Projection.specialize_product x.val sub).symm
  obtain ⟨d, m, hcount⟩ := activeProduct fs base h
  have hcoeff (p : sub) (j : ℕ) : Continuous fun x => (family p x).coeff j := by
    have heq : (fun x : base.carrier => (family p x).coeff j) =
        (fun x => MvPolynomial.aeval x.val (lastCoefficientValue p.val j)) :=
      funext fun x => Projection.specialize_coeff x.val p.val j
    rw [heq]
    exact (continuous_eval _).comp continuous_subtype_val
  have hdegree (p : sub) :
      (∀ x, family p x = 0) ∨ ∃ d, ∀ x, family p x ≠ 0 ∧ (family p x).natDegree = d := by
    rcases memberDegrees fs base h p.val (activeMembers_subset p.property) with
      hz | ⟨e, he⟩
    · exact Or.inl hz
    · exact Or.inr ⟨e, fun x => ⟨activeMember_ne_zero h p.property x, (he x).1⟩⟩
  obtain ⟨k, r, hr, hmono, hroots, hinc⟩ :=
    orderedRealRootSections base.carrier hbase family hcoeff hdegree
      (fun x y => by rw [hprod, hprod]; exact ((hcount x).2.2).trans ((hcount y).2.2).symm)
  let s : Stack base := ⟨k, r, stack_continuity r hr, hmono⟩
  have hroots' (x : base.carrier) :
      Set.range (fun i => s.cut i x) = (F x).rootSet ℝ := (hroots x).trans (by rw [hprod])
  have hinc' (p : RationalPolynomial (n + 1)) (hp : p ∈ sub) (i : Fin s.count)
      (x y : base.carrier) :
      (specializeLastValue x.val p).eval (s.cut i x) = 0 ↔
        (specializeLastValue y.val p).eval (s.cut i y) = 0 :=
    hinc ⟨p, hp⟩ (ha.symm ▸ Finset.mem_univ _) i x y
  refine ⟨s, hroots', hinc', ?_⟩
  intro i p hp
  apply stackSign s (fun z => MvPolynomial.aeval z p) hbase (continuous_eval p).continuousOn
  by_cases hpa : p ∈ sub
  · refine Or.inr ⟨?_, ?_⟩
    · intro z hz he
      let x : base.carrier := ⟨Fin.init z, hz⟩
      have heval : (specializeLastValue x.val p).eval (z (Fin.last n)) = 0 := by
        have hzEval : (specializeLastValue x.val p).eval (z (Fin.last n)) =
            MvPolynomial.aeval (Fin.snoc (Fin.init z) (z (Fin.last n))) p :=
          VariableBlocks.evalSpecializeLast x.val (z (Fin.last n)) p
        rw [Fin.snoc_init_self] at hzEval
        exact hzEval.trans he
      have hzroot : z (Fin.last n) ∈ (F x).rootSet ℝ := by
        rw [mem_rootSet_of_ne (hcount x).1]
        change (F x).eval (z (Fin.last n)) = 0
        change (specializeLastValue x.val (∏ f ∈ sub, f)).eval (z (Fin.last n)) = 0
        rw [Projection.specialize_product, eval_prod]
        exact Finset.prod_eq_zero hpa heval
      rw [← hroots' x] at hzroot
      obtain ⟨j, hj⟩ := hzroot
      exact ⟨j, hj.symm⟩
    · intro j
      have hev (x : base.carrier) :
          (specializeLastValue x.val p).eval (s.cut j x) =
            MvPolynomial.aeval (Fin.snoc x.val (s.cut j x)) p :=
        VariableBlocks.evalSpecializeLast x.val (s.cut j x) p
      by_cases hj : ∃ x : base.carrier, (specializeLastValue x.val p).eval (s.cut j x) = 0
      · obtain ⟨x, hx⟩ := hj
        exact Or.inl fun y => (hev y) ▸ (hinc' p hpa j x y).mp hx
      · exact Or.inr fun x hx => hj ⟨x, (hev x).trans hx⟩
  · refine Or.inl fun z hz => ?_
    let x : base.carrier := ⟨Fin.init z, hz⟩
    have hzero : specializeLastValue x.val p = 0 :=
      by_contra fun hne => hpa (mem_activeMembers.mpr ⟨hp, x, hne⟩)
    have he := VariableBlocks.evalSpecializeLast x.val (z (Fin.last n)) p
    change (specializeLastValue x.val p).eval (z (Fin.last n)) =
      MvPolynomial.aeval (Fin.snoc x.val (z (Fin.last n))) p at he
    rw [hzero, eval_zero] at he
    simpa [x] using he.symm

end JointGeometry.CAD.Lift
