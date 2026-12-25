import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BasicOpen
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SmoothPositive
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.List.OfFn

open Set Filter Topology
open scoped Topology

namespace JointGeometry.Nash

open OrderedRing (Term Formula)
open SmoothPositive

noncomputable section

open private semialgebraic_closure semialgebraic_inter from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BasicOpen
open private LocallyAnalyticExtension IsAnalyticMap.localExtension analyticMap_of_localExtension
  graphSet graphSet_iff coordinates_split_right from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
open private eval_analytic semialgebraic_of_formula graphFormula graphFormula_correct
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SmoothPositive

private theorem missingBoundary_closed {n : ℕ} {M : Set (Euclidean n)}
    (hM : IsEmbeddedAnalyticManifold M) : IsClosed (closure M \ M) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxM : x ∈ M
  · obtain ⟨d, k, c, hc⟩ := hM ⟨x, hxM⟩
    let V := c.ambient ∩ (fun y => (c.split y).1) ⁻¹' c.base
    have hp : Continuous (fun y => (c.split y).1) := continuous_fst.comp c.split.continuous
    have hV : IsOpen V := c.isOpen_ambient.inter (c.isOpen_base.preimage hp)
    have hxV : x ∈ V := ⟨hc, c.fst_mem_base (x := ⟨x, hxM⟩) hc⟩
    apply mem_of_superset (hV.mem_nhds hxV)
    intro y hy hyB
    have hyC := hV.closure_inter ⟨hyB.1, hy⟩
    let g (z : Euclidean n) := (c.split z).2 - c.height (c.split z).1
    have hg : ContinuousWithinAt g (M ∩ V) y := by
      have hh : ContinuousAt (fun z => c.height (c.split z).1) y :=
        (c.analytic_height _ hy.2).continuousAt.comp (f := fun z => (c.split z).1)
          hp.continuousAt
      exact ((continuous_snd.comp c.split.continuous).continuousAt.sub hh).continuousWithinAt
    have he : g y = 0 := hg.eq_const_of_mem_closure hyC (by
      intro z hz
      have hz' : z ∈ M ∩ c.ambient := ⟨hz.1, hz.2.1⟩
      rw [c.eq_graph] at hz'
      obtain ⟨a, _, rfl⟩ := hz'
      simp [g])
    apply hyB.2
    have hyG : y ∈ M ∩ c.ambient := by
      rw [c.eq_graph]
      refine ⟨(c.split y).1, hy.2, ?_⟩
      change (c.split y).2 - c.height (c.split y).1 = 0 at he
      change c.split.symm ((c.split y).1, c.height (c.split y).1) = y
      rw [← sub_eq_zero.mp he, Prod.eta, c.split.symm_apply_apply]
    exact hyG.1
  · have hxC : x ∈ (closure M)ᶜ := fun h => hx ⟨h, hxM⟩
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hxC) (fun _ h hb => h hb.1)

private theorem missingBoundary_compl_semialgebraic {n : ℕ} {M : Set (Euclidean n)}
    (hM : IsSemialgebraic M) : IsSemialgebraic (closure M \ M)ᶜ := by
  unfold IsSemialgebraic at *
  let e := coordinates n
  change OrderedRing.IsSemialgebraic (e '' (closure M \ M)ᶜ)
  rw [image_compl_eq e.bijective, image_sdiff e.injective, sdiff_eq,
    show e '' closure M = closure (e '' M) from e.toHomeomorph.image_closure M]
  exact GEO13_C01_06.semialgebraic_compl (RingHom.id ℝ)
    (semialgebraic_inter (semialgebraic_closure hM)
      (GEO13_C01_06.semialgebraic_compl (RingHom.id ℝ) hM))

private theorem strictOpen_pieces {n : ℕ} {U : Set (Euclidean n)}
    (ho : IsOpen U) (hs : IsSemialgebraic U) :
    ∃ pieces : List (List (Term ℝ n)), strictOpen pieces = U := by
  let e := coordinates n
  obtain ⟨r, k, p, hp⟩ := GEO13_BasicOpen.basicOpen _ (e.toHomeomorph.isOpen_image.mpr ho) hs
  choose q hq using fun (i : Fin r) (j : Fin (k i)) => Term.toPolynomial_surjective (p i j)
  refine ⟨List.ofFn (fun i => List.ofFn (q i)), ?_⟩
  ext x
  simp only [strictOpen, mem_ofPred_eq, List.mem_ofFn]
  rw [← show e x ∈ e '' U ↔ x ∈ U from
    ⟨fun ⟨y, hy, h⟩ => e.injective h ▸ hy, mem_image_of_mem _⟩, show e x ∈ e '' U ↔ _ from hp (e x)]
  have heval (i : Fin r) (j : Fin (k i)) :
      (q i j).eval id (coordinates n x) = MvPolynomial.eval (e x) (p i j) := by
    change (q i j).eval (RingHom.id ℝ) (e x) = _
    rw [← Term.eval_toPolynomial, MvPolynomial.eval₂_id, hq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, fun j => (heval i j) ▸ hi _ (List.mem_ofFn.mpr ⟨j, rfl⟩)⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, ⟨i, rfl⟩, List.forall_mem_ofFn_iff.mpr fun j => (heval i j).symm ▸ hi j⟩

private theorem normTerm_exists (n : ℕ) :
    ∃ q : Term ℝ n, ∀ x : Euclidean n,
      q.eval (RingHom.id ℝ) (coordinates n x) = 2 + ‖x‖ ^ 2 := by
  let p : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C 2 + ∑ i : Fin n, MvPolynomial.X i ^ 2
  obtain ⟨q, hq⟩ := Term.toPolynomial_surjective p
  refine ⟨q, fun x => ?_⟩
  rw [← Term.eval_toPolynomial, MvPolynomial.eval₂_id, hq, EuclideanSpace.real_norm_sq_eq]
  simp [p]
  rfl

private theorem exhaustion_analytic {n : ℕ} {M U : Set (Euclidean n)}
    (hM : IsEmbeddedAnalyticManifold M) (hMU : M ⊆ U)
    (q : Term ℝ n) (t : U → ℝ) (ht : IsNashFunction t) (htpos : ∀ x, 0 < t x) :
    let h (x : M) := q.eval (RingHom.id ℝ) (coordinates n x.val) + (t ⟨x.val, hMU x.property⟩)⁻¹
    IsAnalyticMap (N := (univ : Set (Euclidean 1))) (fun x => ⟨lineCoordinates (h x), trivial⟩) ∧
      Continuous h := by
  intro h
  have hlocal : LocallyAnalyticExtension
      (N := (univ : Set (Euclidean 1))) (fun x => ⟨lineCoordinates (h x), trivial⟩) := by
    intro x
    let xu : U := ⟨x.val, hMU x.property⟩
    obtain ⟨V, F, hV, hx, hF, he⟩ := IsAnalyticMap.localExtension ht.2.2.1 xu
    let g := lineCoordinates.symm ∘ F
    have hg : AnalyticOnNhd ℝ g V := fun y hy =>
      (lineCoordinates.symm.toContinuousLinearMap.analyticAt _).comp (hF y hy)
    have hge (y : U) (hy : y.val ∈ V) : g y.val = t y := by
      change lineCoordinates.symm (F y.val) = t y
      rw [he y hy]
      exact lineCoordinates.symm_apply_apply _
    let W := V ∩ g ⁻¹' ({0}ᶜ : Set ℝ)
    have hW : IsOpen W := hg.continuousOn.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
    refine ⟨W, lineCoordinates ∘ (fun y => q.eval (RingHom.id ℝ) (coordinates n y) + (g y)⁻¹),
      hW, ⟨hx, by
        change g xu.val ≠ 0
        rw [hge xu hx]
        exact (htpos xu).ne'⟩, ?_, ?_⟩
    · intro y hy
      exact (lineCoordinates.toContinuousLinearMap.analyticAt _).comp
        ((eval_analytic q y).add ((hg y hy.1).inv (by simpa using hy.2)))
    · intro y hy
      change lineCoordinates (_ + (g y.val)⁻¹) = lineCoordinates (h y)
      rw [hge ⟨y.val, hMU y.property⟩ hy.1]
  refine ⟨analyticMap_of_localExtension hM ht.2.1.1 hlocal, continuous_iff_continuousAt.mpr ?_⟩
  intro x
  obtain ⟨V, F, hV, hx, hF, he⟩ := hlocal x
  have hc : ContinuousAt (fun y : M => lineCoordinates.symm (F y.val)) x :=
    lineCoordinates.symm.continuous.continuousAt.comp
      ((hF _ hx).continuousAt.comp continuous_subtype_val.continuousAt)
  apply hc.congr
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)] with y hy
  rw [he y hy]
  exact lineCoordinates.symm_apply_apply _

private theorem exhaustion_graph {n : ℕ} {M U : Set (Euclidean n)}
    (hM : IsSemialgebraic M) (hMU : M ⊆ U)
    (q : Term ℝ n) (e : Expression n) (c : ℝ) (t : U → ℝ)
    (ht : ∀ (x : U) (s : ℝ), 0 < s ∧ e.smooth x.val s = c * s ↔ s = t x) :
    HasSemialgebraicGraph (N := (univ : Set (Euclidean 1))) (fun x : M =>
      ⟨lineCoordinates (q.eval (RingHom.id ℝ) (coordinates n x.val) +
        (t ⟨x.val, hMU x.property⟩)⁻¹), trivial⟩) := by
  obtain ⟨ψ, _, hψ⟩ := hM
  apply (graphSet_iff _).mp
  let r : Fin n → Fin (n + 2) := Fin.castSucc ∘ Fin.castSucc
  let s : Term ℝ (n + 2) := .var (Fin.last (n + 1))
  let y : Term ℝ (n + 2) := .var (Fin.last n).castSucc
  let eqn : Term ℝ (n + 2) :=
    .add (.mul (.add y (.neg (q.rename r))) s) (.const (-1))
  apply semialgebraic_of_formula
    (.conj (ψ.rename Fin.castSucc)
      (.ex (.conj (.atom .positive s)
        (.conj (graphFormula e r s (.mul (.const c) s)) (.atom .zero eqn)))))
  intro z
  let E := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := 1)
  let x := (E z).1
  let a := coordinates (n + 1) z
  let v := a (Fin.last n)
  have ha : a ∘ Fin.castSucc = coordinates n x := rfl
  have hv : lineCoordinates v = (E z).2 := by
    apply (coordinates 1).injective
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [coordinates_split_right]
    rfl
  have hm : (ψ.rename Fin.castSucc).realize (RingHom.id ℝ) a ↔ x ∈ M := by
    rw [Formula.realize_rename, ha, ← hψ]
    exact ⟨fun ⟨x', hx', he⟩ => (coordinates n).injective he ▸ hx', mem_image_of_mem _⟩
  have hr (u : ℝ) : Fin.snoc a u ∘ r = coordinates n x := by
    funext i
    simp [r, Function.comp_def, ← ha]
  let b := q.eval (RingHom.id ℝ) (coordinates n x)
  have he (u : ℝ) :
      (0 < s.eval (RingHom.id ℝ) (Fin.snoc a u) ∧
        (graphFormula e r s (.mul (.const c) s)).realize (RingHom.id ℝ) (Fin.snoc a u) ∧
        eqn.eval (RingHom.id ℝ) (Fin.snoc a u) = 0) ↔
      (0 < u ∧ e.smooth x u = c * u) ∧ (v - b) * u = 1 := by
    rw [graphFormula_correct e _ _ _ _ x (hr u)]
    simp only [eqn, s, y, Term.eval, Term.eval_rename, hr, RingHom.id_apply,
      Fin.snoc_castSucc, Fin.snoc_last, id_eq]
    rw [← sub_eq_add_neg, sub_eq_zero, and_assoc]
    change (0 < u ∧ e.smooth x u = c * u ∧ (v + -b) * u = 1) ↔ _
    rw [← sub_eq_add_neg]
  change (∃ m : M, m.val = x ∧
      lineCoordinates (q.eval (RingHom.id ℝ) (coordinates n m.val) +
        (t ⟨m.val, hMU m.property⟩)⁻¹) = (E z).2) ↔
    (ψ.rename Fin.castSucc).realize (RingHom.id ℝ) a ∧
      ∃ u : ℝ, 0 < s.eval (RingHom.id ℝ) (Fin.snoc a u) ∧
        (graphFormula e r s (.mul (.const c) s)).realize (RingHom.id ℝ) (Fin.snoc a u) ∧
        eqn.eval (RingHom.id ℝ) (Fin.snoc a u) = 0
  simp only [hm, he, ← hv, lineCoordinates.injective.eq_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, rfl, hv⟩
    let xu : U := ⟨x, hMU hm⟩
    have hroot := (ht xu (t xu)).mpr rfl
    refine ⟨hm, t xu, hroot, ?_⟩
    change b + (t xu)⁻¹ = v at hv
    rw [← hv, add_sub_cancel_left, inv_mul_cancel₀ hroot.1.ne']
  · rintro ⟨hm, u, hu, hmul⟩
    let xu : U := ⟨x, hMU hm⟩
    refine ⟨⟨x, hm⟩, rfl, ?_⟩
    change b + (t xu)⁻¹ = v
    rw [← (ht xu u).mp hu]
    have hh : v - b = u⁻¹ := (eq_div_iff hu.1.ne').mpr hmul |>.trans (one_div u)
    linarith

private theorem exhaustion_proper {n : ℕ} {M U : Set (Euclidean n)}
    (hMU : M ⊆ U) (t : U → ℝ) (ht : ∀ x, 0 < t x)
    (F : Euclidean n → ℝ) (hF : Continuous F) (hpos : ∀ x, x ∈ U ↔ 0 < F x)
    (d : ℝ) (hd : 0 < d) (hle : ∀ x : U, t x ≤ F x.val / d)
    (h : M → ℝ) (hc : Continuous h)
    (hh : ∀ x, h x = 2 + ‖x.val‖ ^ 2 + (t ⟨x.val, hMU x.property⟩)⁻¹)
    (hU : closure M ∩ U ⊆ M) : HasCompactPreimages h := by
  intro K hK
  obtain ⟨a, ha⟩ := hK.bddAbove
  let B := max a 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let A := (Subtype.val : M → Euclidean n) '' (h ⁻¹' K)
  have hupper (x : M) (hx : h x ∈ K) :
      ‖x.val‖ ≤ a + 1 ∧ 1 / B ≤ F x.val / d := by
    let xu : U := ⟨x.val, hMU x.property⟩
    have hap : 2 + ‖x.val‖ ^ 2 + (t xu)⁻¹ ≤ a := hh x ▸ ha hx
    have hip := inv_pos.mpr (ht xu)
    refine ⟨by nlinarith [sq_nonneg (‖x.val‖ - 1)], le_trans ?_ (hle xu)⟩
    have hi : (t xu)⁻¹ ≤ a := by nlinarith [sq_nonneg ‖x.val‖]
    exact (div_le_iff₀ hB).mpr (by
      have h := (div_le_iff₀ (ht xu)).mp
        (show 1 / t xu ≤ B from (one_div (t xu)).trans_le (hi.trans (le_max_left _ _)))
      simpa only [mul_comm B] using h)
  have hsmall : A ⊆ Metric.closedBall 0 (a + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using (hupper x hx).1
  have hclosed : IsClosed A := by
    apply closure_subset_iff_isClosed.mp
    intro y hy
    have hyM : y ∈ closure M := closure_mono (show A ⊆ M from
      fun _ ⟨x, _, hxy⟩ => hxy ▸ x.property) hy
    have hyF : 1 / B ≤ F y / d := closure_minimal
      (show A ⊆ {z | 1 / B ≤ F z / d} from
        fun _ ⟨x, hx, hxy⟩ => hxy ▸ (hupper x hx).2)
      (isClosed_le continuous_const (hF.div_const d)) hy
    have hyU : y ∈ U := (hpos y).mpr
      ((div_pos_iff_of_pos_right hd).mp ((div_pos one_pos hB).trans_le hyF))
    let x : M := ⟨y, hU ⟨hyM, hyU⟩⟩
    have hcl : x ∈ closure (h ⁻¹' K) := by
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact hy
    have hx : x ∈ h ⁻¹' K := (hK.isClosed.preimage hc).closure_subset hcl
    exact ⟨x, hx, rfl⟩
  exact IsEmbedding.subtypeVal.isCompact_iff.mpr
    ((isCompact_closedBall 0 (a + 1)).of_isClosed_subset hclosed hsmall)

/-- A positive proper Nash function exists on any affine Nash manifold. -/
theorem positiveProperNash : Specs.GEO13_D01_A01.PositiveProperNash := by
  intro n M hM
  let U := (closure M \ M)ᶜ
  have hU : IsOpen U := (missingBoundary_closed hM.1).isOpen_compl
  have hMU : M ⊆ U := fun _ hx hb => hb.2 hx
  obtain ⟨pieces, hp⟩ := strictOpen_pieces hU (missingBoundary_compl_semialgebraic hM.2)
  have hpos := positiveNash pieces
  rw [hp] at hpos
  obtain ⟨hpos, b, hb, _, hroot⟩ := hpos
  let c := b + 1
  have hbc : b < c := lt_add_of_pos_right _ one_pos
  obtain ⟨t, ht, hroot, hbounds, _⟩ := hroot c hbc
  let e := Expression.ofPieces pieces
  have htpos (x : U) : 0 < t x := ((hroot x (t x)).mpr rfl).1
  obtain ⟨hcont, _, hzero, _⟩ := smoothApproximation e
  have hF : Continuous e.hard := by
    simpa only [Function.comp_def, id_eq, hzero] using
      hcont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  obtain ⟨q, hq⟩ := normTerm_exists n
  let h (x : M) := q.eval (RingHom.id ℝ) (coordinates n x.val) + (t ⟨x.val, hMU x.property⟩)⁻¹
  have hh (x : M) : h x = 2 + ‖x.val‖ ^ 2 + (t ⟨x.val, hMU x.property⟩)⁻¹ := by
    exact congrArg (fun r => r + (t ⟨x.val, hMU x.property⟩)⁻¹) (hq x.val)
  obtain ⟨ha, hc⟩ := exhaustion_analytic hM.1 hMU q t ht htpos
  refine ⟨h, ⟨hM, ht.2.1, ha, exhaustion_graph hM.2 hMU q e c t hroot⟩, ?_, ?_⟩
  · intro x
    rw [hh]
    have hi := inv_pos.mpr (htpos ⟨x.val, hMU x.property⟩)
    nlinarith [sq_nonneg ‖x.val‖]
  · exact exhaustion_proper hMU t htpos e.hard hF hpos (c - b) (sub_pos.mpr hbc)
      (fun x => (hbounds x).2) h hc hh
      (fun _ hx => by by_contra hm; exact hx.2 ⟨hx.1, hm⟩)

end
end JointGeometry.Nash
