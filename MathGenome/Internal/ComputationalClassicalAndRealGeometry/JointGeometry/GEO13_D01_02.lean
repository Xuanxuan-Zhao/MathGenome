import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_GraphEquation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SquarefreeBranch
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RootIndex
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BoxIdentity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.LocallyConstant.Basic
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_D01_02

open Set Filter Polynomial OrderedRing
open Specs.GEO13_D01_02 Specs.JointGeometry.GEO13_RootIndex
open Specs.JointGeometry.GEO13_OMin Specs.JointGeometry.GEO13_C04_02
open JointGeometry.GEO13_RootIndex
open scoped Topology

open private mem_realRoots specialize_ne_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RootIndex

variable {n : ℕ}

private theorem finite_components {U : Set (Fin n → ℝ)} (hU : IsSemialgebraic U) :
    (range (fun a : U => connectedComponentIn U a.val)).Finite ∧
      ∀ a : U, IsSemialgebraic (connectedComponentIn U a.val) := by
  have hd := (GEO13_Pure.definableIffSemialgebraic U).mpr hU
  have ho := GEO13_Pure.pureIsOMinimal ℝ
  have hfin := (GEO13.definable_components (pureExpansion ℝ) ho U hd).1
  have hc (a : U) : IsDefinableComponent (pureExpansion ℝ) U
      (connectedComponentIn U a.val) := by
    apply (GEO13.real_definable_components (pureExpansion ℝ) ho U hd _).mpr
    exact ⟨a, connectedComponentIn_eq_image a.property⟩
  exact ⟨hfin.subset (by rintro _ ⟨a, rfl⟩; exact hc a),
    fun a => (GEO13_Pure.definableIffSemialgebraic _).mp (GEO13.component_definable ho hd (hc a))⟩

private theorem semialgebraic_inter {S T : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) : IsSemialgebraic (S ∩ T) := by
  obtain ⟨φ, hφ, hp⟩ := hS
  obtain ⟨ψ, hψ, hq⟩ := hT
  exact ⟨φ.conj ψ, by simpa [Formula.IsQF, Formula.isQF] using And.intro hφ hψ, fun x =>
    and_congr (hp x) (hq x)⟩

private theorem semialgebraic_pullback {m : ℕ} {S : Set (Fin m → ℝ)} (hS : IsSemialgebraic S)
    (r : Fin m → Fin n) : IsSemialgebraic {x | x ∘ r ∈ S} := by
  obtain ⟨φ, hφ, hp⟩ := hS
  refine ⟨φ.rename r, (Formula.isQF_replace _ _ _).mpr hφ, ?_⟩
  intro x
  rw [Formula.realize_rename]
  exact hp _

private theorem semialgebraic_nonvanishing (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic {x | MvPolynomial.eval x p ≠ 0} := by
  obtain ⟨t, rfl⟩ := Term.toPolynomial_surjective p
  refine ⟨.neg (.atom .zero t), rfl, ?_⟩
  intro x
  have he := Term.eval_toPolynomial (RingHom.id ℝ) x t
  change (MvPolynomial.eval x t.toPolynomial ≠ 0) ↔
    ¬t.eval (RingHom.id ℝ) x = 0
  simpa only [MvPolynomial.eval₂_id] using not_congr (he ▸ Iff.rfl)

private theorem semialgebraic_finite_union {ι : Type} [Finite ι] (S : ι → Set (Fin n → ℝ))
    (h : ∀ i, IsSemialgebraic (S i)) : IsSemialgebraic (⋃ i, S i) := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have he : (⋃ i, (S ∘ e.symm) i) = ⋃ i, S i := by
    ext x
    simp only [mem_iUnion, Function.comp_apply]
    exact (e.symm.surjective.exists (p := fun i => x ∈ S i)).symm
  rw [← he]
  exact (GEO13_C01_06.semialgebraic_finiteBoolean (RingHom.id ℝ)
    (S ∘ e.symm) (fun i => h (e.symm i))).2

private theorem root_eq_of_index_eq {P : Family n} {x : Fin n → ℝ} {s t : ℝ}
    (hn : specialize P x ≠ 0) (hs : (specialize P x).IsRoot s)
    (ht : (specialize P x).IsRoot t) (he : rootIndex P x s = rootIndex P x t) : s = t := by
  classical
  have lt_index {a b : ℝ} (hab : a < b) (ha : a ∈ realRoots P x) :
      rootIndex P x a < rootIndex P x b := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun z hz => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hab⟩, ?_⟩
    intro eq
    have hz : a ∈ (realRoots P x).filter (· < a) :=
      eq ▸ Finset.mem_filter.mpr ⟨ha, hab⟩
    exact (lt_irrefl a) (Finset.mem_filter.mp hz).2
  rcases lt_trichotomy s t with h | h | h
  · exact (ne_of_lt (lt_index h ((mem_realRoots hn).mpr hs)) he).elim
  · exact h
  · exact (ne_of_lt (lt_index h ((mem_realRoots hn).mpr ht)) he.symm).elim

private theorem scalar_graph_eq_image (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    OrderedRing.graphOn (S := U) (fun x (_ : Fin 1) => f x.val) =
      (fun x => Fin.snoc x (f x)) '' U := by
  ext w
  simp only [OrderedRing.graphOn, Fin.append_right_eq_snoc, mem_range, mem_image]
  exact ⟨fun ⟨x, h⟩ => ⟨x.val, x.property, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

private theorem semialgebraic_graph_of_simple_branch {V : Set (Fin n → ℝ)}
    (P : Family n) {d : ℕ} (f : (Fin n → ℝ) → ℝ) (hV : IsOpen V)
    (hsem : IsSemialgebraic V) (hd : 0 < d) (hdeg : degreeOn P V d) (hs : simpleOn P V)
    (hf : ContinuousOn f V) (hr : ∀ x ∈ V, (specialize P x).IsRoot (f x)) :
    IsSemialgebraic ((fun x => Fin.snoc x (f x)) '' V) := by
  classical
  let ι := range (fun a : V => connectedComponentIn V a.val)
  have hcomp := finite_components hsem
  let : Finite ι := hcomp.1
  let a (C : ι) : V := Classical.choose C.property
  have ha (C : ι) : connectedComponentIn V (a C).val = C.val := Classical.choose_spec C.property
  let k (x : V) := rootIndex P x.val (f x.val)
  have hk : IsLocallyConstant k := (IsLocallyConstant.iff_eventually_eq _).mpr
    (continuousBranchIndexLocallyConstant P hV hd hdeg hs (fun x => f x.val)
      hf.domRestrict (fun x => hr x x.property))
  have hsubset (C : ι) : C.val ⊆ V := ha C ▸ connectedComponentIn_subset V (a C).val
  -- The locally constant root index is constant on each connected component.
  have hconst (C : ι) {x : Fin n → ℝ} (hx : x ∈ C.val) :
      rootIndex P x (f x) = k (a C) := by
    have hi : x ∈ Subtype.val '' connectedComponent (a C) := by
      rwa [← connectedComponentIn_eq_image (a C).property, ha C]
    obtain ⟨y, hy, rfl⟩ := hi
    exact hk.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  let G (C : ι) := indexedRootGraph P C.val (k (a C))
  have hG (C : ι) : IsSemialgebraic (G C) :=
    indexedRootGraphSemialgebraic P (ha C ▸ hcomp.2 (a C)) hd
      (fun x hx => hdeg x (hsubset C hx)) _
  convert semialgebraic_finite_union G hG using 1
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    let C : ι := ⟨connectedComponentIn V x, ⟨⟨x, hx⟩, rfl⟩⟩
    apply mem_iUnion.mpr ⟨C, ?_⟩
    have hxc : x ∈ C.val := mem_connectedComponentIn hx
    simpa [G, indexedRootGraph, Fin.snoc_comp_castSucc, Fin.snoc_last] using
      (show x ∈ C.val ∧ (specialize P x).IsRoot (f x) ∧
        rootIndex P x (f x) = k (a C) from ⟨hxc, hr x hx, hconst C hxc⟩)
  · intro hw
    obtain ⟨C, hC⟩ := mem_iUnion.mp hw
    let x := w ∘ Fin.castSucc
    let z := w (Fin.last n)
    change x ∈ C.val ∧ (specialize P x).IsRoot z ∧ rootIndex P x z = k (a C) at hC
    have hx := hsubset C hC.1
    have hz : z = f x := root_eq_of_index_eq (specialize_ne_zero hd hdeg hx)
      hC.2.1 (hr x hx) (hC.2.2.trans (hconst C hC.1).symm)
    refine ⟨x, hx, ?_⟩
    change Fin.snoc x (f x) = w
    rw [← hz]
    exact Fin.snoc_init_self (q := w)

private theorem semialgebraic_graph_of_dense {U V : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hsem : IsSemialgebraic U) (hVU : V ⊆ U) (hd : U ⊆ closure V)
    (f : (Fin n → ℝ) → ℝ) (hf : ContinuousOn f U)
    (hV : IsSemialgebraic ((fun x => Fin.snoc x (f x)) '' V)) :
    IsSemialgebraic ((fun x => Fin.snoc x (f x)) '' U) := by
  let g (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc x (f x)
  let π := fun w : Fin (n + 1) → ℝ => w ∘ Fin.castSucc
  let z := fun w : Fin (n + 1) → ℝ => w (Fin.last n)
  have hp : Continuous π := continuous_pi (fun i => continuous_apply i.castSucc)
  have hz : Continuous z := continuous_apply _
  have hg : ContinuousOn g U := by
    apply continuousOn_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [g, Fin.snoc_last] using hf
    · simpa only [g, Fin.snoc_castSucc] using (continuous_apply j).continuousOn
  -- Continuity gives both density of the restricted graph and uniqueness of its limits over U.
  have he : g '' U = closure (g '' V) ∩ {w | π w ∈ U} := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨((hg x hx).mono hVU).mem_closure_image (hd hx),
        by simpa [π, g] using hx⟩
    · rintro ⟨hw, hx⟩
      have hfz : ContinuousAt (f ∘ π) w :=
        (hf.continuousAt (hU.mem_nhds hx)).comp hp.continuousAt
      have hEq : f (π w) = z w := by
        have : (𝓝[g '' V] w).NeBot := mem_closure_iff_clusterPt.mp hw
        refine tendsto_nhds_unique_of_eventuallyEq
          (hfz.continuousWithinAt (s := g '' V)) hz.continuousAt.continuousWithinAt ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        obtain ⟨x, _, rfl⟩ := hv
        simp [g, π, z]
      refine ⟨π w, hx, ?_⟩
      change Fin.snoc (π w) (f (π w)) = w
      rw [hEq]
      exact Fin.snoc_init_self w
  rw [show (fun x => Fin.snoc x (f x)) '' U = g '' U from rfl, he]
  apply semialgebraic_inter _ (semialgebraic_pullback hsem Fin.castSucc)
  have htop : (inferInstance : TopologicalSpace ℝ) = Preorder.topology ℝ :=
    OrderTopology.topology_eq_generate_intervals
  have hcoord : (inferInstance : TopologicalSpace (Fin (n + 1) → ℝ)) =
      Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ (n + 1) := by
    unfold Specs.JointGeometry.GEO13_RCF.coordinateTopology
    rw [← htop]
  rw [show closure (g '' V) = @closure _ (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ
    (n + 1)) (g '' V) by rw [← hcoord]]
  exact (GEO13_C01_06.semialgebraic_topological_operations (RingHom.id ℝ) hV).1

private theorem semialgebraic_graph_of_polynomial {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hsem : IsSemialgebraic U) (f : (Fin n → ℝ) → ℝ) (hf : ContinuousOn f U)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hp : p ≠ 0)
    (hr : ∀ x ∈ U, MvPolynomial.eval (Fin.snoc x (f x)) p = 0) :
    IsSemialgebraicMap (S := U) (fun x (_ : Fin 1) => f x.val) := by
  change IsSemialgebraic (OrderedRing.graphOn _)
  rw [scalar_graph_eq_image]
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp only [image_empty]
    exact ⟨.falsum, rfl, fun _ => Iff.rfl⟩
  let P := familyOfPolynomial p
  have hP : P ≠ 0 := fun h => hp ((familyOfPolynomial (n := n)).injective (h.trans (map_zero _).symm))
  have hroot (x : Fin n → ℝ) (hx : x ∈ U) : (specialize P x).eval (f x) = 0 :=
    (eval_familyOfPolynomial p x (f x)).trans (hr x hx)
  -- A polynomial with no dependence on the last coordinate would vanish on an open set.
  have hd : 0 < P.natDegree := by
    by_contra! h
    have hC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have hcoeff : P.coeff 0 ≠ 0 := fun he => hP (by rw [hC, he, C_0])
    have hdense := GEO13_BoxIdentity.dense_nonvanishing (P.coeff 0) hcoeff
    obtain ⟨x, hx, hxne⟩ := hdense.inter_open_nonempty _ hU hne
    apply hxne
    have hv := hroot x hx
    unfold specialize at hv
    nth_rw 1 [hC] at hv
    simpa only [Polynomial.map_C, eval_C] using hv
  obtain ⟨Q, b, hb, hQ, hgood⟩ := JointGeometry.squarefreeBranch n P hP hd
  let V := U ∩ {x : Fin n → ℝ | MvPolynomial.eval x b ≠ 0}
  have hV : IsOpen V := hU.inter (isOpen_ne_fun (MvPolynomial.continuous_eval b) continuous_const)
  have hVU : V ⊆ U := inter_subset_left
  have hVsem := semialgebraic_inter hsem (semialgebraic_nonvanishing b)
  have hDense : U ⊆ closure V :=
    (GEO13_BoxIdentity.dense_nonvanishing b hb).open_subset_closure_inter hU
  have hspec (x : Fin n → ℝ) (hx : x ∈ V) :=
    hgood ℝ (RingHom.id ℝ) x (show MvPolynomial.eval₂Hom (RingHom.id ℝ) x b ≠ 0 from hx.2)
  have hdeg : degreeOn Q V Q.natDegree := fun x hx => (hspec x hx).2.1
  have hs : simpleOn Q V := by
    intro x hx z h
    have hsep : (specialize Q x).Separable := (hspec x hx).2.2.1
    have heval : (specialize Q x).eval₂ (RingHom.id ℝ) z = 0 := by
      rw [eval₂_id]
      exact h
    simpa only [eval₂_id] using hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) heval
  have hqr (x : Fin n → ℝ) (hx : x ∈ V) : (specialize Q x).IsRoot (f x) :=
    ((hspec x hx).2.2.2 (f x)).mp (hroot x hx.1)
  exact semialgebraic_graph_of_dense hU hsem hVU hDense f hf
    (semialgebraic_graph_of_simple_branch Q f hV hVsem hQ hdeg hs (hf.mono hVU) hqr)

theorem algebraicCharacterization : AlgebraicCharacterization := by
  intro n U f hU hsem hf
  constructor
  · intro h
    obtain ⟨P, hP, hzero⟩ := GEO13_GraphEquation.exists_polynomial_vanishing_on_graph
      (fun x : U => f x.val) h
    exact ⟨P, hP, fun x hx => hzero ⟨x, hx⟩⟩
  · rintro ⟨P, hP, hzero⟩
    exact semialgebraic_graph_of_polynomial hU hsem f hf.continuousOn P hP hzero

theorem locallyNashBranch : LocallyNashBranch := by
  classical
  intro n U f hU hsem hf hloc
  have hcomp := finite_components hsem
  let ι := range (fun a : U => connectedComponentIn U a.val)
  let : Finite ι := hcomp.1
  let := Fintype.ofFinite ι
  let a (C : ι) : U := Classical.choose C.property
  have ha (C : ι) : connectedComponentIn U (a C).val = C.val := Classical.choose_spec C.property
  -- Extend one local equation by analyticity on each component, then multiply the equations.
  choose p hp hzero using fun C : ι => hloc (a C).val (a C).property
  refine (algebraicCharacterization f hU hsem hf).mpr
    ⟨∏ C, p C, Finset.prod_ne_zero_iff.mpr fun C _ => hp C, ?_⟩
  intro x hx
  let C : ι := ⟨connectedComponentIn U x, ⟨⟨x, hx⟩, rfl⟩⟩
  have hxC : x ∈ C.val := mem_connectedComponentIn hx
  have hpre : IsPreconnected C.val := ha C ▸ isPreconnected_connectedComponentIn
  have hac : (a C).val ∈ C.val := ha C ▸ mem_connectedComponentIn (a C).property
  have hana : AnalyticOnNhd ℝ (fun y => MvPolynomial.eval (Fin.snoc y (f y)) (p C)) C.val := by
    intro y hy
    have hyU := connectedComponentIn_subset U (a C).val ((ha C).symm ▸ hy)
    have hi (i : Fin (n + 1)) :
        AnalyticAt ℝ (fun w => Fin.snoc (α := fun _ => ℝ) w (f w) i) y := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hf y hyU
      · simp only [Fin.snoc_castSucc]
        exact (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt y
    exact AnalyticAt.aeval_mvPolynomial hi (p C)
  have hz := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hac (hzero C) hxC
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ C) hz

end JointGeometry.GEO13_D01_02
