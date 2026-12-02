import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.DomainChoiceCompatibility
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Domains.StructuralAlternatives
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.LinkedComponents
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.MembershipQueries
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages

namespace TopicsUA.CSP.Affine.LiftingQueries

open UniversalAlgebra
open LiftingQueriesSpec
open scoped BigOperators


universe u v

abbrev project := @LiftingQueriesSpec.project
abbrev projectionSpace := LiftingQueriesSpec.projectionSpace
abbrev fibers := @LiftingQueriesSpec.fibers.{u,v}
abbrev queryCaps := @LiftingQueriesSpec.queryCaps.{u,v}
abbrev liftQuery := @LiftingQueriesSpec.liftQuery.{u,v}
abbrev componentCaps := @LiftingQueriesSpec.componentCaps.{u,v}
abbrev componentQuery := @LiftingQueriesSpec.componentQuery.{u,v}
abbrev scalarCaps := @LiftingQueriesSpec.scalarCaps.{u,v}
abbrev reconstruct := @LiftingQueriesSpec.reconstruct
abbrev eliminate := LiftingQueriesSpec.eliminate
abbrev embedLearnedEquation := @LiftingQueriesSpec.embedLearnedEquation

abbrev lookupQuotient := @LiftingQueriesSpec.lookupQuotient.{u}
abbrev storedQuotient := @LiftingQueriesSpec.QuotientData.toLinearQuotient.{u}
abbrev initialRows := @LiftingQueriesSpec.initialRows.{u,v}
abbrev groupQuotients := @LiftingQueriesSpec.groupQuotients.{v}
abbrev chartFamily := @LiftingQueriesSpec.chartFamily.{u,v}

open private primeSum_isPrimeLinear from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LeastLinearQuotient

theorem leastQuotient : LiftingQueriesSpec.leastQuotient := by
  intro m D _ _ w hm hw hfree
  classical
  let θ := LeastLinearQuotientSpec.leastLinearCongruence w
  have hz := domainChoiceCompatibility w hw
  have hleast := hz.2.2.1
  have hidem (q : Quotient θ.toSetoid) : θ.quotientAlgebra.op () (fun _ => q) = q := by
    obtain ⟨d, rfl⟩ := θ.quotientMap_surjective q
    rw [← θ.quotientMap.map_op () (fun _ => d)]
    change θ.quotientMap (w (fun _ => d)) = θ.quotientMap d
    rw [hw.1.2.1.2]
  obtain ⟨P, ⟨e⟩⟩ := (primeProductSumIffIsPrimeLinear θ.quotientAlgebra hm hidem).mp hleast.1
  refine ⟨⟨θ, P, e⟩, rfl, fun hD => ?_⟩
  let := hD
  obtain ⟨hBA, hC, hPC⟩ := hfree
  rcases structuralAlternatives w hm hw with ⟨U, hU, hAbs⟩ | ⟨U, hU, hne, hCenter⟩ |
      ⟨σ, hσ, hPoly⟩ | ⟨σ, hσ, p, hp, hdiv, ⟨g⟩⟩
  · exact (hU (hBA U hAbs)).elim
  · exact (hU (hC U hCenter hne)).elim
  · let := hσ
    let q : Quotient σ.toSetoid := σ.quotientMap (Classical.choice ‹Nonempty D›)
    exact (hPC σ _ (hz.1 σ hBA hC hσ hPoly q)).elim
  · obtain ⟨Q, ⟨i⟩⟩ := primeSum_isPrimeLinear hm hp hdiv
    have hσlin : LeastLinearQuotientSpec.primeProductSum σ.quotientAlgebra :=
      ⟨Q.toPrimeSpace, ⟨(i.toHom.comp g.toHom).toAlgIso
        (i.toEquiv.bijective.comp g.toEquiv.bijective)⟩⟩
    have hle : θ ≤ σ := hleast.2 hσlin
    obtain ⟨a, b, hab⟩ := nontrivial_iff.mp hσ
    obtain ⟨x, rfl⟩ := σ.quotientMap_surjective a
    obtain ⟨y, rfl⟩ := σ.quotientMap_surjective b
    refine nontrivial_iff.mpr ⟨e (θ.quotientMap x), e (θ.quotientMap y), fun he => hab ?_⟩
    exact (σ.quotientMap_eq_iff x y).2 (hle ((θ.quotientMap_eq_iff x y).1 (e.toEquiv.injective he)))

theorem storedQuotientCorrect : LiftingQueriesSpec.storedQuotientCorrect := by
  intro m D _ w entry he
  refine ⟨Congruence.ext (fun a b => he.kernel a b), fun _ => rfl, he.nontrivial⟩

private theorem tabulated_quotient_value {m : ℕ} {D : Type u} [DecidableEq D]
    (P : PrimeLinearSpace m) (d : D) (xs : List D)
    (f : D → P.Point) (hall : ∀ a, a ∈ xs) (a : D) :
    (QuotientData.mk P d (xs.map fun x => (x, f x))).value a = f a := by
  unfold QuotientData.value
  dsimp only
  cases h : (xs.map fun x => (x, f x)).find? (fun e => e.1 == a) with
  | none =>
    have hn := List.find?_eq_none.mp h (a, f a) (List.mem_map_of_mem (hall a))
    simp at hn
  | some e =>
    have he : e.1 = a := by simpa using List.find?_some h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    change x = a at he
    subst x
    rfl

private theorem quotientData_exists {m : ℕ} {D : Type u} [Fintype D] [DecidableEq D] [Nonempty D]
    (w : (Fin m → D) → D) (hm : 3 ≤ m)
    (hw : OperationIdentitiesSpec.specialWNU w) (hn : NonlinearFree w) :
    ∃ data : QuotientData m D, data.Valid w := by
  obtain ⟨Q, hQ, hnt⟩ := leastQuotient w hm hw hn
  obtain ⟨d⟩ := ‹Nonempty D›
  let xs := (Finset.univ : Finset D).toList
  have hxs (a : D) : a ∈ xs := by simp [xs]
  let f (a : D) : Q.space.Point := BasicSpec.quotientMap Q a
  let data := QuotientData.mk Q.space d (xs.map fun a => (a, f a))
  have hv (a : D) : data.value a = f a := tabulated_quotient_value _ _ _ _ hxs a
  refine ⟨data, ⟨?_, ?_, ?_, ⟨hnt, ?_⟩⟩⟩
  · intro a
    simp only [hv]
    exact (BasicSpec.quotientMap Q).map_op () a
  · intro b
    obtain ⟨a, ha⟩ := Q.map_surjective b
    exact ⟨(a, f a), List.mem_map_of_mem (hxs a), (hv a).trans ha⟩
  · intro a b
    rw [hv, hv, ← hQ]
    exact Q.map_eq_iff a b
  · intro h
    let := h
    exact Q.map_surjective.nontrivial

theorem quotientDictionaryCorrect : LiftingQueriesSpec.quotientDictionaryCorrect := by
  intro m D _ _ w hm
  classical
  let eligible (U : Finset D) :=
    ∃ hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) (U : Set D),
      U.Nonempty ∧ OperationIdentitiesSpec.specialWNU (domainOp w U hU) ∧
        NonlinearFree (domainOp w U hU)
  have existsEntry (U : Finset D) (h : eligible U) :
      ∃ e : QuotientData m ↥U, ∀ hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) (U : Set D),
        e.Valid (domainOp w U hU) := by
    obtain ⟨hU, hn, hw, hf⟩ := h
    let : Nonempty ↥U := ⟨⟨hn.choose, hn.choose_spec⟩⟩
    obtain ⟨e, he⟩ := quotientData_exists (domainOp w U hU) hm hw hf
    exact ⟨e, fun _ => he⟩
  choose entry hentry using existsEntry
  let value (U : Finset D) : Option (Σ U : Finset D, QuotientData m ↥U) :=
    if h : eligible U then some ⟨U, entry U h⟩ else none
  let data : QuotientDictionary m D := (Finset.univ : Finset (Finset D)).toList.filterMap value
  refine ⟨data, fun U hU hn hw hf => ?_⟩
  have hel : eligible U := ⟨hU, hn, hw, hf⟩
  have hmem : (⟨U, entry U hel⟩ : Σ W : Finset D, QuotientData m ↥W) ∈ data := by
    exact List.mem_filterMap.mpr ⟨U, by simp, by simp [value, hel]⟩
  change ∃ e, data.findSome? (fun e => if h : e.1 = U then some (h ▸ e.2) else none) = some e ∧ _
  cases hlook : lookupQuotient data U with
  | none =>
    have hv := List.findSome?_eq_none_iff.mp hlook ⟨U, entry U hel⟩ hmem
    simp at hv
  | some e =>
    refine ⟨e, hlook, ?_⟩
    obtain ⟨⟨W, e'⟩, hW, he⟩ := List.exists_of_findSome?_eq_some hlook
    change (if h : W = U then some (h ▸ e') else none) = some e at he
    split at he
    · rename_i heq
      subst W
      simp only [Option.some.injEq] at he
      subst e'
      obtain ⟨T, _, ht⟩ := List.mem_filterMap.mp hW
      dsimp only [value] at ht
      split at ht
      · rename_i hT
        have hte : (⟨T, entry T hT⟩ : Σ S : Finset D, QuotientData m ↥S) = ⟨U, e⟩ :=
          Option.some.inj ht
        have hTU : T = U := congrArg Sigma.fst hte
        subst T
        have hee : entry U hT = e := eq_of_heq (Sigma.mk.inj_iff.mp hte).2
        exact hee ▸ hentry U hT hU
      · cases ht
    · cases he

private theorem capSolvable : WalksSpec.capSolvable := fun I U => I.cap_solvable_iff U

private theorem queryCaps_true_iff {V : Type v} {D : V → Type u} [Fintype V]
    (I : TableInstance D) (oracle : (∀ x, Finset (D x)) → Bool)
    (h : ∀ U, (∀ x, (U x).Nonempty) →
      (oracle U = true ↔ (I.capSpec fun x => (U x : Set (D x))).SolvableSpec))
    (U : ∀ x, Finset (D x)) :
    queryCaps oracle U = true ↔ ∃ a ∈ I.solutionsSpec, ∀ x, a x ∈ U x := by
  unfold queryCaps LiftingQueriesSpec.queryCaps
  split
  · rename_i hn
    exact (h U hn).trans (I.cap_solvable_iff _)
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨a, _, ha⟩
    exact hn fun x => ⟨a x, ha x⟩

theorem liftingCorrect : LiftingQueriesSpec.liftingCorrect := by
  intro m V D _ _ A F I oracle h b
  change queryCaps oracle (fibers F b) = true ↔ _
  rw [queryCaps_true_iff I oracle h]
  simp only [fibers, LiftingQueriesSpec.fibers, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem maxDomain_lt {V : Type v} {D : V → Type u} [Fintype V]
    [∀ x, Fintype (D x)] (U : ∀ x, Finset (D x)) (hpos : 0 < maxDomain (D := D) (fun _ => Finset.univ))
    (h : ∀ x, (U x).card < maxDomain (D := D) (fun _ => Finset.univ)) :
    maxDomain U < maxDomain (D := D) (fun _ => Finset.univ) := by
  exact (Finset.sup_lt_iff hpos).2 (fun x _ => h x)

private theorem domainCard_le_max {V : Type v} {D : V → Type u} [Fintype V]
    [∀ x, Fintype (D x)] (x : V) :
    Fintype.card (D x) ≤ maxDomain (D := D) (fun _ => Finset.univ) := by
  simpa [maxDomain] using
    (Finset.le_sup (f := fun y : V => (Finset.univ : Finset (D y)).card) (Finset.mem_univ x))

theorem fibersSmaller : LiftingQueriesSpec.fibersSmaller := by
  intro m V D _ _ A F ⟨x₀, hx₀⟩ hQ b
  have hmax : 1 < maxDomain (D := D) (fun _ => Finset.univ) :=
    (Fintype.one_lt_card_iff_nontrivial.mpr hx₀).trans_le (domainCard_le_max x₀)
  refine maxDomain_lt _ (by omega) fun x => ?_
  rcases subsingleton_or_nontrivial (D x) with hs | hn
  · have hle := (fibers F b x).card_le_univ
    have hcard := Fintype.card_le_one_iff_subsingleton.mpr hs
    change (fibers F b x).card < _
    omega
  · have hne : ∃ q : (F.quotients x).space.Point, q ≠ F.parametrization b x := by
      let := hQ x hn
      exact exists_ne _
    obtain ⟨q, hq⟩ := hne
    obtain ⟨a, ha⟩ := (F.quotients x).map_surjective q
    have hnot : a ∉ fibers F b x := by
      simp [fibers, LiftingQueriesSpec.fibers, show BasicSpec.quotientMap (F.quotients x) a = q from ha, hq]
    have hlt : fibers F b x ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => hnot (h ▸ Finset.mem_univ a)⟩
    exact (Finset.card_lt_card hlt).trans_le (by simpa using domainCard_le_max x)

private theorem solutions_closed {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)} {I : TableInstance D}
    (h : I.CompatibleSpec A) : IsSubuniverse (Algebra.pi A) I.solutionsSpec := by
  intro op a ha k
  exact h k op (fun i (x : (I.table k).scope) => a i x.val) (fun i => ha i k)

private theorem quotientImage_closed {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)} {I : TableInstance D}
    (Q : ∀ x, LinearQuotient (A x)) (h : I.CompatibleSpec A) :
    IsSubuniverse (Algebra.pi fun x => (Q x).space.algebraSpec) (quotientImage Q I) := by
  classical
  intro op b hb
  choose a ha he using hb
  refine ⟨(Algebra.pi A).op op a, solutions_closed h op a ha, ?_⟩
  funext x
  exact ((BasicSpec.quotientMap (Q x)).map_op op (fun i => a i x)).trans
    (congrArg (fun z => (Q x).space.algebraSpec.op op z) (funext fun i => congrFun (he i) x))

theorem liftingAffine : LiftingQueriesSpec.liftingAffine := by
  intro m V D A F I h
  classical
  have hc : IsSubuniverse F.space.algebraSpec (BasicSpec.liftingSet F I) := by
    intro op b hb
    choose a ha he using hb
    refine ⟨(Algebra.pi A).op op a, solutions_closed h op a ha, fun x => ?_⟩
    exact ((BasicSpec.quotientMap (F.quotients x)).map_op op (fun i => a i x)).trans
      ((congrArg (fun z => (F.quotients x).space.algebraSpec.op op z)
        (funext fun i => he i x)).trans
          (congrFun (F.parametrization.map_op op b).symm x))
  refine ⟨?_, full_iff_zero_and_units F.space _ hc⟩
  rcases Set.eq_empty_or_nonempty (BasicSpec.liftingSet F I) with he | he
  · exact Or.inl he
  · exact Or.inr (preserved_isAffine F.space _ hc he)

theorem componentQueryCorrect : LiftingQueriesSpec.componentQueryCorrect := by
  intro V D _ _ _ _ tables I hconnected oracle ho U
  unfold LiftingQueriesSpec.componentQuery
  rw [decide_eq_true_eq, capSolvable]
  constructor
  · rintro ⟨root, hr⟩
    obtain ⟨a, ha, hm⟩ := (queryCaps_true_iff I oracle ho _).mp hr
    exact ⟨a, ha, fun x => (Finset.mem_filter.mp (hm x)).1⟩
  · rintro ⟨a, ha, hm⟩
    obtain ⟨C, hC⟩ := LinkedComponents.solutionInComponent I hconnected a ha
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ root =>
      refine ⟨root, (queryCaps_true_iff I oracle ho _).mpr ⟨a, ha, fun x => Finset.mem_filter.mpr ?_⟩⟩
      exact ⟨hm x, (LinkedComponents.componentBlocksCorrect tables root _).mpr (hC x)⟩

theorem componentCapsSmaller : LiftingQueriesSpec.componentCapsSmaller := by
  intro V D _ _ _ _ tables I hc hconn hnl U root
  refine maxDomain_lt _ ((Fintype.card_pos_iff.mpr ⟨root.2⟩).trans_le (domainCard_le_max root.1)) fun x => ?_
  have hd := LinkedComponents.properComponentDomains I hc.1 hconn hnl
    (I.valueGraphSpec.connectedComponentMk root) x
  have hstrict : componentCaps tables U root x ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun he => hd.ne ?_⟩
    refine Set.eq_univ_of_forall fun a => ?_
    exact (LinkedComponents.componentBlocksCorrect tables root _).mp
      (Finset.mem_filter.mp (show a ∈ componentCaps tables U root x from he ▸ Finset.mem_univ a)).2
  exact (Finset.card_lt_card hstrict).trans_le (by simpa using domainCard_le_max x)

theorem unusedExtension : LiftingQueriesSpec.unusedExtension := by
  intro V D _ I h U
  classical
  have hn := LinkedComponents.normalizationSolutions I h
  rw [capSolvable, capSolvable]
  constructor
  · rintro ⟨a, ha, hU⟩
    exact ⟨⟨_, (hn.1 a).mpr ha, fun x => hU x.val⟩, fun x _ => ⟨a x, hU x⟩⟩
  · rintro ⟨⟨b, hb, hU⟩, he⟩
    let f (x : V) (hx : x ∉ LinkedComponentsSpec.retained I) : D x := (he x hx).choose
    obtain ⟨a, ha, ha₁, ha₂⟩ := hn.2.1 b hb f
    refine ⟨a, ha, fun x => ?_⟩
    by_cases hx : x ∈ LinkedComponentsSpec.retained I
    · rw [ha₁ ⟨x, hx⟩]
      exact hU ⟨x, hx⟩
    · rw [ha₂ x hx]
      exact (he x hx).choose_spec

theorem projectionQueryCorrect : LiftingQueriesSpec.projectionQueryCorrect := by
  intro m V D _ _ _ _ A Q P tables I hcon oracle ho s b
  rw [componentQueryCorrect tables hcon oracle ho, capSolvable]
  change (∃ a ∈ I.solutionsSpec, ∀ x, a x ∈ scalarCaps Q P s b x) ↔ _
  constructor
  · rintro ⟨a, ha, hb⟩
    refine ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
    funext p j
    let c : P.space.Coordinate := ⟨p, (blockCoordinates P.space.toPrimeSpace s p).orderEmbOfFin rfl j⟩
    have hh := (Finset.mem_filter.mp (hb (P.coordinates c).1)).2 p j
    rw [dite_eq_left rfl] at hh
    exact (P.apply_coordinate _ c).trans hh
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    refine ⟨a, ha, fun x => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p j => ?_⟩⟩
    dsimp only
    split
    · rename_i h
      subst x
      let c : P.space.Coordinate := ⟨p, (blockCoordinates P.space.toPrimeSpace s p).orderEmbOfFin rfl j⟩
      exact (P.apply_coordinate (fun x => BasicSpec.quotientMap (Q x) (a x)) c).symm
    · trivial

private theorem affineSubset_equations {P : PrimeSpace} (E : AffineSubset P) :
    ∃ rows : List (Equation P), systemPoints rows = BasicSpec.affinePoints E ∧
      rows.length ≤ Fintype.card P.Coordinate := by
  classical
  let d (p : P.primes) := Module.finrank (P.Scalar p) (P.Block p ⧸ E.direction p)
  let basis (p : P.primes) := Module.finBasis (P.Scalar p) (P.Block p ⧸ E.direction p)
  let f (p : P.primes) (i : Fin (d p)) := ((basis p).coord i).comp (E.direction p).mkQ
  have hf (p : P.primes) (i : Fin (d p)) : f p i ≠ 0 := by
    obtain ⟨x, hx⟩ := (E.direction p).mkQ_surjective (basis p i)
    intro h
    have h₀ := DFunLike.congr_fun h x
    change (basis p).coord i ((E.direction p).mkQ x) = 0 at h₀
    rw [hx] at h₀
    simp at h₀
  let I := Σ p : P.primes, Fin (d p)
  let equation (c : I) : Equation P := .linear c.1 (f c.1 c.2) (hf c.1 c.2) (f c.1 c.2 (E.base c.1))
  let rows := (Finset.univ : Finset I).toList.map equation
  refine ⟨rows, ?_, ?_⟩
  · ext x
    have hmem : x ∈ systemPoints rows ↔ ∀ p i, f p i (x p) = f p i (E.base p) := by
      constructor
      · intro h p i
        exact h (equation ⟨p, i⟩) (List.mem_map.mpr ⟨⟨p, i⟩, by simp, rfl⟩)
      · intro h e he
        obtain ⟨⟨p, i⟩, _, rfl⟩ := List.mem_map.mp he
        exact h p i
    rw [hmem]
    constructor
    · intro hh p
      have hz : (E.direction p).mkQ (x p - E.base p) = 0 := by
        apply (basis p).repr.injective
        ext i
        change (basis p).coord i ((E.direction p).mkQ (x p - E.base p)) = _
        rw [map_sub, map_sub, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        exact sub_eq_zero.mpr (hh p i)
      have hk := LinearMap.mem_ker.mpr hz
      rwa [Submodule.ker_mkQ] at hk
    · intro hx p i
      have hz : (E.direction p).mkQ (x p - E.base p) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [Submodule.ker_mkQ]
        exact hx p
      have h := congrArg (fun z => (basis p).coord i z) hz
      rw [map_sub, map_sub, map_zero] at h
      exact sub_eq_zero.mp h
  · rw [show rows.length = Fintype.card I by simp [rows], Fintype.card_sigma,
      Fintype.card_sigma]
    apply Finset.sum_le_sum
    intro p _
    simp only [Fintype.card_fin]
    exact (Submodule.finrank_quotient_le (E.direction p)).trans
      (Module.finrank_fin_fun (R := P.Scalar p)).le

theorem affineEquations : LiftingQueriesSpec.affineEquations := by
  intro P E hE
  rcases hE with rfl | ⟨F, hF⟩
  · refine ⟨[.contradiction], ?_, by simp⟩
    ext x
    simp [systemPoints, BasicSpec.equationPoints]
  · obtain ⟨rows, hr, hlen⟩ := affineSubset_equations F
    exact ⟨rows, hr.trans hF, by omega⟩

private theorem primeSpace_equations {m : ℕ} (P : PrimeLinearSpace m) (R : Set P.Point)
    (h : IsSubuniverse P.algebraSpec R) :
    ∃ rows : List (Equation P.toPrimeSpace), systemPoints rows = R ∧
      rows.length ≤ 1 + Fintype.card P.Coordinate := by
  apply affineEquations
  rcases Set.eq_empty_or_nonempty R with he | he
  · exact Or.inl he
  · exact Or.inr (preserved_isAffine P R h he)

private theorem quotientRows_closed {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (T : Table D) (h : T.CompatibleSpec A) :
    IsSubuniverse (Algebra.pi fun i : T.scope => (Q i.val).space.algebraSpec) (quotientRows Q T) := by
  let f : Hom (Algebra.pi fun i : T.scope => A i.val)
      (Algebra.pi fun i : T.scope => (Q i.val).space.algebraSpec) :=
    ⟨fun r i => BasicSpec.quotientMap (Q i.val) (r i),
      fun op r => funext fun i => (BasicSpec.quotientMap (Q i.val)).map_op op (fun j => r j i)⟩
  exact f.isSubuniverse_image h

private theorem quotientImage_subset_candidates {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (I : TableInstance D) :
    quotientImage Q I ⊆ quotientCandidates Q I := by
  rintro _ ⟨a, ha, rfl⟩ k
  exact ⟨fun i => a i.val, ha k, rfl⟩

theorem quotientTables : LiftingQueriesSpec.quotientTables := by
  intro m V D A Q I h
  refine ⟨quotientImage_subset_candidates Q I, fun k P => ?_⟩
  exact primeSpace_equations P.space _ (P.coordinateIso.toHom.isSubuniverse_image (quotientRows_closed Q _ (h k)))

theorem initialCandidateEquations : LiftingQueriesSpec.initialCandidateEquations := by
  intro m V D A Q P I h
  have hc : IsSubuniverse (Algebra.pi fun x => (Q x).space.algebraSpec) (quotientCandidates Q I) := by
    intro op a ha k
    exact quotientRows_closed Q _ (h k) op (fun j i => a j i.val) (fun j => ha j k)
  obtain ⟨rows, hrows, _⟩ :=
    primeSpace_equations P.space _ (P.coordinateIso.toHom.isSubuniverse_image hc)
  exact ⟨rows, hrows, hrows ▸ Set.image_mono (quotientImage_subset_candidates Q I)⟩

private theorem mem_block (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes)
    (i : Fin (P.dimension p)) : i ∈ blockCoordinates P s p ↔ (⟨p, i⟩ : P.Coordinate) ∈ s := by
  simp [blockCoordinates]

private theorem blockExtend_apply_mem {P : PrimeSpace} {s : Finset P.Coordinate} {p : P.primes}
    (z : (projectionSpace P s).Block p) {i : Fin (P.dimension p)}
    (h : i ∈ blockCoordinates P s p) :
    blockExtend P s p z i = z ((selectIndex P s p).symm ⟨i, h⟩) := by
  exact dite_eq_left h

private theorem blockProject_extend (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes)
    (z : (projectionSpace P s).Block p) : blockProject P s p (blockExtend P s p z) = z := by
  funext i
  change blockExtend P s p z (selectIndex P s p i).val = z i
  rw [blockExtend_apply_mem _ (selectIndex P s p i).property, OrderIso.symm_apply_apply]

private theorem blockExtend_project_apply {P : PrimeSpace} {s : Finset P.Coordinate}
    {p : P.primes} (z : P.Block p) {i : Fin (P.dimension p)}
    (h : i ∈ blockCoordinates P s p) :
    blockExtend P s p (blockProject P s p z) i = z i := by
  rw [blockExtend_apply_mem _ h]
  change z (selectIndex P s p ((selectIndex P s p).symm ⟨i, h⟩)).val = z i
  rw [OrderIso.apply_symm_apply]

private theorem blockProject_eq_iff {P : PrimeSpace} {s : Finset P.Coordinate} {p : P.primes}
    {x y : P.Block p} :
    blockProject P s p x = blockProject P s p y ↔
      ∀ i ∈ blockCoordinates P s p, x i = y i := by
  constructor
  · intro h i hi
    rw [← blockExtend_project_apply x hi, h, blockExtend_project_apply y hi]
  · intro h
    funext i
    exact h _ (selectIndex P s p i).property

private theorem project_eq_iff {P : PrimeSpace} {s : Finset P.Coordinate} {x y : P.Point} :
    project s x = project s y ↔ ∀ c ∈ s, x c.1 c.2 = y c.1 c.2 := by
  constructor
  · intro h c hc
    exact blockProject_eq_iff.mp (congrFun h c.1) c.2 ((mem_block P s c.1 c.2).mpr hc)
  · intro h
    funext p
    exact blockProject_eq_iff.mpr fun i hi => h ⟨p, i⟩ ((mem_block P s p i).mp hi)

private def betweenBlocks {P : PrimeSpace} {s t : Finset P.Coordinate} (p : P.primes) :
    (projectionSpace P t).Block p →ₗ[P.Scalar p] (projectionSpace P s).Block p :=
  (blockProject P s p).comp (blockExtend P t p)

private theorem betweenBlocks_project {P : PrimeSpace} {s t : Finset P.Coordinate}
    (hst : s ⊆ t) (p : P.primes) (x : P.Block p) :
    betweenBlocks (s := s) (t := t) p (blockProject P t p x) = blockProject P s p x := by
  change blockProject P s p (blockExtend P t p (blockProject P t p x)) = blockProject P s p x
  apply blockProject_eq_iff.mpr
  intro i hi
  exact blockExtend_project_apply x ((mem_block P t p i).mpr (hst ((mem_block P s p i).mp hi)))

open private sum_op_block sum_const_point from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables

private def projectHom {m : ℕ} (P : PrimeLinearSpace m) (s : Finset P.Coordinate) :
    Hom P.algebraSpec (selectLinear P s).algebraSpec where
  toFun := project s
  map_op' op a := by
    funext p
    change blockProject P.toPrimeSpace s p ((P.algebra.op op a) p) =
      ((selectLinear P s).algebra.op op (fun i => project s (a i))) p
    rw [sum_op_block, sum_op_block, map_sum]
    rfl

theorem chartPreservesOperation : LiftingQueriesSpec.chartPreservesOperation := by
  intro m P C
  exact ⟨selectLinear P C.free, rfl, chartHom P C, fun _ => rfl⟩

theorem parameterFamilyFromChart : LiftingQueriesSpec.parameterFamilyFromChart := by
  intro m V D A Q P C rows hr hi
  refine ⟨chartFamily Q P C, rfl, ?_, ?_⟩
  · intro x y h
    exact (hi x).symm.trans ((congrArg (project C.free) (P.coordinateIso.symm.toEquiv.injective h)).trans (hi y))
  · ext x
    change (∃ t, P.coordinateIso.symm (C.point t) = x) ↔ P.coordinateIso x ∈ systemPoints rows
    rw [← hr]
    change (∃ t, P.coordinateIso.toEquiv.symm (C.point t) = x) ↔
      ∃ t, C.point t = P.coordinateIso.toEquiv x
    simp only [Equiv.symm_apply_eq]

private def projectedAffineData {P : PrimeSpace} (F : AffineSubset P)
    (s : Finset P.Coordinate) : AffineSubset (projectionSpace P s) :=
  ⟨project s F.base, fun p => (F.direction p).map (blockProject P s p)⟩

private theorem projectedAffine_exact {P : PrimeSpace} (F : AffineSubset P)
    (s : Finset P.Coordinate) :
    BasicSpec.affinePoints (projectedAffineData F s) = projectedImage (BasicSpec.affinePoints F) s := by
  classical
  ext x
  constructor
  · intro h
    have hw (p : P.primes) : ∃ z ∈ F.direction p,
        blockProject P s p z = x p - blockProject P s p (F.base p) := h p
    choose z hz he using hw
    refine ⟨fun p => z p + F.base p, fun p => ?_, ?_⟩
    · change z p + F.base p - F.base p ∈ F.direction p
      simpa only [add_sub_cancel_right] using hz p
    · funext p
      change blockProject P s p (z p + F.base p) = x p
      rw [map_add, he, sub_add_cancel]
  · rintro ⟨y, hy, rfl⟩ p
    refine ⟨y p - F.base p, hy p, ?_⟩
    exact map_sub (blockProject P s p) _ _

private theorem affinePoints_full_iff {P : PrimeSpace} (F : AffineSubset P) :
    BasicSpec.affinePoints F = Set.univ ↔ ∀ p, F.direction p = ⊤ := by
  constructor
  · intro h p
    apply top_unique
    intro z _
    let x := Function.update F.base p (z + F.base p)
    have hx : x ∈ BasicSpec.affinePoints F := h ▸ Set.mem_univ x
    have hp := hx p
    change x p - F.base p ∈ F.direction p at hp
    simpa only [x, Function.update_self, add_sub_cancel_right] using hp
  · intro h
    apply Set.eq_univ_of_forall
    intro x p
    rw [h]
    exact Submodule.mem_top

private theorem codimension_pos {P : PrimeSpace} (F : AffineSubset P)
    (h : BasicSpec.affinePoints F ≠ Set.univ) : 0 < BasicSpec.codimension F := by
  classical
  obtain ⟨p, hp⟩ := not_forall.mp (mt (affinePoints_full_iff F).mpr h)
  have hr := Submodule.finrank_lt hp
  rw [Module.finrank_fin_fun] at hr
  exact (Nat.sub_pos_of_lt hr).trans_le
    (Finset.single_le_sum (f := fun q => P.dimension q - Module.finrank (P.Scalar q) (F.direction q))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))

private theorem linear_expansion {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    (∑ i, x i • Pi.single i (1 : K)) = x := by
  funext j
  simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply,
    Finset.sum_pi_single, Finset.mem_univ, ite_true]

private theorem affine_seed_test {P : PrimeSpace} (F : AffineSubset P)
    (h₀ : 0 ∈ BasicSpec.affinePoints F) (hunit : ∀ c, BasicSpec.unit P c ∈ BasicSpec.affinePoints F) :
    BasicSpec.affinePoints F = Set.univ := by
  apply (affinePoints_full_iff F).mpr
  intro p
  apply top_unique
  intro x _
  rw [← linear_expansion x]
  apply (F.direction p).sum_mem
  intro i hi
  apply (F.direction p).smul_mem
  have hu := hunit ⟨p, i⟩ p
  have h := (F.direction p).sub_mem hu (h₀ p)
  change (Pi.single p (Pi.single i 1) p - F.base p) - (0 - F.base p) ∈ F.direction p at h
  simpa only [Pi.single_eq_same, sub_sub_sub_cancel_right, sub_zero] using h

private theorem block_insert_same {P : PrimeSpace} (s : Finset P.Coordinate)
    (p : P.primes) (i : Fin (P.dimension p)) :
    blockCoordinates P (insert ⟨p, i⟩ s) p = insert i (blockCoordinates P s p) := by
  ext j
  simp [blockCoordinates]

private theorem block_insert_other {P : PrimeSpace} (s : Finset P.Coordinate)
    (c : P.Coordinate) (p : P.primes) (h : p ≠ c.1) :
    blockCoordinates P (insert c s) p = blockCoordinates P s p := by
  ext j
  simp only [mem_block, Finset.mem_insert]
  exact or_iff_right (fun he => h (congrArg Sigma.fst he))

private theorem projectedCodimOne {P : PrimeSpace} (E : Set P.Point) (hE : BasicSpec.isAffine E)
    (s : Finset P.Coordinate) (c : P.Coordinate) (hc : c ∉ s)
    (hfull : projectedImage E s = Set.univ) (hproper : projectedImage E (insert c s) ≠ Set.univ) :
    BasicSpec.isAffineOfCodimension (projectedImage E (insert c s)) 1 ∧
      ∀ x ∈ E, ∀ y ∈ E, project s x = project s y → project (insert c s) x = project (insert c s) y := by
  classical
  obtain ⟨F, rfl⟩ := hE
  let t := insert c s
  let G := projectedAffineData F t
  have hs : s ⊆ t := Finset.subset_insert _ _
  have hsfull := (affinePoints_full_iff (projectedAffineData F s)).mp
    ((projectedAffine_exact F s).trans hfull)
  let f (p : P.primes) := (betweenBlocks (s := s) (t := t) p).comp (G.direction p).subtype
  have hf (p : P.primes) : Function.Surjective (f p) := by
    intro z
    have hm : z ∈ (projectedAffineData F s).direction p := hsfull p ▸ Submodule.mem_top
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_map.mp hm)
    refine ⟨⟨blockProject P t p w, Submodule.mem_map_of_mem hw⟩, ?_⟩
    exact betweenBlocks_project hs p w
  have lower (p : P.primes) : (projectionSpace P s).dimension p ≤
      Module.finrank (P.Scalar p) (G.direction p) := by
    simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective (hf p)
  have upper (p : P.primes) : Module.finrank (P.Scalar p) (G.direction p) ≤
      (projectionSpace P t).dimension p := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (G.direction p)
  have other (p : P.primes) (hp : p ≠ c.1) :
      (projectionSpace P t).dimension p = (projectionSpace P s).dimension p := by
    exact congrArg Finset.card (block_insert_other s c p hp)
  have same : (projectionSpace P t).dimension c.1 = (projectionSpace P s).dimension c.1 + 1 := by
    change (blockCoordinates P t c.1).card = (blockCoordinates P s c.1).card + 1
    obtain ⟨p, i⟩ := c
    rw [show t = insert ⟨p, i⟩ s from rfl, block_insert_same, Finset.card_insert_of_notMem]
    exact fun h => hc ((mem_block P s p i).mp h)
  have codim : BasicSpec.codimension G = 1 := by
    have hp := codimension_pos G ((projectedAffine_exact F t) ▸ hproper)
    unfold BasicSpec.codimension at hp ⊢
    have he : (∑ p : P.primes, ((projectionSpace P t).dimension p -
        Module.finrank (P.Scalar p) (G.direction p))) =
        (projectionSpace P t).dimension c.1 - Module.finrank (P.Scalar c.1) (G.direction c.1) :=
      Fintype.sum_eq_single c.1 (fun p hn => Nat.sub_eq_zero_of_le ((other p hn).trans_le (lower p)))
    rw [he] at hp ⊢
    have hl := lower c.1
    omega
  have ranks (p : P.primes) :
      Module.finrank (P.Scalar p) (G.direction p) = (projectionSpace P s).dimension p := by
    by_cases h : p = c.1
    · subst p
      unfold BasicSpec.codimension at codim
      rw [Fintype.sum_eq_single c.1 (fun p hn => Nat.sub_eq_zero_of_le
        ((other p hn).trans_le (lower p)))] at codim
      have hu := upper c.1
      omega
    · exact (lower p).antisymm' ((upper p).trans_eq (other p h))
  refine ⟨⟨G, projectedAffine_exact F t, codim⟩, fun x hx y hy hxy => ?_⟩
  funext p
  have inj : Function.Injective (f p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [ranks, Module.finrank_fin_fun])).mpr (hf p)
  have hm (x : P.Point) (hx : x ∈ BasicSpec.affinePoints F) :
      blockProject P t p (x p - F.base p) ∈ G.direction p := Submodule.mem_map_of_mem (hx p)
  have he := congrArg Subtype.val (inj (a₁ := ⟨_, hm x hx⟩) (a₂ := ⟨_, hm y hy⟩) (by
    change betweenBlocks (s := s) (t := t) p (blockProject P t p (x p - F.base p)) =
      betweenBlocks (s := s) (t := t) p (blockProject P t p (y p - F.base p))
    rw [betweenBlocks_project hs, betweenBlocks_project hs, map_sub, map_sub]
    exact congrArg (· - blockProject P s p (F.base p)) (congrFun hxy p)))
  change blockProject P t p (x p - F.base p) = blockProject P t p (y p - F.base p) at he
  rw [map_sub, map_sub] at he
  exact sub_left_injective he

private theorem blockExtend_apply_notMem {P : PrimeSpace} {s : Finset P.Coordinate}
    {p : P.primes} (z : (projectionSpace P s).Block p) {i : Fin (P.dimension p)}
    (h : i ∉ blockCoordinates P s p) : blockExtend P s p z i = 0 := by
  exact dite_eq_right h

private theorem initialChart_identity (P : PrimeSpace) (x : P.Point) :
    (initialChart P).point (project Finset.univ x) = x := by
  funext p i
  change (0 : P.Block p) i + blockExtend P Finset.univ p (blockProject P Finset.univ p (x p)) i = x p i
  rw [Pi.zero_apply, zero_add, blockExtend_project_apply]
  simp [mem_block]

private theorem pivot_found {P : PrimeSpace} {s : Finset P.Coordinate} {p : P.primes}
    {g : P.Block p →ₗ[P.Scalar p] P.Scalar p} {i}
    (h : findPivot P s p g = some i) :
    (⟨p, i⟩ : P.Coordinate) ∈ s ∧ g (Pi.single i 1) ≠ 0 := by
  unfold findPivot at h
  have hi := List.mem_of_find?_eq_some h
  have hk := List.find?_some h
  exact ⟨(mem_block P s p i).mp (by simpa using hi), by simpa using hk⟩

private theorem pivot_none {P : PrimeSpace} {s : Finset P.Coordinate} {p : P.primes}
    (f : (projectionSpace P s).Block p →ₗ[P.Scalar p] P.Scalar p)
    (h : findPivot P s p (f.comp (blockProject P s p)) = none) : f = 0 := by
  apply LinearMap.ext
  intro z
  change f z = 0
  rw [← blockProject_extend P s p z, ← linear_expansion (blockExtend P s p z), map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ blockCoordinates P s p
  · have hk := List.find?_eq_none.mp h i (by simpa using hi)
    have hz : f (blockProject P s p (Pi.single i 1)) = 0 := by
      simpa only [LinearMap.comp_apply, bne_iff_ne, decide_eq_false_iff_not, not_ne_iff] using hk
    rw [map_smul, map_smul, hz, smul_zero]
  · rw [blockExtend_apply_notMem _ hi, zero_smul, map_zero, map_zero]

private def pivotInput {P : PrimeSpace} (s : Finset P.Coordinate) {p : P.primes}
    (i : Fin (P.dimension p)) (g : P.Block p →ₗ[P.Scalar p] P.Scalar p)
    (r : P.Scalar p) (y : (projectionSpace P (s.erase ⟨p, i⟩)).Point) : P.Point :=
  let u : P.Block p := Pi.single i 1
  fun q => Pi.single p ((r / g u) • u) q + pivotLinear s i g q (y q)

private theorem pivotChart_apply {P : PrimeSpace} (C : Chart P) {p : P.primes}
    (i : Fin (P.dimension p)) (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (r : P.Scalar p)
    (y : (projectionSpace P (C.free.erase ⟨p, i⟩)).Point) :
    (pivotChart C i g r).point y = C.point (project C.free (pivotInput C.free i g r y)) := by
  funext q
  change _ = C.base q + C.linear q (blockProject P C.free q (pivotInput C.free i g r y q))
  unfold pivotInput
  rw [map_add, map_add, ← add_assoc]
  rfl

private theorem pivotInput_projects {P : PrimeSpace} (s : Finset P.Coordinate) {p : P.primes}
    (i : Fin (P.dimension p)) (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (r : P.Scalar p)
    (y : (projectionSpace P (s.erase ⟨p, i⟩)).Point) :
    project (s.erase ⟨p, i⟩) (pivotInput s i g r y) = y := by
  let t := s.erase ⟨p, i⟩
  let w : P.Point := fun q => blockExtend P t q (y q)
  have hw : project t w = y := funext fun q => blockProject_extend P t q (y q)
  refine (project_eq_iff.mpr ?_).trans hw
  rintro ⟨q, j⟩ hj
  by_cases he : q = p
  · subst q
    have hji : j ≠ i := fun h => (Finset.mem_erase.mp hj).1 (by rw [h])
    have hu : (Pi.single i 1 : P.Block p) j = 0 := Pi.single_eq_of_ne hji _
    simp [pivotInput, pivotLinear, w, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hu]
  · simp [pivotInput, pivotLinear, he, w, t, Pi.single_eq_of_ne]

private theorem pivotInput_row {P : PrimeSpace} (s : Finset P.Coordinate) {p : P.primes}
    (i : Fin (P.dimension p)) (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (r : P.Scalar p)
    (hg : g (Pi.single i 1) ≠ 0) (y : (projectionSpace P (s.erase ⟨p, i⟩)).Point) :
    g (pivotInput s i g r y p) = r := by
  let u : P.Block p := Pi.single i 1
  let x := blockExtend P (s.erase ⟨p, i⟩) p (y p)
  have he : pivotInput s i g r y p =
      (r / g u) • u + (x - g x • ((g u)⁻¹ • u)) := by
    simp [pivotInput, pivotLinear, u, x]
  rw [he, map_add, map_sub, map_smul, smul_smul, map_smul]
  change (r / g u) * g u + (g x - (g x * (g u)⁻¹) * g u) = r
  rw [div_mul_cancel₀ _ hg, mul_assoc, inv_mul_cancel₀ hg, mul_one, sub_self, add_zero]

private theorem projection_subset_eq {P : PrimeSpace} {s t : Finset P.Coordinate}
    {x y : P.Point} (hst : s ⊆ t) (h : project t x = project t y) :
    project s x = project s y :=
  project_eq_iff.mpr fun c hc => project_eq_iff.mp h c (hst hc)

private theorem affine_row_value {P : PrimeSpace} (C : Chart P) (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p) (x : P.Point) :
    f (C.point (project C.free x) p) = rhs ↔
      ((f.comp (C.linear p)).comp (blockProject P C.free p)) (x p) = rhs - f (C.base p) := by
  change f (C.base p + C.linear p (blockProject P C.free p (x p))) = rhs ↔ _
  rw [map_add, add_comm, ← eq_sub_iff_add_eq]
  rfl

private theorem same_pivot_value {P : PrimeSpace} (s : Finset P.Coordinate) {p : P.primes}
    (i : Fin (P.dimension p)) (g : (projectionSpace P s).Block p →ₗ[P.Scalar p] P.Scalar p)
    (hg : g (blockProject P s p (Pi.single i 1)) ≠ 0)
    {x y : P.Point} (hxy : project (s.erase ⟨p, i⟩) x = project (s.erase ⟨p, i⟩) y)
    (he : g (blockProject P s p (x p)) = g (blockProject P s p (y p))) :
    project s x = project s y := by
  have hdiff : blockProject P s p (x p - y p) =
      blockProject P s p ((x p i - y p i) • Pi.single i 1) := by
    apply blockProject_eq_iff.mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    · have hj' : (⟨p, j⟩ : P.Coordinate) ∈ s.erase ⟨p, i⟩ :=
        Finset.mem_erase.mpr ⟨by simpa, (mem_block P s p j).mp hj⟩
      simp [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hji, project_eq_iff.mp hxy _ hj']
  have hz := congrArg g hdiff
  simp only [map_sub, map_smul, he, sub_self, smul_eq_mul] at hz
  have hi : x p i = y p i :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hg)
  apply project_eq_iff.mpr
  intro c hc
  by_cases h : c = ⟨p, i⟩
  · subst c
    exact hi
  · exact project_eq_iff.mp hxy c (Finset.mem_erase.mpr ⟨h, hc⟩)

private theorem pivotChart_correct {P : PrimeSpace} (C : Chart P) {p : P.primes}
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p) (i : Fin (P.dimension p))
    (inv : ∀ a, project C.free (C.point a) = a)
    (hg : ((f.comp (C.linear p)).comp (blockProject P C.free p)) (Pi.single i 1) ≠ 0) :
    let g := (f.comp (C.linear p)).comp (blockProject P C.free p)
    let r := rhs - f (C.base p)
    let C' := pivotChart C i g r
    (∀ y, f (C'.point y p) = rhs) ∧
    (∀ y, ∃ a, C.point a = C'.point y) ∧
    (∀ a, f (C.point a p) = rhs → C'.point (project C'.free (C.point a)) = C.point a) ∧
    (∀ y, project C'.free (C'.point y) = y) := by
  intro g r C'
  let t := C.free.erase ⟨p, i⟩
  have hsub : t ⊆ C.free := Finset.erase_subset _ _
  have hpoint (y) : C'.point y = C.point (project C.free (pivotInput C.free i g r y)) :=
    pivotChart_apply C i g r y
  have hrow (y) : g (pivotInput C.free i g r y p) = r := pivotInput_row _ _ _ _ hg y
  have hcorrect (y) : f (C'.point y p) = rhs := by
    rw [hpoint, affine_row_value]
    exact hrow y
  refine ⟨hcorrect, fun y => ⟨_, (hpoint y).symm⟩, ?_, ?_⟩
  · intro a ha
    let x := C.point a
    let y := project t x
    change C'.point y = x
    refine (hpoint y).trans ?_
    have hxy := pivotInput_projects C.free i g r y
    have hex : g (x p) = r := by
      change ((f.comp (C.linear p)).comp (blockProject P C.free p)) (x p) = rhs - f (C.base p)
      apply (affine_row_value C p f rhs x).mp
      rw [show project C.free x = a from inv a]
      exact ha
    have hsame := same_pivot_value C.free i (f.comp (C.linear p)) hg hxy ((hrow y).trans hex.symm)
    rw [hsame, show project C.free x = a from inv a]
  · intro y
    change project t (C'.point y) = y
    refine (congrArg (project t) (hpoint y)).trans ?_
    exact (projection_subset_eq hsub (inv _)).trans (pivotInput_projects C.free i g r y)

private theorem tabulateVector_eq {K : Type} {n : ℕ} (v : Fin n → K) :
    tabulateVector v = v := by
  funext i
  simp [tabulateVector]

private theorem tabulateLinear_eq {K : Type} [Field K] {n d : ℕ} (f : (Fin n → K) →ₗ[K] (Fin d → K)) :
    tabulateLinear f = f := by
  apply LinearMap.ext
  intro x
  simp only [tabulateLinear, tabulateVector_eq, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, ← map_smul, ← map_sum]
  congr 1
  funext j
  simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply,
    Finset.sum_pi_single, Finset.mem_univ, ite_true]

private theorem tabulateBlock_eq {P : PrimeSpace} (C : Chart P) (p : P.primes) :
    C.tabulateBlock p = C := by
  cases C
  simp [Chart.tabulateBlock, tabulateVector_eq, tabulateLinear_eq]

private theorem tabulateChart_eq {P : PrimeSpace} (C : Chart P) : C.tabulate = C := by
  unfold Chart.tabulate
  generalize (Finset.univ : Finset P.primes).sort = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, tabulateBlock_eq, ih]

private theorem systemPoints_append {P : PrimeSpace} (rows : List (Equation P)) (e : Equation P) :
    systemPoints (rows ++ [e]) = systemPoints rows ∩ BasicSpec.equationPoints e := by
  ext x
  simp [systemPoints, or_imp, forall_and]

theorem eliminationCorrect : LiftingQueriesSpec.eliminationCorrect := by
  intro P rows
  induction rows using List.reverseRecOn with
  | nil =>
    change Elimination [] (some (initialChart P)) ∧ _
    refine ⟨.start _ rfl (initialChart_identity P), ?_⟩
    refine ⟨?_, fun y => ?_⟩
    · ext x
      simp only [systemPoints, List.not_mem_nil, false_implies, implies_true, Set.mem_ofPred_eq,
        iff_true, Set.mem_range]
      exact ⟨_, initialChart_identity P x⟩
    · change (projectionSpace P Finset.univ).Point at y
      change project Finset.univ (fun p => (0 : P.Block p) + blockExtend P Finset.univ p (y p)) = y
      funext p
      change blockProject P Finset.univ p (0 + blockExtend P Finset.univ p (y p)) = y p
      rw [zero_add, blockProject_extend]
  | append_singleton rows e ih =>
    dsimp only
    dsimp only at ih
    rw [show LiftingQueriesSpec.eliminate P (rows ++ [e]) =
      eliminateRow (LiftingQueriesSpec.eliminate P rows) e by
      simp [LiftingQueriesSpec.eliminate, List.foldl_append]]
    obtain ⟨htrace, hresult⟩ := ih
    cases hout : LiftingQueriesSpec.eliminate P rows with
    | none =>
      rw [hout] at htrace hresult
      refine ⟨.empty htrace e, ?_⟩
      change systemPoints (rows ++ [e]) = ∅
      rw [systemPoints_append, hresult, Set.empty_inter]
    | some C =>
      rw [hout] at htrace hresult
      obtain ⟨hrange, hinv⟩ := hresult
      have redundant (he : ∀ y, C.point y ∈ BasicSpec.equationPoints e) :
          Set.range C.point = systemPoints (rows ++ [e]) := by
        rw [systemPoints_append, ← hrange, eq_comm, Set.inter_eq_left]
        rintro _ ⟨y, rfl⟩
        exact he y
      have inconsistent (he : ∀ y, C.point y ∉ BasicSpec.equationPoints e) :
          systemPoints (rows ++ [e]) = ∅ := by
        rw [systemPoints_append, ← hrange, Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨⟨y, rfl⟩, hy⟩
        exact he y hy
      cases e with
      | identity =>
        exact ⟨.redundant htrace _ (fun _ => trivial), redundant (fun _ => trivial), hinv⟩
      | contradiction =>
        exact ⟨.inconsistent htrace _ (fun _ h => h), inconsistent (fun _ h => h)⟩
      | linear p f hnonzero rhs =>
        let g := (f.comp (C.linear p)).comp (blockProject P C.free p)
        let r := rhs - f (C.base p)
        have hstep : eliminateRow (some C) (.linear p f hnonzero rhs) =
          (match findPivot P C.free p g with
           | none => if r = 0 then some C else none
           | some i => some (pivotChart C i g r).tabulate) := rfl
        rw [hstep]
        cases hpivot : findPivot P C.free p g with
        | none =>
          have hg : f.comp (C.linear p) = 0 := pivot_none (f.comp (C.linear p)) hpivot
          have he (y) : C.point y ∈ BasicSpec.equationPoints (.linear p f hnonzero rhs) ↔ r = 0 := by
            have hz : f (C.linear p (y p)) = 0 := DFunLike.congr_fun hg (y p)
            change f (C.base p + C.linear p (y p)) = rhs ↔ rhs - f (C.base p) = 0
            rw [map_add, hz, add_zero, sub_eq_zero, eq_comm]
          by_cases hz : r = 0
          · have hall := fun y => (he y).mpr hz
            simp only [ite_eq_left hz]
            exact ⟨.redundant htrace _ hall, redundant hall, hinv⟩
          · have hbad := fun y => mt (he y).mp hz
            simp only [ite_eq_right hz]
            exact ⟨.inconsistent htrace _ hbad, inconsistent hbad⟩
        | some i =>
          dsimp only
          rw [tabulateChart_eq]
          obtain ⟨hi, hg⟩ := pivot_found hpivot
          obtain ⟨hs, ha, hu, hv⟩ := pivotChart_correct C f rhs i hinv hg
          refine ⟨.pivot htrace _ ⟨p, i⟩ hi rfl hs ha hu hv, ?_, hv⟩
          rw [systemPoints_append, ← hrange]
          ext x
          constructor
          · rintro ⟨y, rfl⟩
            exact ⟨ha y, hs y⟩
          · rintro ⟨⟨a, rfl⟩, hx⟩
            exact ⟨_, hu a hx⟩

private theorem projectedImage_insert {P : PrimeSpace} {E : Set P.Point} {s seen : Finset P.Coordinate}
    (c : P.Coordinate) (hs : s ⊆ seen)
    (hunique : ∀ x ∈ E, ∀ y ∈ E, project s x = project s y → project seen x = project seen y)
    (x : P.Point) :
    project (insert c seen) x ∈ projectedImage E (insert c seen) ↔
      project seen x ∈ projectedImage E seen ∧ project (insert c s) x ∈ projectedImage E (insert c s) := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨⟨y, hy, projection_subset_eq (Finset.subset_insert _ _) h⟩,
      ⟨y, hy, projection_subset_eq (Finset.insert_subset_insert _ hs) h⟩⟩
  · rintro ⟨⟨y, hy, hey⟩, ⟨z, hz, hez⟩⟩
    have hs_eq := (projection_subset_eq hs hey).trans
      (projection_subset_eq (Finset.subset_insert c s) hez).symm
    refine ⟨z, hz, project_eq_iff.mpr fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact project_eq_iff.mp hez i (Finset.mem_insert_self _ _)
    · exact project_eq_iff.mp ((hunique y hy z hz hs_eq).symm.trans hey) i hi

private theorem projectedSystem_cons {P : PrimeSpace} (row : ProjectedEquation P)
    (rows : List (ProjectedEquation P)) (x : P.Point) :
    x ∈ projectedSystemPoints (row :: rows) ↔ x ∈ row.points ∧ x ∈ projectedSystemPoints rows := by
  simp [projectedSystemPoints, or_imp, forall_and]

open private mem_coordinates coordinates_nodup mem_seeds_zero mem_seeds_unit
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.MembershipQueries

private theorem reconstructFrom_correct {P : PrimeSpace} {E : Set P.Point} (hE : BasicSpec.isAffine E)
    (oracle : ProjectionOracle P) (ho : ∀ s y, oracle s y = true ↔ y ∈ projectedImage E s)
    (todo : List P.Coordinate) (s seen : Finset P.Coordinate) (rows : List (ProjectedEquation P))
    (hnd : todo.Nodup) (hfresh : ∀ c ∈ todo, c ∉ seen) (hcover : ∀ c, c ∈ seen ∨ c ∈ todo)
    (hs : s ⊆ seen) (hfull : projectedImage E s = Set.univ)
    (hunique : ∀ x ∈ E, ∀ y ∈ E, project s x = project s y → project seen x = project seen y)
    (hrows : ∀ x, x ∈ projectedSystemPoints rows ↔ project seen x ∈ projectedImage E seen) :
    ∃ out, reconstructFrom oracle todo s rows = some out ∧
      projectedSystemPoints out = E ∧ out.length ≤ rows.length + todo.length := by
  classical
  induction todo generalizing s seen rows with
  | nil =>
    have he : seen = Finset.univ := Finset.eq_univ_of_forall fun c => by simpa using hcover c
    refine ⟨rows, rfl, ?_, by simp⟩
    ext x
    rw [hrows]
    constructor
    · rintro ⟨y, hy, hey⟩
      have h : y = x := by
        funext p i
        exact project_eq_iff.mp hey ⟨p, i⟩ (he ▸ Finset.mem_univ _)
      exact h ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  | cons c cs ih =>
    let t := insert c s
    let next := insert c seen
    have hcs : cs.Nodup := (List.nodup_cons.mp hnd).2
    have hfresh' : ∀ d ∈ cs, d ∉ next := by
      intro d hd hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact (List.nodup_cons.mp hnd).1 hd
      · exact hfresh d (List.mem_cons_of_mem _ hd) hm
    have hcover' : ∀ d, d ∈ next ∨ d ∈ cs := by
      intro d
      rcases hcover d with hm | hm
      · exact Or.inl (Finset.mem_insert_of_mem hm)
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr hm
    have hnew (x) := projectedImage_insert c hs hunique x
    have hseed : (MembershipQuerySpec.seeds (projectionSpace P t)).all (oracle t) = true ↔
        projectedImage E t = Set.univ := by
      rw [List.all_eq_true]
      constructor
      · intro ha
        obtain ⟨F, rfl⟩ := hE
        rw [← projectedAffine_exact]
        apply affine_seed_test
        · rw [projectedAffine_exact]
          exact (ho t 0).mp (ha _ (mem_seeds_zero _))
        · intro k
          rw [projectedAffine_exact]
          exact (ho t _).mp (ha _ (mem_seeds_unit k))
      · intro h x _
        exact (ho t x).mpr (h ▸ Set.mem_univ x)
    by_cases ha : (MembershipQuerySpec.seeds (projectionSpace P t)).all (oracle t) = true
    · have ht := hseed.mp ha
      have hu : ∀ x ∈ E, ∀ y ∈ E, project t x = project t y → project next x = project next y := by
        intro x hx y hy heq
        apply project_eq_iff.mpr
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact project_eq_iff.mp heq d (Finset.mem_insert_self _ _)
        · exact project_eq_iff.mp
            (hunique x hx y hy (projection_subset_eq (Finset.subset_insert c s) heq)) d hd
      have hr (x) : x ∈ projectedSystemPoints rows ↔ project next x ∈ projectedImage E next := by
        rw [hrows, hnew, ht]
        simp
      obtain ⟨out, hout, he, hl⟩ :=
        ih t next rows hcs hfresh' hcover' (Finset.insert_subset_insert _ hs) ht hu hr
      refine ⟨out, ?_, he, by simp only [List.length_cons]; omega⟩
      simpa only [reconstructFrom, t, ha, ite_true] using hout
    · have hproper := mt hseed.mpr ha
      obtain ⟨hcodim, huni⟩ := projectedCodimOne E hE s c
        (fun h => hfresh c List.mem_cons_self (hs h)) hfull hproper
      have hr := MembershipQuery.recover_correct (projectedImage E t) (.inr hcodim) (oracle t) (ho t)
      change MembershipQuerySpec.Correct _ ((MembershipQuerySpec.recoveryProgram _).run (oracle t)).1 at hr
      cases heq : ((MembershipQuerySpec.recoveryProgram (projectionSpace P t)).run (oracle t)).1 with
      | none =>
        rw [heq] at hr
        obtain ⟨F, hF⟩ := hE
        have hb : F.base ∈ E := hF ▸ (fun p => by simp : F.base ∈ BasicSpec.affinePoints F)
        have hmem : project t F.base ∈ projectedImage E t := ⟨F.base, hb, rfl⟩
        rw [show projectedImage E t = ∅ from hr] at hmem
        exact (Set.notMem_empty _ hmem).elim
      | some eq =>
        rw [heq] at hr
        have he : eq.points = projectedImage E t := hr.1
        let row : ProjectedEquation P := ⟨t, eq⟩
        have hh (x) : x ∈ projectedSystemPoints (row :: rows) ↔
            project next x ∈ projectedImage E next := by
          rw [projectedSystem_cons, hrows, hnew, and_comm]
          change (_ ∧ project t x ∈ eq.points) ↔ (_ ∧ _)
          rw [he]
        have hu : ∀ x ∈ E, ∀ y ∈ E, project s x = project s y → project next x = project next y := by
          intro x hx y hy he'
          apply project_eq_iff.mpr
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd
          · exact project_eq_iff.mp (huni x hx y hy he') d (Finset.mem_insert_self _ _)
          · exact project_eq_iff.mp (hunique x hx y hy he') d hd
        obtain ⟨out, hout, hpoints, hl⟩ :=
          ih s next (row :: rows) hcs hfresh' hcover' (hs.trans (Finset.subset_insert _ _)) hfull hu hh
        refine ⟨out, ?_, hpoints, by simp only [List.length_cons] at hl ⊢; omega⟩
        simpa [reconstructFrom, t, ha, heq, row] using hout

theorem reconstructCorrect : LiftingQueriesSpec.reconstructCorrect := by
  intro P E hE oracle ho
  rcases hE with rfl | hE
  · have he : oracle ∅ 0 ≠ true := fun h => Set.notMem_empty _ ((ho ∅ 0).mp h).choose_spec.1
    simp [LiftingQueriesSpec.reconstruct, he]
  · obtain ⟨F, hF⟩ := hE
    have hb : F.base ∈ E := hF ▸ (fun p => by simp : F.base ∈ BasicSpec.affinePoints F)
    have hzero (x : P.Point) : project ∅ x = 0 := by
      funext p i
      have hi := i.isLt
      simp [blockCoordinates] at hi
    have hmem : (0 : (projectionSpace P ∅).Point) ∈ projectedImage E ∅ :=
      ⟨F.base, hb, hzero _⟩
    have hfull : projectedImage E ∅ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      have hy : y = 0 := by
        funext p i
        have hi := i.isLt
        simp [blockCoordinates] at hi
      exact hy.symm ▸ hmem
    have hrows (x : P.Point) : x ∈ projectedSystemPoints [] ↔ project ∅ x ∈ projectedImage E ∅ := by
      simp [projectedSystemPoints, hfull]
    obtain ⟨out, hout, he, hl⟩ := reconstructFrom_correct ⟨F, hF⟩ oracle ho
      (MembershipQuerySpec.coordinates P) ∅ ∅ [] (coordinates_nodup P) (by simp)
      (fun c => Or.inr (mem_coordinates c)) (Finset.Subset.rfl) hfull
      (fun _ _ _ _ h => h) hrows
    have hlength : (MembershipQuerySpec.coordinates P).length = Fintype.card P.Coordinate := by
      rw [← List.toFinset_card_of_nodup (coordinates_nodup P),
        Finset.eq_univ_of_forall (fun c => List.mem_toFinset.mpr (mem_coordinates c))]
      simp
    simpa [reconstruct, LiftingQueriesSpec.reconstruct, (ho ∅ 0).mpr hmem, hout] using
      (show E.Nonempty ∧ projectedSystemPoints out = E ∧ out.length ≤ Fintype.card P.Coordinate from
        ⟨⟨F.base, hb⟩, he, by simpa [hlength] using hl⟩)

theorem componentReconstruction : LiftingQueriesSpec.componentReconstruction := by
  intro m V D _ _ _ _ A Q P tables I hcompat hcon oracle ho
  let E : Set P.space.Point := P.coordinateIso.toEquiv '' quotientImage Q I
  have hE : E = ∅ ∨ BasicSpec.isAffine E := by
    apply Or.imp id (fun h => preserved_isAffine P.space _
      (P.coordinateIso.toHom.isSubuniverse_image (quotientImage_closed Q hcompat)) h)
    exact Set.eq_empty_or_nonempty _
  dsimp only
  let query : ProjectionOracle P.space.toPrimeSpace :=
    fun s b => LiftingQueriesSpec.componentQuery tables oracle (LiftingQueriesSpec.scalarCaps Q P s b)
  have hc := reconstructCorrect P.space.toPrimeSpace E hE query
    (projectionQueryCorrect Q P tables hcon oracle ho)
  cases h : LiftingQueriesSpec.reconstruct query <;> rw [h] at hc <;> exact hc

theorem embedLearnedEquationCorrect : LiftingQueriesSpec.embedLearnedEquationCorrect := by
  intro P row
  let p := row.equation.prime
  let f := rowFunctional p row.equation.coefficient
  let g := f.comp (blockProject P row.selected p)
  let b := 1 + f row.equation.anchor
  have hrow (x : P.Point) : x ∈ row.points ↔ g (x p) = b := by
    change f (blockProject P row.selected p (x p) - row.equation.anchor) = 1 ↔ _
    rw [map_sub, sub_eq_iff_eq_add]
    rfl
  unfold LiftingQueriesSpec.embedLearnedEquation
  dsimp only
  split
  · rename_i hpivot
    have hg : g = 0 := by
      apply LinearMap.ext
      intro x
      change g x = 0
      rw [← linear_expansion x, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hz := List.find?_eq_none.mp hpivot i (by simp [blockCoordinates])
      have he : g (Pi.single i 1) = 0 := by simpa [g, f, p] using hz
      rw [map_smul, he, smul_zero]
    ext x
    rw [hrow, hg, LinearMap.zero_apply]
    by_cases hb : b = 0
    · simp [b, f, p] at hb ⊢
      simp [hb, BasicSpec.equationPoints]
    · simp [b, f, p] at hb ⊢
      simp [hb, Ne.symm hb, BasicSpec.equationPoints]
  · ext x
    rw [hrow]
    rfl

private theorem finiteRowEquations_exact {P : PrimeSpace} (R : Finset P.Point)
    (hR : (R : Set P.Point) = ∅ ∨ BasicSpec.isAffine (R : Set P.Point)) :
    systemPoints (finiteRowEquations R) = (R : Set P.Point) := by
  let query : ProjectionOracle P := fun s y => decide (∃ x ∈ R, project s x = y)
  have ho (s) (y) : query s y = true ↔ y ∈ projectedImage (R : Set P.Point) s := by
    change decide (∃ x ∈ R, project s x = y) = true ↔ _
    rw [decide_eq_true_eq]
    rfl
  have hr := reconstructCorrect P (R : Set P.Point) hR query ho
  change systemPoints (match LiftingQueriesSpec.reconstruct query with
    | none => [.contradiction]
    | some out => out.map LiftingQueriesSpec.embedLearnedEquation) = (R : Set P.Point)
  cases h : LiftingQueriesSpec.reconstruct query with
  | none =>
    rw [h] at hr
    change (R : Set P.Point) = ∅ at hr
    rw [hr]
    ext x
    simp [systemPoints, BasicSpec.equationPoints]
  | some rows =>
    rw [h] at hr
    change R.Nonempty ∧ projectedSystemPoints rows = (R : Set P.Point) ∧ _ at hr
    rw [← hr.2.1]
    ext x
    change x ∈ systemPoints (rows.map LiftingQueriesSpec.embedLearnedEquation) ↔
      x ∈ projectedSystemPoints rows
    constructor
    · intro hx e he
      rw [← embedLearnedEquationCorrect e]
      exact hx _ (List.mem_map_of_mem he)
    · intro hx eq he
      obtain ⟨e, hm, rfl⟩ := List.mem_map.mp he
      rw [embedLearnedEquationCorrect e]
      exact hx e hm

private theorem extendEquation_points {P : PrimeSpace} (s : Finset P.Coordinate)
    (e : Equation (projectionSpace P s)) :
    BasicSpec.equationPoints (extendEquation s e) = project s ⁻¹' BasicSpec.equationPoints e := by
  cases e <;> rfl

private theorem scope_projection_eq {m : ℕ} {V : Type v} [DecidableEq V]
    {G : V → PrimeLinearSpace m} (P : ProductPresentation G) (scope : Finset V)
    (a b : ∀ x, (G x).Point) :
    project (scopeCoordinates P scope) (P.coordinateIso a) =
      project (scopeCoordinates P scope) (P.coordinateIso b) ↔
      ∀ x ∈ scope, a x = b x := by
  rw [project_eq_iff]
  have hc (c : P.space.Coordinate) :
      P.coordinateIso a c.1 c.2 = P.coordinateIso b c.1 c.2 ↔
      a (P.coordinates c).1 (P.coordinates c).2.1 (P.coordinates c).2.2 =
        b (P.coordinates c).1 (P.coordinates c).2.1 (P.coordinates c).2.2 := by
    rw [P.apply_coordinate a c, P.apply_coordinate b c]
    exact (ZMod.ringEquivCongr (P.prime_eq c)).injective.eq_iff
  constructor
  · intro h x hx
    funext p j
    let c := P.coordinates.symm ⟨x, ⟨p, j⟩⟩
    have hci : P.coordinates c = ⟨x, ⟨p, j⟩⟩ := P.coordinates.apply_symm_apply _
    have hm : c ∈ scopeCoordinates P scope := by simp [scopeCoordinates, hci, hx]
    have hab := (hc c).mp (h c hm)
    rw [hci] at hab
    exact hab
  · intro h c hm
    apply (hc c).mpr
    have hmem := (Finset.mem_filter.mp hm).2
    rw [h _ hmem]

private def extendScopeHom {m : ℕ} {V : Type v} [DecidableEq V]
    (G : V → PrimeLinearSpace m) (scope : Finset V) :
    Hom (Algebra.pi fun i : scope => (G i.val).algebraSpec)
      (Algebra.pi fun x => (G x).algebraSpec) where
  toFun := extendScope scope
  map_op' op a := by
    funext x
    change extendScope scope ((Algebra.pi fun i : scope => (G i.val).algebraSpec).op op a) x =
      (G x).algebraSpec.op op (fun i => extendScope scope (a i) x)
    by_cases hx : x ∈ scope
    · simp only [extendScope, dite_eq_left hx]
      rfl
    · simp only [extendScope, dite_eq_right hx]
      funext p i
      change (0 : (G x).Scalar p) = ∑ _ : Fin m, 0
      simp

private theorem scopeQuotientRows_closed {m : ℕ} {V : Type v} [DecidableEq V] {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun x => (Q x).space)
    (T : ExplicitTable D) (hT : T.toTable.CompatibleSpec A) :
    IsSubuniverse (selectLinear P.space (scopeCoordinates P T.scope)).algebraSpec
      (scopeQuotientRows Q P T : Set _) := by
  let f := (projectHom P.space (scopeCoordinates P T.scope)).comp
    (P.coordinateIso.toHom.comp (extendScopeHom (fun x => (Q x).space) T.scope))
  have he : (scopeQuotientRows Q P T : Set _) = f '' quotientRows Q T.toTable := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, hr, hy⟩ := Finset.mem_image.mp hy
      exact ⟨_, ⟨r, hr, rfl⟩, hy⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, hy⟩
      exact Finset.mem_image.mpr ⟨r, hr, hy⟩
  rw [he]
  exact f.isSubuniverse_image (quotientRows_closed Q T.toTable hT)

private theorem mem_scopeQuotientRows {m : ℕ} {V : Type v} [DecidableEq V] {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun x => (Q x).space)
    (T : ExplicitTable D) (b : ∀ x, (Q x).space.Point) :
    project (scopeCoordinates P T.scope) (P.coordinateIso b) ∈ scopeQuotientRows Q P T ↔
      (fun i : T.scope => b i.val) ∈ quotientRows Q T.toTable := by
  unfold scopeQuotientRows
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, he⟩
    refine ⟨r, hr, funext fun i => ?_⟩
    have h := (scope_projection_eq P T.scope _ b).mp he i.val i.property
    change (if h : i.val ∈ T.scope then
        BasicSpec.quotientMap (Q i.val) (r ⟨i.val, h⟩) else 0) = b i.val at h
    have hi : i.val ∈ T.scope := i.property
    rw [dite_eq_left hi] at h
    exact h
  · rintro ⟨r, hr, he⟩
    refine ⟨r, hr, (scope_projection_eq P T.scope _ b).mpr fun x hx => ?_⟩
    rw [extendScope, dite_eq_left hx]
    exact congrFun he ⟨x, hx⟩

theorem initialRowsCorrect : LiftingQueriesSpec.initialRowsCorrect := by
  intro m V _ D A Q P tables I hI
  have getTable (k : Fin tables.length) :
      (tables.get k).toTable = I.table ⟨k.val, by simp [I, explicitTableInstance]⟩ := by
    simp [TableInstance.table, I, explicitTableInstance, List.get_eq_getElem]
  have localExact (T : ExplicitTable D) (hT : T ∈ tables) :
      systemPoints (finiteRowEquations (scopeQuotientRows Q P T)) =
        (scopeQuotientRows Q P T : Set _) := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hT
    have hc : T.toTable.CompatibleSpec A := (congrArg ExplicitTable.toTable hk) ▸ (getTable k ▸ hI _)
    apply finiteRowEquations_exact
    exact (Set.eq_empty_or_nonempty _).imp id (fun hn =>
      preserved_isAffine (selectLinear P.space (scopeCoordinates P T.scope)) _
        (scopeQuotientRows_closed Q P T hc) hn)
  have hsol (b : ∀ x, (Q x).space.Point) :
      b ∈ quotientCandidates Q I ↔
        ∀ T ∈ tables, (fun i : T.scope => b i.val) ∈ quotientRows Q T.toTable := by
    let holds (T : Table D) : Prop := (fun i : T.scope => b i.val) ∈ quotientRows Q T
    constructor
    · intro hb T hT
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hT
      exact (congrArg holds (getTable k)).mpr (hb _)
    · intro hb k
      let j : Fin tables.length := ⟨k.val, by simpa [I, explicitTableInstance, TableInstance.Index]
        using k.isLt⟩
      have hk : (tables.get j).toTable = I.table k := getTable j
      exact (congrArg holds hk).mp (hb _ (List.get_mem _ _))
  ext y
  obtain ⟨b, rfl⟩ := P.coordinateIso.toEquiv.surjective y
  change P.coordinateIso b ∈ systemPoints (LiftingQueriesSpec.initialRows Q P tables) ↔
    P.coordinateIso b ∈ P.coordinateIso '' quotientCandidates Q I
  rw [P.coordinateIso.toEquiv.injective.mem_set_image, hsol]
  constructor
  · intro hall T hT
    apply (mem_scopeQuotientRows Q P T b).mp
    change project (scopeCoordinates P T.scope) (P.coordinateIso b) ∈
      (scopeQuotientRows Q P T : Set _)
    rw [← localExact T hT]
    intro e he
    have hp := hall (extendEquation (scopeCoordinates P T.scope) e)
      (List.mem_flatMap.mpr ⟨T, hT, List.mem_map_of_mem he⟩)
    change P.coordinateIso b ∈ project (scopeCoordinates P T.scope) ⁻¹' BasicSpec.equationPoints e
    rw [← extendEquation_points]
    exact hp
  · intro hall e he
    obtain ⟨T, hT, he⟩ := List.mem_flatMap.mp he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    rw [extendEquation_points]
    have hmem : project (scopeCoordinates P T.scope) (P.coordinateIso b) ∈
        (scopeQuotientRows Q P T : Set _) := (mem_scopeQuotientRows Q P T b).mpr (hall T hT)
    rw [← localExact T hT] at hmem
    exact hmem f hf

private theorem equationPoints_closed {m : ℕ} (P : PrimeLinearSpace m)
    (e : Equation P.toPrimeSpace) :
    IsSubuniverse P.algebraSpec (BasicSpec.equationPoints e) := by
  intro op a ha
  cases e with
  | identity => trivial
  | contradiction =>
    have hm := P.validArity.1
    change (Fin m → P.Point) at a
    exact ha ⟨0, (show 0 < m by omega)⟩
  | linear p f _ rhs =>
    change (Fin m → P.Point) at a
    have h (i : Fin m) : f (a i p) = rhs := ha i
    have hm := P.validArity.1
    let i₀ : Fin m := ⟨0, by omega⟩
    have hrhs : (∑ _j : Fin m, rhs) = rhs := by
      simp only [← h i₀, ← map_sum, ← Finset.sum_apply p, sum_const_point P]
    change f ((P.algebra.op op a) p) = rhs
    rw [sum_op_block P op a p, map_sum]
    exact (Finset.sum_congr rfl (fun i _ => h i)).trans hrhs

private theorem projectedSystemPoints_closed {m : ℕ} (P : PrimeLinearSpace m)
    (rows : List (ProjectedEquation P.toPrimeSpace)) :
    IsSubuniverse P.algebraSpec (projectedSystemPoints rows) := by
  intro op a ha row hm
  rw [← embedLearnedEquationCorrect row]
  exact equationPoints_closed P _ op a (fun i => (embedLearnedEquationCorrect row).symm ▸ ha i row hm)

theorem pullbackPreservesLifts : LiftingQueriesSpec.pullbackPreservesLifts := by
  intro m V D A F I P E rows hsub hrows hproper
  let f := P.coordinateIso.toHom.comp F.parametrization
  let B := {b | f b ∈ projectedSystemPoints rows}
  have hc : IsSubuniverse F.space.algebraSpec B := by
    intro op a ha
    change f (F.space.algebraSpec.op op a) ∈ projectedSystemPoints rows
    rw [f.map_op]
    exact projectedSystemPoints_closed P.space rows op _ ha
  have hp : B ≠ Set.univ := by
    rintro h
    obtain ⟨b, hb⟩ := hproper
    have hb' : b ∈ B := h ▸ Set.mem_univ _
    exact hb (hrows ▸ hb')
  refine ⟨?_, hp, ?_⟩
  · rintro b ⟨a, ha, hab⟩
    change f b ∈ projectedSystemPoints rows
    rw [hrows]
    exact hsub ⟨F.parametrization b, ⟨a, ha, funext hab⟩, rfl⟩
  · rcases Set.eq_empty_or_nonempty B with he | hn
    · exact Or.inl he
    · obtain ⟨C, hC⟩ := preserved_isAffine F.space B hc hn
      exact Or.inr ⟨C, hC, codimension_pos C (by change BasicSpec.affinePoints C = B at hC; rwa [hC])⟩

end TopicsUA.CSP.Affine.LiftingQueries
