import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.MaximalMissingPolynomialClass
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PropagateSingleCap
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.StrongArcPruning
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Preorder.Finite

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PropagateSingleCap
namespace TopicsUA.CSP

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open MaximalMissingPolynomialClassSpec (attainableClasses pinClass)
open Strong.StepsSpec (ambient isStep isStrong dividingStep)

open private TableInstance.mem_omitNullary TableInstance.holds_of_nullary
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
open private expandedCover_arcConsistent from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.ExpandedCover
open private arcConsistent_iff_support from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees

section
universe u v w
variable {n : ℕ} {V : Type v} {D : V → Type u}
  {A : ∀ x, Algebra (signature n) (D x)}
  {y : V} {σ : Congruence (A y)}

private theorem pinClass_at_parent (q : Quotient σ.toSetoid) :
    pinClass y σ q y = σ.quotientMap ⁻¹' {q} := by
  ext a
  exact ⟨fun h => h rfl, fun h e => by simpa using h⟩

private theorem pinClass_at_other (q : Quotient σ.toSetoid) {x : V} (h : x ≠ y) :
    pinClass y σ q x = Set.univ := by
  ext a
  exact ⟨fun _ => Set.mem_univ a, fun _ e => (h e).elim⟩

private theorem class_step [Finite (D y)] {G : Set (D y)}
    (hG : isStep () (.PC σ) G Set.univ) (q : Quotient σ.toSetoid) :
    isStep () (.PC σ) (pinClass y σ q y) Set.univ := by
  obtain ⟨hdiv, hpc, _, _⟩ := (show dividingStep () .PC σ G Set.univ from hG)
  obtain ⟨a, ha⟩ := Quotient.exists_rep q
  change σ.quotientMap a = q at ha
  refine ⟨hdiv, hpc, ⟨a, fun e => by simpa using ha⟩, q, ?_⟩
  rw [Set.univ_inter, pinClass_at_parent]

private theorem pinClass_strong [∀ x, Finite (D x)] (q : Quotient σ.toSetoid)
    (hamb : ∀ x, ambient (A x) ()) (hne : ∀ x, Nonempty (D x))
    (hpc : isStep () (.PC σ) (pinClass y σ q y) Set.univ) :
    ∀ x, isStrong (A x) () (pinClass y σ q x) := by
  have hfull (x : V) : Strong.IsNonemptySubalgebra (A x) Set.univ :=
    ⟨fun _ _ _ => Set.mem_univ _, ⟨(hne x).some, Set.mem_univ _⟩⟩
  intro x
  by_cases h : x = y
  · subst x
    have hd := (show dividingStep () .PC σ (pinClass y σ q y) Set.univ from hpc)
    have hstep : dividingStep () .D σ (pinClass y σ q y) Set.univ :=
      ⟨hd.1, hd.1.2.1, hd.2.2⟩
    refine ⟨{ ambient := hamb y
              length := 1
              domain := Fin.cases Set.univ (fun _ => pinClass y σ q y)
              first := rfl
              last := rfl
              subalgebra := ?_
              label := fun _ => .D σ
              chainType := fun _ => trivial
              step := ?_ }⟩
    · intro i
      refine Fin.cases (hfull y) (fun _ => ?_) i
      have hdStep : Strong.IsDividingStep () .D σ (pinClass y σ q y) Set.univ := hstep
      exact hdStep.properSubalgebra.1
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hstep
  · rw [pinClass_at_other q h]
    exact Strong.IsStrongIn.refl (hamb x) (hfull x)

private theorem identity_cover (I : TableInstance D) : IsExpandedCover I id I := by
  intro k
  exact .inl ⟨Subtype.val_injective, k, fun i => i.property, fun _ hr => hr⟩

private theorem omission_preserves_compatibility {I : TableInstance D}
    (h : I.Compatible A) : I.omitNullary.Compatible A := by
  intro k
  have hk := (TableInstance.mem_omitNullary (I := I)).mp
    (List.mem_iff_get.mpr ⟨k, rfl⟩)
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp hk.1
  have he : I.table l = I.omitNullary.table k := hl
  change (I.omitNullary.table k).Compatible A
  rw [← he]
  exact h l

private theorem omission_nonempty_scopes (I : TableInstance D) (k : I.omitNullary.Index) :
    (I.omitNullary.table k).scope.Nonempty :=
  ((TableInstance.mem_omitNullary (I := I)).mp
    (List.mem_iff_get.mpr ⟨k, rfl⟩)).2

private theorem cover_of_omitted_parent {W : Type w} {parent : W → V}
    {I : TableInstance D} {J : TableInstance (fun x => D (parent x))}
    (hc : IsExpandedCover I parent J) (hscope : ∀ k : J.Index, (J.table k).scope.Nonempty) :
    IsExpandedCover I.omitNullary parent J := by
  intro k
  rcases hc k with ⟨hi, l, hp, hr⟩ | hdiag
  · obtain ⟨x, hx⟩ := hscope k
    have hl : I.table l ∈ I.omitNullary.constraints :=
      (TableInstance.mem_omitNullary (I := I)).mpr
        ⟨List.mem_iff_get.mpr ⟨l, rfl⟩, ⟨parent x, hp ⟨x, hx⟩⟩⟩
    obtain ⟨m, hm⟩ := List.mem_iff_get.mp hl
    refine .inl ⟨hi, m, ?_⟩
    have he : I.omitNullary.table m = I.table l := hm
    rw [he]
    exact ⟨hp, hr⟩
  · exact .inr hdiag

private theorem omitNullary_classes {W : Type w} {parent : W → V}
    {J : TableInstance (fun x => D (parent x))} (hs : J.omitNullary.solutions = J.solutions) :
    attainableClasses parent J.omitNullary y σ = attainableClasses parent J y σ := by
  ext q
  let U := fun x => pinClass y σ q (parent x)
  change (J.omitNullary.cap U).Solvable ↔ (J.cap U).Solvable
  rw [J.omitNullary.cap_solvable_iff, J.cap_solvable_iff, hs]

private theorem used_of_missing_class {I : TableInstance D} {G : Set (D y)}
    (hs : I.Solvable) (hne : G.Nonempty) (hm : ¬ ∃ a ∈ I.solutions, a y ∈ G) :
    I.Used y := by
  classical
  by_contra hu
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hne
  let a' := Function.update a y b
  refine hm ⟨a', ?_, by simpa [a'] using hb⟩
  intro k
  have he : (fun i : (I.table k).scope => a' i.val) = (fun i : (I.table k).scope => a i.val) := by
    funext i
    have hne : i.val ≠ y := fun he => hu ⟨k, he ▸ i.property⟩
    exact Function.update_of_ne hne _ _
  change (fun i : (I.table k).scope => a' i.val) ∈ (I.table k).rows
  rw [he]
  exact ha k

private theorem crucial_nonempty_scopes {I : TableInstance D} [∀ x, Finite (D x)]
    {U : ∀ x, Set (D x)} (hc : I.Crucial A U) (hr : ∀ k : I.Index, (I.table k).rows.Nonempty)
    (k : I.Index) : (I.table k).scope.Nonempty := by
  by_contra hk
  have hempty := Finset.not_nonempty_iff_eq_empty.mp hk
  obtain ⟨hfail, hrestore, _⟩ := hc.2 k
  apply hfail
  obtain ⟨a, ha, hU⟩ := (I.replaceByWeakenings A k).cap_solvable_iff U |>.mp hrestore
  have hother := ((I.replaceByWeakenings_solutions_iff A k a).mp ha).1
  refine (I.cap_solvable_iff U).mpr ⟨a, ?_, hU⟩
  intro l
  by_cases he : l = k
  · subst l
    exact TableInstance.holds_of_nullary I hempty (hr k) a
  · exact hother l he

end

theorem maximalMissingPolynomialClass_conditional.{u, v}
    (propagate : PropagateSingleCapSpec.propagateSingleCap.{u, v}) :
    MaximalMissingPolynomialClassSpec.maximalMissingPolynomialClass.{u, v} := by
  classical
  intro n V D hV hD A I y σ G hamb hcompat hcycle hirr hsol hpc hmissing
  obtain ⟨a, ha⟩ := hsol
  have hne (x : V) : Nonempty (D x) := ⟨a x⟩
  have hrows (k : I.Index) : (I.table k).rows.Nonempty := ⟨_, ha k⟩
  obtain ⟨_, _, hGne, q₀, hG⟩ := (show dividingStep () .PC σ G Set.univ from hpc)
  have hused := used_of_missing_class ⟨a, ha⟩ hGne hmissing
  have hI0rows : ∀ k : I.Index, (I.table k).scope = ∅ → (I.table k).rows.Nonempty :=
    fun k _ => hrows k
  obtain ⟨hI0desc, hI0sol⟩ := TableInstance.omitNullary_descendant I hI0rows
  refine ⟨hused, hI0sol, ?_⟩

  let C : Set (Set (Quotient σ.toSetoid)) :=
    {S | S ≠ Set.univ ∧ ∃ (X : Type v) (_ : Finite X) (p : X → V)
      (H : TableInstance (fun x => D (p x))),
      IsExpandedCover I p H ∧ H.Compatible (fun x => A (p x)) ∧
      attainableClasses p H y σ = S}
  have hproper : attainableClasses id I y σ ≠ Set.univ := by
    intro h
    have hq : q₀ ∈ attainableClasses id I y σ := h.symm ▸ Set.mem_univ q₀
    obtain ⟨b, hb, hpin⟩ := (I.cap_solvable_iff (pinClass y σ q₀)).mp hq
    exact hmissing ⟨b, hb, by rw [hG]; exact ⟨Set.mem_univ _, hpin y rfl⟩⟩
  have hCne : C.Nonempty :=
    ⟨_, hproper, V, hV, id, I, identity_cover I, hcompat, rfl⟩
  obtain ⟨S, hS⟩ := C.toFinite.exists_maximal hCne
  obtain ⟨hneS, W, hW, parent, Jraw, hraw, hrawcomp, hrawS⟩ := hS.1
  let : Finite W := hW
  let J := Jraw.omitNullary
  let B := fun x => A (parent x)
  have hrawsol := expandedCover_lift_solution hraw a ha
  have hJrawrows (k : Jraw.Index) : (Jraw.table k).rows.Nonempty := ⟨_, hrawsol k⟩
  obtain ⟨hJdesc, hJsol⟩ :=
    TableInstance.omitNullary_descendant Jraw (fun k _ => hJrawrows k)
  have hcover : IsExpandedCover I parent J := expandedCover_trans hraw hJdesc.isExpandedCover
  have hJscope := omission_nonempty_scopes Jraw
  have hcover0 := cover_of_omitted_parent hcover hJscope
  have hJcomp : J.Compatible B := omission_preserves_compatibility hrawcomp
  have hJS : attainableClasses parent J y σ = S :=
    (omitNullary_classes (parent := parent) hJsol).trans hrawS
  have hmax (X : Type v) (hX : Finite X) (p : X → V)
      (H : TableInstance (fun x => D (p x))) (hc : IsExpandedCover I p H)
      (hcomp : H.Compatible (fun x => A (p x)))
      (hproper' : attainableClasses p H y σ ≠ Set.univ)
      (hle : attainableClasses parent J y σ ⊆ attainableClasses p H y σ) :
      attainableClasses p H y σ = attainableClasses parent J y σ := by
    rw [hJS] at hle ⊢
    exact hS.eq_of_superset (show attainableClasses p H y σ ∈ C from
      ⟨hproper', X, hX, p, H, hc, hcomp, rfl⟩) hle
  have hJne : (attainableClasses parent J y σ).Nonempty := by
    refine ⟨σ.quotientMap (a y), (J.cap_solvable_iff _).mpr
      ⟨_, expandedCover_lift_solution hcover a ha, ?_⟩⟩
    intro x e
    obtain he : e ▸ a (parent x) = a y := by cases e; rfl
    rw [he]
  obtain ⟨q, hq⟩ : ∃ q, q ∉ attainableClasses parent J y σ := by
    by_contra! h
    exact hneS (hJS ▸ Set.eq_univ_of_forall h)

  let P := pinClass y σ q
  let U := fun x => P (parent x)
  let T := arcClosure J U
  have hPc := class_step hpc q
  have hPstrong := pinClass_strong q hamb hne hPc
  let Iamb : AmbientTableInstance D := ⟨I, hV, hD, hne⟩
  let I0amb : AmbientTableInstance D := ⟨I.omitNullary, hV, hD, hne⟩
  let Jamb : AmbientTableInstance (fun x => D (parent x)) :=
    ⟨J, hW, fun x => hD (parent x), fun x => hne (parent x)⟩
  obtain ⟨hI0cycle, _⟩ := TableInstance.expandedCover_preserves_supported_incidence_consistency
    Iamb id I0amb hI0desc.isExpandedCover hcycle hirr hrows
  obtain ⟨hJcycle, hJirr⟩ := TableInstance.expandedCover_preserves_supported_incidence_consistency
    Iamb parent Jamb hcover hcycle hirr hrows

  have htop : ∀ x, isStrong (A x) () Set.univ := fun x =>
    Strong.IsStrongIn.refl (hamb x) ⟨fun _ _ _ => Set.mem_univ _, ⟨(hne x).some, Set.mem_univ _⟩⟩
  have htoparc : I.omitNullary.ArcConsistentCap (fun _ => Set.univ) := by
    apply (arcConsistent_iff_support _ _).mpr
    intro k i c _
    obtain ⟨r, hr, he⟩ := (I.omitNullary.table k).subdirect_iff.mp (hI0cycle.1 k) i c
    exact ⟨r, hr, fun _ => Set.mem_univ _, he⟩
  obtain ⟨L, hLarc, hLne, _, hLy, _⟩ := propagate A I.omitNullary (fun _ => Set.univ)
    y (P y) (.PC σ) (omission_preserves_compatibility hcompat) hI0cycle htop htoparc
    (Or.inr (Or.inr ⟨σ, rfl⟩)) hPc
  have hLle : L ≤ P := by
    intro x
    by_cases hx : x = y
    · subst x
      exact hLy
    · rw [show P x = Set.univ from pinClass_at_other q hx]
      exact Set.subset_univ _
  have hcopyarc : J.ArcConsistentCap (fun x => L (parent x)) :=
    expandedCover_arcConsistent (fun x => ⟨⟨(hLne x).choose, (hLne x).choose_spec⟩⟩)
      (expandedCover_cap L hcover0) hLarc
  have hgreat := arcClosure_greatest J U
  have hTne (x : W) : (T x).Nonempty := by
    obtain ⟨c, hc⟩ := hLne (parent x)
    exact ⟨c, hgreat.2 (show (fun z => L (parent z)) ≤ U ∧
      J.ArcConsistentCap (fun z => L (parent z)) from ⟨fun z => hLle (parent z), hcopyarc⟩) x hc⟩
  have hTstrong (x : W) : isStrong (B x) () (T x) := by
    have hx := strongArcPruning B J U hJcomp hJcycle.1 (fun z => hPstrong (parent z)) hTne x
    exact Strong.IsStrongIn.trans hx.1 hx.2
  have hfail : ¬ (J.cap T).Solvable := by
    intro ht
    obtain ⟨b, hb, hcap⟩ := (J.cap_solvable_iff _).mp ht
    exact hq ((J.cap_solvable_iff U).mpr ⟨b, hb, fun x => hgreat.1.1 x (hcap x)⟩)
  obtain ⟨K, _, _, hKcomp, hdesc, hKcrucial⟩ := J.exists_crucial_descendant B T hTne hJcomp hfail
  have hJK := hdesc.isExpandedCover
  have hKcover : IsExpandedCover I parent K := expandedCover_trans hcover hJK
  let Kamb : AmbientTableInstance (fun x => D (parent x)) :=
    ⟨K, hW, fun x => hD (parent x), fun x => hne (parent x)⟩
  have hJrows (k : J.Index) : (J.table k).rows.Nonempty :=
    ⟨_, expandedCover_lift_solution hcover a ha k⟩
  obtain ⟨hKcycle, hKirr⟩ :=
    TableInstance.expandedCover_preserves_supported_incidence_consistency Jamb id Kamb
      hJK hJcycle hJirr hJrows
  have hKrows (k : K.Index) : (K.table k).rows.Nonempty :=
    ⟨_, expandedCover_lift_solution hKcover a ha k⟩
  refine ⟨W, hW, parent, J, K, q, hcover0, hcover, hJcomp, hJscope, hJcycle, hJirr,
    hJne, hq, hmax, hPc, hgreat.1.1, hgreat.1.2, hTne, hTstrong, ?_, hdesc, hJK,
    hKcover, hKcomp, crucial_nonempty_scopes hKcrucial hKrows, hKcycle, hKirr,
    TableInstance.arcConsistentCap_of_descendant T hdesc hgreat.1.2, hKcrucial⟩
  intro x
  obtain ⟨Y, hY, p, H, r, hpr, htree, hval⟩ := arcPruning_treeWitness J U x
  exact ⟨Y, hY, p, H, r, hpr, htree, expandedCover_trans hcover (treeCover_isExpandedCover htree),
    hval⟩

end TopicsUA.CSP

universe v8_closure_4f56748ea13ea57f_u0 v8_closure_4f56748ea13ea57f_u1
theorem _root_.«TopicsUA».«CSP».«maximalMissingPolynomialClass» : _root_.«TopicsUA».«CSP».«MaximalMissingPolynomialClassSpec».«maximalMissingPolynomialClass».{v8_closure_4f56748ea13ea57f_u0, v8_closure_4f56748ea13ea57f_u1} :=
  @_root_.«TopicsUA».«CSP».«maximalMissingPolynomialClass_conditional».{v8_closure_4f56748ea13ea57f_u0, v8_closure_4f56748ea13ea57f_u1} (@_root_.«TopicsUA».«CSP».«propagateSingleCap».{v8_closure_4f56748ea13ea57f_u0, v8_closure_4f56748ea13ea57f_u1})
