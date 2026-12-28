import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLocalStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.CohomologyPairs
open P202.Cellular P202.Topology P202Specs.Topology Set Topology
open scoped unitInterval
universe u v
namespace JointTopology.Homotopy.HLocalTest
open LocalSystems CellChains HCG.Spec HReplacements.Spec
open private classes from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {X Y U V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V]

private def Good (D : Type u) [AddCommGroup D] (f : C(X,Y)) : Prop :=
  ∀ q : ℤ, IsIso ((ordinaryCohomologyFunctor ℤ D q).map (TopCat.ofHom f).op)

open CategoryTheory.Limits P202Specs.MayerVietoris P202Specs.CohomologyExcisionMV

variable {D : Type u} [AddCommGroup D]

private lemma pull_comp (f : C(X,Y)) (g : C(Y,V)) (q : ℤ) :
    (ordinaryCohomologyFunctor ℤ D q).map (TopCat.ofHom (g.comp f)).op =
    (ordinaryCohomologyFunctor ℤ D q).map (TopCat.ofHom g).op ≫
    (ordinaryCohomologyFunctor ℤ D q).map (TopCat.ofHom f).op :=
  Functor.map_comp (ordinaryCohomologyFunctor ℤ D q) (TopCat.ofHom g).op (TopCat.ofHom f).op

private lemma Good.comp {f : C(X,Y)} {g : C(Y,V)} (hg : Good D g) (hf : Good D f) :
    Good D (g.comp f) := by
  intro q
  rw [pull_comp]
  have := hf q
  have := hg q
  infer_instance

private lemma Good.cancel {f : C(X,Y)} {g : C(Y,V)} (hg : Good D g)
    (h : Good D (g.comp f)) : Good D f := by
  intro q
  have a := h q
  rw [pull_comp] at a
  have := hg q
  exact IsIso.of_isIso_comp_left ((ordinaryCohomologyFunctor ℤ D q).map (TopCat.ofHom g).op) _

private lemma invariant {f g : C(X,Y)} (H : f.Homotopy g) (q : ℤ) :
    (ordinaryCohomologyFunctor ℤ D q).map (TopCat.ofHom f).op =
    (ordinaryCohomologyFunctor ℤ D q).map (TopCat.ofHom g).op :=
  (P202.CohomologyPairs.homotopy_invariant ℤ D).1 H q

private lemma retract (p : C(X,Y)) (s : C(Y,X)) (e : ∀ y, p (s y) = y)
    (H : (ContinuousMap.id X).Homotopy (s.comp p)) : Good D p := by
  intro q
  let F := ordinaryCohomologyFunctor ℤ D q
  refine ⟨F.map (TopCat.ofHom s).op,?_,?_⟩
  · rw [← pull_comp, show p.comp s = ContinuousMap.id Y from ContinuousMap.ext e]
    exact F.map_id _
  · rw [← pull_comp,← invariant H]
    exact F.map_id _

/-- If the overlap restricts isomorphically from the right, the difference map
is epic. Exactness then detects a global class on the left piece alone. -/
private lemma mv (C : CoverPair.{u,u}) (p : C(C.pair.space,X))
    (hl : Good D (p.comp C.leftInclusion.map.hom))
    (hr : Good D C.toRight.map.hom) : Good D p := by
  obtain ⟨_,_,δ,⟨ex,_⟩,_⟩ := (P202.CohomologyExcisionMV.mayer_vietoris ℤ D).2
  have inj (q : ℤ) : Mono (restrictions ℤ D C (q+1)) := by
    have hi : IsIso ((ordinaryCohomologyFunctor ℤ D q).map C.toRight.map.op) := hr q
    have he : Epi (difference ℤ D C q) := by
      have hrn : Epi (biprod.inr ≫ difference ℤ D C q) := by
        rw [difference,biprod.inr_desc]
        infer_instance
      exact epi_of_epi biprod.inr _
    apply ((ex C q).exact 2).mono_g
    change δ C q = 0
    rw [← cancel_epi (difference ℤ D C q), comp_zero]
    exact ((ex C q).sc 1).zero
  intro q
  let F := ordinaryCohomologyFunctor ℤ D q
  have hj : Mono (restrictions ℤ D C q) := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, q = n+1 := ⟨q-1,by omega⟩
    subst q
    exact inj n
  have hi : IsIso (F.map C.toRight.map.op) := hr q
  have hm : Mono (F.map C.leftInclusion.map.op) := by
    constructor
    intro W a b hab
    apply (cancel_mono (restrictions ℤ D C q)).mp
    apply biprod.hom_ext
    · simpa only [restrictions,Category.assoc,biprod.lift_fst] using hab
    · simp only [restrictions,Category.assoc,biprod.lift_snd]
      apply (cancel_mono (F.map C.toRight.map.op)).mp
      have sq : F.map C.rightInclusion.map.op ≫ F.map C.toRight.map.op =
          F.map C.leftInclusion.map.op ≫ F.map C.toLeft.map.op := by
        rw [← F.map_comp,← F.map_comp]
        rfl
      rw [Category.assoc,Category.assoc,sq,← Category.assoc,← Category.assoc,hab]
  have h := hl q
  rw [pull_comp] at h
  have hk : IsIso (F.map (TopCat.ofHom p).op ≫ F.map C.leftInclusion.map.op) := h
  have he := epi_of_epi (F.map (TopCat.ofHom p).op) (F.map C.leftInclusion.map.op)
  have := isIso_of_mono_of_epi (F.map C.leftInclusion.map.op)
  exact IsIso.of_isIso_comp_right _ (F.map C.leftInclusion.map.op)

private def inc (S : Set X) : C(S,X) := ⟨Subtype.val,continuous_subtype_val⟩

private lemma vertical (T : Set (I × X)) (S : Set T) (t : I)
    (p : C(S,Y)) (s : C(Y,S)) (e : ∀ y, p (s y) = y)
    (endpt : ∀ z, (s (p z)).val.val = (t,z.val.val.2))
    (stay : ∀ z : S, ∀ r : I, ∃ h : (Icc.convexComb z.val.val.1 t r,z.val.val.2) ∈ T,
      (⟨_,h⟩ : T) ∈ S) : Good D p := by
  choose a b using stay
  apply retract p s e
  exact {
    toFun := fun z => ⟨⟨_,a z.2 z.1⟩,b z.2 z.1⟩
    continuous_toFun := by
      have hc : Continuous fun z : I × S => z.2.val.val :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      exact ((Icc.continuous_convexComb_prod.comp
        (hc.fst.prodMk (continuous_const.prodMk continuous_fst))).prodMk hc.snd).subtype_mk _
        |>.subtype_mk _
    map_zero_left := fun z => Subtype.ext (Subtype.ext (Prod.ext (Icc.convexComb_zero _ _) rfl))
    map_one_left := fun z => Subtype.ext (Subtype.ext
      (by dsimp only [ContinuousMap.comp_apply]; rw [endpt]; exact Prod.ext (Icc.convexComb_one _ _) rfl)) }

/-- The prism boundary is covered by the complements of the opposite ends.
Both pieces retract to X and their intersection retracts to A. -/
private lemma prism [CWStructure X] (A : Subcomplex X) (h : Good D (inc A.carrier)) :
    Good D (inc (cylinderRelativeSet A)) := by
  let T := cylinderRelativeSet A
  let L : Set T := {z | z.val.1 < 1}
  let R : Set T := {z | 0 < z.val.1}
  let P : P202Specs.RelativeSingularChains.Pair := ⟨TopCat.of T,∅⟩
  let C : CoverPair.{u,u} := CoverPair.ofSets P L R
    (isOpen_lt continuous_subtype_val.fst continuous_const)
    (isOpen_lt continuous_const continuous_subtype_val.fst) (by
      apply eq_univ_of_forall
      intro z
      exact (lt_or_ge z.val.1 1).imp_right (fun h => zero_lt_one.trans_le h))
  let q : C(I × X,X) := ⟨Prod.snd,continuous_snd⟩
  have hq : Good D q := by
    apply retract q (⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩) (fun _ => rfl)
    exact {
      toFun := fun z => (Icc.convexComb z.2.1 0 z.1,z.2.2)
      continuous_toFun := (Icc.continuous_convexComb_prod.comp
        (continuous_snd.fst.prodMk (continuous_const.prodMk continuous_fst))).prodMk continuous_snd.snd
      map_zero_left := fun _ => Prod.ext (Icc.convexComb_zero _ _) rfl
      map_one_left := fun _ => Prod.ext (Icc.convexComb_one _ _) rfl }
  let p := q.comp (inc T)
  apply hq.cancel
  apply mv C p
  · let s : C(X,L) := ⟨fun x => ⟨⟨(0,x),Or.inl rfl⟩,show (0 : I) < 1 from zero_lt_one⟩,
      ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _⟩
    apply vertical T L 0 _ s (fun _ => rfl) (fun _ => rfl)
    intro z r
    have zl : z.val.val.1 < 1 := z.property
    have b : Icc.convexComb z.val.val.1 0 r ≤ z.val.val.1 := by
      rw [← Icc.convexComb_symm _ _ r]
      exact Icc.convexComb_le (show (0 : I) ≤ _ from bot_le) _
    refine ⟨?_,b.trans_lt zl⟩
    rcases z.val.property with hz|hz|hz
    · exact Or.inl (by rw [hz,Icc.convexComb_eq])
    · exact (zl.ne hz).elim
    · exact Or.inr (Or.inr hz)
  · have hr : Good D (p.comp (inc R)) := by
      let s : C(X,R) := ⟨fun x => ⟨⟨(1,x),Or.inr (Or.inl rfl)⟩,show (0 : I) < 1 from zero_lt_one⟩,
        ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _⟩
      apply vertical T R 1 _ s (fun _ => rfl) (fun _ => rfl)
      intro z r
      have zr : 0 < z.val.val.1 := z.property
      refine ⟨?_,zr.trans_le (Icc.le_convexComb (show _ ≤ (1 : I) from le_top) _)⟩
      rcases z.val.property with hz|hz|hz
      · exact (zr.ne hz.symm).elim
      · exact Or.inr (Or.inl (by rw [hz,Icc.convexComb_eq]))
      · exact Or.inr (Or.inr hz)
    let S := L ∩ R
    have side (z : S) : z.val.val.2 ∈ A.carrier :=
      z.val.property.resolve_left (ne_of_gt z.property.2) |>.resolve_left (ne_of_lt z.property.1)
    let d : C(S,A) := ⟨fun z => ⟨_,side z⟩,
      (continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _⟩
    apply hr.cancel
    change Good D ((inc A.carrier).comp d)
    apply h.comp
    obtain ⟨t,ht,ht'⟩ := exists_between (zero_lt_one : (0 : I) < 1)
    let s : C(A,S) := ⟨fun x => ⟨⟨(t,x.val),Or.inr (Or.inr x.property)⟩,ht',ht⟩,
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _⟩
    apply vertical T S t _ s (fun _ => rfl) (fun _ => rfl)
    intro z r
    refine ⟨Or.inr (Or.inr (side z)),?_⟩
    have hl : z.val.val.1 < 1 := z.property.1
    have hb : 0 < z.val.val.1 := z.property.2
    change Icc.convexComb z.val.val.1 t r < 1 ∧ 0 < Icc.convexComb z.val.val.1 t r
    rcases le_total z.val.val.1 t with a|a
    · exact ⟨(Icc.convexComb_le a _).trans_lt ht',hb.trans_le (Icc.le_convexComb a _)⟩
    · rw [← Icc.convexComb_symm _ _ r]
      exact ⟨(Icc.convexComb_le a _).trans_lt hl,ht.trans_le (Icc.le_convexComb a _)⟩

/-- Transfer exactness from the usual integral singular cochain sequence to
the relative constant system used for the obstruction groups. -/
private lemma relative (P : P202Specs.RelativeSingularChains.Pair.{u})
    (D : Type u) [AddCommGroup D] (h : ∀ q : ℤ,
      IsIso ((ordinaryCohomologyFunctor ℤ D q).map P.inclusion.op)) (n : ℕ) :
    let L := constant P.space (ModuleCat.of ℤ D)
    ∀ z : RelativeCochain P L (n+1), relativeCoboundary P L (n+1) z = 0 →
      ∃ t, relativeCoboundary P L n t = z := by
  let M := ModuleCat.of ℤ D
  let L := constant P.space M
  let K := relativeCochains ℤ D P
  obtain ⟨hs,_⟩ := P202.CohomologyPairs.long_exact ℤ D
  have iso (q : ℤ) : IsIso (homologyMap (cochainSequence ℤ D P).g q) := h q
  have ex : K.ExactAt ((n+1 : ℕ) : ℤ) :=
    (shortExact_of_degreewise_shortExact _ (hs P)).exactAt_X₁ _
      (by have := iso ((n+1 : ℕ) : ℤ); infer_instance) (fun i _ => by have := iso i; infer_instance)
  choose e he using fun i => ((Compare.constants M i).2.1 P).2
  let E (i : ℕ) := (e i).trans (quotientCochainsEquiv ℤ D P i).symm
  have ev (i : ℕ) (b : RelativeCochain P L i) (c : P202Specs.SingularChains.Chains ℤ P.space i) :
      ordinaryCochainsEquiv ℤ D P.space i ((relativeToAbsolute ℤ D P).f i (E i b)) c =
        Compare.evaluate P.space M i b.val c := by
    rw [← P202.CohomologyPairs.quotient_identification]
    dsimp only [E,LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply]
    exact he i b c
  have comm (i : ℕ) (b : RelativeCochain P L i) :
      E (i+1) (relativeCoboundary P L i b) = K.d i ((i+1 : ℕ) : ℤ) (E i b) := by
    apply (quotientCochainsEquiv ℤ D P (i+1)).injective
    apply LinearMap.ext
    intro c
    induction c using Submodule.Quotient.induction_on with
    | _ c =>
      rw [P202.CohomologyPairs.quotient_identification,ev,
        P202.CohomologyPairs.quotient_identification]
      have eq := ConcreteCategory.congr_hom ((relativeToAbsolute ℤ D P).comm (i : ℤ) ((i+1 : ℕ) : ℤ)) (E i b)
      simp only [ConcreteCategory.comp_apply] at eq
      dsimp only [K]
      rw [← eq]
      generalize ht : (relativeToAbsolute ℤ D P).f (i : ℤ) (E i b) = t
      have a := P202.CohomologyPairs.natural_coboundary ℤ D P.space i
        (ordinaryCochainsEquiv ℤ D P.space i t) c
      rw [LinearEquiv.symm_apply_apply,← ht,ev] at a
      rw [← ht,a]
      exact ((Compare.constants M i).1 P.space).2.2.2 b.val c
  intro _ z hz
  rw [exactAt_iff' _ (n : ℤ) _ ((n+2 : ℕ) : ℤ) (by simp) (by simp; omega)] at ex
  obtain ⟨t,ht⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex (E (n+1) z)
    (show K.d _ ((n+2 : ℕ) : ℤ) (E (n+1) z) = 0 by rw [← comm,hz,map_zero])
  refine ⟨(E n).symm t,(E (n+1)).injective ?_⟩
  rw [comm,LinearEquiv.apply_symm_apply]
  exact ht

private def Ext (S : Set X) (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ a : C(S,Y), ∃ g : C(X,Y), ∀ z : S, g z.val = a z

private lemma fixed [CWStructure X] (A : Subcomplex X)
    (ex : Ext (cylinderRelativeSet A) Y) (f g : C(X,Y)) (h : EqOn f g A.carrier) :
    f.HomotopicRel g A.carrier := by
  let S := cylinderRelativeSet A
  obtain ⟨t,ht,ht'⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  let b : C(S,Y) :=
    { toFun := fun z => if z.val.1 ≤ t then f z.val.2 else g z.val.2
      continuous_toFun := by
        apply Continuous.if_le (f.continuous.comp continuous_subtype_val.snd)
          (g.continuous.comp continuous_subtype_val.snd) continuous_subtype_val.fst continuous_const
        intro z he
        rcases z.property with a|a|a
        · exact (ht.ne (a.symm.trans he)).elim
        · exact (ht'.ne (he.symm.trans a)).elim
        · exact h a }
  obtain ⟨G,hG⟩ := ex b
  exact ⟨{ toFun := G
           continuous_toFun := G.continuous
           map_zero_left := fun x =>
             (hG ⟨(0,x),Or.inl rfl⟩).trans (ite_eq_left ht.le)
           map_one_left := fun x =>
             (hG ⟨(1,x),Or.inr (Or.inl rfl)⟩).trans (ite_eq_right (not_le.mpr ht'))
           prop' := by
             intro s x hx
             refine (hG ⟨(s,x),Or.inr (Or.inr hx)⟩).trans ?_
             change (if s ≤ t then f x else g x) = f x
             rw [h hx,ite_self] }⟩

private lemma reflect [CWStructure X] (A : Subcomplex X)
    (ex : Ext (cylinderRelativeSet A) Y) {i : C(U,X)} (hi : IsClosedEmbedding i)
    (ha : A.carrier = range i) (a : U) (f g : C(X,Y))
    (H : (f.comp i).HomotopicRel (g.comp i) {a}) : f.HomotopicRel g {i a} := by
  obtain ⟨D⟩ := H
  let e := hi.isEmbedding.toHomeomorph
  let j : C(A,U) := ⟨fun z => e.symm ⟨z.val,ha ▸ z.property⟩,
    e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have ij (z : A) : i (j z) = z.val := congrArg Subtype.val
    (e.apply_symm_apply ⟨z.val,ha ▸ z.property⟩)
  let K : (f.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion A)).Homotopy
      (g.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion A)) :=
    { toFun := fun z => D (z.1,j z.2)
      continuous_toFun := D.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))
      map_zero_left := fun z => (D.apply_zero _).trans (congrArg f (ij z))
      map_one_left := fun z => (D.apply_one _).trans (congrArg g (ij z)) }
  obtain ⟨F,L,hL⟩ := cwHomotopyExtension X Y A f _ K
  have ag : EqOn F g A.carrier := by
    intro x hx
    exact (L.apply_one x).symm.trans ((hL 1 ⟨x,hx⟩).trans (K.apply_one _))
  let w : A := ⟨i a,ha.symm ▸ mem_range_self a⟩
  have hw : j w = a := hi.injective (ij w)
  obtain ⟨Q⟩ := fixed A ex F g ag
  have l : f.HomotopicRel F {i a} := by
    refine ⟨{ toHomotopy := L, prop' := ?_ }⟩
    rintro t _ rfl
    refine (hL t w).trans ?_
    change D (t,j w) = f (i a)
    rw [hw,D.eq_fst _ (mem_singleton a)]
    rfl
  apply l.trans
  exact ⟨{ toHomotopy := Q.toHomotopy
           prop' := by rintro t _ rfl; exact Q.eq_fst _ w.property }⟩

open P202.Topology.CellularApproximation.Cylinder

/-- The weak comparison lifts the tower extension relative to the entire subcomplex. -/
private lemma extend [CWStructure Y] [SimplyConnectedSpace Y] (y : Y)
    (hy : y ∈ skeleton Y 0) [CWStructure X] [ConnectedSpace X]
    (A : Subcomplex X) (ha : A.carrier.Nonempty)
    (h : ∀ r, Good (HObCo.Spec.M r y) (inc A.carrier)) : Ext A.carrier Y := by
  obtain ⟨_,_,_,c,_,_,wc,ext⟩ := HLocalStage.extension.{u,u} Y y hy
  have van : HLocalStage.Spec.Vanishing A y := fun r =>
    relative (total A) (HObCo.Spec.M r y) (h r) (r+2)
  intro a
  obtain ⟨k,hk⟩ := ext X A ha van a
  obtain ⟨g,hg,_⟩ := HWeakLift.lift c.map wc X A k a (fun z => (hk z).symm)
  exact ⟨g,hg⟩

private lemma pair [CWStructure Y] [SimplyConnectedSpace Y] (y : Y)
    (hy : y ∈ skeleton Y 0) [CWStructure X] [ConnectedSpace X]
    (A : Subcomplex X) (ha : A.carrier.Nonempty)
    (h : ∀ r, Good (HObCo.Spec.M r y) (inc A.carrier)) :
    Ext A.carrier Y ∧ Ext (cylinderRelativeSet A) Y := by
  refine ⟨extend y hy A ha h,?_⟩
  let := cylinderCWStructure X
  obtain ⟨B,hB⟩ := cylinderCW_relativeSubcomplex X A
  rw [← hB]
  apply extend y hy B
  · rw [hB]
    exact ⟨(0,ha.choose),Or.inl rfl⟩
  rw [hB]
  exact fun r => prism A (h r)

private lemma restrictionsGood {i : C(U,X)} (hi : IsClosedEmbedding i)
    (S : Set X) (hs : S = range i) (h : Good D i) : Good D (inc S) := by
  subst S
  let e := hi.isEmbedding.toHomeomorph
  let j : C(range i,U) := ⟨e.symm,e.symm.continuous⟩
  have hj : Good D j := by
    let k : C(U,range i) := ⟨e,e.continuous⟩
    apply retract j k e.symm_apply_apply
    rw [show k.comp j = ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply]
    exact .refl _
  rw [show inc (range i) = i.comp j from ContinuousMap.ext fun z =>
    congrArg Subtype.val (e.apply_symm_apply z).symm]
  exact h.comp hj

/-- Descend strict extension and relative uniqueness across the cylinder retraction. -/
private lemma test [CWStructure Y] [SimplyConnectedSpace Y] (y : Y)
    (hy : y ∈ skeleton Y 0) [CWStructure X] [ConnectedSpace X]
    (a : U) (b : V) (f : PointedMap U V a b)
    (i : C(U,X)) (hi : IsClosedEmbedding i) (A : Subcomplex X) (ha : A.carrier = range i)
    (p : C(X,V)) (j : C(V,X)) (base : i a = j b) (pj : ∀ z, p (j z) = z)
    (K : (ContinuousMap.id X).HomotopyRel (j.comp p) {i a})
    (H : f.map.HomotopyRel (p.comp i) {a})
    (good : ∀ r, Good (HObCo.Spec.M r y) f.map) :
    ∃ F : basedClasses b y → basedClasses a y,
      Function.Bijective F ∧ ∀ g : basedMap b y,
        F (Quotient.mk (basedSetoid b y) g) =
          Quotient.mk (basedSetoid a y) ⟨g.val.comp f.map,(congrArg g.val f.point).trans g.property⟩ := by
  have gi (r : ℕ) : Good (HObCo.Spec.M r y) i := by
    apply (retract p j pj K.toHomotopy).cancel
    intro q
    rw [← invariant H.toHomotopy]
    exact good r q
  obtain ⟨ext,uniq⟩ := pair y hy A ⟨i a,ha.symm ▸ mem_range_self a⟩
    (fun r => restrictionsGood hi _ ha (gi r))
  apply classes (basedSetoid b y) (basedSetoid a y)
    (fun g => ⟨g.val.comp f.map,(congrArg g.val f.point).trans g.property⟩)
  · intro g k
    constructor
    · intro h
      have hm : ((g.val.comp p).comp i).HomotopicRel ((k.val.comp p).comp i) {a} :=
        (ContinuousMap.HomotopicRel.symm ⟨H.compContinuousMap g.val⟩).trans
          (ContinuousMap.HomotopicRel.trans h ⟨H.compContinuousMap k.val⟩)
      obtain ⟨L⟩ := reflect A uniq hi ha a _ _ hm
      change g.val.HomotopicRel k.val {b}
      have hh : ((g.val.comp p).comp j).HomotopicRel ((k.val.comp p).comp j) {b} := by
        refine ⟨{ toHomotopy := L.toHomotopy.compContinuousMap j, prop' := ?_ }⟩
        rintro t _ rfl
        exact L.eq_fst _ base.symm
      rwa [show (g.val.comp p).comp j = g.val from ContinuousMap.ext fun z => congrArg g.val (pj z),
        show (k.val.comp p).comp j = k.val from ContinuousMap.ext fun z => congrArg k.val (pj z)] at hh
    · rintro ⟨L⟩
      exact ⟨{ toHomotopy := L.toHomotopy.compContinuousMap f.map
               prop' := by rintro t _ rfl; exact L.eq_fst _ f.point }⟩
  · intro g
    rw [ha] at ext
    let e := hi.isEmbedding.toHomeomorph
    obtain ⟨k,hk⟩ := ext (g.val.comp ⟨e.symm,e.symm.continuous⟩)
    have eq : k.comp i = g.val := ContinuousMap.ext fun x =>
      (hk (e x)).trans (congrArg g.val (e.symm_apply_apply x))
    refine ⟨⟨k.comp j,(congrArg k base.symm).trans
      ((DFunLike.congr_fun eq a).trans g.property)⟩,?_⟩
    change ((k.comp j).comp f.map).HomotopicRel g.val {a}
    apply ContinuousMap.HomotopicRel.trans ⟨H.compContinuousMap (k.comp j)⟩
    rw [← eq]
    apply ContinuousMap.HomotopicRel.symm
    exact ⟨{ toHomotopy := (K.compContinuousMap k).toHomotopy.compContinuousMap i
             prop' := by rintro t _ rfl; exact (K.compContinuousMap k).eq_fst _ (mem_singleton _) }⟩

theorem locality : Spec.locality.{u,v} := by
  intro B _ Y _ _ _ y hy crit U V _ _ _ _ _ _ a b ha hb f hf
  obtain ⟨L,hL⟩ := CellularApproximation.exists_vertexSubcomplex a ha
  obtain ⟨g,cg,⟨H⟩⟩ := relativeCellularApproximation L f.map (by
    rw [hL]
    rintro n x ⟨rfl,_⟩
    rw [f.point]
    exact CellularApproximation.skeleton_mono (by omega) hb)
  rw [hL] at H
  let d : basedMap a b := ⟨g,(H.apply_one a).symm.trans
    ((H.eq_fst 1 (mem_singleton a)).trans f.point)⟩
  let := C1_6.cwGenerated U
  let := C1_6.cwGenerated V
  obtain ⟨cw,⟨ci,hi,A,hA,_⟩,_⟩ := HCWCylinder.reduced d cg ha
  obtain ⟨gen,_,base,_,cj,cp,pj,D,d0,d1,fix⟩ := HCylinder.reduced d
  let i : C(U,reducedCylinder d) := ⟨_,ci⟩
  let p : C(reducedCylinder d,V) := ⟨_,cp⟩
  let j : C(V,reducedCylinder d) := ⟨_,cj⟩
  let K : (ContinuousMap.id (reducedCylinder d)).HomotopyRel (j.comp p) {i a} :=
    { toFun := fun z => D (HCG.forgetK.symm (z.2,z.1))
      continuous_toFun := D.continuous.comp ((HCGMaps.product (reducedCylinder d) I).comp continuous_swap)
      map_zero_left := d0
      map_one_left := d1
      prop' := by
        rintro t _ rfl
        change D (HCG.forgetK.symm (reducedIn d a,t)) = reducedIn d a
        rw [base,fix] }
  let := CWTopology.localPaths V
  let : PathConnectedSpace V := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace (reducedCylinder d) :=
    ⟨⟨i a⟩,fun x z => (Joined.trans ⟨K.evalAt x⟩
      ((Joined.map (PathConnectedSpace.joined (p x) (p z)) j.continuous).trans
        (Joined.symm ⟨K.evalAt z⟩)))⟩
  exact test y hy a b f i hi A hA p j base pj K H (fun r => crit r ha hb f hf)

end JointTopology.Homotopy.HLocalTest
